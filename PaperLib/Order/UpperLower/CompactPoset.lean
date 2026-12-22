module

public import PaperLib.Order.Heyting.PosetComb
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Topology.Order.Hom.Esakia

/-!
# Compact Posets, Maximal Cones, Strict Depth, Antichain Width, and Alpha/Beta Reductions

Reusable order-theoretic infrastructure for maximal elements, maximal cones above a point, compact
posets, strict point depth and antichain width bridged to `PaperLib.Order.Heyting.PosetComb`,
immediate successors (`CovBy`), quotient-order $\alpha$- and $\beta$-reductions (Bezhanishvili
2006, Def. 3.1.4), and Bezhanishvili's finite factorization step for non-injective
pseudo-epimorphisms.

## Main declarations

- `Order.maximalElements`, `Order.maxElements`, `Order.maximalAbove`, `Order.IsCompactPoset`,
  `Order.instIsCompactPosetOfWellFoundedGT`, `Order.isCompactPoset_of_finite`,
  `OrderIso.isCompactPoset_iff`, `PseudoEpimorphism.map_isMax`,
  `PseudoEpimorphism.image_maximalAbove_subset`, `PseudoEpimorphism.image_maximalAbove`,
  `PseudoEpimorphism.image_maxElements`, `PseudoEpimorphism.isCompactPoset_of_surjective`.
- `Order.strictPointDepth`, `Order.strictPointDepth_add_one`, `Order.strictPointDepth_eq_sub_one`,
  `Order.strictPointDepth_eq_zero_iff_isMax`, `Order.posetDepth_eq_sup_strictPointDepth_add_one`,
  `Order.antichainWidth`, `Order.antichainWidth_le_iff`, `Order.card_le_antichainWidth`,
  `Order.exists_isAntichain_card_eq_antichainWidth`, `OrderIso.antichainWidth_eq`.
- `Order.immediateSucc`, `Order.mem_immediateSucc_iff_covBy`,
  `Order.nonempty_immediateSucc_iff_not_isMax`, `Order.immediateSucc_upperClosure_eq_Ioi`,
  `Order.immediateSucc_eq_iff_Ioi_eq`, `Order.immediateSucc_eq_singleton_iff`.
- `Order.IsAlphaPair`, `Order.IsBetaPair`, `Order.alphaRetract`, `Order.BetaQuot`,
  `Order.betaQuotMap`, `Order.IsAlphaReduction`, `Order.IsBetaReduction`,
  `Order.IsAlphaPair.factor`, `Order.IsBetaPair.factor`,
  `Order.IsAlphaPair.orderIsoOfIdentifiesPair`, `Order.IsBetaPair.orderIsoOfIdentifiesPair`,
  `PseudoEpimorphism.exists_alpha_or_beta_pair_of_not_injective`,
  `PseudoEpimorphism.exists_alpha_or_beta_pair_nonMax_of_not_injective_of_injOn_maxElements`,
  `Order.no_alphaPair_iff_forall_immediateSucc_nontrivial`,
  `Order.no_nonMax_betaPair_iff_forall_immediateSucc_ne`,
  `Order.forall_injective_of_injOn_maxElements_iff_no_pairs`.

## References

* Ivan Chajda, Helmut Länger, *The logic with unsharp implication and negation*,
  arXiv:2301.02205 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Order

/-! ### Maximal sets, maximal cones, and compact posets -/

section MaximalElements
variable {P : Type*} [PartialOrder P]

/-- The set of maximal elements of a subset `s` of a partially ordered set `P`. -/
def maximalElements (s : Set P) : Set P := {q ∈ s | ∀ q' ∈ s, q ≤ q' → q' = q}

theorem maximalElements_def (s : Set P) :
    maximalElements s = {q ∈ s | ∀ q' ∈ s, q ≤ q' → q' = q} := rfl

@[simp, grind =] lemma mem_maximalElements_iff {s : Set P} {q : P} :
    q ∈ maximalElements s ↔ q ∈ s ∧ ∀ q' ∈ s, q ≤ q' → q' = q := Iff.rfl

/-- The maximal elements of any subset of a partial order form an antichain. -/
theorem isAntichain_maximalElements (s : Set P) : IsAntichain (· ≤ ·) (maximalElements s) :=
  fun _ hq _ hr hne hqr ↦ hne (hq.2 _ hr.1 hqr).symm

/-- Bridge to Mathlib's `Maximal`: `q ∈ maximalElements s ↔ Maximal (· ∈ s) q`. -/
theorem mem_maximalElements_iff_maximal {s : Set P} {q : P} :
    q ∈ maximalElements s ↔ Maximal (· ∈ s) q :=
  ⟨fun ⟨hqs, hmax⟩ ↦ ⟨hqs, fun _ hy hqy ↦ (hmax _ hy hqy).le⟩,
    fun ⟨hqs, hmax⟩ ↦ ⟨hqs, fun _ hy hqy ↦ le_antisymm (hmax hy hqy) hqy⟩⟩

/-- Under `[WellFoundedGT P]`, every `x ∈ s` lies below a maximal element of `s`. -/
theorem exists_le_mem_maximalElements_of_wellFoundedGT [WellFoundedGT P] {s : Set P} {x : P}
    (hx : x ∈ s) : ∃ m ∈ maximalElements s, x ≤ m := by
  obtain ⟨m, hmax⟩ := exists_maximal_of_wellFoundedGT (fun y : P ↦ y ∈ s ∧ x ≤ y) ⟨x, hx, le_rfl⟩
  exact ⟨m, ⟨hmax.1.1, fun _ hqs hmq ↦
    le_antisymm (hmax.2 ⟨hqs, hmax.1.2.trans hmq⟩ hmq) hmq⟩, hmax.1.2⟩

/-- Every element of a finite subset `s` of a partial order lies below a maximal element of `s`. -/
theorem exists_le_mem_maximalElements_of_finite {s : Set P} (hs : s.Finite) {x : P} (hx : x ∈ s) :
    ∃ m ∈ maximalElements s, x ≤ m := by
  have hsub : {y : P | y ∈ s ∧ x ≤ y} ⊆ s := fun _ hy ↦ hy.1
  have : Finite {y : P // y ∈ s ∧ x ≤ y} := (hs.subset hsub).to_subtype
  obtain ⟨⟨m, hms, hxm⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun _ : {y : P // y ∈ s ∧ x ≤ y} ↦ True) ⟨⟨x, hx, le_rfl⟩, trivial⟩
  exact ⟨m, ⟨hms, fun q hqs hmq ↦
    le_antisymm (hmax.2 (y := ⟨q, hqs, hxm.trans hmq⟩) trivial hmq) hmq⟩, hxm⟩

/-- Every finite nonempty subset of a partial order has a maximal element. -/
theorem maximalElements_nonempty_of_finite {s : Set P} (hs : s.Finite) (hne : s.Nonempty) :
    (maximalElements s).Nonempty :=
  let ⟨_, hx⟩ := hne; let ⟨m, hm, _⟩ := exists_le_mem_maximalElements_of_finite hs hx; ⟨m, hm⟩

variable (P) in
/-- The set of globally maximal elements of a partially ordered set `P`. -/
def maxElements : Set P := {x : P | IsMax x}

variable (P) in
theorem maxElements_def : maxElements P = {x : P | IsMax x} := rfl

@[simp, grind =] lemma mem_maxElements_iff {x : P} : x ∈ maxElements P ↔ IsMax x := Iff.rfl

variable (P) in
/-- `Order.maxElements P` equals `Order.maximalElements Set.univ`. -/
theorem maxElements_eq_maximalElements_univ : maxElements P = maximalElements Set.univ := by
  ext x; simp only [mem_maxElements_iff, mem_maximalElements_iff, mem_univ, true_and, forall_const]
  exact ⟨fun hx _ hxq ↦ le_antisymm (hx hxq) hxq, fun hx q hxq ↦ (hx q hxq).le⟩

variable (P) in
/-- The set of globally maximal elements of a partial order is an antichain. -/
theorem isAntichain_maxElements : IsAntichain (· ≤ ·) (maxElements P) :=
  maxElements_eq_maximalElements_univ P ▸ isAntichain_maximalElements Set.univ

/-- On an upper set `s`, `q ∈ maximalElements s` iff `q ∈ s` and `IsMax q`. -/
theorem mem_maximalElements_iff_isMax_of_isUpperSet {s : Set P} (hs : IsUpperSet s) {q : P} :
    q ∈ maximalElements s ↔ q ∈ s ∧ IsMax q :=
  ⟨fun ⟨hqs, hmax⟩ ↦ ⟨hqs, fun r hqr ↦ (hmax r (hs hqr hqs) hqr).le⟩,
    fun ⟨hqs, hmax⟩ ↦ ⟨hqs, fun _ _ hqr ↦ le_antisymm (hmax hqr) hqr⟩⟩

/-- For an upper set `s`, `maximalElements s = s ∩ maxElements P`. -/
theorem maximalElements_eq_inter_maxElements_of_isUpperSet {s : Set P} (hs : IsUpperSet s) :
    maximalElements s = s ∩ maxElements P := by
  ext q; exact mem_maximalElements_iff_isMax_of_isUpperSet hs

/-- The cone of maximal elements lying above `x` in a partial order `P`. -/
def maximalAbove (x : P) : Set P := {m : P | x ≤ m ∧ IsMax m}

theorem maximalAbove_def (x : P) : maximalAbove x = {m : P | x ≤ m ∧ IsMax m} := rfl

@[simp, grind =] lemma mem_maximalAbove_iff {x m : P} : m ∈ maximalAbove x ↔ x ≤ m ∧ IsMax m :=
  Iff.rfl

/-- `Order.maximalAbove x` equals the maximal elements of `Set.Ici x`. -/
theorem maximalAbove_eq_maximalElements_Ici (x : P) :
    maximalAbove x = maximalElements (Set.Ici x) :=
  (maximalElements_eq_inter_maxElements_of_isUpperSet (IsUpperSet.Ici x)).symm

/-- `Order.maximalAbove` is antitone: `x ≤ y` implies `maximalAbove y ⊆ maximalAbove x`. -/
theorem maximalAbove_anti {x y : P} (hxy : x ≤ y) : maximalAbove y ⊆ maximalAbove x :=
  fun _ ⟨hym, hmax⟩ ↦ ⟨hxy.trans hym, hmax⟩

/-- If `x` is maximal, `Order.maximalAbove x = {x}`. -/
theorem maximalAbove_eq_singleton_of_isMax {x : P} (hx : IsMax x) : maximalAbove x = {x} := by
  ext m; simp only [mem_maximalAbove_iff, mem_singleton_iff]
  exact ⟨fun ⟨hxm, _⟩ ↦ le_antisymm (hx hxm) hxm, fun h ↦ h.symm ▸ ⟨le_rfl, hx⟩⟩

end MaximalElements

/-- A partially ordered set `P` is a *compact poset* if every element `x : P` lies below at least
one maximal element (`(maximalAbove x).Nonempty`). -/
class IsCompactPoset (P : Type*) [PartialOrder P] : Prop where
  /-- Every element `x : P` lies below some maximal element of `P`. -/
  exists_maximalAbove : ∀ x : P, (maximalAbove x).Nonempty

section CompactPosetAPI
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

variable (P) in
theorem isCompactPoset_def : IsCompactPoset P ↔ ∀ x : P, ∃ m : P, x ≤ m ∧ IsMax m :=
  ⟨fun h x ↦ h.exists_maximalAbove x, fun h ↦ ⟨h⟩⟩

variable (P) in
@[simp, grind =] lemma isCompactPoset_iff :
    IsCompactPoset P ↔ ∀ x : P, (maximalAbove x).Nonempty :=
  ⟨fun h ↦ h.exists_maximalAbove, fun h ↦ ⟨h⟩⟩

/-- Every partially ordered set with well-founded `>` (`[WellFoundedGT P]`) is a compact poset. -/
instance (priority := 100) instIsCompactPosetOfWellFoundedGT [WellFoundedGT P] :
    IsCompactPoset P where
  exists_maximalAbove x := by
    obtain ⟨m, hm, hxm⟩ :=
      exists_le_mem_maximalElements_of_wellFoundedGT (s := Set.univ) (x := x) (mem_univ x)
    rw [← maxElements_eq_maximalElements_univ] at hm; exact ⟨m, hxm, hm⟩

/-- Every finite partially ordered set is a compact poset. -/
theorem isCompactPoset_of_finite [Finite P] : IsCompactPoset P := inferInstance

private lemma isCompactPoset_of_orderIso (e : P ≃o Q) (hP : IsCompactPoset P) :
    IsCompactPoset Q where
  exists_maximalAbove q := by
    obtain ⟨m, hqm, hmax⟩ := hP.exists_maximalAbove (e.symm q)
    refine ⟨e m, by simpa only [e.apply_symm_apply] using e.monotone hqm, fun r hmr ↦ ?_⟩
    have h1 : m ≤ e.symm r := by rw [← e.symm_apply_apply m]; exact e.symm.monotone hmr
    simpa only [e.apply_symm_apply] using e.monotone (hmax h1)

/-- Compactness of posets is invariant under order isomorphism. -/
theorem _root_.OrderIso.isCompactPoset_iff (e : P ≃o Q) : IsCompactPoset P ↔ IsCompactPoset Q :=
  ⟨isCompactPoset_of_orderIso e, isCompactPoset_of_orderIso e.symm⟩

end CompactPosetAPI
end Order

namespace PseudoEpimorphism
open Order

/-- Every pseudo-epimorphism preserves maximal elements. -/
theorem map_isMax {P Q : Type*} [Preorder P] [Preorder Q] (f : PseudoEpimorphism P Q)
    {x : P} (hx : IsMax x) : IsMax (f x) := fun _ hq ↦ by
  obtain ⟨y, hxy, rfl⟩ := exists_map_eq_of_map_le f hq; exact f.monotone (hx hxy)

section PartialOrderMax
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Every pseudo-epimorphism maps `Order.maxElements P` into `Order.maxElements Q`. -/
theorem image_maxElements_subset (f : PseudoEpimorphism P Q) :
    f '' maxElements P ⊆ maxElements Q := by rintro _ ⟨_, hx, rfl⟩; exact f.map_isMax hx

/-- Every pseudo-epimorphism maps `Order.maximalAbove x` into `Order.maximalAbove (f x)`. -/
theorem image_maximalAbove_subset (f : PseudoEpimorphism P Q) (x : P) :
    f '' maximalAbove x ⊆ maximalAbove (f x) := by
  rintro _ ⟨_, ⟨hxm, hmax⟩, rfl⟩; exact ⟨f.monotone hxm, f.map_isMax hmax⟩

/-- Out of a compact poset, `f '' maximalAbove x = maximalAbove (f x)`. -/
theorem image_maximalAbove [IsCompactPoset P] (f : PseudoEpimorphism P Q) (x : P) :
    f '' maximalAbove x = maximalAbove (f x) := by
  refine Subset.antisymm (f.image_maximalAbove_subset x) fun q ⟨hfxq, hqmax⟩ ↦ ?_
  obtain ⟨y, hxy, rfl⟩ := exists_map_eq_of_map_le f hfxq
  obtain ⟨m, hym, hmmax⟩ := IsCompactPoset.exists_maximalAbove y
  exact ⟨m, ⟨hxy.trans hym, hmmax⟩, le_antisymm (hqmax (f.monotone hym)) (f.monotone hym)⟩

/-- A surjective pseudo-epimorphism out of a compact poset maps `maxElements P` onto
`maxElements Q`. -/
theorem image_maxElements [IsCompactPoset P] (f : PseudoEpimorphism P Q)
    (hf : Function.Surjective f) : f '' maxElements P = maxElements Q := by
  refine Subset.antisymm f.image_maxElements_subset fun q hqmax ↦ ?_
  obtain ⟨x, rfl⟩ := hf q; have hmem : f x ∈ maximalAbove (f x) := ⟨le_rfl, hqmax⟩
  rw [← f.image_maximalAbove x] at hmem; obtain ⟨m, hm, hfm⟩ := hmem; exact ⟨m, hm.2, hfm⟩

/-- Compactness of posets transfers along surjective pseudo-epimorphisms. -/
theorem isCompactPoset_of_surjective [IsCompactPoset P] (f : PseudoEpimorphism P Q)
    (hf : Function.Surjective f) : IsCompactPoset Q where
  exists_maximalAbove q := by
    obtain ⟨x, rfl⟩ := hf q; obtain ⟨m, hxm, hmax⟩ := IsCompactPoset.exists_maximalAbove x
    exact ⟨f m, f.monotone hxm, f.map_isMax hmax⟩

end PartialOrderMax
end PseudoEpimorphism

namespace Order

/-! ### Strict point depth and antichain width bridges -/

section StrictPointDepthAndAntichainWidth
variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

/-- The strict point depth of `p` in a finite partial order `P`: the maximum length of a strictly
ascending chain in `Set.Ioi p`. -/
noncomputable def strictPointDepth (p : P) : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, p < f i) ∧ StrictMono f}

theorem strictPointDepth_def (p : P) :
    strictPointDepth p =
      sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, p < f i) ∧ StrictMono f} := rfl

private lemma strictPointDepth_set_nonempty (p : P) :
    {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, p < f i) ∧ StrictMono f}.Nonempty :=
  ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

private lemma strictPointDepth_set_bddAbove (p : P) :
    BddAbove {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, p < f i) ∧ StrictMono f} :=
  ⟨Fintype.card P, fun _ hm ↦ hm.1⟩

/-- Every strictly monotone chain of length `m` strictly above `p` gives
`m ≤ strictPointDepth p`. -/
theorem le_strictPointDepth_of_strictMono {p : P} {m : ℕ} {f : Fin m → P}
    (hlt : ∀ i, p < f i) (hf : StrictMono f) : m ≤ strictPointDepth p :=
  le_csSup (strictPointDepth_set_bddAbove p) ⟨hf.card_le_fintype_card, f, hlt, hf⟩

/-- Adding `1` to `Order.strictPointDepth p` equals `Order.posetPointDepth p`. -/
@[grind =] theorem strictPointDepth_add_one (p : P) :
    strictPointDepth p + 1 = posetPointDepth p := by
  apply le_antisymm
  · have hmem : strictPointDepth p ∈
        {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, p < f i) ∧ StrictMono f} :=
      Nat.sSup_mem (strictPointDepth_set_nonempty p) (strictPointDepth_set_bddAbove p)
    obtain ⟨_, f, hf_lt, hf_mono⟩ := hmem
    refine le_posetPointDepth_of_isUpperChain (f := Fin.cons p f)
      ⟨Fin.cases le_rfl (fun k ↦ (hf_lt k).le), fun i j hij ↦
        Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ hf_lt j') j)
          (fun _ ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
            (fun _ h ↦ hf_mono (Fin.succ_lt_succ_iff.mp h)) j) i hij⟩
  · have h1 : 1 ≤ posetPointDepth p := one_le_posetPointDepth p
    have hmem : posetPointDepth p ∈
        {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, IsUpperChain p f} :=
      Nat.sSup_mem (posetPointDepth_set_nonempty p) (posetPointDepth_set_bddAbove p)
    obtain ⟨_, g, hg⟩ := hmem
    let d := posetPointDepth p - 1
    let f : Fin d → P := fun i ↦ g ⟨i.val + 1, by omega⟩
    have hd_le : d ≤ strictPointDepth p := le_strictPointDepth_of_strictMono (f := f)
      (fun i ↦ lt_of_le_of_lt (hg.1 ⟨0, by omega⟩) (hg.2 (Nat.zero_lt_succ i.val)))
      (fun _ _ hij ↦ hg.2 (Nat.add_lt_add_right hij 1))
    omega

@[simp, grind =] lemma strictPointDepth_eq_sub_one (p : P) :
    strictPointDepth p = posetPointDepth p - 1 := by have := strictPointDepth_add_one p; omega

/-- A point `p` in a finite partial order has strict depth `0` if and only if `p` is maximal. -/
theorem strictPointDepth_eq_zero_iff_isMax {p : P} : strictPointDepth p = 0 ↔ IsMax p := by
  refine ⟨fun h0 q hpq ↦ ?_, fun hmax ↦ Nat.eq_zero_of_le_zero
    (csSup_le (strictPointDepth_set_nonempty p) ?_)⟩
  · by_contra hnq
    have h1 : 1 ≤ strictPointDepth p := le_strictPointDepth_of_strictMono (f := fun _ : Fin 1 ↦ q)
      (fun _ ↦ lt_of_le_of_ne hpq fun h ↦ hnq h.ge) (Subsingleton.strictMono _)
    omega
  · rintro m ⟨_, f, hf_lt, _⟩; by_contra hpos
    exact not_lt_of_ge (hmax (hf_lt ⟨0, by omega⟩).le) (hf_lt ⟨0, by omega⟩)

/-- Strict point depth is antitone and strictly antitone on `<`. -/
theorem strictPointDepth_antitone {p q : P} (hpq : p ≤ q) :
    strictPointDepth q ≤ strictPointDepth p := by
  have := posetPointDepth_antitone hpq
  have := strictPointDepth_add_one p; have := strictPointDepth_add_one q; omega

theorem strictPointDepth_strict_anti {p q : P} (hpq : p < q) :
    strictPointDepth q + 1 ≤ strictPointDepth p := by
  have := posetPointDepth_strict_anti hpq
  have := strictPointDepth_add_one p; have := strictPointDepth_add_one q; omega

variable (P) in
/-- The global depth `Order.posetDepth P` equals the supremum of `strictPointDepth p + 1`. -/
theorem posetDepth_eq_sup_strictPointDepth_add_one :
    posetDepth P = Finset.univ.sup (fun p : P ↦ strictPointDepth p + 1) := by
  apply le_antisymm
  · have hmem : posetDepth P ∈ {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f} :=
      Nat.sSup_mem (posetDepth_set_nonempty P) (posetDepth_set_bddAbove P)
    obtain ⟨_, f, hf⟩ := hmem
    rcases Nat.eq_zero_or_pos (posetDepth P) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · let p₀ : P := f ⟨0, hpos⟩
      calc posetDepth P ≤ posetPointDepth p₀ :=
            le_posetPointDepth_of_isUpperChain ⟨fun i ↦ hf.monotone (Nat.zero_le i.val), hf⟩
        _ = strictPointDepth p₀ + 1 := (strictPointDepth_add_one p₀).symm
        _ ≤ Finset.univ.sup (fun p : P ↦ strictPointDepth p + 1) :=
            Finset.le_sup (f := fun p : P ↦ strictPointDepth p + 1) (Finset.mem_univ p₀)
  · exact Finset.sup_le fun p _ ↦ by
      rw [strictPointDepth_add_one]; exact posetPointDepth_le_posetDepth p

variable (P) in
/-- The antichain width of a finite partial order `P`: the maximum cardinality of an antichain. -/
noncomputable def antichainWidth : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = m}

variable (P) in
theorem antichainWidth_def : antichainWidth P = sSup {m : ℕ | m ≤ Fintype.card P ∧
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = m} := rfl

variable (P) in
private lemma antichainWidth_set_nonempty : {m : ℕ | m ≤ Fintype.card P ∧
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = m}.Nonempty :=
  ⟨0, Nat.zero_le _, ∅, by simp, rfl⟩

variable (P) in
private lemma antichainWidth_set_bddAbove : BddAbove {m : ℕ | m ≤ Fintype.card P ∧
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = m} :=
  ⟨Fintype.card P, fun _ hm ↦ hm.1⟩

/-- Every finite antichain `A : Finset P` has cardinality at most `Order.antichainWidth P`. -/
theorem card_le_antichainWidth {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ antichainWidth P :=
  le_csSup (antichainWidth_set_bddAbove P) ⟨A.card_le_univ, A, hA, rfl⟩

variable (P) in
/-- `Order.antichainWidth P` is bounded above by `Fintype.card P`. -/
theorem antichainWidth_le_card : antichainWidth P ≤ Fintype.card P :=
  csSup_le (antichainWidth_set_nonempty P) fun _ hm ↦ hm.1

variable (P) in
/-- Every finite partial order admits an antichain achieving `Order.antichainWidth P`. -/
theorem exists_isAntichain_card_eq_antichainWidth :
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = antichainWidth P := by
  have hmem : antichainWidth P ∈ {m : ℕ | m ≤ Fintype.card P ∧
      ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = m} :=
    Nat.sSup_mem (antichainWidth_set_nonempty P) (antichainWidth_set_bddAbove P)
  obtain ⟨_, A, hA, hcard⟩ := hmem; exact ⟨A, hA, hcard⟩

/-- `antichainWidth P ≤ w` if and only if `Order.HasBoundedAntichainWidth P w`. -/
@[simp, grind =] theorem antichainWidth_le_iff (w : ℕ) :
    antichainWidth P ≤ w ↔ HasBoundedAntichainWidth P w := by
  rw [hasBoundedAntichainWidth_iff]
  refine ⟨fun hw A hA ↦ (card_le_antichainWidth hA).trans hw,
    fun hw ↦ csSup_le (antichainWidth_set_nonempty P) ?_⟩
  rintro _ ⟨_, A, hA, rfl⟩; exact hw A hA

variable (P) in
/-- Every nonempty finite partial order has positive antichain width. -/
theorem antichainWidth_pos_of_nonempty [Nonempty P] : 0 < antichainWidth P := by
  obtain ⟨x⟩ := ‹Nonempty P›
  have : 1 ≤ antichainWidth P := by
    simpa using card_le_antichainWidth (A := ({x} : Finset P)) (by simp)
  omega

private lemma antichainWidth_le_of_orderIso (e : P ≃o Q) : antichainWidth P ≤ antichainWidth Q := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth P
  have hA' : IsAntichain (· ≤ ·) ((A.image e : Finset Q) : Set Q) := by
    rw [Finset.coe_image]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hrel
    exact hA ha hb (fun h ↦ hne (congrArg e h)) (e.le_iff_le.mp hrel)
  rw [← hcard, ← Finset.card_image_of_injective A e.injective]; exact card_le_antichainWidth hA'

/-- `Order.antichainWidth` is invariant under order isomorphism. -/
theorem _root_.OrderIso.antichainWidth_eq (e : P ≃o Q) : antichainWidth P = antichainWidth Q :=
  le_antisymm (antichainWidth_le_of_orderIso e) (antichainWidth_le_of_orderIso e.symm)

end StrictPointDepthAndAntichainWidth

/-! ### Immediate successors on posets -/

section ImmediateSuccessors
variable {P : Type*} [PartialOrder P]

/-- The set of immediate successors (covers) of `x` in a partial order `P`. -/
def immediateSucc (x : P) : Set P := {y : P | x < y ∧ ∀ z : P, x < z → z ≤ y → z = y}

theorem immediateSucc_def (x : P) :
    immediateSucc x = {y : P | x < y ∧ ∀ z : P, x < z → z ≤ y → z = y} := rfl

@[simp, grind =] lemma mem_immediateSucc_iff {x y : P} :
    y ∈ immediateSucc x ↔ x < y ∧ ∀ z : P, x < z → z ≤ y → z = y := Iff.rfl

/-- Bridge to Mathlib's covering relation `CovBy`: `y ∈ immediateSucc x ↔ x ⋖ y`. -/
theorem mem_immediateSucc_iff_covBy {x y : P} : y ∈ immediateSucc x ↔ x ⋖ y :=
  ⟨fun ⟨hxy, hcov⟩ ↦ ⟨hxy, fun _ hxz hzy ↦ (ne_of_lt hzy) (hcov _ hxz hzy.le)⟩,
    fun h ↦ ⟨h.lt, fun _ hxz hzy ↦ (eq_or_lt_of_le hzy).elim id fun hlt ↦ (h.2 hxz hlt).elim⟩⟩

/-- The immediate successors of any element form an antichain. -/
theorem isAntichain_immediateSucc (x : P) : IsAntichain (· ≤ ·) (immediateSucc x) :=
  fun _ hy₁ _ hy₂ hne hle ↦ hne (hy₂.2 _ hy₁.1 hle)

/-- A maximal element has no immediate successors. -/
theorem immediateSucc_eq_empty_of_isMax {x : P} (hx : IsMax x) : immediateSucc x = ∅ := by
  ext y; simp only [mem_immediateSucc_iff, mem_empty_iff_false, iff_false]
  exact fun hy ↦ not_lt_of_ge (hx hy.1.le) hy.1

/-- Equal strict upper cones imply equal immediate-successor sets unconditionally. -/
theorem immediateSucc_eq_of_Ioi_eq {x y : P} (h : Set.Ioi x = Set.Ioi y) :
    immediateSucc x = immediateSucc y := by
  have hlt : ∀ z : P, x < z ↔ y < z := fun z ↦ Set.ext_iff.mp h z
  ext w; simp only [mem_immediateSucc_iff, hlt]

section WellFoundedLT
variable [WellFoundedLT P]

/-- Under `[WellFoundedLT P]` (in particular, `[Finite P]`), every `z > x` lies above some
immediate successor of `x`. -/
theorem exists_mem_immediateSucc_le_of_lt {x z : P} (hxz : x < z) :
    ∃ y ∈ immediateSucc x, y ≤ z := by
  obtain ⟨y, hmin⟩ := exists_minimal_of_wellFoundedLT (fun w : P ↦ x < w ∧ w ≤ z) ⟨z, hxz, le_rfl⟩
  exact ⟨y, ⟨hmin.1.1, fun _ hxw hwy ↦
    le_antisymm hwy (hmin.2 ⟨hxw, hwy.trans hmin.1.2⟩ hwy)⟩, hmin.1.2⟩

/-- Under `[WellFoundedLT P]`, `x` has an immediate successor iff `x` is not maximal. -/
theorem nonempty_immediateSucc_iff_not_isMax {x : P} : (immediateSucc x).Nonempty ↔ ¬ IsMax x := by
  refine ⟨fun ⟨_, hy⟩ hmax ↦ not_lt_of_ge (hmax hy.1.le) hy.1, fun hnm ↦ ?_⟩
  have hex : ∃ z : P, x < z := by
    by_contra! hle
    exact hnm fun z hxz ↦ (eq_or_lt_of_le hxz).elim (fun h ↦ h.symm.le) fun h ↦ (hle z h).elim
  obtain ⟨z, hxz⟩ := hex; obtain ⟨y, hy, _⟩ := exists_mem_immediateSucc_le_of_lt hxz; exact ⟨y, hy⟩

/-- Under `[WellFoundedLT P]`, `upperClosure (immediateSucc x) = Set.Ioi x`. -/
theorem immediateSucc_upperClosure_eq_Ioi (x : P) :
    (upperClosure (immediateSucc x) : Set P) = Set.Ioi x := by
  ext z; simp only [SetLike.mem_coe, mem_upperClosure, mem_Ioi]
  exact ⟨fun ⟨_, hy, hyz⟩ ↦ lt_of_lt_of_le hy.1 hyz, exists_mem_immediateSucc_le_of_lt⟩

/-- Under `[WellFoundedLT P]`, `immediateSucc x = immediateSucc y ↔ Set.Ioi x = Set.Ioi y`. -/
theorem immediateSucc_eq_iff_Ioi_eq {x y : P} :
    immediateSucc x = immediateSucc y ↔ Set.Ioi x = Set.Ioi y :=
  ⟨fun h ↦ by rw [← immediateSucc_upperClosure_eq_Ioi x, ← immediateSucc_upperClosure_eq_Ioi y, h],
    immediateSucc_eq_of_Ioi_eq⟩

/-- Under `[WellFoundedLT P]`, `immediateSucc x = {y} ↔ x < y ∧ ∀ z, x < z → y ≤ z`. -/
theorem immediateSucc_eq_singleton_iff {x y : P} :
    immediateSucc x = {y} ↔ x < y ∧ ∀ z : P, x < z → y ≤ z := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hleast⟩ ↦ ?_⟩
  · have hy : y ∈ immediateSucc x := h ▸ mem_singleton y
    refine ⟨hy.1, fun z hxz ↦ ?_⟩
    obtain ⟨w, hw, hwz⟩ := exists_mem_immediateSucc_le_of_lt hxz
    rw [h, mem_singleton_iff] at hw; exact hw ▸ hwz
  · ext w; simp only [mem_immediateSucc_iff, mem_singleton_iff]
    exact ⟨fun ⟨hxw, hcov⟩ ↦ (hcov y hxy (hleast w hxw)).symm,
      fun hw ↦ hw ▸ ⟨hxy, fun z hxz hzy ↦ le_antisymm hzy (hleast z hxz)⟩⟩

end WellFoundedLT
end ImmediateSuccessors

/-! ### Quotient-order alpha- and beta-reductions and Bezhanishvili's finite factorization -/

section AlphaBetaPairs
variable {P : Type*} [PartialOrder P]

/-- An ordered pair `(x, y)` is an *$\alpha$-pair* if `x ≠ y` and
`Set.Ici x = insert x (Set.Ici y)`. -/
def IsAlphaPair (x y : P) : Prop := x ≠ y ∧ Set.Ici x = insert x (Set.Ici y)

theorem isAlphaPair_def (x y : P) :
    IsAlphaPair x y ↔ x ≠ y ∧ Set.Ici x = insert x (Set.Ici y) := Iff.rfl

@[simp, grind =] lemma isAlphaPair_iff (x y : P) :
    IsAlphaPair x y ↔ x ≠ y ∧ Set.Ici x = insert x (Set.Ici y) := Iff.rfl

/-- `IsAlphaPair x y` holds iff `x < y` and every `z > x` lies above `y`. -/
theorem isAlphaPair_iff_lt_and_forall_lt_le {x y : P} :
    IsAlphaPair x y ↔ x < y ∧ ∀ z : P, x < z → y ≤ z := by
  refine ⟨fun ⟨hne, hIci⟩ ↦ ?_, fun ⟨hxy, hleast⟩ ↦ ⟨ne_of_lt hxy, ?_⟩⟩
  · have hxy : x ≤ y := by change y ∈ Set.Ici x; rw [hIci]; exact Or.inr le_rfl
    refine ⟨lt_of_le_of_ne hxy hne, fun z hxz ↦ ?_⟩
    exact (show z ∈ insert x (Set.Ici y) by rw [← hIci]; exact hxz.le).resolve_left (ne_of_gt hxz)
  · ext z; simp only [mem_Ici, mem_insert_iff]
    exact ⟨fun hxz ↦ (eq_or_lt_of_le hxz).imp Eq.symm (hleast z),
      fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) (fun hyz ↦ hxy.le.trans hyz)⟩

/-- `IsAlphaPair x y` holds iff `Set.Ioi x = Set.Ici y`. -/
theorem isAlphaPair_iff_Ioi_eq_Ici {x y : P} : IsAlphaPair x y ↔ Set.Ioi x = Set.Ici y := by
  rw [isAlphaPair_iff_lt_and_forall_lt_le]
  refine ⟨fun ⟨hxy, hl⟩ ↦ by ext z; exact ⟨hl z, lt_of_lt_of_le hxy⟩, fun h ↦ ?_⟩
  exact ⟨by change y ∈ Set.Ioi x; rw [h]; exact le_rfl,
    fun z hxz ↦ by change z ∈ Set.Ici y; rw [← h]; exact hxz⟩

lemma IsAlphaPair.ne {x y : P} (h : IsAlphaPair x y) : x ≠ y := h.1

lemma IsAlphaPair.lt {x y : P} (h : IsAlphaPair x y) : x < y :=
  (isAlphaPair_iff_lt_and_forall_lt_le.mp h).1

lemma IsAlphaPair.le_of_lt {x y : P} (h : IsAlphaPair x y) {z : P} (hz : x < z) : y ≤ z :=
  (isAlphaPair_iff_lt_and_forall_lt_le.mp h).2 z hz

/-- The lower element of an $\alpha$-pair is never maximal. -/
theorem IsAlphaPair.not_isMax {x y : P} (h : IsAlphaPair x y) : ¬ IsMax x :=
  fun hx ↦ not_lt_of_ge (hx h.lt.le) h.lt

/-- The upper element of an $\alpha$-pair is the unique immediate successor of the lower element. -/
theorem IsAlphaPair.immediateSucc_eq_singleton {x y : P} (h : IsAlphaPair x y) :
    immediateSucc x = {y} := by
  ext w; simp only [mem_immediateSucc_iff, mem_singleton_iff]
  exact ⟨fun ⟨hxw, hcov⟩ ↦ (hcov y h.lt (h.le_of_lt hxw)).symm,
    fun hw ↦ hw ▸ ⟨h.lt, fun z hxz hzy ↦ le_antisymm hzy (h.le_of_lt hxz)⟩⟩

/-- Under `[WellFoundedLT P]`, `IsAlphaPair x y ↔ immediateSucc x = {y}`. -/
theorem isAlphaPair_iff_immediateSucc_eq_singleton [WellFoundedLT P] {x y : P} :
    IsAlphaPair x y ↔ immediateSucc x = {y} :=
  isAlphaPair_iff_lt_and_forall_lt_le.trans immediateSucc_eq_singleton_iff.symm

/-- An unordered pair `(x, y)` is a *$\beta$-pair* if `x ≠ y` and `Set.Ioi x = Set.Ioi y`. -/
def IsBetaPair (x y : P) : Prop := x ≠ y ∧ Set.Ioi x = Set.Ioi y

theorem isBetaPair_def (x y : P) : IsBetaPair x y ↔ x ≠ y ∧ Set.Ioi x = Set.Ioi y := Iff.rfl

@[simp, grind =] lemma isBetaPair_iff (x y : P) :
    IsBetaPair x y ↔ x ≠ y ∧ Set.Ioi x = Set.Ioi y := Iff.rfl

lemma IsBetaPair.ne {x y : P} (h : IsBetaPair x y) : x ≠ y := h.1

theorem IsBetaPair.symm {x y : P} (h : IsBetaPair x y) : IsBetaPair y x := ⟨h.1.symm, h.2.symm⟩

theorem IsBetaPair.lt_iff {x y : P} (h : IsBetaPair x y) {z : P} : x < z ↔ y < z :=
  Set.ext_iff.mp h.2 z

/-- Elements of a $\beta$-pair are incomparable. -/
theorem IsBetaPair.not_le {x y : P} (h : IsBetaPair x y) : ¬ x ≤ y := fun hle ↦
  (lt_irrefl y) (h.lt_iff.mp (lt_of_le_of_ne hle h.ne))

theorem IsBetaPair.not_ge {x y : P} (h : IsBetaPair x y) : ¬ y ≤ x := h.symm.not_le

theorem IsBetaPair.immediateSucc_eq {x y : P} (h : IsBetaPair x y) :
    immediateSucc x = immediateSucc y := immediateSucc_eq_of_Ioi_eq h.2

theorem IsAlphaPair.not_isBetaPair {x y : P} (h : IsAlphaPair x y) : ¬ IsBetaPair x y :=
  fun hβ ↦ hβ.not_le h.lt.le

/-- One element of a $\beta$-pair is maximal iff the other is maximal. -/
theorem IsBetaPair.isMax_iff {x y : P} (h : IsBetaPair x y) : IsMax x ↔ IsMax y := by
  have aux : ∀ {a b : P}, IsBetaPair a b → IsMax a → IsMax b := fun {a _} hab ha _ hbz ↦ by
    by_contra hnb
    have haz : a < _ := hab.lt_iff.mpr (lt_of_le_of_ne hbz fun heq ↦ hnb heq.ge)
    exact not_lt_of_ge (ha haz.le) haz
  exact ⟨aux h, aux h.symm⟩

/-- Under `[WellFoundedLT P]`, `IsBetaPair x y ↔ x ≠ y ∧ immediateSucc x = immediateSucc y`. -/
theorem isBetaPair_iff_immediateSucc_eq [WellFoundedLT P] {x y : P} :
    IsBetaPair x y ↔ x ≠ y ∧ immediateSucc x = immediateSucc y := by
  rw [isBetaPair_iff, immediateSucc_eq_iff_Ioi_eq]

end AlphaBetaPairs

section AlphaRetract
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Canonical $\alpha$-retraction `P → {z : P // z ≠ x}` sending `x` to `y` and fixing `z ≠ x`. -/
noncomputable def alphaRetract {x y : P} (h : IsAlphaPair x y) :
    PseudoEpimorphism P {z : P // z ≠ x} where
  toFun z := by classical exact if hz : z = x then ⟨y, h.ne.symm⟩ else ⟨z, hz⟩
  monotone' a b hab := by
    classical
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp
    · subst ha; simp only [↓reduceDIte, hb, Subtype.mk_le_mk]
      exact h.le_of_lt (lt_of_le_of_ne hab (Ne.symm hb))
    · subst hb; simp only [ha, ↓reduceDIte, Subtype.mk_le_mk]; exact hab.trans h.lt.le
    · simp only [ha, hb, ↓reduceDIte, Subtype.mk_le_mk]; exact hab
  exists_map_eq_of_map_le' a b hab := by
    classical
    refine ⟨b.val, ?_, by simp [b.property]⟩
    by_cases ha : a = x
    · subst ha; simp only [↓reduceDIte] at hab; exact h.lt.le.trans hab
    · simp only [ha, ↓reduceDIte] at hab; exact hab

theorem alphaRetract_def {x y : P} (h : IsAlphaPair x y) (z : P) :
    alphaRetract h z =
      (by classical exact if hz : z = x then ⟨y, h.ne.symm⟩ else ⟨z, hz⟩) := rfl

@[simp, grind =] lemma alphaRetract_apply_of_eq {x y : P} (h : IsAlphaPair x y) :
    alphaRetract h x = ⟨y, h.ne.symm⟩ := by classical simp [alphaRetract_def]

@[simp, grind =] lemma alphaRetract_apply_of_ne {x y : P} (h : IsAlphaPair x y) {z : P}
    (hz : z ≠ x) : alphaRetract h z = ⟨z, hz⟩ := by classical simp [alphaRetract_def, hz]

@[simp, grind =] lemma alphaRetract_retract {x y : P} (h : IsAlphaPair x y)
    (z : {z : P // z ≠ x}) : alphaRetract h z.val = z := alphaRetract_apply_of_ne h z.property

/-- Exact kernel characterization: `alphaRetract h` identifies precisely `{x, y}`. -/
theorem alphaRetract_eq_iff {x y : P} (h : IsAlphaPair x y) {a b : P} :
    alphaRetract h a = alphaRetract h b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases ha : a = x <;> by_cases hb : b = x
  · subst ha hb; simp
  · subst ha; rw [alphaRetract_apply_of_eq, alphaRetract_apply_of_ne h hb, Subtype.mk.injEq]
    exact ⟨fun hyb ↦ Or.inr (Or.inl ⟨rfl, hyb.symm⟩),
      by rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> tauto⟩
  · subst hb; rw [alphaRetract_apply_of_ne h ha, alphaRetract_apply_of_eq, Subtype.mk.injEq]
    exact ⟨fun hay ↦ Or.inr (Or.inr ⟨hay, rfl⟩),
      by rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> tauto⟩
  · rw [alphaRetract_apply_of_ne h ha, alphaRetract_apply_of_ne h hb, Subtype.mk.injEq]
    exact ⟨Or.inl, by rintro (hab | ⟨rfl, _⟩ | ⟨_, rfl⟩) <;> tauto⟩

theorem alphaRetract_surjective {x y : P} (h : IsAlphaPair x y) :
    Function.Surjective (alphaRetract h) := fun z ↦ ⟨z.val, alphaRetract_retract h z⟩

theorem alphaRetract_not_injective {x y : P} (h : IsAlphaPair x y) :
    ¬ Function.Injective (alphaRetract h) := fun hinj ↦
  h.ne (hinj (by rw [alphaRetract_apply_of_eq, alphaRetract_apply_of_ne h h.ne.symm]))

/-- `Order.alphaRetract h` is always injective on `Order.maxElements P`. -/
theorem alphaRetract_injOn_maxElements {x y : P} (h : IsAlphaPair x y) :
    Set.InjOn (alphaRetract h) (maxElements P) := fun _ ha _ hb heq ↦ by
  rcases (alphaRetract_eq_iff h).mp heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (h.not_isMax ha).elim
  · exact (h.not_isMax hb).elim

/-- Universal factorization: any pseudo-epimorphism `f : P → Q` with `f x = f y` factors through
`alphaRetract h` via `z ↦ f z.1`. -/
def IsAlphaPair.factor {x y : P} (h : IsAlphaPair x y) (f : PseudoEpimorphism P Q)
    (hf : f x = f y) : PseudoEpimorphism {z : P // z ≠ x} Q where
  toFun z := f z.val
  monotone' _ _ hab := f.monotone hab
  exists_map_eq_of_map_le' _ _ hq := by
    obtain ⟨c, huc, rfl⟩ := exists_map_eq_of_map_le f hq
    by_cases hcx : c = x
    · subst hcx; exact ⟨⟨y, h.ne.symm⟩, huc.trans h.lt.le, hf.symm⟩
    · exact ⟨⟨c, hcx⟩, huc, rfl⟩

@[simp, grind =] lemma IsAlphaPair.factor_apply {x y : P} (h : IsAlphaPair x y)
    (f : PseudoEpimorphism P Q) (hf : f x = f y) (z : {z : P // z ≠ x}) :
    h.factor f hf z = f z.val := rfl

theorem IsAlphaPair.factor_comp_alphaRetract {x y : P} (h : IsAlphaPair x y)
    (f : PseudoEpimorphism P Q) (hf : f x = f y) :
    (h.factor f hf).comp (alphaRetract h) = f := by
  ext a; by_cases ha : a = x
  · subst ha; simp [hf]
  · simp [ha]

/-- Any surjective pseudo-epimorphism collapsing precisely an $\alpha$-pair `{x, y}` induces an
order isomorphism `{z : P // z ≠ x} ≃o Q`. -/
noncomputable def IsAlphaPair.orderIsoOfIdentifiesPair {x y : P} (h : IsAlphaPair x y)
    (f : PseudoEpimorphism P Q) (hsurj : Function.Surjective f)
    (hker : ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    {z : P // z ≠ x} ≃o Q :=
  have hxy : f x = f y := (hker x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  { toEquiv := Equiv.ofBijective (h.factor f hxy)
      ⟨fun u v huv ↦ by
        rcases (hker u.val v.val).mp huv with heq | ⟨hux, _⟩ | ⟨_, hvx⟩
        · exact Subtype.ext heq
        · exact (u.property hux).elim
        · exact (v.property hvx).elim,
       fun q ↦ let ⟨a, ha⟩ := hsurj q; ⟨alphaRetract h a, by
         simpa [ha] using DFunLike.congr_fun (h.factor_comp_alphaRetract f hxy) a⟩⟩
    map_rel_iff' {u v} := ⟨fun huv ↦ by
      obtain ⟨c, huc, hcf⟩ := exists_map_eq_of_map_le f huv
      rcases (hker c v.val).mp hcf with rfl | ⟨rfl, rfl⟩ | ⟨_, hvx⟩
      · exact huc
      · exact huc.trans h.lt.le
      · exact (v.property hvx).elim, fun huv ↦ f.monotone huv⟩ }

end AlphaRetract

section BetaQuotient
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- The quotient poset carrier collapsing a $\beta$-pair `h : IsBetaPair x y`, represented by
elements `val : P` distinct from `y`, with quotient partial order
`u ≤ v ↔ u.val ≤ v.val ∨ (u.val ≤ y ∧ v.val = x)`. -/
@[ext] structure BetaQuot {x y : P} (_h : IsBetaPair x y) where
  /-- Underlying representative element in `P`, distinct from `y`. -/
  val : P
  /-- Proof that the representative is distinct from `y`. -/
  ne_right : val ≠ y

namespace BetaQuot

/-- Equivalence between `Order.BetaQuot h` and `{z : P // z ≠ y}`. -/
def equivSubtype {x y : P} (h : IsBetaPair x y) : BetaQuot h ≃ {z : P // z ≠ y} where
  toFun u := ⟨u.val, u.ne_right⟩
  invFun z := ⟨z.val, z.property⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] lemma equivSubtype_apply {x y : P} (h : IsBetaPair x y) (u : BetaQuot h) :
    equivSubtype h u = ⟨u.val, u.ne_right⟩ := rfl

@[simp, grind =] lemma equivSubtype_symm_apply {x y : P} (h : IsBetaPair x y)
    (z : {z : P // z ≠ y}) : (equivSubtype h).symm z = ⟨z.val, z.property⟩ := rfl

instance instFinite {x y : P} (h : IsBetaPair x y) [Finite P] : Finite (BetaQuot h) :=
  Finite.of_equiv {z : P // z ≠ y} (equivSubtype h).symm

noncomputable instance instFintype {x y : P} (h : IsBetaPair x y) [Fintype P] :
    Fintype (BetaQuot h) := by
  classical exact Fintype.ofEquiv {z : P // z ≠ y} (equivSubtype h).symm

/-- The quotient partial order relation on `Order.BetaQuot h`. -/
def le {x y : P} {h : IsBetaPair x y} (u v : BetaQuot h) : Prop :=
  u.val ≤ v.val ∨ (u.val ≤ y ∧ v.val = x)

theorem le_def {x y : P} {h : IsBetaPair x y} (u v : BetaQuot h) :
    BetaQuot.le u v ↔ u.val ≤ v.val ∨ (u.val ≤ y ∧ v.val = x) := Iff.rfl

/-- Canonical quotient `PartialOrder` structure on `Order.BetaQuot h`. -/
instance instPartialOrder {x y : P} (h : IsBetaPair x y) : PartialOrder (BetaQuot h) where
  le := BetaQuot.le
  le_refl _ := Or.inl le_rfl
  le_trans u v w huv hvw := by
    rcases huv with huv | ⟨huy, hvx⟩ <;> rcases hvw with hvw | ⟨hvy, hwx⟩
    · exact Or.inl (huv.trans hvw)
    · exact Or.inr ⟨huv.trans hvy, hwx⟩
    · by_cases hwx : w.val = x
      · exact Or.inr ⟨huy, hwx⟩
      · rw [hvx] at hvw
        exact Or.inl (huy.trans (h.lt_iff.mp (lt_of_le_of_ne hvw (Ne.symm hwx))).le)
    · rw [hvx] at hvy; exact (h.not_le hvy).elim
  le_antisymm u v huv hvu := by
    rcases huv with huv | ⟨huy, hvx⟩ <;> rcases hvu with hvu | ⟨hvy, hux⟩
    · exact BetaQuot.ext (le_antisymm huv hvu)
    · exact (h.not_le (by rw [← hux]; exact huv.trans hvy)).elim
    · exact (h.not_le (by rw [← hvx]; exact hvu.trans huy)).elim
    · rw [hvx] at hvy; exact (h.not_le hvy).elim

@[simp, grind =] lemma le_iff {x y : P} {h : IsBetaPair x y} {u v : BetaQuot h} :
    u ≤ v ↔ u.val ≤ v.val ∨ (u.val ≤ y ∧ v.val = x) := Iff.rfl

/-- Equivalent transitive-closure form: `u ≤ v ↔ u.val ≤ v.val ∨ (u.val ≤ y ∧ x ≤ v.val)`. -/
theorem le_iff_or_le_left_and_right {x y : P} {h : IsBetaPair x y} {u v : BetaQuot h} :
    u ≤ v ↔ u.val ≤ v.val ∨ (u.val ≤ y ∧ x ≤ v.val) := by
  refine ⟨fun hle ↦ hle.imp id fun ⟨huy, hvx⟩ ↦ ⟨huy, by rw [hvx]⟩, fun hle ↦ ?_⟩
  rcases hle with huv | ⟨huy, hxv⟩
  · exact Or.inl huv
  · by_cases hvx : v.val = x
    · exact Or.inr ⟨huy, hvx⟩
    · exact Or.inl (huy.trans (h.lt_iff.mp (lt_of_le_of_ne hxv (Ne.symm hvx))).le)

end BetaQuot

/-- Canonical quotient projection `P → Order.BetaQuot h` sending `y` to `x` and fixing `z ≠ y`. -/
noncomputable def betaQuotMap {x y : P} (h : IsBetaPair x y) :
    PseudoEpimorphism P (BetaQuot h) where
  toFun z := by classical exact if hz : z = y then ⟨x, h.ne⟩ else ⟨z, hz⟩
  monotone' a b hab := by
    classical
    by_cases ha : a = y <;> by_cases hb : b = y
    · subst ha hb; simp
    · subst ha; simp only [↓reduceDIte, hb]
      exact Or.inl (h.lt_iff.mpr (lt_of_le_of_ne hab (Ne.symm hb))).le
    · subst hb; simp only [ha, ↓reduceDIte]; exact Or.inr ⟨hab, rfl⟩
    · simp only [ha, hb, ↓reduceDIte]; exact Or.inl hab
  exists_map_eq_of_map_le' a v hav := by
    classical
    by_cases ha : a = y
    · subst ha; simp only [↓reduceDIte] at hav
      rcases hav with hxv | ⟨hxy, _⟩
      · by_cases hvx : v.val = x
        · exact ⟨a, le_rfl, by simp only [↓reduceDIte]; exact BetaQuot.ext hvx.symm⟩
        · exact ⟨v.val, (h.lt_iff.mp (lt_of_le_of_ne hxv (Ne.symm hvx))).le,
            by simp [v.ne_right]⟩
      · exact (h.not_le hxy).elim
    · simp only [ha, ↓reduceDIte] at hav
      rcases hav with hav | ⟨hay, hvx⟩
      · exact ⟨v.val, hav, by simp [v.ne_right]⟩
      · exact ⟨y, hay, by simp only [↓reduceDIte]; exact BetaQuot.ext hvx.symm⟩

theorem betaQuotMap_def {x y : P} (h : IsBetaPair x y) (z : P) :
    betaQuotMap h z = (by classical exact if hz : z = y then ⟨x, h.ne⟩ else ⟨z, hz⟩) := rfl

@[simp, grind =] lemma betaQuotMap_apply_of_eq {x y : P} (h : IsBetaPair x y) :
    betaQuotMap h y = ⟨x, h.ne⟩ := by classical simp [betaQuotMap_def]

@[simp, grind =] lemma betaQuotMap_apply_of_ne {x y : P} (h : IsBetaPair x y) {z : P}
    (hz : z ≠ y) : betaQuotMap h z = ⟨z, hz⟩ := by classical simp [betaQuotMap_def, hz]

@[simp, grind =] lemma betaQuotMap_retract {x y : P} (h : IsBetaPair x y) (u : BetaQuot h) :
    betaQuotMap h u.val = u := betaQuotMap_apply_of_ne h u.ne_right

/-- Exact kernel characterization: `Order.betaQuotMap h` identifies precisely `{x, y}`. -/
theorem betaQuotMap_eq_iff {x y : P} (h : IsBetaPair x y) {a b : P} :
    betaQuotMap h a = betaQuotMap h b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases ha : a = y <;> by_cases hb : b = y
  · subst ha hb; simp
  · subst ha; rw [betaQuotMap_apply_of_eq, betaQuotMap_apply_of_ne h hb, BetaQuot.ext_iff]
    exact ⟨fun hxb ↦ Or.inr (Or.inr ⟨rfl, hxb.symm⟩),
      by rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> tauto⟩
  · subst hb; rw [betaQuotMap_apply_of_ne h ha, betaQuotMap_apply_of_eq, BetaQuot.ext_iff]
    exact ⟨fun hax ↦ Or.inr (Or.inl ⟨hax, rfl⟩),
      by rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> tauto⟩
  · rw [betaQuotMap_apply_of_ne h ha, betaQuotMap_apply_of_ne h hb, BetaQuot.ext_iff]
    exact ⟨Or.inl, by rintro (hab | ⟨_, rfl⟩ | ⟨rfl, _⟩) <;> tauto⟩

theorem betaQuotMap_surjective {x y : P} (h : IsBetaPair x y) :
    Function.Surjective (betaQuotMap h) := fun u ↦ ⟨u.val, betaQuotMap_retract h u⟩

theorem betaQuotMap_not_injective {x y : P} (h : IsBetaPair x y) :
    ¬ Function.Injective (betaQuotMap h) := fun hinj ↦
  h.ne (hinj (by rw [betaQuotMap_apply_of_ne h h.ne, betaQuotMap_apply_of_eq]))

/-- `Order.betaQuotMap h` is injective on `Order.maxElements P` iff `¬ IsMax x`. -/
theorem betaQuotMap_injOn_maxElements_iff {x y : P} (h : IsBetaPair x y) :
    Set.InjOn (betaQuotMap h) (maxElements P) ↔ ¬ IsMax x := by
  refine ⟨fun hinj hx ↦ h.ne (hinj hx (h.isMax_iff.mp hx)
    (by rw [betaQuotMap_apply_of_ne h h.ne, betaQuotMap_apply_of_eq])), fun hnx _ ha _ hb heq ↦ ?_⟩
  rcases (betaQuotMap_eq_iff h).mp heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hnx ha).elim
  · exact (hnx hb).elim

/-- Symmetric form: `betaQuotMap h` is injective on `maxElements P` iff `¬ IsMax x ∧ ¬ IsMax y`. -/
theorem betaQuotMap_injOn_maxElements_iff_both {x y : P} (h : IsBetaPair x y) :
    Set.InjOn (betaQuotMap h) (maxElements P) ↔ ¬ IsMax x ∧ ¬ IsMax y := by
  rw [betaQuotMap_injOn_maxElements_iff h]
  exact ⟨fun hnx ↦ ⟨hnx, mt h.isMax_iff.mpr hnx⟩, fun hboth ↦ hboth.1⟩

/-- Universal factorization: any pseudo-epimorphism `f : P → Q` with `f x = f y` factors through
`betaQuotMap h` via `u ↦ f u.val`. -/
def IsBetaPair.factor {x y : P} (h : IsBetaPair x y) (f : PseudoEpimorphism P Q)
    (hf : f x = f y) : PseudoEpimorphism (BetaQuot h) Q where
  toFun u := f u.val
  monotone' u v huv := by
    rcases huv with huv | ⟨huy, hvx⟩
    · exact f.monotone huv
    · change f u.val ≤ f v.val; rw [hvx, hf]; exact f.monotone huy
  exists_map_eq_of_map_le' _ _ hq := by
    obtain ⟨c, huc, rfl⟩ := exists_map_eq_of_map_le f hq
    by_cases hcy : c = y
    · subst hcy; exact ⟨⟨x, h.ne⟩, Or.inr ⟨huc, rfl⟩, hf⟩
    · exact ⟨⟨c, hcy⟩, Or.inl huc, rfl⟩

@[simp, grind =] lemma IsBetaPair.factor_apply {x y : P} (h : IsBetaPair x y)
    (f : PseudoEpimorphism P Q) (hf : f x = f y) (u : BetaQuot h) :
    h.factor f hf u = f u.val := rfl

theorem IsBetaPair.factor_comp_betaQuotMap {x y : P} (h : IsBetaPair x y)
    (f : PseudoEpimorphism P Q) (hf : f x = f y) :
    (h.factor f hf).comp (betaQuotMap h) = f := by
  ext a; by_cases ha : a = y
  · subst ha; simp [hf]
  · simp [ha]

/-- Any surjective pseudo-epimorphism collapsing precisely a $\beta$-pair `{x, y}` induces an
order isomorphism `Order.BetaQuot h ≃o Q`. -/
noncomputable def IsBetaPair.orderIsoOfIdentifiesPair {x y : P} (h : IsBetaPair x y)
    (f : PseudoEpimorphism P Q) (hsurj : Function.Surjective f)
    (hker : ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    BetaQuot h ≃o Q :=
  have hxy : f x = f y := (hker x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  { toEquiv := Equiv.ofBijective (h.factor f hxy)
      ⟨fun u v huv ↦ by
        rcases (hker u.val v.val).mp huv with heq | ⟨_, hvy⟩ | ⟨huy, _⟩
        · exact BetaQuot.ext heq
        · exact (v.ne_right hvy).elim
        · exact (u.ne_right huy).elim,
       fun q ↦ let ⟨a, ha⟩ := hsurj q; ⟨betaQuotMap h a, by
         simpa [ha] using DFunLike.congr_fun (h.factor_comp_betaQuotMap f hxy) a⟩⟩
    map_rel_iff' {u v} := ⟨fun huv ↦ by
      obtain ⟨c, huc, hcf⟩ := exists_map_eq_of_map_le f huv
      rcases (hker c v.val).mp hcf with rfl | ⟨_, hvy⟩ | ⟨rfl, hvx⟩
      · exact Or.inl huc
      · exact (v.ne_right hvy).elim
      · exact Or.inr ⟨huc, hvx⟩, fun huv ↦ (h.factor f hxy).monotone huv⟩ }

end BetaQuotient

section AlphaBetaReductions
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A pseudo-epimorphism `f : P → Q` is an *$\alpha$-reduction* if it is surjective and identifies
precisely a single $\alpha$-pair `{x, y}`. -/
def IsAlphaReduction (f : PseudoEpimorphism P Q) : Prop :=
  Function.Surjective f ∧ ∃ x y : P, IsAlphaPair x y ∧
    ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem isAlphaReduction_def (f : PseudoEpimorphism P Q) :
    IsAlphaReduction f ↔ Function.Surjective f ∧ ∃ x y : P, IsAlphaPair x y ∧
      ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := Iff.rfl

@[simp, grind =] lemma isAlphaReduction_iff (f : PseudoEpimorphism P Q) :
    IsAlphaReduction f ↔ Function.Surjective f ∧ ∃ x y : P, IsAlphaPair x y ∧
      ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := Iff.rfl

/-- A pseudo-epimorphism `f : P → Q` is a *$\beta$-reduction* if it is surjective and identifies
precisely a single $\beta$-pair `{x, y}`. -/
def IsBetaReduction (f : PseudoEpimorphism P Q) : Prop :=
  Function.Surjective f ∧ ∃ x y : P, IsBetaPair x y ∧
    ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem isBetaReduction_def (f : PseudoEpimorphism P Q) :
    IsBetaReduction f ↔ Function.Surjective f ∧ ∃ x y : P, IsBetaPair x y ∧
      ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := Iff.rfl

@[simp, grind =] lemma isBetaReduction_iff (f : PseudoEpimorphism P Q) :
    IsBetaReduction f ↔ Function.Surjective f ∧ ∃ x y : P, IsBetaPair x y ∧
      ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := Iff.rfl

theorem IsAlphaPair.isAlphaReduction_alphaRetract {x y : P} (h : IsAlphaPair x y) :
    IsAlphaReduction (alphaRetract h) :=
  ⟨alphaRetract_surjective h, x, y, h, fun _ _ ↦ alphaRetract_eq_iff h⟩

theorem IsBetaPair.isBetaReduction_betaQuotMap {x y : P} (h : IsBetaPair x y) :
    IsBetaReduction (betaQuotMap h) :=
  ⟨betaQuotMap_surjective h, x, y, h, fun _ _ ↦ betaQuotMap_eq_iff h⟩

theorem IsAlphaReduction.not_injective {f : PseudoEpimorphism P Q} (hf : IsAlphaReduction f) :
    ¬ Function.Injective f := by
  obtain ⟨_, x, y, hα, hker⟩ := hf
  exact fun hinj ↦ hα.ne (hinj ((hker x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem IsBetaReduction.not_injective {f : PseudoEpimorphism P Q} (hf : IsBetaReduction f) :
    ¬ Function.Injective f := by
  obtain ⟨_, x, y, hβ, hker⟩ := hf
  exact fun hinj ↦ hβ.ne (hinj ((hker x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- Every $\alpha$-reduction is injective on `Order.maxElements P`. -/
theorem IsAlphaReduction.injOn_maxElements {f : PseudoEpimorphism P Q} (hf : IsAlphaReduction f) :
    Set.InjOn f (maxElements P) := by
  obtain ⟨_, _, _, hα, hker⟩ := hf; intro _ ha _ hb heq
  rcases (hker _ _).mp heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hα.not_isMax ha).elim
  · exact (hα.not_isMax hb).elim

/-- A $\beta$-reduction identifying `{x, y}` is injective on `maxElements P` iff `¬ IsMax x`. -/
theorem IsBetaReduction.injOn_maxElements_iff {f : PseudoEpimorphism P Q} {x y : P}
    (hβ : IsBetaPair x y)
    (hker : ∀ a b : P, f a = f b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    Set.InjOn f (maxElements P) ↔ ¬ IsMax x := by
  refine ⟨fun hinj hx ↦ hβ.ne (hinj hx (hβ.isMax_iff.mp hx)
    ((hker x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), fun hnx _ ha _ hb heq ↦ ?_⟩
  rcases (hker _ _).mp heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hnx ha).elim
  · exact (hnx hb).elim

/-- No pseudo-epimorphism is simultaneously an $\alpha$-reduction and a $\beta$-reduction. -/
theorem IsAlphaReduction.not_isBetaReduction {f : PseudoEpimorphism P Q}
    (hα : IsAlphaReduction f) : ¬ IsBetaReduction f := by
  rintro ⟨_, _, _, hβ, hker₂⟩; obtain ⟨_, x₁, y₁, hα₁, hker₁⟩ := hα
  rcases (hker₂ x₁ y₁).mp ((hker₁ x₁ y₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) with
    h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hα₁.ne h
  · exact hα₁.not_isBetaPair hβ
  · exact hα₁.not_isBetaPair hβ.symm

/-- Every $\alpha$-reduction between finite posets reduces cardinality by `1`. -/
theorem IsAlphaReduction.card_add_one [Fintype P] [Fintype Q] {f : PseudoEpimorphism P Q}
    (hf : IsAlphaReduction f) : Fintype.card Q + 1 = Fintype.card P := by
  classical
  obtain ⟨hsurj, x, _, hα, hker⟩ := hf
  have e := hα.orderIsoOfIdentifiesPair f hsurj hker
  have hc : Fintype.card {z : P // z = x} = 1 := Fintype.card_unique
  have hpos : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [← Fintype.card_congr e.toEquiv, Fintype.card_subtype_compl, hc]; omega

/-- Every $\beta$-reduction between finite posets reduces cardinality by `1`. -/
theorem IsBetaReduction.card_add_one [Fintype P] [Fintype Q] {f : PseudoEpimorphism P Q}
    (hf : IsBetaReduction f) : Fintype.card Q + 1 = Fintype.card P := by
  classical
  obtain ⟨hsurj, _, y, hβ, hker⟩ := hf
  have e := hβ.orderIsoOfIdentifiesPair f hsurj hker
  have hc : Fintype.card {z : P // z = y} = 1 := Fintype.card_unique
  have hpos : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨y⟩
  rw [← Fintype.card_congr e.toEquiv, Fintype.card_congr (BetaQuot.equivSubtype hβ),
    Fintype.card_subtype_compl, hc]; omega

end AlphaBetaReductions
end Order

namespace PseudoEpimorphism
open Order

section FactorizationStep
variable {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- If `f = g ∘ r` where `r` is a surjective pseudo-epimorphism out of a compact poset `P` and `f`
is injective on `maxElements P`, then `g` is injective on `maxElements R`. -/
theorem injOn_maxElements_of_factor_comp [IsCompactPoset P]
    {r : PseudoEpimorphism P R} (hr : Function.Surjective r) (g : PseudoEpimorphism R Q)
    (hmax : Set.InjOn (g.comp r) (maxElements P)) : Set.InjOn g (maxElements R) := by
  intro _ hu _ hv huv; rw [← r.image_maxElements hr] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv; exact congrArg r (hmax ha hb huv)

/-- **Bezhanishvili's finite factorization step**: for any non-injective pseudo-epimorphism
`f : P → Q` from a finite partial order `P` to a partial order `Q` (without requiring finiteness of
`Q` or surjectivity of `f`), some fiber contains either an $\alpha$-pair or a $\beta$-pair. -/
theorem exists_alpha_or_beta_pair_of_not_injective [Finite P]
    (f : PseudoEpimorphism P Q) (hni : ¬ Function.Injective f) :
    (∃ x y : P, f x = f y ∧ IsAlphaPair x y) ∨
    (∃ x y : P, f x = f y ∧ IsBetaPair x y) := by
  let S : Set Q := {q : Q | ∃ a b : P, a ≠ b ∧ f a = q ∧ f b = q}
  have hS_fin : S.Finite := (Set.finite_range f).subset fun _ ⟨a, _, _, ha, _⟩ ↦ ⟨a, ha⟩
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine hni fun a b hab ↦ ?_; by_contra hne
    have hmem : f a ∈ S := ⟨a, b, hne, rfl, hab.symm⟩; rw [h] at hmem; exact hmem
  obtain ⟨q, ⟨a₀, b₀, hab_ne, ha₀, hb₀⟩, hq_max⟩ := maximalElements_nonempty_of_finite hS_fin hS_ne
  have hinj_gt : ∀ {a b : P}, q < f a → f b = f a → b = a := fun {a b} hgt hba ↦ by
    by_contra hne; exact (ne_of_gt hgt) (hq_max (f a) ⟨b, a, hne, hba, rfl⟩ hgt.le)
  let F : Set P := {a : P | f a = q}; have hF_fin : F.Finite := Set.toFinite F
  let M : Set P := maximalElements F
  obtain ⟨y₁, hy₁M⟩ := maximalElements_nonempty_of_finite hF_fin ⟨a₀, ha₀⟩
  by_cases hM_nt : M.Nontrivial
  · right; obtain ⟨u, huM, v, hvM, huv⟩ := hM_nt
    refine ⟨u, v, huM.1.trans hvM.1.symm, huv, ?_⟩
    have hstep : ∀ {c d : P}, c ∈ M → d ∈ M → ∀ {z : P}, c < z → d < z := by
      intro c d hcM hdM z hcz
      have hfz_ne : f z ≠ q := fun hfz ↦ (ne_of_gt hcz) (hcM.2 z hfz hcz.le)
      have hq_lt : q < f z := lt_of_le_of_ne (hcM.1 ▸ f.monotone hcz.le) hfz_ne.symm
      obtain ⟨w, hdw, hfw⟩ := exists_map_eq_of_map_le f (hdM.1 ▸ hq_lt.le)
      have hwz : w = z := hinj_gt hq_lt hfw; subst hwz
      exact lt_of_le_of_ne hdw fun hdz ↦ hfz_ne (hdz ▸ hdM.1)
    ext z; exact ⟨hstep huM hvM, hstep hvM huM⟩
  · left
    have hM_sub : M.Subsingleton := Set.not_nontrivial_iff.mp hM_nt
    have hF_le : ∀ u ∈ F, u ≤ y₁ := fun u hu ↦
      let ⟨_, hmM, hum⟩ := exists_le_mem_maximalElements_of_finite hF_fin hu
      (hM_sub hmM hy₁M) ▸ hum
    have hF'_ne : (F \ {y₁}).Nonempty := by
      by_cases ha : a₀ = y₁
      · exact ⟨b₀, hb₀, fun hb ↦ hab_ne (ha.trans hb.symm)⟩
      · exact ⟨a₀, ha₀, ha⟩
    obtain ⟨x, ⟨hxF, hxy⟩, hx_max⟩ := maximalElements_nonempty_of_finite (Set.toFinite _) hF'_ne
    refine ⟨x, y₁, hxF.trans hy₁M.1.symm,
      isAlphaPair_iff_lt_and_forall_lt_le.mpr ⟨lt_of_le_of_ne (hF_le x hxF) hxy, fun z hxz ↦ ?_⟩⟩
    by_cases hfz : f z = q
    · by_contra hne; exact (ne_of_gt hxz) (hx_max z ⟨hfz, fun h ↦ hne (h ▸ le_rfl)⟩ hxz.le)
    · have hq_lt : q < f z := lt_of_le_of_ne (hxF ▸ f.monotone hxz.le) (Ne.symm hfz)
      obtain ⟨w, hyw, hfw⟩ := exists_map_eq_of_map_le f (hy₁M.1 ▸ hq_lt.le)
      exact (hinj_gt hq_lt hfw) ▸ hyw

/-- When a non-injective pseudo-epimorphism `f : P → Q` from a finite partial order `P` is also
injective on `Order.maxElements P`, any $\beta$-pair extracted consists of non-maximal points. -/
theorem exists_alpha_or_beta_pair_nonMax_of_not_injective_of_injOn_maxElements [Finite P]
    (f : PseudoEpimorphism P Q) (hni : ¬ Function.Injective f)
    (hmax : Set.InjOn f (maxElements P)) :
    (∃ x y : P, f x = f y ∧ IsAlphaPair x y) ∨
    (∃ x y : P, f x = f y ∧ ¬ IsMax x ∧ ¬ IsMax y ∧ IsBetaPair x y) := by
  rcases f.exists_alpha_or_beta_pair_of_not_injective hni with hα | ⟨x, y, hxy, hβ⟩
  · exact Or.inl hα
  · have hnx : ¬ IsMax x := fun hx ↦ hβ.ne (hmax hx (hβ.isMax_iff.mp hx) hxy)
    exact Or.inr ⟨x, y, hxy, hnx, mt hβ.isMax_iff.mpr hnx, hβ⟩

end FactorizationStep
end PseudoEpimorphism

namespace Order

section ReductionFreeCharacterization

/-- Under `[WellFoundedLT P]`, absence of $\alpha$-pairs is equivalent to every non-maximal element
having at least two immediate successors. -/
theorem no_alphaPair_iff_forall_immediateSucc_nontrivial {P : Type*} [PartialOrder P]
    [WellFoundedLT P] :
    (∀ x y : P, ¬ IsAlphaPair x y) ↔ ∀ x : P, ¬ IsMax x → (immediateSucc x).Nontrivial := by
  refine ⟨fun h x hx ↦ ?_, fun h x y hα ↦ ?_⟩
  · obtain ⟨y, hy⟩ := nonempty_immediateSucc_iff_not_isMax.mpr hx; by_contra hnt
    have hsub := Set.not_nontrivial_iff.mp hnt
    exact h x y (isAlphaPair_iff_immediateSucc_eq_singleton.mpr
      (by ext z; exact ⟨fun hz ↦ hsub hz hy, fun hz ↦ hz ▸ hy⟩))
  · have hnt := h x hα.not_isMax; rw [hα.immediateSucc_eq_singleton] at hnt
    exact Set.not_nontrivial_singleton hnt

/-- Under `[WellFoundedLT P]`, absence of non-maximal $\beta$-pairs is equivalent to distinct
non-maximal elements having distinct immediate-successor sets. -/
theorem no_nonMax_betaPair_iff_forall_immediateSucc_ne {P : Type*} [PartialOrder P]
    [WellFoundedLT P] :
    (∀ x y : P, ¬ IsMax x → ¬ IsBetaPair x y) ↔
      ∀ x y : P, ¬ IsMax x → ¬ IsMax y → x ≠ y → immediateSucc x ≠ immediateSucc y :=
  ⟨fun h x y hx _ hne hS ↦ h x y hx (isBetaPair_iff_immediateSucc_eq.mpr ⟨hne, hS⟩),
    fun h x y hx hβ ↦ h x y hx (mt hβ.isMax_iff.mpr hx) hβ.ne hβ.immediateSucc_eq⟩

universe u

/-- On a finite partial order `P : Type u`, every pseudo-epimorphism out of `P` that is injective
on `maxElements P` is globally injective iff every non-maximal point has at least two immediate
successors and distinct non-maximal points have distinct immediate-successor sets. -/
theorem forall_injective_of_injOn_maxElements_iff_no_pairs {P : Type u} [PartialOrder P]
    [Finite P] :
    (∀ (Q : Type u) [PartialOrder Q] (f : PseudoEpimorphism P Q),
      Set.InjOn f (maxElements P) → Function.Injective f) ↔
      ((∀ x : P, ¬ IsMax x → (immediateSucc x).Nontrivial) ∧
        ∀ x y : P, ¬ IsMax x → ¬ IsMax y → x ≠ y → immediateSucc x ≠ immediateSucc y) := by
  rw [← no_alphaPair_iff_forall_immediateSucc_nontrivial,
    ← no_nonMax_betaPair_iff_forall_immediateSucc_ne]
  refine ⟨fun hall ↦ ⟨fun x y hα ↦ alphaRetract_not_injective hα
      (hall {z : P // z ≠ x} (alphaRetract hα) (alphaRetract_injOn_maxElements hα)),
    fun x y hnx hβ ↦ betaQuotMap_not_injective hβ
      (hall (BetaQuot hβ) (betaQuotMap hβ) ((betaQuotMap_injOn_maxElements_iff hβ).mpr hnx))⟩,
    fun ⟨hα, hβ⟩ _ _ f hmax ↦ by
      by_contra hni
      rcases f.exists_alpha_or_beta_pair_nonMax_of_not_injective_of_injOn_maxElements hni hmax with
        ⟨x, y, _, hp⟩ | ⟨x, y, _, hnx, _, hp⟩
      · exact hα x y hp
      · exact hβ x y hnx hp⟩

end ReductionFreeCharacterization

/-! ### Non-vacuity, sharpness, and concrete witnesses -/

section NonVacuityWitnesses

/-- Positive and negative nontrivial witnesses for `Order.IsCompactPoset`. -/
theorem isCompactPoset_fin_two : IsCompactPoset (Fin 2) := isCompactPoset_of_finite

theorem not_isCompactPoset_nat : ¬ IsCompactPoset ℕ := fun h ↦ by
  obtain ⟨m, _, hmax⟩ := h.exists_maximalAbove 0; have := hmax (Nat.le_succ m); omega

/-- Constant-top pseudo-epimorphism `ℕ → Fin 2` sending every `n` to `1`. -/
def _root_.PseudoEpimorphism.constTopNatFinTwo : PseudoEpimorphism ℕ (Fin 2) where
  toFun _ := 1
  monotone' _ _ _ := le_rfl
  exists_map_eq_of_map_le' n _ hq := ⟨n, le_rfl, (le_antisymm (by omega) hq).symm⟩

@[simp, grind =] lemma _root_.PseudoEpimorphism.constTopNatFinTwo_apply (n : ℕ) :
    PseudoEpimorphism.constTopNatFinTwo n = 1 := rfl

/-- Sharpness witness for `PseudoEpimorphism.image_maximalAbove` without `[IsCompactPoset P]`. -/
theorem _root_.PseudoEpimorphism.image_maximalAbove_constTopNatFinTwo_ne :
    PseudoEpimorphism.constTopNatFinTwo '' maximalAbove (0 : ℕ) ≠
      maximalAbove (PseudoEpimorphism.constTopNatFinTwo 0) := by
  intro heq
  have h1 : (1 : Fin 2) ∈ maximalAbove (PseudoEpimorphism.constTopNatFinTwo 0) :=
    ⟨le_rfl, fun _ _ ↦ by omega⟩
  rw [← heq] at h1; obtain ⟨m, ⟨_, hm⟩, _⟩ := h1; have := hm (Nat.le_succ m); omega

/-- Concrete depth and antichain width witnesses on `Fin 3` and `Bool × Bool`. -/
theorem strictPointDepth_fin_three_two : strictPointDepth (2 : Fin 3) = 0 :=
  strictPointDepth_eq_zero_iff_isMax.mpr fun _ _ ↦ by omega

theorem antichainWidth_fin_three : antichainWidth (Fin 3) = 1 :=
  le_antisymm ((antichainWidth_le_iff 1).mpr hasBoundedAntichainWidth_fin_three_one)
    (antichainWidth_pos_of_nonempty (Fin 3))

theorem antichainWidth_bool_prod : antichainWidth (Bool × Bool) = 2 := by
  have hgt : ¬ antichainWidth (Bool × Bool) ≤ 1 := by
    rw [antichainWidth_le_iff]; exact not_hasBoundedAntichainWidth_bool_prod_one
  refine le_antisymm ((antichainWidth_le_iff 2).mpr fun A hA ↦ ?_) (by omega)
  by_contra hcard
  have h1 : ∀ e : Bool × Bool, (∀ x : Bool × Bool, e ≤ x ∨ x ≤ e) → e ∈ A → A.card ≤ 1 :=
    fun e he heA ↦ Finset.card_le_one.mpr fun x hx y hy ↦
      (by_contra fun h ↦ (he x).elim (hA heA hx (Ne.symm h)) (hA hx heA h) : x = e).trans
      (by_contra fun h ↦ (he y).elim (hA heA hy (Ne.symm h)) (hA hy heA h) : y = e).symm
  have hsub : A ⊆ {(true, false), (false, true)} := fun ⟨a, b⟩ hx ↦ by
    cases a <;> cases b
    · have := h1 (false, false) (fun z ↦ Or.inl (by cases z; simp)) hx; omega
    · simp
    · simp
    · have := h1 (true, true) (fun z ↦ Or.inr (by cases z; simp)) hx; omega
  have := Finset.card_le_card hsub
  have h2 : ({(true, false), (false, true)} : Finset (Bool × Bool)).card = 2 := by decide
  omega

/-- Concrete immediate successor on `Fin 3` and sharpness witness on `WithBot ℕᵒᵈ`. -/
theorem immediateSucc_fin_three_zero : immediateSucc (0 : Fin 3) = {1} := by
  ext y; simp only [mem_immediateSucc_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hcov⟩ ↦ ?_, fun h ↦ h ▸ ⟨by decide, fun _ _ _ ↦ by omega⟩⟩
  by_cases hy1 : y = 1
  · exact hy1
  · exact (hcov 1 (by decide) (by omega)).symm

theorem not_isMax_bot_withBot_dual_nat : ¬ IsMax (⊥ : WithBot ℕᵒᵈ) := fun h ↦
  not_le_of_gt (WithBot.bot_lt_coe (OrderDual.toDual (0 : ℕ)))
    (h (bot_le : (⊥ : WithBot ℕᵒᵈ) ≤ WithBot.some (OrderDual.toDual (0 : ℕ))))

theorem immediateSucc_bot_withBot_dual_nat_eq_empty : immediateSucc (⊥ : WithBot ℕᵒᵈ) = ∅ := by
  ext y; simp only [mem_immediateSucc_iff, mem_empty_iff_false, iff_false]; rintro ⟨hlt, hcov⟩
  cases y with
  | bot => exact lt_irrefl _ hlt
  | coe n =>
      let m : WithBot ℕᵒᵈ := WithBot.some (OrderDual.toDual (OrderDual.ofDual n + 1))
      have heq := hcov m (WithBot.bot_lt_coe _) (WithBot.coe_le_coe.mpr (Nat.le_succ _))
      have : OrderDual.ofDual n + 1 = OrderDual.ofDual n := by
        simpa [m] using WithBot.coe_injective heq
      omega

/-- Positive and negative witnesses for `Order.IsAlphaPair` and `Order.IsAlphaReduction`. -/
theorem isAlphaPair_fin_three : IsAlphaPair (0 : Fin 3) 1 :=
  isAlphaPair_iff_immediateSucc_eq_singleton.mpr immediateSucc_fin_three_zero

theorem isAlphaReduction_alphaRetract_fin_three :
    IsAlphaReduction (alphaRetract isAlphaPair_fin_three) :=
  isAlphaPair_fin_three.isAlphaReduction_alphaRetract

theorem not_isAlphaPair_bool_prod_bot :
    ¬ IsAlphaPair ((false, false) : Bool × Bool) (true, false) := fun h ↦
  absurd (h.le_of_lt (lt_of_le_of_ne (b := ((false, true) : Bool × Bool))
    (by decide) (by decide))).1 (by decide)

/-- Positive, negative, and sharpness witnesses for `Order.IsBetaPair` and `Order.betaQuotMap`. -/
theorem isBetaPair_bool_prod : IsBetaPair ((true, false) : Bool × Bool) (false, true) := by
  refine ⟨by decide, ?_⟩
  ext ⟨a, b⟩; simp only [mem_Ioi, lt_iff_le_and_ne]; cases a <;> cases b <;> simp

theorem injOn_maxElements_betaQuotMap_bool_prod :
    Set.InjOn (betaQuotMap isBetaPair_bool_prod) (maxElements (Bool × Bool)) := by
  rw [betaQuotMap_injOn_maxElements_iff]; intro hmax
  exact absurd (hmax (show ((true, false) : Bool × Bool) ≤ (true, true) by decide)).2 (by decide)

theorem not_isBetaPair_fin_three : ¬ IsBetaPair (0 : Fin 3) 1 :=
  isAlphaPair_fin_three.not_isBetaPair

theorem isBetaPair_combPoset_two_teeth :
    IsBetaPair (CombPoset.tooth (0 : Fin 2)) (CombPoset.tooth (1 : Fin 2)) := by
  refine ⟨fun h ↦ absurd (CombPoset.tooth_inj.mp h) (by decide), ?_⟩
  have hIoi : ∀ i : Fin 2, Set.Ioi (CombPoset.tooth i) = ∅ := fun i ↦ by
    ext x; simp only [mem_Ioi, mem_empty_iff_false, iff_false]; rintro ⟨hle, hlt⟩
    rcases x with ⟨j | j⟩
    · exact CombPoset.not_tooth_le_spine i j hle
    · have hij : i = j := (CombPoset.tooth_le_tooth_iff i j).mp hle
      subst hij; exact hlt ((CombPoset.tooth_le_tooth_iff i i).mpr rfl)
  rw [hIoi 0, hIoi 1]

theorem not_injOn_maxElements_betaQuotMap_combPoset_two :
    ¬ Set.InjOn (betaQuotMap isBetaPair_combPoset_two_teeth) (maxElements (CombPoset 2)) := by
  rw [betaQuotMap_injOn_maxElements_iff, not_not]; intro x hx; rcases x with ⟨j | j⟩
  · exact (CombPoset.not_tooth_le_spine 0 j hx).elim
  · have hij : (0 : Fin 2) = j := (CombPoset.tooth_le_tooth_iff 0 j).mp hx
    subst hij; exact le_rfl

end NonVacuityWitnesses
end Order
