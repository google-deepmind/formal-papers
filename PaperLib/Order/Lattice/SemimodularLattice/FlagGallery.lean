module

public import PaperLib.Order.Lattice.SemimodularLattice.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Finset.Grade

/-!
# Flag Rank Indexing, Gallery Distance, and Abels's Inversion Theorems

This module develops the combinatorial and metric geometry of maximal chains (`Flag L`) in
finite-dimensional upper-semimodular lattices (`[Lattice L] [BoundedOrder L]
[IsUpperModularLattice L] [FiniteDimensionalOrder L]`): canonical rank indexing (`atRank`,
`ofCovBySeries`, `supAtom`, `consBot`), the flag gallery graph (`galleryGraph`, `galleryDist`),
Jordan–Hölder permutations and Abels's distance theorem (`jordanHolderPerm`,
`galleryDist_eq_card_inversions`), and sublattice-closure shortest galleries in `Finset (Fin n)`.

## Main definitions

`PaperLib.Flag.atRank`, `PaperLib.Flag.atRank_def`, `PaperLib.Flag.ofCovBySeries`,
`PaperLib.Flag.supAtom`, `PaperLib.Flag.consBot`, `PaperLib.Flag.galleryGraph`,
`PaperLib.Flag.galleryDist`, `PaperLib.Flag.jordanHolderPerm`, `PaperLib.Sublattice.closure`,
`PaperLib.Finset.instFiniteDimensionalOrder`, `PaperLib.Flag.sevenSemimodularLeft`,
`PaperLib.Flag.sevenSemimodularRight`, `PaperLib.Flag.finsetFinTwoLeft`,
`PaperLib.Flag.finsetFinTwoRight`.

## Main results

`PaperLib.Flag.finite_coe`, `PaperLib.Flag.existsUnique_mem_rank_eq`, `PaperLib.Flag.atRank_mem`,
`PaperLib.Flag.rank_atRank`, `PaperLib.Flag.atRank_eq_iff`, `PaperLib.Flag.atRank_strictMonoOn`,
`PaperLib.Flag.atRank_mono`, `PaperLib.Flag.atRank_strictMono`, `PaperLib.Flag.atRank_covBy`,
`PaperLib.Flag.mem_iff_exists_atRank`, `PaperLib.Flag.ncard_coe`, `PaperLib.Flag.ext_atRank`,
`PaperLib.Flag.ofCovBySeries_atRank`, `PaperLib.Flag.supAtom_consBot`,
`PaperLib.Flag.consBot_supAtom_of_mem`, `PaperLib.Flag.atRank_supAtom_of_mem`,
`PaperLib.Flag.galleryGraph_adj_iff_ncard_inter_eq`,
`PaperLib.Flag.galleryGraph_adj_iff_exists_rank`, `PaperLib.Flag.galleryGraph_adj_consBot`,
`PaperLib.Flag.exists_shortest_walk_mem_of_dist_add`, `PaperLib.Flag.jordanHolderPerm_spec`,
`PaperLib.Flag.jordanHolderPerm_min`, `PaperLib.Flag.jordanHolderPerm_eq_iff`,
`PaperLib.Flag.jordanHolderPerm_covBy`, `PaperLib.Flag.jordanHolderPerm_eq_one_iff`,
`PaperLib.Flag.galleryGraph_connected`, `PaperLib.Flag.galleryDist_eq_card_inversions`,
`PaperLib.Flag.jordanHolderPerm_swap_of_adj`, `PaperLib.Sublattice.closure_le`,
`PaperLib.Sublattice.closure_induction`, `PaperLib.Order.rank_finset`,
`PaperLib.Order.rank_top_finset_fin`,
`PaperLib.Flag.galleryDist_add_galleryDist_eq_of_mem_sublatticeClosure_finset`,
`PaperLib.Flag.exists_shortest_walk_mem_of_mem_sublatticeClosure_finset`,
`PaperLib.Flag.jordanHolderPerm_sevenSemimodular`, `PaperLib.Flag.galleryDist_sevenSemimodular`,
`PaperLib.Flag.jordanHolderPerm_finsetFinTwo`, `PaperLib.Flag.galleryDist_finsetFinTwo`.

## References

- Herbert Abels, *The geometry of the chamber system of a semimodular lattice*, Order **8**
  (1991), 143–158, doi:10.1007/bf00383400.
- Manfred Stern, *Semimodular Lattices: Theory and Applications*, Encyclopedia of Mathematics and
  its Applications, vol. 73, Cambridge University Press, 1999, doi:10.1017/cbo9780511665578.
- Anders Björner and Francesco Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in
  Mathematics, vol. 231, Springer, New York, 2005, doi:10.1007/3-540-27596-7.
* Koyo Hayashi, Hiroshi Hirai, *Two flags in a semimodular lattice generate an antimatroid*,
  arXiv:2204.03188 (2022) (source licensed under CC BY 4.0).

## Tags

semimodular lattice, flag, maximal chain, gallery graph, Jordan-Hölder permutation, inversion number
-/

public section

namespace PaperLib

open scoped Finset PaperLib.Set.Ici

/-! ### 1. Canonical Rank Indexing of Flags, Saturated Series, and Atom Shifts -/

namespace Flag

section

variable {L : Type*} [PartialOrder L] [OrderTop L] [FiniteDimensionalOrder L]

/-- Every flag in a finite-dimensional partial order with top is finite. -/
theorem finite_coe (F : _root_.Flag L) : (F : Set L).Finite := by
  let f : F → Fin (Order.rank (⊤ : L) + 1) := fun x ↦
    ⟨Order.rank x.val, Nat.lt_succ_of_le (Order.rank_le_rank_top x.val)⟩
  have hf : Function.Injective f := fun x y hxy ↦ by_contra fun hne ↦
    (F.chain_lt x.property y.property (fun h ↦ hne (Subtype.ext h))).elim
      (fun h ↦ (Order.rank_strictMono h).ne (congrArg Fin.val hxy))
      fun h ↦ (Order.rank_strictMono h).ne.symm (congrArg Fin.val hxy)
  have hfin : Finite F := Finite.of_injective f hf; exact Set.toFinite (F : Set L)

end

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
  [FiniteDimensionalOrder L]

/-- Every flag `F` in a finite-dimensional bounded upper-semimodular lattice contains a unique
element of each rank `k ≤ PaperLib.Order.rank (⊤ : L)`. -/
theorem existsUnique_mem_rank_eq (F : _root_.Flag L) {k : ℕ} (hk : k ≤ Order.rank (⊤ : L)) :
    ∃! x : L, x ∈ F ∧ Order.rank x = k := by
  classical
  have huniq : ∀ x y : L, x ∈ F ∧ Order.rank x = k → y ∈ F ∧ Order.rank y = k → x = y :=
    fun x y ⟨hx, hrx⟩ ⟨hy, hry⟩ ↦ by_contra fun hne ↦
      (F.chain_lt hx hy hne).elim (fun h ↦ (Order.rank_strictMono h).ne (hrx.trans hry.symm))
        fun h ↦ (Order.rank_strictMono h).ne (hry.trans hrx.symm)
  let s : _root_.Finset L := (finite_coe F).toFinset.filter fun x ↦ Order.rank x ≤ k
  obtain ⟨a, has, hamax⟩ := s.exists_max_image Order.rank ⟨⊥, _root_.Finset.mem_filter.mpr
    ⟨(finite_coe F).mem_toFinset.mpr F.bot_mem, by rw [Order.rank_bot]; exact Nat.zero_le k⟩⟩
  have haF : a ∈ F := (finite_coe F).mem_toFinset.mp (_root_.Finset.mem_filter.mp has).1
  rcases (_root_.Finset.mem_filter.mp has).2.eq_or_lt with hr_eq | hr_lt
  · exact ⟨a, ⟨haF, hr_eq⟩, fun y hy ↦ huniq y a hy ⟨haF, hr_eq⟩⟩
  · exfalso; have hatop : a < ⊤ := le_top.lt_of_ne fun h ↦ by subst h; omega
    let t : _root_.Finset L := (finite_coe F).toFinset.filter fun y ↦ a < y
    obtain ⟨b, hbt, hbmin⟩ := t.exists_min_image Order.rank
      ⟨⊤, _root_.Finset.mem_filter.mpr ⟨(finite_coe F).mem_toFinset.mpr F.top_mem, hatop⟩⟩
    have hbF : b ∈ F := (finite_coe F).mem_toFinset.mp (_root_.Finset.mem_filter.mp hbt).1
    have hab : a < b := (_root_.Finset.mem_filter.mp hbt).2
    have hbr_gt : k < Order.rank b := by
      by_contra hle; push Not at hle; exact (Order.rank_strictMono hab).not_ge
        (hamax b (_root_.Finset.mem_filter.mpr ⟨(finite_coe F).mem_toFinset.mpr hbF, hle⟩))
    have hcov : a ⋖ b := ⟨hab, fun z haz hzb ↦ by
      have hz_not : z ∉ F := fun hzF ↦ (Order.rank_strictMono hzb).not_ge
        (hbmin z (_root_.Finset.mem_filter.mpr ⟨(finite_coe F).mem_toFinset.mpr hzF, haz⟩))
      apply hz_not; rw [_root_.Flag.mem_iff_forall_le_or_ge]; intro w hwF; by_cases hwa : w ≤ a
      · exact Or.inr (hwa.trans haz.le)
      · have hwt : w ∈ t := _root_.Finset.mem_filter.mpr
          ⟨(finite_coe F).mem_toFinset.mpr hwF, F.chain_le.lt_of_not_ge hwF haF hwa⟩
        exact Or.inl (hzb.le.trans (by_contra fun hnbw ↦ (Order.rank_strictMono
          (F.chain_le.lt_of_not_ge hbF hwF hnbw)).not_ge (hbmin w hwt)))⟩
    have hrank_cov := (Order.covBy_iff_le_and_rank_eq_add_one.mp hcov).2; omega

/-- The unique element of `F` of rank `k` when `k ≤ PaperLib.Order.rank (⊤ : L)`, defaulting to
`⊤`. -/
@[expose] noncomputable def atRank (F : _root_.Flag L) (k : ℕ) : L :=
  if h : k ≤ Order.rank (⊤ : L) then (existsUnique_mem_rank_eq F h).choose else ⊤

/-- Definitional formula for `PaperLib.Flag.atRank`. -/
lemma atRank_def (F : _root_.Flag L) (k : ℕ) : atRank F k =
    if h : k ≤ Order.rank (⊤ : L) then (existsUnique_mem_rank_eq F h).choose else ⊤ := rfl

/-- Above `PaperLib.Order.rank (⊤ : L)`, `PaperLib.Flag.atRank` takes the default value `⊤`. -/
lemma atRank_of_rank_top_lt (F : _root_.Flag L) {k : ℕ} (hk : Order.rank (⊤ : L) < k) :
    atRank F k = ⊤ :=
  dite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hk)

/-- For `k ≤ PaperLib.Order.rank (⊤ : L)`, `atRank F k` belongs to `F`. -/
theorem atRank_mem (F : _root_.Flag L) {k : ℕ} (hk : k ≤ Order.rank (⊤ : L)) : atRank F k ∈ F := by
  rw [atRank_def]; split_ifs; exact (existsUnique_mem_rank_eq F hk).choose_spec.1.1

/-- For `k ≤ PaperLib.Order.rank (⊤ : L)`, `atRank F k` has `PaperLib.Order.rank` equal to `k`. -/
theorem rank_atRank (F : _root_.Flag L) {k : ℕ} (hk : k ≤ Order.rank (⊤ : L)) :
    Order.rank (atRank F k) = k := by
  rw [atRank_def]; split_ifs; exact (existsUnique_mem_rank_eq F hk).choose_spec.1.2

/-- Characterization of `atRank F k = x` for `k ≤ PaperLib.Order.rank (⊤ : L)`. -/
theorem atRank_eq_iff (F : _root_.Flag L) {k : ℕ} (hk : k ≤ Order.rank (⊤ : L)) {x : L} :
    atRank F k = x ↔ x ∈ F ∧ Order.rank x = k := by
  refine ⟨fun h ↦ h ▸ ⟨atRank_mem F hk, rank_atRank F hk⟩, fun hx ↦ ?_⟩
  rw [atRank_def]; split_ifs; exact ((existsUnique_mem_rank_eq F hk).choose_spec.2 x hx).symm

/-- At rank `0`, `PaperLib.Flag.atRank` evaluates to `⊥`. -/
@[simp] theorem atRank_zero (F : _root_.Flag L) : atRank F 0 = ⊥ :=
  (atRank_eq_iff F (Nat.zero_le _)).mpr ⟨F.bot_mem, Order.rank_bot⟩

/-- At rank `PaperLib.Order.rank (⊤ : L)`, `PaperLib.Flag.atRank` evaluates to `⊤`. -/
@[simp] theorem atRank_rank_top (F : _root_.Flag L) : atRank F (Order.rank (⊤ : L)) = ⊤ :=
  (atRank_eq_iff F le_rfl).mpr ⟨F.top_mem, rfl⟩

/-- `atRank F` is strictly monotone on `Set.Iic (PaperLib.Order.rank (⊤ : L))`. -/
theorem atRank_strictMonoOn (F : _root_.Flag L) :
    StrictMonoOn (atRank F) (_root_.Set.Iic (Order.rank (⊤ : L))) := by
  intro i hi j hj hij; have hi' : i ≤ Order.rank (⊤ : L) := hi
  have hj' : j ≤ Order.rank (⊤ : L) := hj; by_contra hnot
  have hle := F.chain_le.le_of_not_gt (atRank_mem F hi') (atRank_mem F hj') hnot
  have hrank : j ≤ i := by
    rw [← rank_atRank F hj', ← rank_atRank F hi']; exact Order.rank_mono hle
  omega

/-- `atRank F` is monotone on `Set.Iic (PaperLib.Order.rank (⊤ : L))`. -/
theorem atRank_monoOn (F : _root_.Flag L) :
    MonotoneOn (atRank F) (_root_.Set.Iic (Order.rank (⊤ : L))) :=
  (atRank_strictMonoOn F).monotoneOn

/-- Monotonicity of `PaperLib.Flag.atRank` for indices `i ≤ j ≤ PaperLib.Order.rank (⊤ : L)`. -/
theorem atRank_mono (F : _root_.Flag L) {i j : ℕ} (hj : j ≤ Order.rank (⊤ : L)) (hij : i ≤ j) :
    atRank F i ≤ atRank F j :=
  (atRank_monoOn F) (_root_.Set.mem_Iic.mpr (hij.trans hj)) (_root_.Set.mem_Iic.mpr hj) hij

/-- Strict monotonicity of `PaperLib.Flag.atRank` for indices
`i < j ≤ PaperLib.Order.rank (⊤ : L)`. -/
theorem atRank_strictMono (F : _root_.Flag L) {i j : ℕ} (hj : j ≤ Order.rank (⊤ : L))
    (hij : i < j) : atRank F i < atRank F j :=
  (atRank_strictMonoOn F) (_root_.Set.mem_Iic.mpr (hij.le.trans hj)) (_root_.Set.mem_Iic.mpr hj) hij

/-- Consecutive rank values in a flag form a covering pair `atRank F k ⋖ atRank F (k + 1)`. -/
theorem atRank_covBy (F : _root_.Flag L) {k : ℕ} (hk : k < Order.rank (⊤ : L)) :
    atRank F k ⋖ atRank F (k + 1) :=
  Order.covBy_iff_le_and_rank_eq_add_one.mpr ⟨(atRank_strictMono F hk (Nat.lt_succ_self k)).le,
    by rw [rank_atRank F hk, rank_atRank F hk.le]⟩

/-- When `0 < PaperLib.Order.rank (⊤ : L)`, `atRank F 1` is an atom of `L`. -/
theorem isAtom_atRank_one (F : _root_.Flag L) (hpos : 0 < Order.rank (⊤ : L)) :
    IsAtom (atRank F 1) :=
  bot_covBy_iff.mp (atRank_zero F ▸ atRank_covBy F hpos)

/-- An element belongs to `F` iff it is `atRank F k` for some `k ≤ PaperLib.Order.rank (⊤ : L)`. -/
theorem mem_iff_exists_atRank (F : _root_.Flag L) {x : L} :
    x ∈ F ↔ ∃ k ≤ Order.rank (⊤ : L), atRank F k = x :=
  ⟨fun hx ↦ ⟨Order.rank x, Order.rank_le_rank_top x,
    (atRank_eq_iff F (Order.rank_le_rank_top x)).mpr ⟨hx, rfl⟩⟩,
    fun ⟨_, hk, h⟩ ↦ h ▸ atRank_mem F hk⟩

/-- Every flag has cardinality `PaperLib.Order.rank (⊤ : L) + 1`. -/
theorem ncard_coe (F : _root_.Flag L) : (F : Set L).ncard = Order.rank (⊤ : L) + 1 := by
  have himg : atRank F '' (_root_.Finset.range (Order.rank (⊤ : L) + 1) : Set ℕ) = (F : Set L) := by
    ext x; simp only [_root_.Set.mem_image, _root_.Finset.mem_range, Nat.lt_succ_iff,
      SetLike.mem_coe, mem_iff_exists_atRank F]
  have hinj :
      Set.InjOn (atRank F) (_root_.Finset.range (Order.rank (⊤ : L) + 1) : Set ℕ) :=
    fun _ hi _ hj hij ↦ (atRank_strictMonoOn F).injOn (Nat.lt_succ_iff.mp
      (_root_.Finset.mem_range.mp hi)) (Nat.lt_succ_iff.mp (_root_.Finset.mem_range.mp hj)) hij
  rw [← himg, hinj.ncard_image, _root_.Set.ncard_coe_finset, _root_.Finset.card_range]

/-- Two flags are equal iff they agree at every rank `k ≤ PaperLib.Order.rank (⊤ : L)`. -/
theorem ext_atRank {C D : _root_.Flag L} (h : ∀ k ≤ Order.rank (⊤ : L), atRank C k = atRank D k) :
    C = D := by
  ext x; simp only [SetLike.mem_coe, mem_iff_exists_atRank]
  exact ⟨fun ⟨k, hk, he⟩ ↦ ⟨k, hk, (h k hk).symm.trans he⟩,
    fun ⟨k, hk, he⟩ ↦ ⟨k, hk, (h k hk).trans he⟩⟩

end

section

variable {L : Type*} [PartialOrder L] [BoundedOrder L]

/-- A saturated covering series from `⊥` to `⊤` defines a flag with carrier `Set.range s`. -/
@[expose] def ofCovBySeries (s : RelSeries {(x, y) : L × L | x ⋖ y}) (hbot : s.head = ⊥)
    (htop : s.last = ⊤) : _root_.Flag L where
  carrier := Set.range s
  Chain' := LTSeries.monotone (s.map ⟨id, fun h ↦ CovBy.lt h⟩) |>.isChain_range
  max_chain' t ht hsub := by
    refine Set.Subset.antisymm hsub fun x hx ↦ ?_; classical
    let S : _root_.Finset (Fin (s.length + 1)) := _root_.Finset.univ.filter fun i ↦ s i ≤ x
    have h0 : (0 : Fin (s.length + 1)) ∈ S := _root_.Finset.mem_filter.mpr
      ⟨_root_.Finset.mem_univ _, by rw [RelSeries.apply_zero, hbot]; exact bot_le⟩
    let i := S.max' ⟨0, h0⟩
    have hsi : s i ≤ x := (_root_.Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)).2
    by_cases hilast : i = Fin.last s.length
    · have htop_le : ⊤ ≤ x := by rw [← htop, ← RelSeries.apply_last, ← hilast]; exact hsi
      exact ⟨Fin.last s.length, (RelSeries.apply_last s).trans
        (htop.trans (le_antisymm le_top htop_le).symm)⟩
    · have hilt : i.val < s.length := lt_of_le_of_ne (Fin.is_le i) fun h ↦ hilast (Fin.ext h)
      let j : Fin s.length := ⟨i.val, hilt⟩; have hsi' : s j.castSucc ≤ x := hsi
      have hnot : ¬ s j.succ ≤ x := fun hle ↦ (Fin.lt_def.mpr (Nat.lt_succ_self i.val)).not_ge
        (S.le_max' j.succ (_root_.Finset.mem_filter.mpr ⟨_root_.Finset.mem_univ _, hle⟩))
      have hxs : x ≤ s j.succ := ht.le_of_not_gt (hsub ⟨j.succ, rfl⟩) hx fun hgt ↦ hnot hgt.le
      rcases (s.step j).eq_or_eq hsi' hxs with heq | heq
      · exact ⟨j.castSucc, heq.symm⟩
      · exact ⟨j.succ, heq.symm⟩

/-- Carrier set of `PaperLib.Flag.ofCovBySeries`. -/
@[simp, grind =] lemma coe_ofCovBySeries (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    (ofCovBySeries s hbot htop : Set L) = Set.range s := rfl

/-- Membership characterization for `PaperLib.Flag.ofCovBySeries`. -/
@[simp] lemma mem_ofCovBySeries (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) {x : L} :
    x ∈ ofCovBySeries s hbot htop ↔ x ∈ Set.range s := Iff.rfl

end

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
  [FiniteDimensionalOrder L]

/-- In a finite-dimensional bounded upper-semimodular lattice,
`PaperLib.Order.rank (s i) = i.1`. -/
theorem rank_covBySeries (s : RelSeries {(x, y) : L × L | x ⋖ y}) (hbot : s.head = ⊥)
    (i : Fin (s.length + 1)) : Order.rank (s i) = i.val := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero, RelSeries.apply_zero, hbot, Order.rank_bot]
  | succ j ih => rw [(Order.covBy_iff_le_and_rank_eq_add_one.mp (s.step j)).2, ih]; rfl

/-- Any saturated covering series from `⊥` to `⊤` has length `PaperLib.Order.rank (⊤ : L)`. -/
theorem length_eq_rank_top_of_covBySeries (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) : s.length = Order.rank (⊤ : L) := by
  have h := rank_covBySeries s hbot (Fin.last s.length)
  rw [RelSeries.apply_last, htop, Fin.val_last] at h; exact h.symm

/-- `PaperLib.Flag.atRank` evaluates `PaperLib.Flag.ofCovBySeries` back to the series entries. -/
theorem ofCovBySeries_atRank (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) (i : Fin (s.length + 1)) :
    atRank (ofCovBySeries s hbot htop) i.val = s i :=
  (atRank_eq_iff (ofCovBySeries s hbot htop)
    ((length_eq_rank_top_of_covBySeries s hbot htop) ▸ Fin.is_le i)).mpr
    ⟨(mem_ofCovBySeries s hbot htop).mpr ⟨i, rfl⟩, rank_covBySeries s hbot i⟩

end

section

/-- Pushing a flag `F` up by joining with `d` produces a flag `supAtom F d` in `Set.Ici d`. -/
@[expose] def supAtom {L : Type*} [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
    [FiniteDimensionalOrder L] (F : _root_.Flag L) (d : L) : _root_.Flag (_root_.Set.Ici d) where
  carrier := (fun x : L ↦ (⟨x ⊔ d, le_sup_right⟩ : _root_.Set.Ici d)) '' (F : Set L)
  Chain' :=
    Monotone.isChain_image (fun _ _ hxy ↦ Subtype.mk_le_mk.mpr (sup_le_sup_right hxy d)) F.chain_le
  max_chain' t ht hsub := by
    refine Set.Subset.antisymm hsub fun z hz ↦ ?_; classical
    let n := Order.rank (⊤ : L)
    let f : ℕ → _root_.Set.Ici d := fun k ↦ ⟨atRank F k ⊔ d, le_sup_right⟩
    have hf_mem : ∀ k ≤ n,
        f k ∈ (fun x : L ↦ (⟨x ⊔ d, le_sup_right⟩ : _root_.Set.Ici d)) '' (F : Set L) :=
      fun k hk ↦ ⟨atRank F k, atRank_mem F hk, rfl⟩
    let A : _root_.Finset ℕ := (_root_.Finset.range (n + 1)).filter fun k ↦ f k ≤ z
    have h0 : 0 ∈ A := _root_.Finset.mem_filter.mpr
      ⟨_root_.Finset.mem_range.mpr (Nat.zero_lt_succ n),
       Subtype.mk_le_mk.mpr (by rw [atRank_zero F, bot_sup_eq]; exact z.property)⟩
    let k := A.max' ⟨0, h0⟩; have hkA := _root_.Finset.mem_filter.mp (A.max'_mem ⟨0, h0⟩)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (_root_.Finset.mem_range.mp hkA.1)
    by_cases hkn : k = n
    · have htop_eq : f k = ⊤ :=
        Subtype.ext (by change atRank F k ⊔ d = ⊤; rw [hkn, atRank_rank_top F, top_sup_eq])
      exact (le_antisymm le_top (htop_eq ▸ hkA.2)) ▸ htop_eq ▸ hf_mem k hk_le
    · have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
      have hnot : ¬ f (k + 1) ≤ z := fun hle ↦ (Nat.lt_succ_self k).not_ge (A.le_max' (k + 1)
        (_root_.Finset.mem_filter.mpr ⟨_root_.Finset.mem_range.mpr (Nat.lt_succ_of_le hk_lt), hle⟩))
      have hz_le : z ≤ f (k + 1) :=
        ht.le_of_not_gt (hsub (hf_mem (k + 1) hk_lt)) hz fun hgt ↦ hnot hgt.le
      rcases ModularLattice.sup_eq_or_covBy_of_covBy (atRank_covBy F hk_lt) d with heq | hcov
      · exact (le_antisymm ((Subtype.ext heq : f k = f (k + 1)) ▸ hz_le) hkA.2) ▸ hf_mem k hk_le
      · have hcov_ici : f k ⋖ f (k + 1) := ⟨hcov.1, fun _ hw1 hw2 ↦ hcov.2 hw1 hw2⟩
        rcases hcov_ici.eq_or_eq hkA.2 hz_le with heq1 | heq2
        · exact heq1 ▸ hf_mem k hk_le
        · exact heq2 ▸ hf_mem (k + 1) hk_lt

/-- Carrier set of `PaperLib.Flag.supAtom`. -/
@[simp, grind =] lemma coe_supAtom {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] [FiniteDimensionalOrder L] (F : _root_.Flag L) (d : L) :
    (supAtom F d : Set (_root_.Set.Ici d)) =
      (fun x : L ↦ (⟨x ⊔ d, le_sup_right⟩ : _root_.Set.Ici d)) '' (F : Set L) := rfl

/-- Membership characterization for `PaperLib.Flag.supAtom`. -/
lemma mem_supAtom_iff {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] [FiniteDimensionalOrder L] {F : _root_.Flag L} {d : L}
    {y : _root_.Set.Ici d} :
    y ∈ supAtom F d ↔ ∃ x ∈ F, x ⊔ d = (y : L) := by
  simp only [← SetLike.mem_coe, coe_supAtom, Set.mem_image, Subtype.ext_iff]

/-- Prepending `⊥` to a flag `F'` of `Set.Ici d` (for an atom `d`) produces a flag of `L`. -/
@[expose]
def consBot {L : Type*} [PartialOrder L] [OrderBot L] {d : L} (F' : _root_.Flag (_root_.Set.Ici d))
    (hd : IsAtom d) : _root_.Flag L where
  carrier := insert (⊥ : L) (Subtype.val '' (F' : Set (_root_.Set.Ici d)))
  Chain' := ((Subtype.val_strictMono _).monotone.isChain_image F'.chain_le).insert
    fun _ _ _ ↦ Or.inl bot_le
  max_chain' t ht hsub := by
    refine Set.Subset.antisymm hsub fun x hx ↦ ?_
    have hd_mem : d ∈ insert (⊥ : L) (Subtype.val '' (F' : Set (_root_.Set.Ici d))) :=
      Or.inr ⟨⊥, F'.bot_mem, rfl⟩
    rcases ht.total hx (hsub hd_mem) with hxd | hdx
    · rcases hd.le_iff.mp hxd with rfl | rfl
      · exact Or.inl rfl
      · exact hd_mem
    · exact Or.inr ⟨⟨x, hdx⟩,
        _root_.Flag.mem_iff_forall_le_or_ge.mpr fun y hy ↦ ht.total hx (hsub (Or.inr ⟨y, hy, rfl⟩)),
        rfl⟩

/-- Carrier set of `PaperLib.Flag.consBot`. -/
@[simp, grind =] lemma coe_consBot {L : Type*} [PartialOrder L] [OrderBot L] {d : L}
    (F' : _root_.Flag (_root_.Set.Ici d)) (hd : IsAtom d) :
    (consBot F' hd : Set L) = insert (⊥ : L) (Subtype.val '' (F' : Set (_root_.Set.Ici d))) := rfl

/-- Membership characterization for `PaperLib.Flag.consBot`. -/
lemma mem_consBot_iff {L : Type*} [PartialOrder L] [OrderBot L] {d : L}
    (F' : _root_.Flag (_root_.Set.Ici d)) (hd : IsAtom d) {x : L} :
    x ∈ consBot F' hd ↔ x = ⊥ ∨ ∃ h : d ≤ x, (⟨x, h⟩ : _root_.Set.Ici d) ∈ F' := by
  rw [← SetLike.mem_coe, coe_consBot, Set.mem_insert_iff, Set.mem_image]; constructor
  · rintro (rfl | ⟨⟨y, hy_ici⟩, hy, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy_ici, hy⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx⟩, hy, rfl⟩

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
  [FiniteDimensionalOrder L]

/-- Shifting `F' : Flag (Set.Ici d)` via `consBot` and `supAtom` recovers `F'`. -/
theorem supAtom_consBot {d : L} (F' : _root_.Flag (_root_.Set.Ici d)) (hd : IsAtom d) :
    supAtom (consBot F' hd) d = F' := by
  ext y; simp only [SetLike.mem_coe, mem_supAtom_iff, mem_consBot_iff]; constructor
  · rintro ⟨x, rfl | ⟨hx, hxF⟩, hsup⟩
    · exact (Subtype.ext (by simpa using hsup.symm) : y = ⊥) ▸ F'.bot_mem
    · exact (Subtype.ext (hsup.symm.trans (sup_eq_left.mpr hx)) : y = ⟨x, hx⟩) ▸ hxF
  · intro hy; exact ⟨y.val, Or.inr ⟨y.property, hy⟩, sup_eq_left.mpr y.property⟩

/-- When an atom `d` belongs to `F`, `consBot (supAtom F d) hd = F`. -/
theorem consBot_supAtom_of_mem {F : _root_.Flag L} {d : L} (hd : IsAtom d) (hdF : d ∈ F) :
    consBot (supAtom F d) hd = F := by
  ext x; simp only [SetLike.mem_coe, mem_consBot_iff, mem_supAtom_iff]; constructor
  · rintro (rfl | ⟨_, y, hyF, hy_eq⟩)
    · exact F.bot_mem
    · rcases F.le_or_le hyF hdF with hyd | hdy
      · exact ((sup_eq_right.mpr hyd).symm.trans hy_eq) ▸ hdF
      · exact (hy_eq.symm.trans (sup_eq_left.mpr hdy)) ▸ hyF
  · intro hxF; by_cases hbot : x = ⊥
    · exact Or.inl hbot
    · have hdx : d ≤ x := F.le_or_le hxF hdF |>.elim (fun hxd ↦
        (hd.le_iff.mp hxd).elim (fun h ↦ absurd h hbot) fun h ↦ h ▸ le_rfl) id
      exact Or.inr ⟨hdx, x, hxF, sup_eq_left.mpr hdx⟩

/-- When an atom `d` belongs to `F`, `atRank (supAtom F d) k` coerces to `atRank F (k + 1)`. -/
theorem atRank_supAtom_of_mem {F : _root_.Flag L} {d : L} (hd : IsAtom d) (hdF : d ∈ F)
    {k : ℕ} (hk : k ≤ Order.rank (⊤ : _root_.Set.Ici d)) :
    ((atRank (supAtom F d) k : _root_.Set.Ici d) : L) = atRank F (k + 1) := by
  have hd_rank : Order.rank d = 1 :=
    (Order.covBy_iff_le_and_rank_eq_add_one.mp hd.bot_covBy).2.trans (by simp)
  have htop_rank : Order.rank (⊤ : L) = 1 + Order.rank (⊤ : _root_.Set.Ici d) := by
    have h := Order.rank_coe_ici d (⊤ : _root_.Set.Ici d); rwa [hd_rank] at h
  have hrank_sup : Order.rank (((atRank (supAtom F d) k : _root_.Set.Ici d) : L)) = k + 1 := by
    rw [Order.rank_coe_ici, hd_rank, rank_atRank (supAtom F d) hk]; omega
  have hmem_F : (((atRank (supAtom F d) k : _root_.Set.Ici d) : L)) ∈ F := by
    have hmem_cons :
        (((atRank (supAtom F d) k : _root_.Set.Ici d) : L)) ∈ consBot (supAtom F d) hd :=
      (mem_consBot_iff _ hd).mpr
        (Or.inr ⟨(atRank (supAtom F d) k).property, atRank_mem (supAtom F d) hk⟩)
    rwa [consBot_supAtom_of_mem hd hdF] at hmem_cons
  exact ((atRank_eq_iff F (by omega)).mpr ⟨hmem_F, hrank_sup⟩).symm

end

end

/-! ### 2. Flag Gallery Graph and Metric Distance -/

section

/-- The flag gallery graph on `L`: two flags `C` and `D` are adjacent iff they differ by
exchanging a single element (`C \ {x} = D \ {y}` for `x ≠ y`). -/
@[expose] def galleryGraph (L : Type*) [LE L] : SimpleGraph (_root_.Flag L) where
  Adj C D := ∃ x ∈ C, ∃ y ∈ D, x ≠ y ∧ (C : Set L) \ {x} = (D : Set L) \ {y}
  symm := ⟨fun _ _ ⟨x, hx, y, hy, hne, heq⟩ ↦ ⟨y, hy, x, hx, hne.symm, heq.symm⟩⟩
  loopless := ⟨fun C ⟨x, _, y, hy, hne, heq⟩ ↦ by
    have hm : y ∈ (C : Set L) \ {x} := ⟨hy, hne.symm⟩; rw [heq] at hm; exact hm.2 rfl⟩

/-- Definitional formula for `PaperLib.Flag.galleryGraph`. -/
lemma galleryGraph_def (L : Type*) [LE L] : (galleryGraph L).Adj =
    fun C D : _root_.Flag L ↦ ∃ x ∈ C, ∃ y ∈ D, x ≠ y ∧ (C : Set L) \ {x} = (D : Set L) \ {y} := rfl

/-- Adjacency characterization for `PaperLib.Flag.galleryGraph`. -/
@[simp, grind =] lemma galleryGraph_adj {L : Type*} [LE L] {C D : _root_.Flag L} :
    (galleryGraph L).Adj C D ↔
      ∃ x ∈ C, ∃ y ∈ D, x ≠ y ∧ (C : Set L) \ {x} = (D : Set L) \ {y} := Iff.rfl

/-- Graph distance in the flag gallery graph `PaperLib.Flag.galleryGraph L`. -/
@[expose] noncomputable def galleryDist {L : Type*} [LE L] (C D : _root_.Flag L) : ℕ :=
  (galleryGraph L).dist C D

/-- Definitional formula for `PaperLib.Flag.galleryDist`. -/
lemma galleryDist_def {L : Type*} [LE L] (C D : _root_.Flag L) :
    galleryDist C D = (galleryGraph L).dist C D := rfl

/-- The gallery distance from a flag to itself is `0`. -/
@[simp] lemma galleryDist_self {L : Type*} [LE L] (C : _root_.Flag L) : galleryDist C C = 0 :=
  SimpleGraph.dist_self

/-- Gallery distance is symmetric. -/
theorem galleryDist_comm {L : Type*} [LE L] (C D : _root_.Flag L) :
    galleryDist C D = galleryDist D C := SimpleGraph.dist_comm

/-- If `F` lies at an additive distance between reachable flags `C` and `D`, then a shortest
walk from `C` to `D` passes through `F`. -/
theorem exists_shortest_walk_mem_of_dist_add {L : Type*} [LE L] {C F D : _root_.Flag L}
    (hCF : (galleryGraph L).Reachable C F) (hFD : (galleryGraph L).Reachable F D)
    (hdist : galleryDist C F + galleryDist F D = galleryDist C D) :
    ∃ p : (galleryGraph L).Walk C D, p.length = galleryDist C D ∧ F ∈ p.support := by
  obtain ⟨w₁, hw₁⟩ := hCF.exists_walk_length_eq_dist
  obtain ⟨w₂, hw₂⟩ := hFD.exists_walk_length_eq_dist
  exact ⟨w₁.append w₂, by rw [SimpleGraph.Walk.length_append, hw₁, hw₂, ← galleryDist_def,
    ← galleryDist_def, hdist], SimpleGraph.Walk.support_subset_support_append_left w₁ w₂
    w₁.end_mem_support⟩

end

section

variable {L : Type*} [PartialOrder L] [OrderBot L]

/-- Lifting an adjacency edge in `PaperLib.Flag.galleryGraph (Set.Ici d)` via
`PaperLib.Flag.consBot`. -/
theorem galleryGraph_adj_consBot {d : L} (hd : IsAtom d) {F₁ F₂ : _root_.Flag (_root_.Set.Ici d)}
    (hadj : (galleryGraph (_root_.Set.Ici d)).Adj F₁ F₂) :
    (galleryGraph L).Adj (consBot F₁ hd) (consBot F₂ hd) := by
  obtain ⟨x, hx₁, y, hy₂, hne, heq⟩ := hadj
  have hbot : ∀ {z : _root_.Set.Ici d}, (z : L) ≠ ⊥ :=
      fun {z} hb ↦ hd.1 (le_bot_iff.mp (hb ▸ z.property))
  refine ⟨x.val, (mem_consBot_iff F₁ hd).mpr (Or.inr ⟨x.property, hx₁⟩),
    y.val, (mem_consBot_iff F₂ hd).mpr (Or.inr ⟨y.property, hy₂⟩), fun h ↦ hne (Subtype.ext h), ?_⟩
  ext z; simp only [Set.mem_sdiff, SetLike.mem_coe, coe_consBot, Set.mem_insert_iff, Set.mem_image,
    Set.mem_singleton_iff]; constructor
  · rintro ⟨rfl | ⟨w, hw₁, rfl⟩, hzx⟩
    · exact ⟨Or.inl rfl, hbot.symm⟩
    · have hw₂ : w ∈ (F₂ : Set (_root_.Set.Ici d)) \ {y} :=
        heq ▸ ⟨hw₁, fun h ↦ hzx (congrArg Subtype.val h)⟩
      exact ⟨Or.inr ⟨w, hw₂.1, rfl⟩, fun h ↦ hw₂.2 (Subtype.ext h)⟩
  · rintro ⟨rfl | ⟨w, hw₂, rfl⟩, hzy⟩
    · exact ⟨Or.inl rfl, hbot.symm⟩
    · have hw₁ : w ∈ (F₁ : Set (_root_.Set.Ici d)) \ {x} :=
        heq.symm ▸ ⟨hw₂, fun h ↦ hzy (congrArg Subtype.val h)⟩
      exact ⟨Or.inr ⟨w, hw₁.1, rfl⟩, fun h ↦ hw₁.2 (Subtype.ext h)⟩

end

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
  [FiniteDimensionalOrder L]

/-- Two flags in a finite-dimensional bounded upper-semimodular lattice are adjacent in
`PaperLib.Flag.galleryGraph L` iff their intersection has cardinality
`PaperLib.Order.rank (⊤ : L)`. -/
theorem galleryGraph_adj_iff_ncard_inter_eq {C D : _root_.Flag L} :
    (galleryGraph L).Adj C D ↔ ((C : Set L) ∩ (D : Set L)).ncard = Order.rank (⊤ : L) := by
  constructor
  · rintro ⟨x, hxC, y, _hyD, hne, heq⟩; have hxD : x ∉ D := fun hxD ↦ by
      have hm : x ∈ (D : Set L) \ {y} := ⟨hxD, hne⟩; rw [← heq] at hm; exact hm.2 rfl
    have hinter : (C : Set L) ∩ (D : Set L) = (C : Set L) \ {x} := by
      ext z; refine ⟨fun ⟨hzC, hzD⟩ ↦ ⟨hzC, fun hzx ↦ hxD (hzx ▸ hzD)⟩, fun h ↦ ⟨h.1, ?_⟩⟩
      have hm : z ∈ (C : Set L) \ {x} := h; rw [heq] at hm; exact hm.1
    rw [hinter, Set.ncard_sdiff_singleton_of_mem hxC, ncard_coe C]; simp
  · intro hcard
    have hsC : ((C : Set L) \ ((C : Set L) ∩ D)).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset
        (Set.inter_subset_left : (C : Set L) ∩ D ⊆ C) (finite_coe C)
      rw [hcard, ncard_coe C] at h; omega
    have hsD : ((D : Set L) \ ((C : Set L) ∩ D)).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset
        (Set.inter_subset_right : (C : Set L) ∩ D ⊆ D) (finite_coe D)
      rw [hcard, ncard_coe D] at h; omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hsC; obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hsD
    have hx_m : x ∈ (C : Set L) \ ((C : Set L) ∩ D) := hx ▸ rfl
    have hy_m : y ∈ (D : Set L) \ ((C : Set L) ∩ D) := hy ▸ rfl
    have hC_eq : (C : Set L) \ {x} = (C : Set L) ∩ D := by
      ext z; refine ⟨fun ⟨hzC, hzx⟩ ↦ ?_, fun hz ↦ ⟨hz.1, fun hzx ↦ hx_m.2 (hzx ▸ hz)⟩⟩
      by_contra hn
      exact hzx (by simpa [hx] using show z ∈ (C : Set L) \ ((C : Set L) ∩ D) from ⟨hzC, hn⟩)
    have hD_eq : (D : Set L) \ {y} = (C : Set L) ∩ D := by
      ext z; refine ⟨fun ⟨hzD, hzy⟩ ↦ ?_, fun hz ↦ ⟨hz.2, fun hzy ↦ hy_m.2 (hzy ▸ hz)⟩⟩
      by_contra hn
      exact hzy (by simpa [hy] using show z ∈ (D : Set L) \ ((C : Set L) ∩ D) from ⟨hzD, hn⟩)
    exact ⟨x, hx_m.1, y, hy_m.1, fun heq ↦ hy_m.2 ⟨heq ▸ hx_m.1, hy_m.1⟩, hC_eq.trans hD_eq.symm⟩

/-- Two flags `C` and `D` are adjacent in `PaperLib.Flag.galleryGraph L` iff they differ at a
unique intermediate rank `0 < i < PaperLib.Order.rank (⊤ : L)`. -/
theorem galleryGraph_adj_iff_exists_rank {C D : _root_.Flag L} : (galleryGraph L).Adj C D ↔
      ∃ i : ℕ, 0 < i ∧ i < Order.rank (⊤ : L) ∧ atRank C i ≠ atRank D i ∧
        ∀ j ≤ Order.rank (⊤ : L), j ≠ i → atRank C j = atRank D j := by
  constructor
  · rintro ⟨x, hxC, y, _hyD, hne, heq⟩; have hxD : x ∉ D := fun hxD ↦ by
      have hm : x ∈ (D : Set L) \ {y} := ⟨hxD, hne⟩; rw [← heq] at hm; exact hm.2 rfl
    let i := Order.rank x; have hi_le : i ≤ Order.rank (⊤ : L) := Order.rank_le_rank_top x
    have hi_pos : 0 < i := Order.rank_bot (L := L) ▸
      Order.rank_strictMono (bot_lt_iff_ne_bot.mpr fun h ↦ hxD (h ▸ D.bot_mem))
    have hi_lt : i < Order.rank (⊤ : L) :=
      Order.rank_strictMono (lt_top_iff_ne_top.mpr fun h ↦ hxD (h ▸ D.top_mem))
    refine ⟨i, hi_pos, hi_lt, fun heq_i ↦ hxD (((atRank_eq_iff C hi_le).mpr ⟨hxC, rfl⟩ ▸
      heq_i) ▸ atRank_mem D hi_le), fun j hj hji ↦ ?_⟩
    have hCj_D : atRank C j ∈ D := by
      have hm : atRank C j ∈ (C : Set L) \ {x} :=
        ⟨atRank_mem C hj, fun h ↦ hji (by simpa [rank_atRank C hj] using congrArg Order.rank h)⟩
      rw [heq] at hm; exact hm.1
    exact ((atRank_eq_iff D hj).mpr ⟨hCj_D, rank_atRank C hj⟩).symm
  · rintro ⟨i, _, hi_lt, hne, hagree⟩
    refine ⟨atRank C i, atRank_mem C hi_lt.le, atRank D i, atRank_mem D hi_lt.le, hne, ?_⟩
    ext z; simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]; constructor
    · rintro ⟨hzC, hzx⟩; obtain ⟨j, hj, rfl⟩ := (mem_iff_exists_atRank C).mp hzC
      have hji : j ≠ i := fun heq ↦ hzx (heq ▸ rfl); rw [hagree j hj hji]
      exact ⟨atRank_mem D hj, fun heq ↦ hji (by
        have hr := congrArg Order.rank heq
        rwa [rank_atRank D hj, rank_atRank D hi_lt.le] at hr)⟩
    · rintro ⟨hzD, hzy⟩; obtain ⟨j, hj, rfl⟩ := (mem_iff_exists_atRank D).mp hzD
      have hji : j ≠ i := fun heq ↦ hzy (heq ▸ rfl); rw [← hagree j hj hji]
      exact ⟨atRank_mem C hj, fun heq ↦ hji (by
        have hr := congrArg Order.rank heq
        rwa [rank_atRank C hj, rank_atRank C hi_lt.le] at hr)⟩

end

/-! ### 3. Relative Jordan–Hölder Permutation and Abels's Gallery-Distance Theorem -/

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
  [FiniteDimensionalOrder L]

private lemma exists_atRank_le_sup {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) (i : Fin n) :
    ∃ j : ℕ, atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (j + 1) := by
  refine ⟨n - 1, ?_⟩; have hn_pos : 0 < n := i.pos
  have htop_eq : n - 1 + 1 = Order.rank (⊤ : L) := by omega
  rw [htop_eq, atRank_rank_top C, sup_top_eq]; exact le_top

/-- The relative Jordan–Hölder permutation comparing two flags `C` and `D` in a finite-dimensional
bounded upper-semimodular lattice of top rank `n`. -/
noncomputable def jordanHolderPerm {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) : Equiv.Perm (Fin n) := by
  classical
  have hex : ∀ i : Fin n, ∃ j : ℕ, atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (j + 1) :=
    fun i ↦ ⟨n - 1, by
      have hn_pos : 0 < n := i.pos; have htop_eq : n - 1 + 1 = Order.rank (⊤ : L) := by omega
      rw [htop_eq, atRank_rank_top C, sup_top_eq]; exact le_top⟩
  let f : Fin n → Fin n := fun i ↦ ⟨Nat.find (hex i), by
    have hn_pos : 0 < n := i.pos; have hle : Nat.find (hex i) ≤ n - 1 := Nat.find_le (by
      have htop_eq : n - 1 + 1 = Order.rank (⊤ : L) := by omega
      rw [htop_eq, atRank_rank_top C, sup_top_eq]; exact le_top); omega⟩
  have hspec : ∀ i, atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C ((f i).val + 1) :=
    fun i ↦ Nat.find_spec (hex i)
  have hnot : ∀ i, ¬ atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (f i).val := fun i ↦ by
    rcases Nat.eq_zero_or_pos (f i).val with hj0 | hjpos
    · rw [hj0, atRank_zero C, sup_bot_eq]; exact (atRank_covBy D
        (by rw [hn]; exact i.isLt)).lt.not_ge
    · rw [← Nat.sub_add_cancel hjpos]; exact Nat.find_min (hex i) (Nat.sub_lt hjpos zero_lt_one)
  have hsup_eq : ∀ i, atRank D (i.val + 1) ⊔ atRank C (f i).val =
      atRank D i.val ⊔ atRank C ((f i).val + 1) := fun i ↦ by
    have hi_lt : i.val < Order.rank (⊤ : L) := hn ▸ i.isLt
    have hj_lt : (f i).val < Order.rank (⊤ : L) := hn ▸ (f i).isLt
    have hcov_d := (ModularLattice.sup_eq_or_covBy_of_covBy (atRank_covBy D hi_lt)
      (atRank C (f i).val)).resolve_left fun heq ↦ hnot i (le_sup_left.trans heq.symm.le)
    have hcov_c : atRank D i.val ⊔ atRank C (f i).val ⋖ atRank D i.val ⊔ atRank C ((f i).val + 1) :=
      (ModularLattice.sup_eq_or_covBy_of_covBy (atRank_covBy C hj_lt) (atRank D i.val)).elim
        (fun heq ↦ by rw [sup_comm (atRank C (f i).val), sup_comm (atRank C ((f i).val + 1))] at heq
                      exact absurd ((hspec i).trans heq.symm.le) (hnot i))
        fun hcov ↦ by rwa [sup_comm (atRank C (f i).val), sup_comm (atRank C ((f i).val +
            1))] at hcov
    exact (hcov_c.eq_or_eq hcov_d.lt.le (sup_le (hspec i) (le_sup_of_le_right
      (atRank_mono C hj_lt (Nat.le_succ _))))).resolve_left hcov_d.ne'
  have hlt_absurd : ∀ {a b : Fin n}, a < b → f a = f b → False := fun {a b} hab heq ↦ by
    have hdi : atRank D (a.val + 1) ≤ atRank D b.val :=
      atRank_mono D (by rw [hn]; omega) (Fin.lt_def.mp hab)
    have hspec2 := hspec b; have hnot2 := hnot b; rw [← heq] at hspec2 hnot2
    exact hnot2 (hspec2.trans (sup_le le_sup_left
      ((le_sup_right.trans (hsup_eq a).symm.le).trans (sup_le_sup_right hdi _))))
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦
    (lt_trichotomy i₁ i₂).elim (fun h ↦ absurd heq (hlt_absurd h))
      fun h ↦ h.elim id fun h ↦ absurd heq.symm (hlt_absurd h))

/-- Specification inequality for `PaperLib.Flag.jordanHolderPerm`. -/
theorem jordanHolderPerm_spec {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) (i : Fin n) :
    atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C ((jordanHolderPerm hn C D i).val + 1) :=
  by classical exact Nat.find_spec (exists_atRank_le_sup hn C D i)

/-- Minimality of `PaperLib.Flag.jordanHolderPerm`. -/
theorem jordanHolderPerm_min {n : ℕ} (hn : Order.rank (⊤ : L) = n) (C D : _root_.Flag L)
    {i j : Fin n} (hj : atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (j.val + 1)) :
    jordanHolderPerm hn C D i ≤ j := by classical exact Fin.le_def.mpr (Nat.find_le hj)

/-- Non-containment below `jordanHolderPerm hn C D i`. -/
theorem not_le_sup_atRank_jordanHolderPerm {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) (i : Fin n) :
    ¬ atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (jordanHolderPerm hn C D i).val := by
  rcases Nat.eq_zero_or_pos (jordanHolderPerm hn C D i).val with hj0 | hjpos
  · rw [hj0, atRank_zero C, sup_bot_eq]; exact (atRank_covBy D (hn ▸ i.isLt)).lt.not_ge
  · let j' : Fin n := ⟨(jordanHolderPerm hn C D i).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (jordanHolderPerm hn C D i).isLt⟩; intro hle
    have hle' : atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (j'.val + 1) := by
      simpa [j', Nat.sub_add_cancel hjpos] using hle
    exact (jordanHolderPerm_min hn C D (i := i) (j := j') hle').not_gt
      (Fin.lt_def.mpr (Nat.sub_lt hjpos zero_lt_one))

/-- Characterization of `PaperLib.Flag.jordanHolderPerm`. -/
theorem jordanHolderPerm_eq_iff {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) (i j : Fin n) : jordanHolderPerm hn C D i = j ↔
      atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C (j.val + 1) ∧
      ¬ atRank D (i.val + 1) ≤ atRank D i.val ⊔ atRank C j.val := by
  constructor
  · rintro rfl; exact ⟨jordanHolderPerm_spec hn C D i, not_le_sup_atRank_jordanHolderPerm hn C D i⟩
  · rintro ⟨hle, hnot⟩; apply le_antisymm (jordanHolderPerm_min hn C D hle)
    by_contra hlt; push Not at hlt; exact hnot ((jordanHolderPerm_spec hn C D i).trans
      (sup_le_sup_left (atRank_mono C (by rw [hn]; exact j.isLt.le) (Fin.lt_def.mp hlt)) _))

/-- Comparing a flag with itself yields the identity permutation. -/
@[simp] theorem jordanHolderPerm_self {n : ℕ} (hn : Order.rank (⊤ : L) = n) (C : _root_.Flag L) :
    jordanHolderPerm hn C C = 1 := by
  ext i; rw [Fin.val_eq_val, Equiv.Perm.coe_one, id_eq, jordanHolderPerm_eq_iff]
  exact ⟨le_sup_right, by rw [sup_idem]; exact (atRank_covBy C (hn ▸ i.isLt)).lt.not_ge⟩

/-- Diamond join identity for `PaperLib.Flag.jordanHolderPerm`. -/
theorem jordanHolderPerm_sup_eq {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) (i : Fin n) :
    atRank D (i.val + 1) ⊔ atRank C (jordanHolderPerm hn C D i).val =
      atRank D i.val ⊔ atRank C ((jordanHolderPerm hn C D i).val + 1) := by
  set j := jordanHolderPerm hn C D i; have hi_lt : i.val < Order.rank (⊤ : L) := hn ▸ i.isLt
  have hj_lt : j.val < Order.rank (⊤ : L) := hn ▸ j.isLt
  have hnot := not_le_sup_atRank_jordanHolderPerm hn C D i
  have hspec := jordanHolderPerm_spec hn C D i
  have hcov_d := (ModularLattice.sup_eq_or_covBy_of_covBy (atRank_covBy D hi_lt)
    (atRank C j.val)).resolve_left fun heq ↦ hnot (le_sup_left.trans heq.symm.le)
  have hcov_c : atRank D i.val ⊔ atRank C j.val ⋖ atRank D i.val ⊔ atRank C (j.val + 1) := by
    rcases ModularLattice.sup_eq_or_covBy_of_covBy (atRank_covBy C hj_lt) (atRank D i.val)
      with heq | hcov
    · rw [sup_comm (atRank C j.val), sup_comm (atRank C (j.val + 1))] at heq
      exact absurd (hspec.trans heq.symm.le) hnot
    · rwa [sup_comm (atRank C j.val), sup_comm (atRank C (j.val + 1))] at hcov
  exact (hcov_c.eq_or_eq hcov_d.lt.le (sup_le hspec (le_sup_of_le_right
    (atRank_mono C hj_lt (Nat.le_succ _))))).resolve_left hcov_d.ne'

/-- Covering property for `PaperLib.Flag.jordanHolderPerm`. -/
theorem jordanHolderPerm_covBy {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D : _root_.Flag L) (i : Fin n) :
    atRank D i.val ⊔ atRank C (jordanHolderPerm hn C D i).val ⋖
      atRank D (i.val + 1) ⊔ atRank C (jordanHolderPerm hn C D i).val :=
  (ModularLattice.sup_eq_or_covBy_of_covBy (atRank_covBy D (hn ▸ i.isLt)) _).resolve_left fun heq ↦
    not_le_sup_atRank_jordanHolderPerm hn C D i (le_sup_left.trans heq.symm.le)

/-- The Jordan–Hölder permutation between `C` and `D` is `1` if and only if `C = D`. -/
theorem jordanHolderPerm_eq_one_iff {n : ℕ} (hn : Order.rank (⊤ : L) = n) (C D : _root_.Flag L) :
    jordanHolderPerm hn C D = 1 ↔ C = D := by
  refine ⟨fun h ↦ ext_atRank fun k hk ↦ ?_, fun h ↦ h ▸ jordanHolderPerm_self hn C⟩
  rw [hn] at hk; induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < n := by omega
    have hspec := jordanHolderPerm_spec hn C D ⟨k, hkm⟩
    have hi : jordanHolderPerm hn C D ⟨k, hkm⟩ = ⟨k, hkm⟩ := by rw [h]; rfl
    rw [hi, ← ih hkm.le, sup_eq_right.mpr
      (atRank_mono C (by rw [hn]; exact hk) (Nat.le_succ k))] at hspec
    have hrank : Order.rank (atRank C (k + 1)) = Order.rank (atRank D (k + 1)) := by
      rw [rank_atRank C (hn ▸ hk), rank_atRank D (hn ▸ hk)]
    exact (eq_of_le_of_not_lt hspec fun hlt ↦ (Order.rank_strictMono hlt).ne hrank.symm).symm

private lemma jordanHolderPerm_eq_of_adj_ne {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D D' : _root_.Flag L) (hadj : (galleryGraph L).Adj D D') {i : ℕ} (hi : i + 1 < n)
    (hne : atRank D (i + 1) ≠ atRank D' (i + 1)) {m : Fin n}
    (hm₀ : m ≠ ⟨i, Nat.lt_of_succ_lt hi⟩) (hm₁ : m ≠ ⟨i + 1, hi⟩) :
    jordanHolderPerm hn C D' m = jordanHolderPerm hn C D m := by
  obtain ⟨r, _, _, _, hagree⟩ := galleryGraph_adj_iff_exists_rank.mp hadj
  have hri : r = i + 1 := by
    by_contra hne_r; exact hne (hagree (i + 1) (hn ▸ hi.le) (Ne.symm hne_r))
  subst hri; have hm_lt : m.val < n := m.isLt; have hm0 : m.val ≠ i + 1 := fun h ↦ hm₁ (Fin.ext h)
  have hm1 : m.val + 1 ≠ i + 1 := fun h ↦ hm₀ (Fin.ext (Nat.succ.inj h))
  rw [jordanHolderPerm_eq_iff, ← hagree m.val (by rw [hn]; omega) hm0,
    ← hagree (m.val + 1) (by rw [hn]; omega) hm1]
  exact ⟨jordanHolderPerm_spec hn C D m, not_le_sup_atRank_jordanHolderPerm hn C D m⟩

private lemma perm_eq_or_eq_mul_swap {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (hagree : ∀ m : Fin n, m ≠ i₀ → m ≠ i₁ → σ' m = σ m) :
    σ' = σ ∨ σ' = σ * Equiv.swap i₀ i₁ := by
  let τ : Equiv.Perm (Fin n) := σ⁻¹ * σ'
  have hfix : ∀ m : Fin n, m ≠ i₀ → m ≠ i₁ → τ m = m := fun m hm0 hm1 ↦ by
    simp [τ, Equiv.Perm.mul_apply, hagree m hm0 hm1]
  have hmul : σ' = σ * τ := by simp [τ]
  by_cases h0 : τ i₀ = i₀
  · refine Or.inl ?_; suffices hτ : τ = 1 by rw [hmul, hτ, mul_one]
    refine Equiv.ext fun m ↦ ?_; by_cases hm1 : m = i₁
    · rw [hm1]; exact by_contra fun hne1 ↦ hne1 (τ.injective
        (hfix (τ i₁) (fun h ↦ hne.symm (τ.injective (h.trans h0.symm))) hne1))
    · exact if hm0 : m = i₀ then hm0 ▸ h0 else hfix m hm0 hm1
  · refine Or.inr ?_; suffices hτ : τ = Equiv.swap i₀ i₁ by rw [hmul, hτ]
    have h01 : τ i₀ = i₁ := by_contra fun hne1 ↦ h0 (τ.injective (hfix (τ i₀) h0 hne1))
    have h10 : τ i₁ = i₀ := by_contra fun hne0 ↦
      (fun h ↦ hne.symm (τ.injective (h.trans h01.symm)))
        (τ.injective (hfix (τ i₁) hne0 (fun h ↦ hne.symm (τ.injective (h.trans h01.symm)))))
    refine Equiv.ext fun m ↦ ?_; by_cases hm0 : m = i₀
    · rw [hm0, h01, Equiv.swap_apply_left]
    · exact if hm1 : m = i₁ then by rw [hm1, h10, Equiv.swap_apply_right]
        else by rw [hfix m hm0 hm1, Equiv.swap_apply_of_ne_of_ne hm0 hm1]

private lemma jordanHolderPerm_adj_dichotomy {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D D' : _root_.Flag L) (hadj : (galleryGraph L).Adj D D') :
    ∃ (i : ℕ) (hi : i + 1 < n), atRank D (i + 1) ≠ atRank D' (i + 1) ∧
      (jordanHolderPerm hn C D' = jordanHolderPerm hn C D ∨ jordanHolderPerm hn C D' =
        jordanHolderPerm hn C D * Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩) := by
  obtain ⟨r, hr_pos, hr_lt, hr_ne, _⟩ := galleryGraph_adj_iff_exists_rank.mp hadj
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, (Nat.sub_add_cancel hr_pos).symm⟩
  have hi : i + 1 < n := hn ▸ hr_lt
  exact ⟨i, hi, hr_ne, perm_eq_or_eq_mul_swap _ _ (fun h ↦ absurd (congrArg Fin.val h) (by simp))
    fun m hm0 hm1 ↦ jordanHolderPerm_eq_of_adj_ne hn C D D' hadj hi hr_ne hm0 hm1⟩

private lemma card_univ_inversions_mul_adjacent_swap_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : ℕ} (hi : i + 1 < n) :
    #((_root_.Finset.univ : _root_.Finset (Fin n)).inversions
        (σ * Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩)) ≤
      #((_root_.Finset.univ : _root_.Finset (Fin n)).inversions σ) + 1 := by
  classical
  let i₀ : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩; let i₁ : Fin n := ⟨i + 1, hi⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  let e : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr τ τ
  have h_lt : ∀ x y : Fin n, x < y → ¬ (x = i₀ ∧ y = i₁) → τ x < τ y := fun x y hxy hne ↦ by
    have hxyv : x.val < y.val := hxy; rw [Fin.lt_def]; dsimp only [τ]
    rcases eq_or_ne x i₀ with rfl | hx0
    · have hy1 : y ≠ i₁ := fun h ↦ hne ⟨rfl, h⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.ne' hy1]
      have : y.val ≠ i + 1 := fun h ↦ hy1 (Fin.ext h)
      change i + 1 < y.val; change i < y.val at hxyv; omega
    · rcases eq_or_ne x i₁ with rfl | hx1
      · have hy0 : y ≠ i₀ := fun h ↦ by subst h; simp [i₀, i₁] at hxyv
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hxy.ne']
        change i < y.val; change i + 1 < y.val at hxyv; omega
      · rcases eq_or_ne y i₀ with rfl | hy0
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
          change x.val < i + 1; change x.val < i at hxyv; omega
        · rcases eq_or_ne y i₁ with rfl | hy1
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
            have : x.val ≠ i := fun h ↦ hx0 (Fin.ext h); change x.val < i
            change x.val < i + 1 at hxyv; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
            exact hxyv
  have hsub : (_root_.Finset.univ : _root_.Finset (Fin n)).inversions (σ * τ) ⊆
      insert (i₀, i₁) (((_root_.Finset.univ : _root_.Finset (Fin n)).inversions σ).map
        e.toEmbedding) := by
    rintro ⟨x, y⟩ hp; obtain ⟨-, -, hxy, hσxy⟩ := _root_.Finset.mem_inversions.mp hp
    rw [_root_.Finset.mem_insert, _root_.Finset.mem_map_equiv]; by_cases hp_eq : x = i₀ ∧ y = i₁
    · exact Or.inl (Prod.ext hp_eq.1 hp_eq.2)
    · refine Or.inr (_root_.Finset.mem_inversions.mpr ?_)
      rw [show e.symm (x, y) = (τ x, τ y) by simp [e, τ, Equiv.symm_swap]]
      exact ⟨_root_.Finset.mem_univ _, _root_.Finset.mem_univ _, h_lt x y hxy hp_eq,
        by simpa [Equiv.Perm.mul_apply] using hσxy⟩
  exact (_root_.Finset.card_le_card hsub).trans ((_root_.Finset.card_insert_le _ _).trans (by simp))

private lemma card_univ_inversions_le_walk_length {n : ℕ} (hn : Order.rank (⊤ : L) = n) :
    ∀ {C D : _root_.Flag L} (p : (galleryGraph L).Walk D C),
      #((_root_.Finset.univ : _root_.Finset (Fin n)).inversions (jordanHolderPerm hn C D)) ≤
        p.length := by
  intro C D p; induction p with
  | nil =>
    rw [jordanHolderPerm_self, SimpleGraph.Walk.length_nil, Nat.le_zero, _root_.Finset.card_eq_zero,
      _root_.Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ h; rw [_root_.Finset.mem_inversions] at h
    exact lt_asymm h.2.2.1 (by simpa using h.2.2.2)
  | @cons D D' C hadj p' ih =>
    obtain ⟨i, hi, _, hdic⟩ := jordanHolderPerm_adj_dichotomy hn C D' D hadj.symm
    rw [SimpleGraph.Walk.length_cons]; rcases hdic with heq | heq
    · exact heq ▸ ih.trans (Nat.le_succ _)
    · exact heq ▸ (card_univ_inversions_mul_adjacent_swap_le (jordanHolderPerm hn C D') hi).trans
        (Nat.add_le_add_right ih 1)

private lemma walk_length_cast {V : Type*} {G : SimpleGraph V} {u v v' : V} (h : v = v')
    (p : G.Walk u v) : (h ▸ p).length = p.length := by subst h; rfl

private lemma not_le_atRank_of_jordanHolderPerm_eq_zero {m : ℕ} (hn : Order.rank (⊤ : L) = m + 1)
    (C D : _root_.Flag L) (kFin : Fin (m + 1)) (hk : jordanHolderPerm hn C D kFin = 0)
    {r : ℕ} (hr : r ≤ kFin.val) : ¬ atRank C 1 ≤ atRank D r := by
  intro hle
  have h1_le : atRank C 1 ≤ atRank D kFin.val := hle.trans (atRank_mono D (by rw [hn]; omega) hr)
  have hnot := not_le_sup_atRank_jordanHolderPerm hn C D kFin
  rw [hk, Fin.val_zero, atRank_zero C, sup_bot_eq] at hnot
  have hspec := jordanHolderPerm_spec hn C D kFin
  rw [hk, Fin.val_zero, sup_eq_left.mpr h1_le] at hspec; exact hnot hspec

private lemma atRank_succ_eq_sup_of_jordanHolderPerm_eq_zero {m : ℕ}
    (hn : Order.rank (⊤ : L) = m + 1) (C D : _root_.Flag L) (kFin : Fin (m + 1))
    (hk : jordanHolderPerm hn C D kFin = 0) :
    atRank D (kFin.val + 1) = atRank D kFin.val ⊔ atRank C 1 := by
  have hk_lt : kFin.val < m + 1 := kFin.isLt
  have hcov_sup : atRank D kFin.val ⋖ atRank D kFin.val ⊔ atRank C 1 :=
    sup_comm (atRank C 1) (atRank D kFin.val) ▸ Order.covBy_sup_of_isAtom
      (isAtom_atRank_one C (by rw [hn]; omega))
      (not_le_atRank_of_jordanHolderPerm_eq_zero hn C D kFin hk le_rfl) le_rfl
  have hspec := jordanHolderPerm_spec hn C D kFin; rw [hk, Fin.val_zero] at hspec
  have hlt : atRank D kFin.val < atRank D (kFin.val + 1) :=
    atRank_strictMono D (by rw [hn]; omega) (Nat.lt_succ_self _)
  exact (hcov_sup.eq_or_eq hlt.le hspec).resolve_left hlt.ne'

private lemma exists_walk_to_consBot_supAtom {m : ℕ} (hn : Order.rank (⊤ : L) = m + 1)
    (C D : _root_.Flag L) (kFin : Fin (m + 1)) (hk : jordanHolderPerm hn C D kFin = 0) :
    ∃ p : (galleryGraph L).Walk D
      (consBot (supAtom D (atRank C 1)) (isAtom_atRank_one C (by rw [hn]; omega))),
      p.length = kFin.val := by
  let a := atRank C 1; have ha : IsAtom a := isAtom_atRank_one C (by rw [hn]; omega)
  have hk_lt : kFin.val < m + 1 := kFin.isLt
  have hna := fun r hr ↦ not_le_atRank_of_jordanHolderPerm_eq_zero hn C D kFin hk (r := r) hr
  have hsup_eq := atRank_succ_eq_sup_of_jordanHolderPerm_eq_zero hn C D kFin hk
  have hsup_cov : ∀ r ≤ kFin.val, atRank D r ⋖ atRank D r ⊔ a := fun r hr ↦
    sup_comm a (atRank D r) ▸ Order.covBy_sup_of_isAtom ha (hna r hr) le_rfl
  have hsup_rank : ∀ r ≤ kFin.val, Order.rank (atRank D r ⊔ a) = r + 1 := fun r hr ↦ by
    rw [(Order.covBy_iff_le_and_rank_eq_add_one.mp (hsup_cov r hr)).2,
      rank_atRank D (by rw [hn]; omega)]
  have hsup_cov_sup : ∀ r < kFin.val, atRank D r ⊔ a ⋖ atRank D (r + 1) ⊔ a := fun r hr ↦
    Order.covBy_iff_le_and_rank_eq_add_one.mpr
      ⟨sup_le_sup_right (atRank_mono D (by rw [hn]; omega) (Nat.le_succ r)) a,
        by rw [hsup_rank (r + 1) hr, hsup_rank r hr.le]⟩
  let valFn : ℕ → ℕ → L := fun s j ↦
    if j ≤ kFin.val - s then atRank D j else if j ≤
        kFin.val then atRank D (j - 1) ⊔ a else atRank D j
  have valFn_cov : ∀ s ≤ kFin.val, ∀ j < m + 1, valFn s j ⋖ valFn s (j + 1) := by
    intro s hs j hj; dsimp only [valFn]; split_ifs
    · exact atRank_covBy D (by rw [hn]; omega)
    · rw [Nat.add_sub_cancel j 1, show j = kFin.val - s by omega]; exact hsup_cov _ (Nat.sub_le _ _)
    · rw [show j = kFin.val by omega, hsup_eq]; exact hsup_cov kFin.val le_rfl
    · omega
    · rw [Nat.add_sub_cancel j 1, ← Nat.sub_add_cancel (show 0 < j by omega)]
      exact hsup_cov_sup (j - 1) (by omega)
    · rw [show j = kFin.val by omega, hsup_eq, ← Nat.sub_add_cancel (show 0 < kFin.val by omega)]
      exact hsup_cov_sup (kFin.val - 1) (by omega)
    · omega
    · omega
    · exact atRank_covBy D (by rw [hn]; omega)
  let mkSeries : (s : ℕ) → s ≤ kFin.val → RelSeries {(x, y) : L × L | x ⋖ y} := fun s hs ↦
    ⟨m + 1, fun j ↦ valFn s j.val, fun j ↦ valFn_cov s hs j.val j.isLt⟩
  have hbot : ∀ s (hs : s ≤ kFin.val), (mkSeries s hs).head = ⊥ := fun s _ ↦ by
    change valFn s 0 = ⊥; simp [valFn, atRank_zero D]
  have htop : ∀ s (hs : s ≤ kFin.val), (mkSeries s hs).last = ⊤ := fun s _ ↦ by
    change valFn s (m + 1) = ⊤; dsimp only [valFn]
    split_ifs <;> first | omega | exact hn ▸ atRank_rank_top D
  let Fstep : (s : ℕ) → s ≤ kFin.val → _root_.Flag L :=
    fun s hs ↦ ofCovBySeries (mkSeries s hs) (hbot s hs) (htop s hs)
  have hstep_adj : ∀ s (hs : s < kFin.val),
      (galleryGraph L).Adj (Fstep s hs.le) (Fstep (s + 1) hs) := by
    intro s hs; rw [galleryGraph_adj_iff_exists_rank]
    refine ⟨kFin.val - s, by omega, by rw [hn]; omega, ?_, fun j hj _ ↦ ?_⟩
    · dsimp only [Fstep]
      rw [ofCovBySeries_atRank _ _ _ ⟨kFin.val - s, by change kFin.val - s < m + 2; omega⟩,
        ofCovBySeries_atRank _ _ _ ⟨kFin.val - s, by change kFin.val - s < m + 2; omega⟩]
      have hv1 : valFn s (kFin.val - s) = atRank D (kFin.val - s) := by
        dsimp only [valFn]; split_ifs <;> first | rfl | omega
      have hv2 : valFn (s + 1) (kFin.val - s) = atRank D (kFin.val - s - 1) ⊔ a := by
        dsimp only [valFn]; split_ifs <;> first | omega | rfl
      change valFn s (kFin.val - s) ≠ valFn (s + 1) (kFin.val - s); rw [hv1, hv2]
      exact fun heq ↦ hna (kFin.val - s) (Nat.sub_le _ _) (heq ▸ le_sup_right)
    · rw [hn] at hj; dsimp only [Fstep]
      rw [ofCovBySeries_atRank _ _ _ ⟨j, by change j < m + 2; omega⟩,
        ofCovBySeries_atRank _ _ _ ⟨j, by change j < m + 2; omega⟩]
      change valFn s j = valFn (s + 1) j; dsimp only [valFn]; split_ifs <;> first | rfl | omega
  have hwalk : ∀ r (hr : r ≤ kFin.val),
      ∃ p : (galleryGraph L).Walk D (Fstep r hr), p.length = r := by
    intro r; induction r with
    | zero =>
      intro hr; have hF0 : Fstep 0 hr = D := ext_atRank fun j hj ↦ by
        rw [hn] at hj; rw [ofCovBySeries_atRank (mkSeries 0 hr) (hbot 0 hr) (htop 0 hr)
          ⟨j, by change j < m + 2; omega⟩]
        change valFn 0 j = atRank D j; dsimp only [valFn]; rw [Nat.sub_zero]; split_ifs <;> rfl
      rw [hF0]; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ r ih => intro hr; obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hr)
                   exact ⟨p.concat (hstep_adj r hr), by simp [hp]⟩
  obtain ⟨p, hp⟩ := hwalk kFin.val le_rfl
  have hFk : Fstep kFin.val le_rfl = consBot (supAtom D a) ha := ext_atRank fun j hj ↦ by
    rw [hn] at hj; rw [ofCovBySeries_atRank (mkSeries kFin.val le_rfl) (hbot kFin.val le_rfl)
      (htop kFin.val le_rfl) ⟨j, by change j < m + 2; omega⟩]
    change valFn kFin.val j = atRank (consBot (supAtom D a) ha) j
    dsimp only [valFn]; rw [Nat.sub_self]; split_ifs with hj0 hjk
    · rw [Nat.le_zero.mp hj0, atRank_zero D, atRank_zero]
    · exact ((atRank_eq_iff _ (by rw [hn]; exact hj)).mpr ⟨(mem_consBot_iff _ ha).mpr
        (Or.inr ⟨le_sup_right, (mem_supAtom_iff).mpr ⟨atRank D (j - 1),
          atRank_mem D (by rw [hn]; omega), rfl⟩⟩),
        (hsup_rank (j - 1) (by omega)).trans (Nat.sub_add_cancel (by omega))⟩).symm
    · have ha_le : a ≤ atRank D j := (le_sup_right.trans hsup_eq.symm.le).trans
        (atRank_mono D (by rw [hn]; exact hj) (by omega))
      exact ((atRank_eq_iff _ (by rw [hn]; exact hj)).mpr ⟨(mem_consBot_iff _ ha).mpr
        (Or.inr ⟨ha_le, (mem_supAtom_iff).mpr ⟨atRank D j, atRank_mem D (by rw [hn]; exact hj),
          sup_eq_left.mpr ha_le⟩⟩), rank_atRank D (by rw [hn]; exact hj)⟩).symm
  exact ⟨hFk ▸ p, (walk_length_cast hFk p).trans hp⟩

private lemma rank_top_ici_of_isAtom {n : ℕ} (hn : Order.rank (⊤ : L) = n + 1)
    {d : L} (hd : IsAtom d) : Order.rank (⊤ : _root_.Set.Ici d) = n := by
  have hd_rank : Order.rank d = 1 :=
    (Order.covBy_iff_le_and_rank_eq_add_one.mp hd.bot_covBy).2.trans (by simp)
  have h := Order.rank_coe_ici d (⊤ : _root_.Set.Ici d)
  change Order.rank (⊤ : L) = Order.rank d + Order.rank (⊤ : _root_.Set.Ici d) at h
  rw [hn, hd_rank] at h; omega

private lemma jordanHolderPerm_supAtom {m : ℕ} (hn : Order.rank (⊤ : L) = m + 1)
    (C D : _root_.Flag L) (kFin : Fin (m + 1)) (hk : jordanHolderPerm hn C D kFin = 0)
    (hn' : Order.rank (⊤ : _root_.Set.Ici (atRank C 1)) = m) : ∀ i : Fin m,
    jordanHolderPerm hn C D (kFin.succAbove i) =
      (jordanHolderPerm hn' (supAtom C (atRank C 1)) (supAtom D (atRank C 1)) i).succ := by
  let a := atRank C 1; have ha : IsAtom a := isAtom_atRank_one C (by rw [hn]; omega)
  have hC' : ∀ r ≤ m, ((atRank (supAtom C a) r : _root_.Set.Ici a) : L) = atRank C (r + 1) :=
    fun r hr ↦ atRank_supAtom_of_mem ha (atRank_mem C (by rw [hn]; omega)) (hn' ▸ hr)
  have hna := fun r hr ↦ not_le_atRank_of_jordanHolderPerm_eq_zero hn C D kFin hk (r := r) hr
  have hsup_eq := atRank_succ_eq_sup_of_jordanHolderPerm_eq_zero hn C D kFin hk
  have hd_rank : Order.rank a = 1 :=
    (Order.covBy_iff_le_and_rank_eq_add_one.mp ha.bot_covBy).2.trans (by simp)
  have hD'_lt : ∀ r ≤ kFin.val, r ≤ m →
      ((atRank (supAtom D a) r : _root_.Set.Ici a) : L) = atRank D r ⊔ a := fun r hrk hrm ↦ by
    have hcov := sup_comm a (atRank D r) ▸ Order.covBy_sup_of_isAtom ha (hna r hrk) le_rfl
    have hcoe := Order.rank_coe_ici a (⟨atRank D r ⊔ a, le_sup_right⟩ : _root_.Set.Ici a)
    rw [hd_rank, (Order.covBy_iff_le_and_rank_eq_add_one.mp hcov).2,
      rank_atRank D (by rw [hn]; omega)] at hcoe; exact congrArg Subtype.val
      ((atRank_eq_iff (supAtom D a) (hn' ▸ hrm) (x := ⟨atRank D r ⊔ a, le_sup_right⟩)).mpr
        ⟨(mem_supAtom_iff).mpr ⟨atRank D r, atRank_mem D (by rw [hn]; omega), rfl⟩, by omega⟩)
  have hD'_ge : ∀ r, kFin.val ≤ r → r ≤ m →
      ((atRank (supAtom D a) r : _root_.Set.Ici a) : L) = atRank D (r + 1) := fun r hkr hrm ↦ by
    have ha_le : a ≤ atRank D (r + 1) := (le_sup_right.trans hsup_eq.symm.le).trans
      (atRank_mono D (by rw [hn]; omega) (by omega))
    have hcoe := Order.rank_coe_ici a (⟨atRank D (r + 1), ha_le⟩ : _root_.Set.Ici a)
    rw [hd_rank, rank_atRank D (by rw [hn]; omega)] at hcoe; exact congrArg Subtype.val
      ((atRank_eq_iff (supAtom D a) (hn' ▸ hrm) (x := ⟨atRank D (r + 1), ha_le⟩)).mpr
        ⟨(mem_supAtom_iff).mpr ⟨atRank D (r + 1), atRank_mem D (by rw [hn]; omega),
          sup_eq_left.mpr ha_le⟩, by omega⟩)
  intro i; have hi_lt : i.val < m := i.isLt
  set j := jordanHolderPerm hn' (supAtom C a) (supAtom D a) i; have hj_lt : j.val < m := j.isLt
  have hspec_L : ((atRank (supAtom D a) (i.val + 1) : _root_.Set.Ici a) : L) ≤
      ((atRank (supAtom D a) i.val : _root_.Set.Ici a) : L) ⊔
      ((atRank (supAtom C a) (j.val + 1) : _root_.Set.Ici a) : L) :=
    jordanHolderPerm_spec hn' (supAtom C a) (supAtom D a) i
  have hnot_L : ¬ ((atRank (supAtom D a) (i.val + 1) : _root_.Set.Ici a) : L) ≤
      ((atRank (supAtom D a) i.val : _root_.Set.Ici a) : L) ⊔
      ((atRank (supAtom C a) j.val : _root_.Set.Ici a) : L) :=
    not_le_sup_atRank_jordanHolderPerm hn' (supAtom C a) (supAtom D a) i
  rw [hC' (j.val + 1) hj_lt] at hspec_L; rw [hC' j.val hj_lt.le] at hnot_L
  by_cases hik : i.castSucc < kFin
  · have hik_val : i.val < kFin.val := hik
    rw [Fin.succAbove_of_castSucc_lt kFin i hik, Fin.castSucc_mk] at *
    rw [hD'_lt i.val hik_val.le hi_lt.le, hD'_lt (i.val + 1) hik_val hi_lt] at hspec_L hnot_L
    have ha_le_C : ∀ r ≤ m, a ≤ atRank C (r + 1) :=
      fun r hr ↦ atRank_mono C (by rw [hn]; omega) (by omega)
    rw [sup_assoc, sup_eq_right.mpr (ha_le_C (j.val + 1) hj_lt)] at hspec_L
    rw [sup_assoc, sup_eq_right.mpr
        (ha_le_C j.val hj_lt.le)] at hnot_L; rw [jordanHolderPerm_eq_iff]
    exact ⟨le_sup_left.trans hspec_L,
      fun hle ↦ hnot_L (sup_le hle (le_sup_of_le_right (ha_le_C j.val hj_lt.le)))⟩
  · have hik_le : kFin ≤ i.castSucc := not_lt.mp hik; have hik_val : kFin.val ≤ i.val := hik_le
    rw [Fin.succAbove_of_le_castSucc kFin i hik_le, Fin.succ_mk]
    rw [hD'_ge i.val hik_val hi_lt.le, hD'_ge (i.val + 1) (by omega) hi_lt] at hspec_L hnot_L
    rw [jordanHolderPerm_eq_iff]; exact ⟨hspec_L, hnot_L⟩

private lemma exists_walk_length_eq_card_inversions.{u} :
    ∀ (n : ℕ) (L : Type u) [Lattice L] [BoundedOrder L] [IsUpperModularLattice L]
      [FiniteDimensionalOrder L] (hn : Order.rank (⊤ : L) = n) (C D : _root_.Flag L),
      ∃ p : (galleryGraph L).Walk D C,
        p.length = #((_root_.Finset.univ : _root_.Finset (Fin n)).inversions
          (jordanHolderPerm hn C D)) := by
  intro n; induction n with
  | zero =>
    intro L _ _ _ _ hn C D; have hCD : D = C := ext_atRank fun k hk ↦ by
      rw [hn] at hk; rw [show k = 0 by omega, atRank_zero D, atRank_zero C]
    subst hCD; refine ⟨SimpleGraph.Walk.nil, ?_⟩
    rw [SimpleGraph.Walk.length_nil, jordanHolderPerm_self, eq_comm, _root_.Finset.card_eq_zero,
      _root_.Finset.inversions_univ, _root_.Finset.filter_eq_empty_iff]
    rintro ⟨i, _⟩; exact i.elim0
  | succ m ih =>
    intro L _ _ _ _ hn C D
    let σ := jordanHolderPerm hn C D; let kFin := σ.symm 0
    have hk : σ kFin = 0 := σ.apply_symm_apply 0
    let a := atRank C 1; have ha : IsAtom a := isAtom_atRank_one C (by rw [hn]; omega)
    have hn' : Order.rank (⊤ : _root_.Set.Ici a) = m := rank_top_ici_of_isAtom hn ha
    obtain ⟨w₁, hw₁⟩ := exists_walk_to_consBot_supAtom hn C D kFin hk
    obtain ⟨w₂, hw₂⟩ := ih (_root_.Set.Ici a) hn' (supAtom C a) (supAtom D a)
    let f : galleryGraph (_root_.Set.Ici a) →g galleryGraph L :=
      ⟨fun F' ↦ consBot F' ha, fun hadj ↦ galleryGraph_adj_consBot ha hadj⟩
    have hC_eq : consBot (supAtom C a) ha = C :=
      consBot_supAtom_of_mem ha (atRank_mem C (by rw [hn]; omega))
    let w₂' : (galleryGraph L).Walk (consBot (supAtom D a) ha) C := hC_eq ▸ w₂.map f
    refine ⟨w₁.append w₂', ?_⟩
    have hcard := _root_.Finset.card_univ_inversions_eq_comp_succAbove σ kFin
    have h1 : #{j : Fin (m + 1) | kFin < j ∧ σ j < σ kFin} = 0 := by
      rw [hk, _root_.Finset.card_eq_zero, _root_.Finset.filter_eq_empty_iff]
      exact fun j _ h ↦ (Fin.not_lt_zero (σ j)) h.2
    have h2 : #{i : Fin (m + 1) | i < kFin ∧ σ kFin < σ i} = kFin.val := by
      have hfilt : (_root_.Finset.univ.filter fun i : Fin (m + 1) ↦ i < kFin ∧ σ kFin < σ i) =
          _root_.Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < kFin.val := by
        ext i; simp only [_root_.Finset.mem_filter, _root_.Finset.mem_univ, true_and, hk,
          Fin.lt_def]
        refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩⟩
        rw [σ.injective ((Fin.ext h0).trans hk.symm)] at hi; exact lt_irrefl _ hi
      rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt kFin.isLt)]
    have h3 : (_root_.Finset.univ : _root_.Finset (Fin m)).inversions (σ ∘ kFin.succAbove) =
        (_root_.Finset.univ : _root_.Finset (Fin m)).inversions
          (jordanHolderPerm hn' (supAtom C a) (supAtom D a)) := by
      have hjh := jordanHolderPerm_supAtom hn C D kFin hk hn'; ext ⟨i, j⟩
      simp only [_root_.Finset.mem_inversions, _root_.Finset.mem_univ, true_and,
        Function.comp_apply]
      dsimp only [σ, a]; rw [hjh j, hjh i]; simp_rw [Fin.lt_def]; simp [Fin.val_succ]
    have hw₂'_len : w₂'.length = w₂.length :=
      (walk_length_cast hC_eq (w₂.map f)).trans (SimpleGraph.Walk.length_map _ _)
    rw [SimpleGraph.Walk.length_append, hw₁, hw₂'_len, hw₂, hcard, h1, h2, h3]; omega

/-- In a finite-dimensional bounded upper-semimodular lattice, flags are pairwise reachable. -/
theorem galleryGraph_reachable (C D : _root_.Flag L) : (galleryGraph L).Reachable C D :=
  ⟨(exists_walk_length_eq_card_inversions (Order.rank (⊤ : L)) L rfl D C).choose⟩

/-- The flag gallery graph `PaperLib.Flag.galleryGraph L` is connected. -/
theorem galleryGraph_connected : (galleryGraph L).Connected := ⟨galleryGraph_reachable⟩

/-- **Abels's Gallery-Distance Theorem**: `PaperLib.Flag.galleryDist C D` equals the inversion count
of `PaperLib.Flag.jordanHolderPerm hn C D`. -/
theorem galleryDist_eq_card_inversions {n : ℕ} (hn : Order.rank (⊤ : L) = n) (C D : _root_.Flag L) :
    galleryDist C D = #((_root_.Finset.univ : _root_.Finset (Fin n)).inversions
      (jordanHolderPerm hn C D)) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_card_inversions n L hn C D
    rw [← hp, galleryDist_def]; exact (SimpleGraph.dist_le p.reverse).trans (by simp)
  · obtain ⟨p, hp⟩ := (galleryGraph_reachable C D).exists_walk_length_eq_dist
    rw [← galleryDist_def] at hp; rw [← hp, ← p.length_reverse]
    exact card_univ_inversions_le_walk_length hn p.reverse

/-- Adjacent flag transposition for `PaperLib.Flag.jordanHolderPerm`: if `D` and `D'` are adjacent
in `PaperLib.Flag.galleryGraph L` differing at rank `i + 1`, then `jordanHolderPerm hn C D'` agrees
with `jordanHolderPerm hn C D` outside `{⟨i, _⟩, ⟨i + 1, _⟩}`, and if
`galleryDist C D' + 1 = galleryDist C D`, then `⟨i, _⟩` and `⟨i + 1, _⟩` form an inversion swapped
in `D'`. -/
theorem jordanHolderPerm_swap_of_adj {n : ℕ} (hn : Order.rank (⊤ : L) = n)
    (C D D' : _root_.Flag L) (hadj : (galleryGraph L).Adj D D') {i : ℕ} (hi : i + 1 < n)
    (hne : atRank D (i + 1) ≠ atRank D' (i + 1)) :
    (∀ m : Fin n, m ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ → m ≠ ⟨i + 1, hi⟩ →
      jordanHolderPerm hn C D' m = jordanHolderPerm hn C D m) ∧
    (galleryDist C D' + 1 = galleryDist C D →
      jordanHolderPerm hn C D ⟨i + 1, hi⟩ < jordanHolderPerm hn C D ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
      jordanHolderPerm hn C D' ⟨i + 1, hi⟩ = jordanHolderPerm hn C D ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
      jordanHolderPerm hn C D' ⟨i, Nat.lt_of_succ_lt hi⟩ =
        jordanHolderPerm hn C D ⟨i + 1, hi⟩) := by
  refine ⟨fun m hm0 hm1 ↦ jordanHolderPerm_eq_of_adj_ne hn C D D' hadj hi hne hm0 hm1, ?_⟩
  intro hdist; let i₀ : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩; let i₁ : Fin n := ⟨i + 1, hi⟩
  have hne_i : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  have hdich := perm_eq_or_eq_mul_swap (jordanHolderPerm hn C D) (jordanHolderPerm hn C D') hne_i
    fun m hm0 hm1 ↦ jordanHolderPerm_eq_of_adj_ne hn C D D' hadj hi hne hm0 hm1
  rw [galleryDist_eq_card_inversions hn, galleryDist_eq_card_inversions hn] at hdist
  rcases hdich with heq | heq
  · rw [heq] at hdist; omega
  · have hlt_inv : jordanHolderPerm hn C D i₁ < jordanHolderPerm hn C D i₀ :=
      ((jordanHolderPerm hn C D).injective.ne hne_i).lt_or_gt.elim (fun hlt ↦ by
        exfalso; have hmem : (i₀, i₁) ∈
            (_root_.Finset.univ : _root_.Finset (Fin n)).inversions (jordanHolderPerm hn C D') := by
          rw [_root_.Finset.mem_inversions, heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨_root_.Finset.mem_univ _, _root_.Finset.mem_univ _,
            Fin.lt_def.mpr (by simp [i₀, i₁]), hlt⟩
        have hdec := _root_.Finset.card_inversions_comp_swap_lt hmem
        rw [show jordanHolderPerm hn C D' ∘ Equiv.swap i₀ i₁ = jordanHolderPerm hn C D by
          ext m; simp [Function.comp_apply, heq]] at hdec; omega) id
    exact ⟨hlt_inv, by rw [heq, Equiv.Perm.mul_apply, Equiv.swap_apply_right],
      by rw [heq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩

end
end Flag

/-! ### 4. Sublattice Closure, Shortest Galleries in `Finset (Fin n)`, and Witnesses -/

namespace Sublattice

/-- The sublattice generated by `s : Set α`. -/
@[expose] def closure {α : Type*} [Lattice α] (s : Set α) : _root_.Sublattice α :=
  sInf {S : _root_.Sublattice α | s ⊆ S}

/-- Definitional formula for `PaperLib.Sublattice.closure`. -/
lemma closure_def {α : Type*} [Lattice α] (s : Set α) :
    closure s = sInf {S : _root_.Sublattice α | s ⊆ S} := rfl

/-- Every set is contained in its sublattice closure. -/
theorem subset_closure {α : Type*} [Lattice α] (s : Set α) : s ⊆ (closure s : Set α) := fun _ hx ↦
  (_root_.Sublattice.mem_sInf.mpr fun _ hS ↦ hS hx : _ ∈ sInf {S : _root_.Sublattice α | s ⊆ S})

/-- Universal property `PaperLib.Sublattice.closure s ≤ S ↔ s ⊆ S`. -/
@[simp, grind =] theorem closure_le {α : Type*} [Lattice α] {s : Set α} {S : _root_.Sublattice α} :
    closure s ≤ S ↔ s ⊆ S := ⟨fun h ↦ (subset_closure s).trans h, fun h ↦ sInf_le h⟩

/-- Membership characterization for `PaperLib.Sublattice.closure`. -/
theorem mem_closure_iff {α : Type*} [Lattice α] {s : Set α} {x : α} :
    x ∈ closure s ↔ ∀ S : _root_.Sublattice α, s ⊆ S → x ∈ S := _root_.Sublattice.mem_sInf

/-- The underlying set of `PaperLib.Sublattice.closure s` coincides with `latticeClosure s`. -/
@[simp, grind =] theorem coe_closure {α : Type*} [Lattice α] (s : Set α) :
    (closure s : Set α) = _root_.latticeClosure s :=
  Set.Subset.antisymm (closure_le.mpr _root_.subset_latticeClosure |>.trans
    (le_refl (_root_.Sublattice.ofIsSublattice (_root_.latticeClosure s)
      _root_.isSublattice_latticeClosure)))
    (_root_.latticeClosure_min (subset_closure s) (closure s).isSublattice)

/-- Induction principle for `PaperLib.Sublattice.closure`. -/
theorem closure_induction {α : Type*} [Lattice α] {s : Set α} {p : α → Prop}
    (hmem : ∀ x ∈ s, p x) (hsup : ∀ x y, p x → p y → p (x ⊔ y))
    (hinf : ∀ x y, p x → p y → p (x ⊓ y)) {x : α} (hx : x ∈ closure s) : p x :=
  (closure_le (S := ⟨{y | p y}, fun _ ha _ hb ↦ hsup _ _ ha hb,
    fun _ ha _ hb ↦ hinf _ _ ha hb⟩)).mpr hmem hx

/-- Sublattice closure is monotone. -/
@[gcongr] theorem closure_mono {α : Type*} [Lattice α] :
    Monotone (closure : Set α → _root_.Sublattice α) :=
  fun _ _ h ↦ closure_le.mpr (h.trans (subset_closure _))

end Sublattice

namespace Finset

/-- The lattice of subsets of a finite type has finite order dimension. -/
scoped instance instFiniteDimensionalOrder {α : Type*} [Finite α] :
    FiniteDimensionalOrder (_root_.Finset α) := by
  classical
  have := Fintype.ofFinite α
  refine _root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨_root_.Order.krullDim_ne_bot_iff.mpr ⟨∅⟩, fun htop ↦ ?_⟩
  rw [_root_.Order.krullDim_eq_top_iff] at htop
  obtain ⟨s, _⟩ := SetRel.InfiniteDimensional.exists_relSeries_with_length
    (r := {(a, b) : _root_.Finset α × _root_.Finset α | a < b}) (Fintype.card (_root_.Finset α))
  exact absurd (LTSeries.length_lt_card s) (by omega)
end Finset

open scoped PaperLib.Finset
namespace Order
/-- In `Finset α` for finite `α`, `PaperLib.Order.rank s` equals the cardinality `#s`. -/
@[simp] theorem rank_finset {α : Type*} [Finite α] (s : _root_.Finset α) : rank s = #s := by
  classical
  induction s using _root_.Finset.induction with
  | empty => exact rank_bot
  | @insert a t ha ih =>
    rw [(covBy_iff_le_and_rank_eq_add_one.mp (_root_.Finset.covBy_insert ha)).2, ih,
      _root_.Finset.card_insert_of_notMem ha]

/-- In `Finset (Fin n)`, `PaperLib.Order.rank (⊤ : Finset (Fin n))` equals `n`. -/
theorem rank_top_finset_fin (n : ℕ) : rank (⊤ : _root_.Finset (Fin n)) = n := by simp
end Order

namespace Flag

section

private noncomputable def finsetPermFun {n : ℕ} (C : _root_.Flag (_root_.Finset (Fin n)))
    (i : Fin n) : Fin n :=
  Classical.choose <| _root_.Finset.covBy_iff_exists_insert.mp
    (atRank_covBy C (by rw [Order.rank_top_finset_fin]; exact i.isLt))

private lemma finsetPermFun_spec {n : ℕ} (C : _root_.Flag (_root_.Finset (Fin n))) (i : Fin n) :
    finsetPermFun C i ∉ atRank C i.val ∧
      insert (finsetPermFun C i) (atRank C i.val) = atRank C (i.val + 1) :=
  Classical.choose_spec <| _root_.Finset.covBy_iff_exists_insert.mp
    (atRank_covBy C (by rw [Order.rank_top_finset_fin]; exact i.isLt))

private lemma finsetPermFun_ne_of_lt {n : ℕ} {C : _root_.Flag (_root_.Finset (Fin n))}
    {i j : Fin n} (hlt : i < j) : finsetPermFun C i ≠ finsetPermFun C j := fun heq ↦
  (finsetPermFun_spec C j).1 (heq ▸ (atRank_mono C
      (by rw [Order.rank_top_finset_fin]; exact j.isLt.le)
    (Fin.lt_def.mp hlt)) ((finsetPermFun_spec C i).2 ▸ _root_.Finset.mem_insert_self _ _))

private noncomputable def finsetPerm {n : ℕ} (C : _root_.Flag (_root_.Finset (Fin n))) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (finsetPermFun C) ((Finite.injective_iff_bijective).mp fun i j heq ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (finsetPermFun_ne_of_lt hlt)
    · rfl
    · exact absurd heq.symm (finsetPermFun_ne_of_lt hgt))

private lemma mem_atRank_iff_finsetPerm {n : ℕ} (C : _root_.Flag (_root_.Finset (Fin n))) :
    ∀ k ≤ n, ∀ a : Fin n, a ∈ atRank C k ↔ ((finsetPerm C).symm a).val < k := by
  intro k; induction k with
  | zero => intro _ a; rw [atRank_zero C]; simp
  | succ k ih =>
    intro hk a; have hlt : k < n := by omega
    have hspec := (finsetPermFun_spec C ⟨k, hlt⟩).2
    change insert (finsetPerm C ⟨k, hlt⟩) (atRank C k) = atRank C (k + 1) at hspec
    rw [← hspec, _root_.Finset.mem_insert, ih hlt.le a]; constructor
    · rintro (rfl | ha)
      · rw [Equiv.symm_apply_apply]; exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt ha
    · intro ha; exact (Nat.lt_succ_iff_lt_or_eq.mp ha).elim Or.inr fun h ↦
        Or.inl (by rw [← (Fin.ext h : (finsetPerm C).symm a = ⟨k, hlt⟩), Equiv.apply_symm_apply])

private noncomputable abbrev SeparatesBefore {n : ℕ} (C : _root_.Flag (_root_.Finset (Fin n)))
    (a b : Fin n) : Prop := (finsetPerm C).symm a < (finsetPerm C).symm b

private lemma separatesBefore_iff_exists {n : ℕ} (C : _root_.Flag (_root_.Finset (Fin n)))
    (a b : Fin n) : SeparatesBefore C a b ↔ ∃ s ∈ C, a ∈ s ∧ b ∉ s := by
  constructor
  · intro hlt; let k := ((finsetPerm C).symm b).val
    have hk : k ≤ n := ((finsetPerm C).symm b).isLt.le
    refine ⟨atRank C k, atRank_mem C (by rw [Order.rank_top_finset_fin]; exact hk), ?_, ?_⟩
    · rw [mem_atRank_iff_finsetPerm C k hk a]; exact Fin.lt_def.mp hlt
    · rw [mem_atRank_iff_finsetPerm C k hk b]; exact Nat.lt_irrefl k
  · rintro ⟨s, hsC, has, hbs⟩; obtain ⟨k, hk, rfl⟩ := (mem_iff_exists_atRank C).mp hsC
    rw [Order.rank_top_finset_fin] at hk
    rw [mem_atRank_iff_finsetPerm C k hk a] at has; rw [mem_atRank_iff_finsetPerm C k hk b] at hbs
    exact Fin.lt_def.mpr (by omega)

private lemma jordanHolderPerm_finset {n : ℕ} (C D : _root_.Flag (_root_.Finset (Fin n))) :
    jordanHolderPerm (Order.rank_top_finset_fin n) C D = (finsetPerm C).symm * finsetPerm D := by
  ext i; rw [Fin.val_eq_val, Equiv.Perm.mul_apply, jordanHolderPerm_eq_iff]
  have h1 := (finsetPermFun_spec D i).2
  change insert (finsetPerm D i) (atRank D i.val) = atRank D (i.val + 1) at h1
  have h2 := (finsetPermFun_spec D i).1; change finsetPerm D i ∉ atRank D i.val at h2
  set j := (finsetPerm C).symm (finsetPerm D i); refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← h1, _root_.Finset.mem_insert] at hx; rcases hx with rfl | hx
    · exact _root_.Finset.mem_union_right _
        ((mem_atRank_iff_finsetPerm C (j.val +
            1) j.isLt (finsetPerm D i)).mpr (Nat.lt_succ_self j.val))
    · exact _root_.Finset.mem_union_left _ hx
  · rcases _root_.Finset.mem_union.mp (hsub (h1 ▸ _root_.Finset.mem_insert_self _ _)) with
        hmemD | hmemC
    · exact h2 hmemD
    · rw [mem_atRank_iff_finsetPerm C j.val j.isLt.le (finsetPerm D i)] at hmemC
      exact Nat.lt_irrefl j.val hmemC

private lemma galleryDist_finset_eq_card_sep {n : ℕ} (C D : _root_.Flag (_root_.Finset (Fin n))) :
    galleryDist C D = #(_root_.Finset.univ.filter fun p : Fin n × Fin n ↦
      (finsetPerm C).symm p.1 < (finsetPerm C).symm p.2 ∧
      (finsetPerm D).symm p.2 < (finsetPerm D).symm p.1) := by
  classical
  rw [galleryDist_eq_card_inversions (Order.rank_top_finset_fin n) C D, jordanHolderPerm_finset]
  let e := (Equiv.prodCongr (finsetPerm D) (finsetPerm D)).trans (Equiv.prodComm _ _)
  rw [← _root_.Finset.card_map e.toEmbedding
    (s := (_root_.Finset.univ : _root_.Finset (Fin n)).inversions
      ((finsetPerm C).symm * finsetPerm D))]; congr 1; ext ⟨a, b⟩
  rw [_root_.Finset.mem_map_equiv, _root_.Finset.mem_inversions, _root_.Finset.mem_filter]
  simp only [e, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    _root_.Finset.mem_univ, true_and, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]; tauto

/-- **Abels's Shortest-Gallery Theorem in `Finset (Fin n)`**: if
`F ⊆ PaperLib.Sublattice.closure (C ∪ D)`, then
`galleryDist C F + galleryDist F D = galleryDist C D`. -/
theorem galleryDist_add_galleryDist_eq_of_mem_sublatticeClosure_finset {n : ℕ}
    {C D F : _root_.Flag (_root_.Finset (Fin n))} (hF : (F : Set (_root_.Finset (Fin n))) ⊆
      ((Sublattice.closure ((C : Set (_root_.Finset (Fin n))) ∪ D) :
        _root_.Sublattice (_root_.Finset (Fin n))) : Set (_root_.Finset (Fin n)))) :
    galleryDist C F + galleryDist F D = galleryDist C D := by
  classical
  have hsep : ∀ a b : Fin n, SeparatesBefore C a b → SeparatesBefore D a b →
      SeparatesBefore F a b := fun a b hCab hDab ↦ by
    have hCab' := (separatesBefore_iff_exists C a b).mp hCab
    have hDab' := (separatesBefore_iff_exists D a b).mp hDab
    have hne : a ≠ b := by rintro rfl; exact hCab.false
    have hcl : ∀ s ∈ Sublattice.closure ((C : Set (_root_.Finset (Fin n))) ∪ D), b ∈ s → a ∈ s := by
      intro s hs; refine Sublattice.closure_induction (p := fun s ↦ b ∈ s → a ∈ s) ?_ ?_ ?_ hs
      · rintro s (hsC | hsD)
        · obtain ⟨t, htC, hat, hbt⟩ := hCab'
          exact C.le_or_le hsC htC |>.elim (fun hst hbs ↦ absurd (hst hbs) hbt) fun hts _ ↦ hts hat
        · obtain ⟨t, htD, hat, hbt⟩ := hDab'
          exact D.le_or_le hsD htD |>.elim (fun hst hbs ↦ absurd (hst hbs) hbt) fun hts _ ↦ hts hat
      · intro _ _ ih₁ ih₂ hb
        exact _root_.Finset.mem_union.mp hb |>.elim (fun h ↦ _root_.Finset.mem_union_left _ (ih₁ h))
          fun h ↦ _root_.Finset.mem_union_right _ (ih₂ h)
      · intro _ _ ih₁ ih₂ hb
        exact _root_.Finset.mem_inter.mpr ⟨ih₁ (_root_.Finset.mem_inter.mp hb).1,
          ih₂ (_root_.Finset.mem_inter.mp hb).2⟩
    have hnot_ba : ¬ SeparatesBefore F b a := by
      rw [separatesBefore_iff_exists]; rintro ⟨s, hsF, hbs, has⟩; exact has (hcl s (hF hsF) hbs)
    exact ((finsetPerm F).symm.injective.ne hne).lt_or_gt.elim id fun hgt ↦ absurd hgt hnot_ba
  rw [galleryDist_finset_eq_card_sep C F, galleryDist_finset_eq_card_sep F D,
    galleryDist_finset_eq_card_sep C D]
  let S_CF := _root_.Finset.univ.filter fun p : Fin n × Fin n ↦
    (finsetPerm C).symm p.1 < (finsetPerm C).symm p.2 ∧
    (finsetPerm F).symm p.2 < (finsetPerm F).symm p.1
  let S_FD := _root_.Finset.univ.filter fun p : Fin n × Fin n ↦
    (finsetPerm F).symm p.1 < (finsetPerm F).symm p.2 ∧
    (finsetPerm D).symm p.2 < (finsetPerm D).symm p.1
  let S_CD := _root_.Finset.univ.filter fun p : Fin n × Fin n ↦
    (finsetPerm C).symm p.1 < (finsetPerm C).symm p.2 ∧
    (finsetPerm D).symm p.2 < (finsetPerm D).symm p.1
  have hdisj : Disjoint S_CF S_FD := _root_.Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
    simp only [S_CF, S_FD, _root_.Finset.mem_filter, _root_.Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1.2 h2.1
  have hunion : S_CF ∪ S_FD = S_CD := by
    ext ⟨a, b⟩; simp only [S_CF, S_FD, S_CD, _root_.Finset.mem_union, _root_.Finset.mem_filter,
      _root_.Finset.mem_univ, true_and]; constructor
    · rintro (⟨hCa, hFb⟩ | ⟨hFa, hDb⟩)
      · refine ⟨hCa, ?_⟩; by_contra hnot; have hne : a ≠ b := fun h ↦ by subst h; exact hFb.false
        exact ((finsetPerm D).symm.injective.ne hne).lt_or_gt.elim
          (fun hDa ↦ lt_asymm (hsep a b hCa hDa) hFb) hnot
      · refine ⟨?_, hDb⟩; by_contra hnot; have hne : a ≠ b := fun h ↦ by subst h; exact hFa.false
        exact ((finsetPerm C).symm.injective.ne hne).lt_or_gt.elim hnot
          fun hCb ↦ lt_asymm hFa (hsep b a hCb hDb)
    · rintro ⟨hCa, hDb⟩; have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hCa
      exact ((finsetPerm F).symm.injective.ne hne).lt_or_gt.elim
        (fun hFa ↦ Or.inr ⟨hFa, hDb⟩) fun hFb ↦ Or.inl ⟨hCa, hFb⟩
  rw [← _root_.Finset.card_union_of_disjoint hdisj, hunion]

/-- Any flag `F` of `Finset (Fin n)` in `PaperLib.Sublattice.closure (C ∪ D)` lies on a shortest
walk from `C` to `D`. -/
theorem exists_shortest_walk_mem_of_mem_sublatticeClosure_finset {n : ℕ}
    {C D F : _root_.Flag (_root_.Finset (Fin n))} (hF : (F : Set (_root_.Finset (Fin n))) ⊆
      ((Sublattice.closure ((C : Set (_root_.Finset (Fin n))) ∪ D) :
        _root_.Sublattice (_root_.Finset (Fin n))) : Set (_root_.Finset (Fin n)))) :
    ∃ p : (galleryGraph (_root_.Finset (Fin n))).Walk C D,
      p.length = galleryDist C D ∧ F ∈ p.support :=
  exists_shortest_walk_mem_of_dist_add (galleryGraph_reachable C F)
    (galleryGraph_reachable F D) (galleryDist_add_galleryDist_eq_of_mem_sublatticeClosure_finset hF)

end

section

private lemma seven_cov {x y : Order.SevenSemimodular} (hxy : x < y)
    (hmid : ∀ z : Order.SevenSemimodular, ¬ (x < z ∧ z < y)) : x ⋖ y :=
  ⟨hxy, fun z hxz hzy ↦ hmid z ⟨hxz, hzy⟩⟩

private abbrev SevenCovPair :=
  {(x, y) : Order.SevenSemimodular × Order.SevenSemimodular | x ⋖ y}

private def sevenLeftSeries : RelSeries SevenCovPair :=
  ⟨3, ![.bot, .a, .u, .top], fun i ↦ by
    fin_cases i <;> exact seven_cov (by decide) (fun z ↦ by cases z <;> decide)⟩

private def sevenRightSeries : RelSeries SevenCovPair :=
  ⟨3, ![.bot, .b, .w, .top], fun i ↦ by
    fin_cases i <;> exact seven_cov (by decide) (fun z ↦ by cases z <;> decide)⟩

/-- The left maximal chain `⊥ ⋖ a ⋖ u ⋖ ⊤` in `PaperLib.Order.SevenSemimodular`. -/
def sevenSemimodularLeft : _root_.Flag Order.SevenSemimodular :=
  ofCovBySeries sevenLeftSeries rfl rfl

/-- The right maximal chain `⊥ ⋖ b ⋖ w ⋖ ⊤` in `PaperLib.Order.SevenSemimodular`. -/
def sevenSemimodularRight : _root_.Flag Order.SevenSemimodular :=
  ofCovBySeries sevenRightSeries rfl rfl

private lemma seven_sup {x y z : Order.SevenSemimodular} (hxz : x ≤ z) (hyz : y ≤ z)
    (hmin : ∀ q : Order.SevenSemimodular, x ≤ q → y ≤ q → z ≤ q) : x ⊔ y = z :=
  le_antisymm (sup_le hxz hyz) (hmin _ le_sup_left le_sup_right)

/-- On `PaperLib.Order.SevenSemimodular`, `jordanHolderPerm` from `sevenSemimodularLeft` to
`sevenSemimodularRight` is `Equiv.swap 0 2`. -/
theorem jordanHolderPerm_sevenSemimodular : jordanHolderPerm Order.SevenSemimodular.rank_top
    sevenSemimodularLeft sevenSemimodularRight = Equiv.swap (0 : Fin 3) 2 := by
  have hc0 : atRank sevenSemimodularLeft 0 = .bot := ofCovBySeries_atRank _ rfl rfl 0
  have hc1 : atRank sevenSemimodularLeft 1 = .a := ofCovBySeries_atRank _ rfl rfl 1
  have hc2 : atRank sevenSemimodularLeft 2 = .u := ofCovBySeries_atRank _ rfl rfl 2
  have hc3 : atRank sevenSemimodularLeft 3 = .top := ofCovBySeries_atRank _ rfl rfl 3
  have hd0 : atRank sevenSemimodularRight 0 = .bot := ofCovBySeries_atRank _ rfl rfl 0
  have hd1 : atRank sevenSemimodularRight 1 = .b := ofCovBySeries_atRank _ rfl rfl 1
  have hd2 : atRank sevenSemimodularRight 2 = .w := ofCovBySeries_atRank _ rfl rfl 2
  have hd3 : atRank sevenSemimodularRight 3 = .top := ofCovBySeries_atRank _ rfl rfl 3
  have hbu := seven_sup (x := .b) (y := .u) (z := .top) (by decide) (by decide)
    fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hba := seven_sup (x := .b) (y := .a) (z := .v) (by decide) (by decide)
    fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hwa := seven_sup (x := .w) (y := .a) (z := .top) (by decide) (by decide)
    fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  ext i; fin_cases i
  · exact congrArg Fin.val (show jordanHolderPerm Order.SevenSemimodular.rank_top
        sevenSemimodularLeft sevenSemimodularRight 0 = 2 by
      rw [jordanHolderPerm_eq_iff, Fin.val_zero, Fin.val_two, hd0, hd1, hc2, hc3,
        ← Order.SevenSemimodular.bot_eq, bot_sup_eq]; exact ⟨by decide, by decide⟩)
  · exact congrArg Fin.val (show jordanHolderPerm Order.SevenSemimodular.rank_top
        sevenSemimodularLeft sevenSemimodularRight 1 = 1 by
      rw [jordanHolderPerm_eq_iff, Fin.val_one, hd1, hd2, hc1, hc2, hbu, hba]
      exact ⟨by decide, by decide⟩)
  · exact congrArg Fin.val (show jordanHolderPerm Order.SevenSemimodular.rank_top
        sevenSemimodularLeft sevenSemimodularRight 2 = 0 by
      rw [jordanHolderPerm_eq_iff, Fin.val_two, Fin.val_zero, hd2, hd3, hc0, hc1,
        ← Order.SevenSemimodular.bot_eq, sup_bot_eq, hwa]; exact ⟨by decide, by decide⟩)

/-- Concrete distance witness on `PaperLib.Order.SevenSemimodular`: distance `3`. -/
theorem galleryDist_sevenSemimodular :
    galleryDist sevenSemimodularLeft sevenSemimodularRight = 3 := by
  rw [galleryDist_eq_card_inversions Order.SevenSemimodular.rank_top,
    jordanHolderPerm_sevenSemimodular, _root_.Finset.inversions_univ]; decide

private abbrev FinsetCovPair :=
  {(a, b) : _root_.Finset (Fin 2) × _root_.Finset (Fin 2) | a ⋖ b}

private def finsetLeftSeries : RelSeries FinsetCovPair :=
  ⟨2, ![∅, ({0} : _root_.Finset (Fin 2)), _root_.Finset.univ], fun i ↦ by
    fin_cases i
    · exact _root_.Finset.empty_covBy_singleton (0 : Fin 2)
    · exact (by decide : insert (1 : Fin 2) ({0} : _root_.Finset (Fin 2)) = _root_.Finset.univ) ▸
        _root_.Finset.covBy_insert (a := (1 : Fin 2)) (s := ({0} : _root_.Finset (Fin 2)))
          (by decide)⟩

private def finsetRightSeries : RelSeries FinsetCovPair :=
  ⟨2, ![∅, ({1} : _root_.Finset (Fin 2)), _root_.Finset.univ], fun i ↦ by
    fin_cases i
    · exact _root_.Finset.empty_covBy_singleton (1 : Fin 2)
    · exact (by decide : insert (0 : Fin 2) ({1} : _root_.Finset (Fin 2)) = _root_.Finset.univ) ▸
        _root_.Finset.covBy_insert (a := (0 : Fin 2)) (s := ({1} : _root_.Finset (Fin 2)))
          (by decide)⟩

/-- The flag `∅ ⋖ {0} ⋖ univ` in `Finset (Fin 2)`. -/
def finsetFinTwoLeft : _root_.Flag (_root_.Finset (Fin 2)) := ofCovBySeries finsetLeftSeries rfl rfl

/-- The flag `∅ ⋖ {1} ⋖ univ` in `Finset (Fin 2)`. -/
def finsetFinTwoRight : _root_.Flag (_root_.Finset (Fin 2)) :=
  ofCovBySeries finsetRightSeries rfl rfl

/-- On `Finset (Fin 2)`, `jordanHolderPerm` from `finsetFinTwoLeft` to `finsetFinTwoRight`
is `Equiv.swap 0 1`. -/
theorem jordanHolderPerm_finsetFinTwo : jordanHolderPerm (Order.rank_top_finset_fin 2)
    finsetFinTwoLeft finsetFinTwoRight = Equiv.swap (0 : Fin 2) 1 := by
  have hc1 : atRank finsetFinTwoLeft 1 = {0} := ofCovBySeries_atRank _ rfl rfl 1
  have hc2 : atRank finsetFinTwoLeft 2 = _root_.Finset.univ := ofCovBySeries_atRank _ rfl rfl 2
  have hd1 : atRank finsetFinTwoRight 1 = {1} := ofCovBySeries_atRank _ rfl rfl 1
  have hd2 : atRank finsetFinTwoRight 2 = _root_.Finset.univ := ofCovBySeries_atRank _ rfl rfl 2
  ext i; fin_cases i
  · exact congrArg Fin.val (show jordanHolderPerm _ finsetFinTwoLeft finsetFinTwoRight 0 = 1 by
      rw [jordanHolderPerm_eq_iff, Fin.val_zero, Fin.val_one, atRank_zero finsetFinTwoRight,
        hd1, hc1, hc2]; change ({1} : _root_.Finset (Fin 2)) ⊆ ∅ ∪ _root_.Finset.univ ∧
        ¬ ({1} : _root_.Finset (Fin 2)) ⊆ ∅ ∪ {0}; decide)
  · exact congrArg Fin.val (show jordanHolderPerm _ finsetFinTwoLeft finsetFinTwoRight 1 = 0 by
      rw [jordanHolderPerm_eq_iff, Fin.val_one, Fin.val_zero, hd1, hd2,
        atRank_zero finsetFinTwoLeft, hc1]; change (_root_.Finset.univ : _root_.Finset (Fin 2)) ⊆
        {1} ∪ {0} ∧ ¬ (_root_.Finset.univ : _root_.Finset (Fin 2)) ⊆ {1} ∪ ∅; decide)

/-- Concrete distance witness on `Finset (Fin 2)`: distance `1`. -/
theorem galleryDist_finsetFinTwo : galleryDist finsetFinTwoLeft finsetFinTwoRight = 1 := by
  rw [galleryDist_eq_card_inversions (Order.rank_top_finset_fin 2),
    jordanHolderPerm_finsetFinTwo, _root_.Finset.inversions_univ]; decide
end
end Flag
end PaperLib
