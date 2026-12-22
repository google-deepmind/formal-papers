module

public import PaperLib.Combinatorics.Matroid.Shifted

/-!
# Duality, Coloops, Loops, and Coloop Contraction for Shifted Matroids

Duality, coloop/loop characterizations, and coloop contraction for lower Schubert matroids and
shifted matroids, proved under standard Lean axioms.

## Main declarations

- `FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt`, `FlaggedWeyl.card_initialPrefixFinset_le`,
  `FlaggedWeyl.reducedColoopShift`, `FlaggedWeyl.reducedColoopShift_def`,
  `FlaggedWeyl.mem_reducedColoopShift_iff`, `FlaggedWeyl.card_reducedColoopShift`,
  `FlaggedWeyl.zero_notMem_reducedColoopShift`,
  `FlaggedWeyl.initialPrefixFinset_reducedColoopShift`.
- `Matroid.Iso.ofForallIsBase`, `Matroid.Iso.ofForallIsBase_toEquiv`, `Matroid.Iso.image_loops`,
  `Matroid.Iso.image_coloops`, `Matroid.Iso.contractColoops`, `Matroid.IsIso.contract_coloops`.
- `Matroid.lowerSchubertMatroid_dual_mapEquiv_rev`, `Matroid.lowerSchubertMatroidDualIso`,
  `Matroid.lowerSchubertMatroidDualIso_toEquiv_val`, `Matroid.IsShifted.dual`,
  `Matroid.isShifted_dual_iff`.
- `Matroid.lowerSchubertMatroid_isColoop_iff`, `Matroid.lowerSchubertMatroid_coloops_eq`,
  `Matroid.lowerSchubertMatroid_isLoop_iff`, `Matroid.lowerSchubertMatroidContractColoopsIso`,
  `Matroid.Iso.contractColoopsLowerSchubert`,
  `Matroid.IsIso.contract_coloops_lowerSchubertMatroid`,
  `Matroid.lowerSchubertMatroidContractZeroIso`, `Matroid.IsShifted.contract_coloops`.
- `Matroid.lowerSchubertMatroid_zeroOneThree_coloop_witness`.

## References

* Ethan Partida, *Shifted and Threshold Matroids*, arXiv:2408.07810 (2024) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### Section 1: Coloop-Shifted Defining Sets -/

namespace FlaggedWeyl

section ColoopShift

/-- Membership in `FlaggedWeyl.initialPrefixFinset T` holds iff
`i.val < (initialPrefixFinset T).card`. -/
theorem mem_initialPrefixFinset_iff_val_lt {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    i ∈ initialPrefixFinset T ↔ i.val < (initialPrefixFinset T).card := by
  have hlow := isLowerSet_initialPrefixFinset T
  refine ⟨fun hi ↦ ?_, fun hlt ↦ by_contra fun hi ↦ ?_⟩
  · have hsub : Finset.univ.filter (· ≤ i) ⊆ initialPrefixFinset T := fun k hk ↦
      hlow (Finset.mem_filter.mp hk).2 hi
    have hflt : (Finset.univ.filter fun k : Fin n ↦ k ≤ i).card = i.val + 1 := by
      rw [show (Finset.univ.filter fun k : Fin n ↦ k ≤ i) =
            Finset.univ.filter fun k : Fin n ↦ k.val < i.val + 1 by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega,
        Fin.card_filter_val_lt, Nat.min_eq_right i.isLt]
    have hcard := hflt ▸ Finset.card_le_card hsub; omega
  · have hcard := Finset.card_le_card (s := initialPrefixFinset T)
      (t := Finset.univ.filter fun k : Fin n ↦ k.val < i.val) fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hge; exact hi (hlow (Fin.le_def.mpr (not_lt.mp hge)) hk)⟩
    rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le] at hcard; omega

/-- The initial prefix of `T` has cardinality at most `n`. -/
theorem card_initialPrefixFinset_le {n : ℕ} (T : Finset (Fin n)) :
    (initialPrefixFinset T).card ≤ n := by simpa using Finset.card_le_univ (initialPrefixFinset T)

/-- Shifting `FlaggedWeyl.reducedColumn T` down by `(FlaggedWeyl.initialPrefixFinset T).card`
produces a finset in `Fin (n - (initialPrefixFinset T).card)`. -/
def reducedColoopShift {n : ℕ} (T : Finset (Fin n)) :
    Finset (Fin (n - (initialPrefixFinset T).card)) :=
  Finset.univ.filter fun y : Fin (n - (initialPrefixFinset T).card) ↦
    ⟨y.val + (initialPrefixFinset T).card, by have := y.isLt; omega⟩ ∈ reducedColumn T

/-- Definitional equality for `FlaggedWeyl.reducedColoopShift`. -/
theorem reducedColoopShift_def {n : ℕ} (T : Finset (Fin n)) :
    reducedColoopShift T = Finset.univ.filter fun y : Fin (n - (initialPrefixFinset T).card) ↦
      ⟨y.val + (initialPrefixFinset T).card, by have := y.isLt; omega⟩ ∈ reducedColumn T := by rfl

/-- Membership characterization for `FlaggedWeyl.reducedColoopShift`. -/
@[simp, grind =] theorem mem_reducedColoopShift_iff {n : ℕ} (T : Finset (Fin n))
    (y : Fin (n - (initialPrefixFinset T).card)) :
    y ∈ reducedColoopShift T ↔
      ⟨y.val + (initialPrefixFinset T).card, by have := y.isLt; omega⟩ ∈ reducedColumn T := by
  simp [reducedColoopShift]

/-- `FlaggedWeyl.reducedColoopShift T` has the same cardinality as
`FlaggedWeyl.reducedColumn T`. -/
theorem card_reducedColoopShift {n : ℕ} (T : Finset (Fin n)) :
    (reducedColoopShift T).card = (reducedColumn T).card := by
  refine Finset.card_bij
    (fun y _ ↦ ⟨y.val + (initialPrefixFinset T).card, by have := y.isLt; omega⟩)
    (fun y hy ↦ (mem_reducedColoopShift_iff T y).mp hy)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) fun x hx ↦ ?_
  have hnot : x ∉ initialPrefixFinset T :=
    (reducedColumn_eq_sdiff_initialPrefixFinset T ▸ hx |> Finset.mem_sdiff.mp).2
  have hge := not_lt.mp ((mem_initialPrefixFinset_iff_val_lt T x).not.mp hnot)
  refine ⟨⟨x.val - (initialPrefixFinset T).card, by have := x.isLt; omega⟩, ?_,
    Fin.ext (by dsimp; omega)⟩
  rw [mem_reducedColoopShift_iff]; convert hx using 1; exact Fin.ext (by dsimp; omega)

/-- When `n - (initialPrefixFinset T).card > 0`, `0 ∉ FlaggedWeyl.reducedColoopShift T`. -/
theorem zero_notMem_reducedColoopShift {n : ℕ} (T : Finset (Fin n))
    [NeZero (n - (initialPrefixFinset T).card)] :
    (0 : Fin (n - (initialPrefixFinset T).card)) ∉ reducedColoopShift T := by
  rw [mem_reducedColoopShift_iff, reducedColumn_eq_sdiff_initialPrefixFinset, Finset.mem_sdiff]
  intro ⟨hmem, hnot⟩
  rw [mem_initialPrefixFinset_iff] at hnot; push Not at hnot
  obtain ⟨k, hkx, hkT⟩ := hnot
  rcases eq_or_lt_of_le hkx with rfl | hlt_k
  · exact hkT hmem
  · exact hkT (initialPrefixFinset_subset T ((mem_initialPrefixFinset_iff_val_lt T k).mpr
      (by simpa using Fin.lt_def.mp hlt_k)))

/-- When `FlaggedWeyl.reducedColumn T` is nonempty, `0 ∉ FlaggedWeyl.reducedColoopShift T`. -/
theorem zero_notMem_reducedColoopShift_of_nonempty {n : ℕ} {T : Finset (Fin n)}
    (hne : (reducedColumn T).Nonempty) :
    ⟨0, by obtain ⟨x, hx⟩ := hne
           rw [reducedColumn_eq_sdiff_initialPrefixFinset] at hx
           have hge := not_lt.mp ((mem_initialPrefixFinset_iff_val_lt T x).not.mp
             (Finset.mem_sdiff.mp hx).2)
           have := x.isLt; omega⟩ ∉ reducedColoopShift T := by
  obtain ⟨x, hx⟩ := hne; rw [reducedColumn_eq_sdiff_initialPrefixFinset] at hx
  have hge := not_lt.mp ((mem_initialPrefixFinset_iff_val_lt T x).not.mp (Finset.mem_sdiff.mp hx).2)
  have _ : NeZero (n - (initialPrefixFinset T).card) := ⟨by have := x.isLt; omega⟩
  simpa using zero_notMem_reducedColoopShift T

/-- `FlaggedWeyl.reducedColoopShift T` always has empty initial prefix. -/
@[simp] theorem initialPrefixFinset_reducedColoopShift {n : ℕ} (T : Finset (Fin n)) :
    initialPrefixFinset (reducedColoopShift T) = ∅ := by
  ext y; simp only [Finset.notMem_empty, iff_false]; intro hy
  have _ : NeZero (n - (initialPrefixFinset T).card) := ⟨(Nat.zero_lt_of_lt y.isLt).ne'⟩
  exact zero_notMem_reducedColoopShift T (initialPrefixFinset_subset _
    ((isLowerSet_initialPrefixFinset _) (Fin.zero_le y) hy))

end ColoopShift

end FlaggedWeyl

/-! ### Section 2: Isomorphisms, Duality, Coloops, Loops, and Coloop Contraction -/

namespace Matroid

section DualityColoop

/-- Construct a bundled matroid isomorphism from a ground-set equivalence `f : M.E ≃ N.E` that
preserves bases of subsets of `M.E` in both directions. -/
def Iso.ofForallIsBase {α β : Type*} {M : Matroid α} {N : Matroid β} (f : M.E ≃ N.E)
    (hbase : ∀ B : Set M.E, M.IsBase ((↑) '' B) ↔ N.IsBase ((↑) '' (f '' B))) : M.Iso N where
  toEquiv := f
  mapEquiv_restrictSubtype' := ext_isBase (by simp) fun J _ ↦ by
    rw [mapEquiv_isBase_iff, restrictSubtype_ground_isBase_iff, restrictSubtype_ground_isBase_iff,
      hbase (f.symm '' J), f.image_symm_image]

/-- The underlying ground-set equivalence of `Iso.ofForallIsBase f hbase` is `f`. -/
@[simp] theorem Iso.ofForallIsBase_toEquiv {α β : Type*} {M : Matroid α} {N : Matroid β}
    (f : M.E ≃ N.E) (hbase : ∀ B : Set M.E, M.IsBase ((↑) '' B) ↔ N.IsBase ((↑) '' (f '' B))) :
    (Iso.ofForallIsBase f hbase).toEquiv = f := by rfl

/-- A bundled matroid isomorphism maps `M.loops` onto `N.loops`. -/
theorem Iso.image_loops {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    e.image M.loops = N.loops := by
  rw [← closure_empty, ← closure_empty, ← e.closure_image (Set.empty_subset M.E), e.image_empty]

/-- A bundled matroid isomorphism maps `M.coloops` onto `N.coloops`. -/
theorem Iso.image_coloops {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    e.image M.coloops = N.coloops := by
  rw [← dual_loops, ← dual_loops, ← e.dual_image]
  exact e.dual.image_loops

/-- Bundled matroid isomorphism `(M ／ M.coloops).Iso (N ／ N.coloops)` induced by `e : M.Iso N`. -/
def Iso.contractColoops {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    (M ／ M.coloops).Iso (N ／ N.coloops) :=
  e.image_coloops ▸ e.contract M.coloops_subset_ground

/-- Propositional matroid isomorphism commutes with contracting all coloops. -/
theorem IsIso.contract_coloops {α β : Type*} {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    (M ／ M.coloops).IsIso (N ／ N.coloops) :=
  let ⟨e⟩ := h; ⟨e.contractColoops⟩

/-- **Duality for lower Schubert matroids**: transporting `(lowerSchubertMatroid T)✶` along
`Fin.revPerm` yields `lowerSchubertMatroid ((Finset.univ \ T).image Fin.rev)`. -/
theorem lowerSchubertMatroid_dual_mapEquiv_rev {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid T)✶.mapEquiv Fin.revPerm =
      lowerSchubertMatroid ((Finset.univ \ T).image Fin.rev) := by
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [mapEquiv_isBase_iff, dual_isBase_iff (Set.subset_univ _), lowerSchubertMatroid_ground]
  let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
  have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
  have hset : Set.univ \ (Fin.revPerm.symm '' B) =
      ((Finset.univ \ Bf.image Fin.rev : Finset (Fin n)) : Set (Fin n)) := by
    ext i
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image, Fin.revPerm_symm,
      Fin.revPerm_apply, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, ← hBf]
  rw [hset, ← hBf, lowerSchubertMatroid_isBase_coe_iff, lowerSchubertMatroid_isBase_coe_iff]
  nth_rw 1 [← (by ext i; simp : Finset.univ \ (Finset.univ \ T) = T)]
  rw [Finset.galeLe_compl_iff,
    ← Finset.galeLe_image_rev_iff (Finset.univ \ T) (Bf.image Fin.rev),
    show (Bf.image Fin.rev).image Fin.rev = Bf by
      ext i; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨k, hk, hkj⟩, hji⟩ ↦ by rwa [← hji, ← hkj, Fin.rev_rev],
        fun hi ↦ ⟨Fin.rev i, ⟨i, hi, rfl⟩, Fin.rev_rev i⟩⟩]

/-- Bundled duality isomorphism
`(lowerSchubertMatroid T)✶.Iso (lowerSchubertMatroid ((Finset.univ \ T).image Fin.rev))`. -/
def lowerSchubertMatroidDualIso {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid T)✶.Iso (lowerSchubertMatroid ((Finset.univ \ T).image Fin.rev)) :=
  Iso.ofEquiv (lowerSchubertMatroid_dual_mapEquiv_rev T)

/-- Coordinate action of `Matroid.lowerSchubertMatroidDualIso`. -/
theorem lowerSchubertMatroidDualIso_toEquiv_val {n : ℕ} (T : Finset (Fin n))
    (x : (lowerSchubertMatroid T)✶.E) :
    ((lowerSchubertMatroidDualIso T).toEquiv x : Fin n) = Fin.rev x.val := by rfl

/-- The dual of a shifted matroid is shifted. -/
theorem IsShifted.dual {α : Type*} {M : Matroid α} (hM : M.IsShifted) : M✶.IsShifted := by
  obtain ⟨n, T, ⟨e⟩⟩ := (isShifted_iff M).mp hM
  exact (isShifted_iff M✶).mpr
    ⟨n, (Finset.univ \ T).image Fin.rev, ⟨e.dual.trans (lowerSchubertMatroidDualIso T)⟩⟩

/-- A matroid `M` is shifted if and only if its dual `M✶` is shifted. -/
@[simp] theorem isShifted_dual_iff {α : Type*} (M : Matroid α) : M✶.IsShifted ↔ M.IsShifted :=
  ⟨fun h ↦ by simpa using h.dual, fun h ↦ h.dual⟩

/-- The coloops of `lowerSchubertMatroid T` are precisely `FlaggedWeyl.initialPrefixFinset T`. -/
theorem lowerSchubertMatroid_isColoop_iff {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (lowerSchubertMatroid T).IsColoop i ↔ i ∈ FlaggedWeyl.initialPrefixFinset T := by
  rw [isColoop_iff_forall_mem_isBase]
  constructor
  · intro hc; by_contra hi
    rw [FlaggedWeyl.mem_initialPrefixFinset_iff] at hi; push Not at hi
    obtain ⟨k, hki, hkT⟩ := hi
    by_cases hiT : i ∈ T
    · have hbase := (lowerSchubertMatroid_isBase_coe_iff T _).mpr
        (Finset.insert_erase_galeLe hki hiT hkT)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp (hc hbase)) with h1 | h2
      · exact (lt_of_le_of_ne hki fun h ↦ hkT (h ▸ hiT)).ne h1.symm
      · exact (Finset.mem_erase.mp h2).1 rfl
    · exact hiT (Finset.mem_coe.mp (hc (lowerSchubertMatroid_isBase_self T)))
  · intro hi B hB
    let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
    have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
    exact hBf ▸ Finset.mem_coe.mpr (FlaggedWeyl.initialPrefixFinset_subset_of_galeLe
      ((lowerSchubertMatroid_isBase_coe_iff T Bf).mp (hBf ▸ hB)) hi)

/-- Explicit set of coloops of `lowerSchubertMatroid T`. -/
@[simp] theorem lowerSchubertMatroid_coloops_eq {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid T).coloops = (FlaggedWeyl.initialPrefixFinset T : Set (Fin n)) := by
  ext i; rw [← isColoop_iff_mem_coloops, lowerSchubertMatroid_isColoop_iff, Finset.mem_coe]

/-- The loops of `lowerSchubertMatroid T` are all elements when `T = ∅`, and the elements
strictly exceeding `max T` when `T ≠ ∅`. -/
theorem lowerSchubertMatroid_isLoop_iff {n : ℕ} (T : Finset (Fin n)) (j : Fin n) :
    (lowerSchubertMatroid T).IsLoop j ↔ T = ∅ ∨ ∀ t ∈ T, t < j := by
  rw [isLoop_iff_forall_notMem_isBase (by simp)]
  constructor
  · intro hl; by_cases hT : T = ∅; · exact Or.inl hT
    refine Or.inr fun t ht ↦ ?_; by_contra hjt
    by_cases hjT : j ∈ T
    · exact hl _ (lowerSchubertMatroid_isBase_self T) (Finset.mem_coe.mpr hjT)
    · exact hl _ ((lowerSchubertMatroid_isBase_coe_iff T _).mpr
        (Finset.insert_erase_galeLe (not_lt.mp hjt) ht hjT))
        (Finset.mem_coe.mpr (Finset.mem_insert_self j _))
  · rintro (rfl | hlt) B hB hjB
    · let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
      have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
      have hBf0 := Finset.galeLe_empty_iff.mp
        ((lowerSchubertMatroid_isBase_coe_iff ∅ Bf).mp (hBf ▸ hB))
      rw [← hBf, hBf0, Finset.coe_empty] at hjB; exact hjB
    · let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
      have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
      have hcnt := ((Finset.galeLe_iff_card_filter_ge Bf T).mp
        ((lowerSchubertMatroid_isBase_coe_iff T Bf).mp (hBf ▸ hB))).2 j
      have hTempty : T.filter (j ≤ ·) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t ht ↦ not_le_of_gt (hlt t ht)
      rw [hTempty, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hcnt
      exact hcnt (Finset.mem_coe.mp (hBf.symm ▸ hjB)) le_rfl

/-- `lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)` has no coloops. -/
theorem lowerSchubertMatroid_reducedColoopShift_not_isColoop {n : ℕ} (T : Finset (Fin n))
    (x : Fin (n - (FlaggedWeyl.initialPrefixFinset T).card)) :
    ¬ (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)).IsColoop x := by
  rw [lowerSchubertMatroid_isColoop_iff, FlaggedWeyl.initialPrefixFinset_reducedColoopShift]
  exact Finset.notMem_empty x

/-- The coloop set of `lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)` is empty. -/
theorem lowerSchubertMatroid_reducedColoopShift_coloops {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)).coloops = ∅ := by
  rw [lowerSchubertMatroid_coloops_eq, FlaggedWeyl.initialPrefixFinset_reducedColoopShift,
    Finset.coe_empty]

private lemma contract_lowerSet_isBase_iff {m n : ℕ} (T P : Finset (Fin n)) (T' : Finset (Fin m))
    {E_P : Set (Fin n)} (hEP : E_P = (P : Set (Fin n))) (hPT : P ⊆ T) (σ : Fin m ↪o Fin n)
    (hσT : T'.map σ.toEmbedding = T \ P)
    (f : (lowerSchubertMatroid T ／ E_P).E ≃ (lowerSchubertMatroid T').E)
    (hσf : ∀ y : (lowerSchubertMatroid T').E, σ y.val = (f.symm y).val)
    (B : Set (lowerSchubertMatroid T ／ E_P).E) :
    (lowerSchubertMatroid T ／ E_P).IsBase ((↑) '' B) ↔
      (lowerSchubertMatroid T').IsBase ((↑) '' (f '' B)) := by
  subst hEP
  have hP_ind : (lowerSchubertMatroid T).Indep (P : Set (Fin n)) :=
    (lowerSchubertMatroid_isBase_self T).indep.subset (Finset.coe_subset.mpr hPT)
  let Bf := (Set.toFinite ((↑) '' B : Set (Fin n))).toFinset
  have hBf : (Bf : Set (Fin n)) = ((↑) '' B : Set (Fin n)) :=
    (Set.toFinite ((↑) '' B : Set (Fin n))).coe_toFinset
  let Cf := (Set.toFinite ((↑) '' (f '' B) : Set (Fin m))).toFinset
  have hCf : (Cf : Set (Fin m)) = ((↑) '' (f '' B) : Set (Fin m)) :=
    (Set.toFinite ((↑) '' (f '' B) : Set (Fin m))).coe_toFinset
  have hdisj : Disjoint (Bf : Set (Fin n)) (P : Set (Fin n)) := by
    rw [hBf, Set.disjoint_left]; rintro x ⟨⟨x', hx'⟩, _, rfl⟩ hxP; exact hx'.2 hxP
  have hmemCf : ∀ z, z ∈ Cf ↔ z ∈ ((↑) '' (f '' B) : Set (Fin m)) := fun z ↦ by
    rw [← Finset.mem_coe, hCf]
  have hmemBf : ∀ z, z ∈ Bf ↔ z ∈ ((↑) '' B : Set (Fin n)) := fun z ↦ by
    rw [← Finset.mem_coe, hBf]
  have hσ_Bf : Cf.map σ.toEmbedding = Bf := by
    ext x; constructor
    · intro hx; obtain ⟨y, hyCf, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', ⟨x', hx'B, rfl⟩, hy'⟩ := (hmemCf y).mp hyCf
      have hxy : σ y = x'.val := by
        rw [← hy']; exact (hσf (f x')).trans (congrArg Subtype.val (f.symm_apply_apply x'))
      exact (hmemBf _).mpr (hxy ▸ ⟨x', hx'B, rfl⟩)
    · intro hxBf; obtain ⟨x', hx'B, rfl⟩ := (hmemBf x).mp hxBf
      exact Finset.mem_map.mpr
        ⟨(f x').val, (hmemCf _).mpr ⟨f x', Set.mem_image_of_mem f hx'B, rfl⟩,
          (hσf (f x')).trans (congrArg Subtype.val (f.symm_apply_apply x'))⟩
  have hB_sdiff : (Bf ∪ P) \ P = Bf := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hn⟩ ↦ hx.resolve_right hn,
      fun hx ↦ ⟨Or.inl hx, Finset.disjoint_left.mp (Finset.disjoint_coe.mp hdisj) hx⟩⟩
  rw [hP_ind.contract_isBase_iff, ← hBf, ← Finset.coe_union, lowerSchubertMatroid_isBase_coe_iff,
    ← hCf, lowerSchubertMatroid_isBase_coe_iff]
  simp only [hdisj, and_true]
  rw [← Finset.galeLe_sdiff_iff_of_subset (Finset.subset_union_right (s₁ := Bf)) hPT,
    hB_sdiff, ← hσ_Bf, ← hσT, Finset.galeLe_map_orderEmbedding_iff σ]

/-- **Coloop contraction isomorphism**: contracting `FlaggedWeyl.initialPrefixFinset T` from
`lowerSchubertMatroid T` yields `lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)`. -/
def lowerSchubertMatroidContractColoopsIso {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid T ／ (FlaggedWeyl.initialPrefixFinset T : Set (Fin n))).Iso
      (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)) :=
  let f : (lowerSchubertMatroid T ／ (FlaggedWeyl.initialPrefixFinset T : Set (Fin n))).E ≃
      (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)).E :=
    { toFun := fun x ↦ ⟨⟨x.val.val - (FlaggedWeyl.initialPrefixFinset T).card, by
          have hm := not_lt.mp
            ((FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T x.val).not.mp x.property.2)
          have := x.val.isLt; omega⟩, Set.mem_univ _⟩
      invFun := fun y ↦ ⟨⟨y.val.val + (FlaggedWeyl.initialPrefixFinset T).card,
          by have := y.val.isLt; omega⟩, Set.mem_univ _, fun h ↦ by
          rw [Finset.mem_coe, FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt] at h
          dsimp only at h; omega⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have hm := not_lt.mp
          ((FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T x.val).not.mp x.property.2)
        dsimp only; omega))
      right_inv := fun y ↦ Subtype.ext (Fin.ext (by dsimp only; omega)) }
  Iso.ofForallIsBase f fun B ↦ by
    let σ : Fin (n - (FlaggedWeyl.initialPrefixFinset T).card) ↪o Fin n :=
      { toFun := fun y ↦
          ⟨y.val + (FlaggedWeyl.initialPrefixFinset T).card, by have := y.isLt; omega⟩
        inj' := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        map_rel_iff' := fun {y₁ y₂} ↦ by
          change y₁.val + (FlaggedWeyl.initialPrefixFinset T).card ≤
            y₂.val + (FlaggedWeyl.initialPrefixFinset T).card ↔ y₁.val ≤ y₂.val; omega }
    have hσT : (FlaggedWeyl.reducedColoopShift T).map σ.toEmbedding =
        T \ FlaggedWeyl.initialPrefixFinset T := by
      rw [← FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset]
      ext x; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
      refine ⟨by rintro ⟨y, hy, rfl⟩; exact (FlaggedWeyl.mem_reducedColoopShift_iff T y).mp hy,
        fun hx ↦ ?_⟩
      have hnot : x ∉ FlaggedWeyl.initialPrefixFinset T :=
        (FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset T ▸ hx |> Finset.mem_sdiff.mp).2
      have hm := not_lt.mp ((FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T x).not.mp hnot)
      let y : Fin (n - (FlaggedWeyl.initialPrefixFinset T).card) :=
        ⟨x.val - (FlaggedWeyl.initialPrefixFinset T).card, by have := x.isLt; omega⟩
      have hxeq : σ y = x := Fin.ext (show y.val + (FlaggedWeyl.initialPrefixFinset T).card = x.val
        by dsimp [y]; omega)
      refine ⟨y, ?_, hxeq⟩
      rw [FlaggedWeyl.mem_reducedColoopShift_iff]; change σ y ∈ _; rw [hxeq]; exact hx
    exact contract_lowerSet_isBase_iff T (FlaggedWeyl.initialPrefixFinset T)
      (FlaggedWeyl.reducedColoopShift T) rfl (FlaggedWeyl.initialPrefixFinset_subset T)
      σ hσT f (fun _ ↦ rfl) B

/-- Coordinate action of `Matroid.lowerSchubertMatroidContractColoopsIso`. -/
theorem lowerSchubertMatroidContractColoopsIso_toEquiv_val {n : ℕ} (T : Finset (Fin n))
    (x : (lowerSchubertMatroid T ／ (FlaggedWeyl.initialPrefixFinset T : Set (Fin n))).E) :
    ((lowerSchubertMatroidContractColoopsIso T).toEquiv x :
      Fin (n - (FlaggedWeyl.initialPrefixFinset T).card)).val =
      x.val.val - (FlaggedWeyl.initialPrefixFinset T).card := by rfl

/-- Inverse coordinate action of `Matroid.lowerSchubertMatroidContractColoopsIso`. -/
theorem lowerSchubertMatroidContractColoopsIso_symm_toEquiv_val {n : ℕ}
    (T : Finset (Fin n)) (y : (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)).E) :
    ((lowerSchubertMatroidContractColoopsIso T).toEquiv.symm y : Fin n).val =
      y.val.val + (FlaggedWeyl.initialPrefixFinset T).card := by rfl

/-- Bundled isomorphism `(M ／ M.coloops).Iso` onto
`lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)` induced by
`e : M.Iso (lowerSchubertMatroid T)`. -/
def Iso.contractColoopsLowerSchubert {α : Type*} {M : Matroid α} {n : ℕ} {T : Finset (Fin n)}
    (e : M.Iso (lowerSchubertMatroid T)) :
    (M ／ M.coloops).Iso (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)) :=
  (lowerSchubertMatroid_coloops_eq T ▸ e.contractColoops).trans
    (lowerSchubertMatroidContractColoopsIso T)

/-- If `M.IsIso (lowerSchubertMatroid T)`, then `M ／ M.coloops` is isomorphic to
`lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)`. -/
theorem IsIso.contract_coloops_lowerSchubertMatroid {α : Type*} {M : Matroid α} {n : ℕ}
    {T : Finset (Fin n)} (h : M.IsIso (lowerSchubertMatroid T)) :
    (M ／ M.coloops).IsIso (lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)) :=
  let ⟨e⟩ := h; ⟨e.contractColoopsLowerSchubert⟩

/-- Single-coloop contraction isomorphism when `0 ∈ T`:
`((lowerSchubertMatroid T) ／ {(0 : Fin (n + 1))}).Iso`
`(lowerSchubertMatroid (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ T))`. -/
def lowerSchubertMatroidContractZeroIso {n : ℕ} {T : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ T) :
    ((lowerSchubertMatroid T) ／ {(0 : Fin (n + 1))}).Iso
      (lowerSchubertMatroid (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ T)) :=
  let T' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ T
  let f : ((lowerSchubertMatroid T) ／ {(0 : Fin (n + 1))}).E ≃ (lowerSchubertMatroid T').E :=
    { toFun := fun x ↦ ⟨⟨x.val.val - 1, by
          have := x.val.isLt; have : 0 < x.val.val :=
              Nat.pos_of_ne_zero (fun h ↦ x.property.2 (Fin.ext h))
          omega⟩, Set.mem_univ _⟩
      invFun := fun y ↦ ⟨y.val.succ, Set.mem_univ _, Fin.succ_ne_zero y.val⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have : 0 < x.val.val := Nat.pos_of_ne_zero (fun h ↦ x.property.2 (Fin.ext h))
        rw [Fin.val_succ]; dsimp only; omega))
      right_inv := fun y ↦ Subtype.ext (Fin.ext (by simp)) }
  Iso.ofForallIsBase f fun B ↦ by
    let σ : Fin n ↪o Fin (n + 1) :=
      { toFun := Fin.succ, inj' := Fin.succ_injective n,
        map_rel_iff' := fun {a b} ↦ Fin.succ_le_succ_iff }
    have hσT : T'.map σ.toEmbedding = T \ {0} := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, T', Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, Fin.succ_ne_zero y⟩, fun ⟨hxT, hx0⟩ ↦ ?_⟩
      obtain ⟨y, rfl⟩ := Fin.eq_succ_of_ne_zero hx0; exact ⟨y, hxT, rfl⟩
    exact contract_lowerSet_isBase_iff T {0} T' (Finset.coe_singleton 0).symm
      (Finset.singleton_subset_iff.mpr h0) σ hσT f (fun _ ↦ rfl) B

/-- Coordinate action of `Matroid.lowerSchubertMatroidContractZeroIso`. -/
theorem lowerSchubertMatroidContractZeroIso_toEquiv_val {n : ℕ} {T : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ T)
    (x : ((lowerSchubertMatroid T) ／ {(0 : Fin (n + 1))}).E) :
    ((lowerSchubertMatroidContractZeroIso h0).toEquiv x : Fin n).val = x.val.val - 1 := by rfl

/-- Contracting all coloops of a shifted matroid yields a shifted matroid. -/
theorem IsShifted.contract_coloops {α : Type*} {M : Matroid α} (hM : M.IsShifted) :
    (M ／ M.coloops).IsShifted := by
  obtain ⟨n, T, h⟩ := (isShifted_iff M).mp hM
  exact (isShifted_iff _).mpr ⟨_, FlaggedWeyl.reducedColoopShift T,
    h.contract_coloops_lowerSchubertMatroid⟩

end DualityColoop

/-! ### Section 3: Concrete Coloop and Contraction Witness -/

section Witness

/-- Concrete coloop and coloop-contraction witness on `{0, 1, 3} : Finset (Fin 4)`. -/
theorem lowerSchubertMatroid_zeroOneThree_coloop_witness :
    let T : Finset (Fin 4) := {0, 1, 3}
    (lowerSchubertMatroid T).IsColoop 0 ∧ (lowerSchubertMatroid T).IsColoop 1 ∧
      ¬ (lowerSchubertMatroid T).IsColoop 2 ∧ FlaggedWeyl.initialPrefixFinset T = {0, 1} ∧
      ((FlaggedWeyl.reducedColoopShift T).image Fin.val : Finset ℕ) = {1} := by
  intro T
  have hP : FlaggedWeyl.initialPrefixFinset T = {0, 1} := by
    ext x; rw [FlaggedWeyl.mem_initialPrefixFinset_iff]; fin_cases x <;> decide
  refine ⟨by rw [lowerSchubertMatroid_isColoop_iff, hP]; decide,
    by rw [lowerSchubertMatroid_isColoop_iff, hP]; decide,
    by rw [lowerSchubertMatroid_isColoop_iff, hP]; decide, hP, ?_⟩
  ext k; simp only [Finset.mem_image, FlaggedWeyl.mem_reducedColoopShift_iff,
    FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset, Finset.mem_singleton]
  have hc : (FlaggedWeyl.initialPrefixFinset T).card = 2 := by rw [hP]; decide
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmem : (⟨y.val + 2, by have := y.isLt; omega⟩ : Fin 4) ∈ T \ {0, 1} := by
      rw [← hP]; convert hy using 1; exact Fin.ext (by dsimp; omega)
    rcases (show y.val = 0 ∨ y.val = 1 by have := y.isLt; omega) with h0 | h1
    · exfalso; simp [h0, T] at hmem
    · exact h1
  · rintro rfl; refine ⟨⟨1, by omega⟩, ?_, rfl⟩
    convert (show (3 : Fin 4) ∈ T \ FlaggedWeyl.initialPrefixFinset T by rw [hP]; decide) using 1
    exact Fin.ext (by dsimp; omega)

end Witness

end Matroid
