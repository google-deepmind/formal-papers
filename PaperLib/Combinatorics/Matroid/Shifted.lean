module

public import PaperLib.Combinatorics.FlaggedWeyl.Diagram

/-!
# Shifted Matroids, the Vicinal Preorder, and Klivans' Characterization

Combinatorial foundations for shifted matroids (`Matroid.IsShifted`), the vicinal preorder
`Matroid.VicinalLe`, Klivans' vicinal and principal-ideal characterizations, the Deza–Onn
basis-exchange characterization, and concrete shifted and non-shifted witnesses, proved under
standard Lean axioms.

## Main declarations

- `Finset.galeLe_compl_iff`, `Finset.insert_erase_galeLe`, `Finset.galeLe_insert_erase`,
  `Finset.galeSup`, `Finset.card_galeSup`, `Finset.orderEmbOfFin_galeSup`,
  `Finset.galeSup_galeLe_iff`.
- `Matroid.IsShifted`, `Matroid.Iso.isShifted_iff`, `Matroid.isShifted_lowerSchubertMatroid`,
  `Matroid.finite_of_isShifted`, `Matroid.lowerSchubertMatroid_indep_finset_iff`.
- `Matroid.openNbhd`, `Matroid.closedNbhd`, `Matroid.VicinalLe`, `Matroid.vicinalLe_iff_exchange`,
  `Matroid.IsVicinalTotal`, `Matroid.VicinalLe.card_bases_le`,
  `Matroid.VicinalLe.symm_of_card_bases_eq`, `Equiv.swap_isBase_iff_of_vicinalLe_and_vicinalLe`,
  `Matroid.mapEquiv_swap_eq_of_vicinalLe`, `Matroid.lowerSchubertMatroid_vicinalLe_of_le`.
- `Matroid.exists_vicinal_equiv`, `Matroid.isBase_galeSup_of_isLowerSet`,
  `Matroid.existsUnique_lowerSchubertMatroid_of_isLowerSet`,
  `Matroid.existsUnique_lowerSchubertMatroid_of_vicinalMono`,
  `Matroid.isShifted_iff_isVicinalTotal`, `Matroid.isShifted_iff_basis_exchange`,
  `Matroid.lowerSchubertMatroid_twoFour_witness`, `Matroid.not_isShifted_u12DisjointSum`,
  `Matroid.not_isShifted_unif_sum_unif`.

## References

* Ethan Partida, *Shifted and Threshold Matroids*, arXiv:2408.07810 (2024) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### Section 1: Gale Order Complements, Swaps, and Componentwise Join -/

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- Complement duality for Gale order on a finite linear order. -/
theorem galeLe_compl_iff [Fintype α] (A B : Finset α) :
    (Finset.univ \ B).GaleLe (Finset.univ \ A) ↔ A.GaleLe B := by
  have hflt : ∀ (S : Finset α) (x : α), ((Finset.univ \ S).filter (· ≤ x)).card +
      (S.filter (· ≤ x)).card = ((Finset.univ : Finset α).filter (· ≤ x)).card := fun S x ↦ by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_left),
      ← filter_union, sdiff_union_of_subset (subset_univ S)]
  rw [galeLe_iff_card_filter_le, galeLe_iff_card_filter_le,
    card_sdiff_of_subset (subset_univ B), card_sdiff_of_subset (subset_univ A)]
  have hA := (card_le_univ A).trans_eq card_univ.symm
  have hB := (card_le_univ B).trans_eq card_univ.symm
  constructor <;> rintro ⟨hcard, hle⟩ <;> refine ⟨by omega, fun x ↦ ?_⟩ <;>
    have h1 := hflt A x <;> have h2 := hflt B x <;> have h3 := hle x <;> omega

/-- Replacing `j ∈ B` by a smaller or equal element `i ∉ B` yields a set Gale-below `B`. -/
theorem insert_erase_galeLe {B : Finset α} {i j : α} (hij : i ≤ j) (hj : j ∈ B) (hi : i ∉ B) :
    (insert i (B.erase j)).GaleLe B := by
  rw [galeLe_iff_card_filter_le]
  refine ⟨by rw [card_insert_of_notMem (fun h ↦ hi (mem_of_mem_erase h)), card_erase_of_mem hj,
    Nat.sub_add_cancel (card_pos.mpr ⟨j, hj⟩)], fun x ↦ ?_⟩
  by_cases hjx : j ≤ x
  · have hix : i ≤ x := hij.trans hjx
    have hsub : insert i ((B.filter (· ≤ x)).erase j) ⊆ (insert i (B.erase j)).filter (· ≤ x) :=
      insert_subset (mem_filter.mpr ⟨mem_insert_self _ _, hix⟩) fun a ha ↦
        let ⟨haj, ha'⟩ := mem_erase.mp ha
        mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨haj, (mem_filter.mp ha').1⟩),
          (mem_filter.mp ha').2⟩
    have hc : (insert i ((B.filter (· ≤ x)).erase j)).card = (B.filter (· ≤ x)).card := by
      rw [card_insert_of_notMem (fun h ↦ hi (mem_filter.mp (mem_of_mem_erase h)).1),
        card_erase_of_mem (mem_filter.mpr ⟨hj, hjx⟩),
        Nat.sub_add_cancel (card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hjx⟩⟩)]
    exact hc ▸ card_le_card hsub
  · exact card_le_card fun a ha ↦ mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun h ↦ hjx (h ▸ (mem_filter.mp ha).2), (mem_filter.mp ha).1⟩), (mem_filter.mp ha).2⟩

/-- Replacing `i ∈ B` by a larger or equal element `j ∉ B` yields a set Gale-above `B`. -/
theorem galeLe_insert_erase {B : Finset α} {i j : α} (hij : i ≤ j) (hi : i ∈ B) (hj : j ∉ B) :
    B.GaleLe (insert j (B.erase i)) := by
  have hi' : i ∉ insert j (B.erase i) := fun h ↦
    (mem_insert.mp h).elim (fun h' ↦ hj (h' ▸ hi)) fun hm ↦ (mem_erase.mp hm).1 rfl
  have heq : insert i ((insert j (B.erase i)).erase j) = B := by
    ext x; simp only [mem_insert, mem_erase]
    exact ⟨by rintro (rfl | ⟨hxj, rfl | ⟨_, hxB⟩⟩); exacts [hi, (hxj rfl).elim, hxB],
      fun hxB ↦ if hxi : x = i then Or.inl hxi else
        Or.inr ⟨fun h ↦ hj (h ▸ hxB), Or.inr ⟨hxi, hxB⟩⟩⟩
  nth_rw 1 [← heq]; exact insert_erase_galeLe hij (mem_insert_self _ _) hi'

/-- The **componentwise Gale join** of `A, B : Finset α` over `i < min A.card B.card`. -/
def galeSup (A B : Finset α) : Finset α :=
  (Finset.univ : Finset (Fin (min A.card B.card))).image fun i ↦
    max (A.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
        (B.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)

theorem galeSup_def (A B : Finset α) :
    A.galeSup B = (Finset.univ : Finset (Fin (min A.card B.card))).image fun i ↦
      max (A.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
          (B.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) := by rfl

/-- The componentwise Gale join has cardinality `min A.card B.card`. -/
@[simp] theorem card_galeSup (A B : Finset α) : (A.galeSup B).card = min A.card B.card := by
  have hsm : StrictMono fun i : Fin (min A.card B.card) ↦
      max (A.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
          (B.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) := fun _ _ hij ↦
    max_lt_max ((A.orderEmbOfFin rfl).strictMono hij) ((B.orderEmbOfFin rfl).strictMono hij)
  rw [galeSup, card_image_of_injective _ hsm.injective, card_univ, Fintype.card_fin]

/-- For equicardinal finsets, `A.galeSup B` has cardinality `A.card`. -/
theorem card_galeSup_of_card_eq {A B : Finset α} (h : A.card = B.card) :
    (A.galeSup B).card = A.card := by rw [card_galeSup, h, min_self]

/-- For equicardinal `A, B`, the `i`-th sorted element of `A.galeSup B` is `max (a_i) (b_i)`. -/
theorem orderEmbOfFin_galeSup {A B : Finset α} (h : A.card = B.card) (i : Fin A.card) :
    (A.galeSup B).orderEmbOfFin (card_galeSup_of_card_eq h) i =
      max (A.orderEmbOfFin rfl i) (B.orderEmbOfFin h.symm i) :=
  congrFun (orderEmbOfFin_unique (card_galeSup_of_card_eq h)
    (fun j ↦ mem_image.mpr ⟨⟨j.val, by omega⟩, mem_univ _, congrArg₂ max rfl
      ((orderEmbOfFin_eq_orderEmbOfFin_iff (h := rfl) (h' := h.symm)).mpr rfl)⟩)
    (fun _ _ hj ↦ max_lt_max ((A.orderEmbOfFin rfl).strictMono hj)
      ((B.orderEmbOfFin h.symm).strictMono hj))).symm i

/-- `Finset.galeSup` is commutative. -/
theorem galeSup_comm (A B : Finset α) : A.galeSup B = B.galeSup A := by
  ext x; simp only [galeSup, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, (min_comm A.card B.card) ▸ i.isLt⟩, (max_comm _ _).trans hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨⟨i.val, (min_comm B.card A.card) ▸ i.isLt⟩, (max_comm _ _).trans hi⟩⟩

/-- `Finset.galeSup` is idempotent. -/
@[simp] theorem galeSup_self (A : Finset α) : A.galeSup A = A := by
  ext x; simp only [galeSup, max_self, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦
      hi ▸ orderEmbOfFin_mem A rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩, ?_⟩
  exact fun hx ↦ let ⟨i, _, hi⟩ := mem_image.mp (image_orderEmbOfFin_univ A rfl ▸ hx)
    ⟨⟨i.val, by simp⟩, hi⟩

/-- For equicardinal finsets, `A` lies below `A.galeSup B` in Gale order. -/
theorem galeLe_galeSup_left {A B : Finset α} (h : A.card = B.card) : A.GaleLe (A.galeSup B) :=
  (galeLe_iff_orderEmbOfFin rfl (card_galeSup_of_card_eq h)).mpr fun i ↦ by
    rw [orderEmbOfFin_galeSup h i]; exact le_max_left _ _

/-- For equicardinal finsets, `B` lies below `A.galeSup B` in Gale order. -/
theorem galeLe_galeSup_right {A B : Finset α} (h : A.card = B.card) : B.GaleLe (A.galeSup B) :=
  galeSup_comm A B ▸ galeLe_galeSup_left h.symm

/-- Universal upper-bound property of `Finset.galeSup`. -/
theorem galeSup_galeLe {A B C : Finset α} (hAC : A.GaleLe C) (hBC : B.GaleLe C) :
    (A.galeSup B).GaleLe C := by
  have hAB : A.card = B.card := hAC.card_eq.trans hBC.card_eq.symm
  refine (galeLe_iff_orderEmbOfFin (card_galeSup_of_card_eq hAB) hAC.card_eq.symm).mpr fun i ↦ ?_
  rw [orderEmbOfFin_galeSup hAB i]
  exact max_le ((galeLe_iff_orderEmbOfFin rfl hAC.card_eq.symm).mp hAC i)
    ((galeLe_iff_orderEmbOfFin hAB.symm hAC.card_eq.symm).mp hBC i)

/-- **Exact join characterization of `Finset.galeSup`** on equicardinal finsets. -/
theorem galeSup_galeLe_iff {A B C : Finset α} (h : A.card = B.card) :
    (A.galeSup B).GaleLe C ↔ A.GaleLe C ∧ B.GaleLe C :=
  ⟨fun hC ↦ ⟨(galeLe_galeSup_left h).trans hC, (galeLe_galeSup_right h).trans hC⟩,
    fun ⟨hAC, hBC⟩ ↦ galeSup_galeLe hAC hBC⟩

/-- Monotonicity of `Finset.galeSup` in both arguments when `A.card = B.card`. -/
theorem GaleLe.galeSup_galeLe_galeSup {A A' B B' : Finset α} (hA : A.GaleLe A')
    (hB : B.GaleLe B') (hcard : A.card = B.card) : (A.galeSup B).GaleLe (A'.galeSup B') :=
  have hcard' := hA.card_eq.symm.trans (hcard.trans hB.card_eq)
  galeSup_galeLe (hA.trans (galeLe_galeSup_left hcard')) (hB.trans (galeLe_galeSup_right hcard'))

end Finset

/-! ### Section 2: Shifted Matroids -/

namespace Matroid

section ShiftedDef

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- `M` is **shifted** if `M.IsIso (lowerSchubertMatroid T)` for some `T : Finset (Fin n)`. -/
def IsShifted (M : Matroid α) : Prop :=
  ∃ (n : ℕ) (T : Finset (Fin n)), M.IsIso (lowerSchubertMatroid T)

theorem isShifted_def (M : Matroid α) :
    M.IsShifted = ∃ (n : ℕ) (T : Finset (Fin n)), M.IsIso (lowerSchubertMatroid T) := by rfl

@[grind =] theorem isShifted_iff (M : Matroid α) :
    M.IsShifted ↔ ∃ (n : ℕ) (T : Finset (Fin n)), M.IsIso (lowerSchubertMatroid T) := by rfl

/-- Shiftedness transfers forward along a bundled matroid isomorphism `M.Iso N`. -/
theorem IsShifted.iso (hM : M.IsShifted) (e : M.Iso N) : N.IsShifted :=
  let ⟨n, T, h⟩ := hM; ⟨n, T, (IsIso.symm ⟨e⟩).trans h⟩

/-- A bundled matroid isomorphism preserves and reflects shiftedness. -/
theorem Iso.isShifted_iff (e : M.Iso N) : M.IsShifted ↔ N.IsShifted := ⟨(·.iso e), (·.iso e.symm)⟩

/-- Propositional matroid isomorphism preserves and reflects shiftedness. -/
theorem IsIso.isShifted_iff (h : M.IsIso N) : M.IsShifted ↔ N.IsShifted :=
  let ⟨e⟩ := h; e.isShifted_iff

/-- Every lower Schubert matroid `Matroid.lowerSchubertMatroid T` is shifted. -/
@[simp] theorem isShifted_lowerSchubertMatroid {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid T).IsShifted := ⟨n, T, isIso_refl _⟩

/-- Every shifted matroid has finite ground set (`Matroid.Finite`). -/
theorem finite_of_isShifted (hM : M.IsShifted) : M.Finite := by
  obtain ⟨n, T, ⟨e⟩⟩ := hM
  have _ : Finite (lowerSchubertMatroid T).E := Set.finite_coe_iff.mpr Set.finite_univ
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ e.toEquiv.symm)⟩

/-- Every shifted matroid has finite rank (`Matroid.RankFinite`). -/
theorem rankFinite_of_isShifted (hM : M.IsShifted) : M.RankFinite :=
  have _ := finite_of_isShifted hM; inferInstance

/-- `I : Finset (Fin n)` is independent in `lowerSchubertMatroid T` iff `I ⊆ B` for some `B ≤ T`. -/
theorem lowerSchubertMatroid_indep_finset_iff {n : ℕ} (T I : Finset (Fin n)) :
    (lowerSchubertMatroid T).Indep (I : Set (Fin n)) ↔
      ∃ B : Finset (Fin n), B.GaleLe T ∧ I ⊆ B := by
  rw [indep_iff]
  refine ⟨fun ⟨B, hB, hIB⟩ ↦ ?_, fun ⟨B, hBT, hIB⟩ ↦ ⟨(B : Set (Fin n)),
    (lowerSchubertMatroid_isBase_coe_iff T B).mpr hBT, Finset.coe_subset.mpr hIB⟩⟩
  let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
  have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
  exact ⟨Bf, (lowerSchubertMatroid_isBase_coe_iff T Bf).mp (hBf ▸ hB),
    Finset.coe_subset.mp (hBf ▸ hIB)⟩

end ShiftedDef

/-! ### Section 3: Open/Closed Neighborhoods, Vicinal Preorder, and Basis Counts -/

section Vicinal

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {i j a b c : α}

/-- The **open neighborhood** of `i` in `M`: sets `B \ {i}` where `B` is a base containing `i`. -/
def openNbhd (M : Matroid α) (i : α) : Set (Set α) := {S | ∃ B, M.IsBase B ∧ i ∈ B ∧ S = B \ {i}}

theorem openNbhd_def (M : Matroid α) (i : α) :
    M.openNbhd i = {S | ∃ B, M.IsBase B ∧ i ∈ B ∧ S = B \ {i}} := by rfl

@[simp, grind =] theorem mem_openNbhd_iff {S : Set α} :
    S ∈ M.openNbhd i ↔ ∃ B, M.IsBase B ∧ i ∈ B ∧ S = B \ {i} := by rfl

/-- The **closed neighborhood** of `i` in `M`: sets `B \ {j}` for bases `B` containing `i, j`. -/
def closedNbhd (M : Matroid α) (i : α) : Set (Set α) :=
  {S | ∃ B j, M.IsBase B ∧ i ∈ B ∧ j ∈ B ∧ S = B \ {j}}

theorem closedNbhd_def (M : Matroid α) (i : α) :
    M.closedNbhd i = {S | ∃ B j, M.IsBase B ∧ i ∈ B ∧ j ∈ B ∧ S = B \ {j}} := by rfl

@[simp, grind =] theorem mem_closedNbhd_iff {S : Set α} :
    S ∈ M.closedNbhd i ↔ ∃ B j, M.IsBase B ∧ i ∈ B ∧ j ∈ B ∧ S = B \ {j} := by rfl

/-- The open neighborhood of `i` is always contained in the closed neighborhood of `i`. -/
theorem openNbhd_subset_closedNbhd (M : Matroid α) (i : α) : M.openNbhd i ⊆ M.closedNbhd i :=
  fun _ ⟨B, hB, hiB, hS⟩ ↦ ⟨B, i, hB, hiB, hiB, hS⟩

/-- The **vicinal preorder** on `M`: `i, j ∈ M.E` and `M.openNbhd j ⊆ M.closedNbhd i`. -/
def VicinalLe (M : Matroid α) (i j : α) : Prop :=
  i ∈ M.E ∧ j ∈ M.E ∧ M.openNbhd j ⊆ M.closedNbhd i

theorem vicinalLe_def (M : Matroid α) (i j : α) :
    M.VicinalLe i j = (i ∈ M.E ∧ j ∈ M.E ∧ M.openNbhd j ⊆ M.closedNbhd i) := by rfl

@[grind =] theorem vicinalLe_iff (M : Matroid α) (i j : α) :
    M.VicinalLe i j ↔ i ∈ M.E ∧ j ∈ M.E ∧ M.openNbhd j ⊆ M.closedNbhd i := by rfl

/-- Left endpoint membership in `M.E` from `M.VicinalLe`. -/
theorem VicinalLe.ground_left (h : M.VicinalLe i j) : i ∈ M.E := h.1

/-- Right endpoint membership in `M.E` from `M.VicinalLe`. -/
theorem VicinalLe.ground_right (h : M.VicinalLe i j) : j ∈ M.E := h.2.1

/-- Basis-swap characterization of `Matroid.VicinalLe`. -/
theorem vicinalLe_iff_exchange :
    M.VicinalLe i j ↔ i ∈ M.E ∧ j ∈ M.E ∧
      ∀ B, M.IsBase B → j ∈ B → i ∉ B → M.IsBase (insert i (B \ {j})) := by
  rw [vicinalLe_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hsub B hB hjB hiB ↦ ?_, ?_⟩
  · obtain ⟨B', r, hB', hiB', _, hS⟩ := hsub ⟨B, hB, hjB, rfl⟩
    have hir : i = r := by
      by_contra hne; have hiS : i ∈ B' \ {r} := ⟨hiB', hne⟩; rw [← hS] at hiS; exact hiB hiS.1
    subst hir; rwa [hS, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hiB']
  · rintro hexch S ⟨B, hB, hjB, rfl⟩
    by_cases hiB : i ∈ B
    · exact ⟨B, j, hB, hiB, hjB, rfl⟩
    · refine ⟨insert i (B \ {j}), i, hexch B hB hjB hiB, Set.mem_insert i _, Set.mem_insert i _,
        (Set.insert_sdiff_self_of_notMem (fun h : i ∈ B \ {j} ↦ hiB h.1)).symm⟩

/-- Reflexivity of `Matroid.VicinalLe` on ground-set elements. -/
theorem VicinalLe.refl (hi : i ∈ M.E) : M.VicinalLe i i :=
  ⟨hi, hi, fun _ hS ↦ openNbhd_subset_closedNbhd M i hS⟩

/-- Transitivity of `Matroid.VicinalLe`. -/
theorem VicinalLe.trans (hab : M.VicinalLe a b) (hbc : M.VicinalLe b c) : M.VicinalLe a c := by
  rw [vicinalLe_iff_exchange] at hab hbc ⊢
  refine ⟨hab.1, hbc.2.1, fun B hB hcB haB ↦ ?_⟩
  rcases eq_or_ne b c with rfl | hbc_ne; · exact hab.2.2 B hB hcB haB
  rcases eq_or_ne a b with rfl | hab_ne; · exact hbc.2.2 B hB hcB haB
  by_cases hbB : b ∈ B
  · have hB3 := hbc.2.2 _ (hab.2.2 B hB hbB haB) (Set.mem_insert_of_mem _ ⟨hcB, hbc_ne.symm⟩)
      (by rintro (rfl | ⟨_, hnb⟩); exacts [hab_ne rfl, hnb rfl])
    have heq : insert b ((insert a (B \ {b})) \ {c}) = insert a (B \ {c}) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all
    exact heq ▸ hB3
  · have hB3 := hab.2.2 _ (hbc.2.2 B hB hcB hbB) (Set.mem_insert _ _)
      (by rintro (rfl | ⟨ha', _⟩); exacts [hab_ne rfl, haB ha'])
    rwa [Set.insert_sdiff_self_of_notMem (fun h : b ∈ B \ {c} ↦ hbB h.1)] at hB3

private lemma iso_image_singleton (e : M.Iso N) {x : α} (hx : x ∈ M.E) :
    e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; rw [e.image_def]
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congrArg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).property, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma mem_iso_image_equiv_iff (e : M.Iso N) {x : α} (hx : x ∈ M.E) {S : Set α}
    (hS : S ⊆ M.E) : (e.toEquiv ⟨x, hx⟩ : β) ∈ e.image S ↔ x ∈ S := by
  rw [← Set.singleton_subset_iff, ← iso_image_singleton e hx]
  refine ⟨fun h ↦ ?_, fun h ↦ e.image_mono (Set.singleton_subset_iff.mpr h)⟩
  have h' := e.symm.image_mono h
  rwa [e.symm_image_image (Set.singleton_subset_iff.mpr hx), e.symm_image_image hS,
    Set.singleton_subset_iff] at h'

private lemma vicinalLe_of_iso {P : Matroid α} {Q : Matroid β} (f : P.Iso Q) (u v : P.E)
    (huv : Q.VicinalLe (f.toEquiv u).val (f.toEquiv v).val) : P.VicinalLe u.val v.val := by
  rw [vicinalLe_iff_exchange] at huv ⊢
  refine ⟨u.property, v.property, fun B hB hvB huB ↦ ?_⟩
  have hBE := hB.subset_ground
  have hBaseN := huv.2.2 (f.image B) ((f.isBase_image_iff hBE).mpr hB)
    ((mem_iso_image_equiv_iff f v.property hBE).mpr hvB)
        (by rwa [mem_iso_image_equiv_iff f u.property hBE])
  have himg : f.image (insert u.val (B \ {v.val})) =
      insert (f.toEquiv u).val (f.image B \ {(f.toEquiv v).val}) := by
    rw [← Set.singleton_union, f.image_union, f.image_sdiff, iso_image_singleton f u.property,
      iso_image_singleton f v.property, Set.singleton_union]
  rwa [← f.isBase_image_iff (Set.insert_subset u.property (Set.sdiff_subset.trans hBE)), himg]

/-- A bundled matroid isomorphism preserves and reflects `Matroid.VicinalLe`. -/
theorem Iso.vicinalLe_iff (e : M.Iso N) (x y : M.E) :
    N.VicinalLe (e.toEquiv x).val (e.toEquiv y).val ↔ M.VicinalLe x.val y.val :=
  ⟨vicinalLe_of_iso e x y,
    fun h ↦ vicinalLe_of_iso e.symm (e.toEquiv x) (e.toEquiv y) (by simpa)⟩

/-- Transfer `Matroid.VicinalLe` forward along a bundled matroid isomorphism. -/
theorem VicinalLe.iso (e : M.Iso N) (h : M.VicinalLe i j) :
    N.VicinalLe (e.toEquiv ⟨i, h.ground_left⟩).val (e.toEquiv ⟨j, h.ground_right⟩).val :=
  (e.vicinalLe_iff ⟨i, h.ground_left⟩ ⟨j, h.ground_right⟩).mpr h

/-- `M` has a **total vicinal preorder** if all elements of `M.E` are `VicinalLe`-comparable. -/
def IsVicinalTotal (M : Matroid α) : Prop :=
  ∀ ⦃i j⦄, i ∈ M.E → j ∈ M.E → M.VicinalLe i j ∨ M.VicinalLe j i

theorem isVicinalTotal_def (M : Matroid α) :
    M.IsVicinalTotal = ∀ ⦃i j⦄, i ∈ M.E → j ∈ M.E → M.VicinalLe i j ∨ M.VicinalLe j i := by rfl

@[grind =] theorem isVicinalTotal_iff (M : Matroid α) :
    M.IsVicinalTotal ↔ ∀ ⦃i j⦄, i ∈ M.E → j ∈ M.E → M.VicinalLe i j ∨ M.VicinalLe j i := by rfl

private lemma isVicinalTotal_of_iso {P : Matroid α} {Q : Matroid β} (f : P.Iso Q)
    (hP : P.IsVicinalTotal) : Q.IsVicinalTotal := fun u v hu hv ↦ by
  obtain ⟨x, hx⟩ := f.toEquiv.surjective ⟨u, hu⟩; obtain ⟨y, hy⟩ := f.toEquiv.surjective ⟨v, hv⟩
  have hxu : (f.toEquiv x).val = u := congrArg Subtype.val hx
  have hyv : (f.toEquiv y).val = v := congrArg Subtype.val hy
  exact (hP x.property y.property).elim (fun h ↦ Or.inl (hxu ▸ hyv ▸ h.iso f))
    (fun h ↦ Or.inr (hxu ▸ hyv ▸ h.iso f))

/-- A bundled matroid isomorphism preserves and reflects `Matroid.IsVicinalTotal`. -/
theorem Iso.isVicinalTotal_iff (e : M.Iso N) : M.IsVicinalTotal ↔ N.IsVicinalTotal :=
  ⟨isVicinalTotal_of_iso e, isVicinalTotal_of_iso e.symm⟩

/-- Transfer `Matroid.IsVicinalTotal` forward along a bundled matroid isomorphism. -/
theorem IsVicinalTotal.iso (h : M.IsVicinalTotal) (e : M.Iso N) : N.IsVicinalTotal :=
  e.isVicinalTotal_iff.mp h

private noncomputable def vicinalSwapMap (M : Matroid α) (i j : α) (hij : M.VicinalLe i j)
    [DecidablePred fun B : Set α ↦ i ∈ B] :
    {B : Set α // M.IsBase B ∧ j ∈ B} → {B : Set α // M.IsBase B ∧ i ∈ B} :=
  fun B ↦ if hiB : i ∈ B.val then ⟨B.val, B.property.1, hiB⟩ else
    ⟨insert i (B.val \ {j}),
        (vicinalLe_iff_exchange.mp hij).2.2 B.val B.property.1 B.property.2 hiB,
      Set.mem_insert i _⟩

private lemma vicinalSwapMap_injective (M : Matroid α) (i j : α) (hij : M.VicinalLe i j)
    [DecidablePred fun B : Set α ↦ i ∈ B] : Function.Injective (vicinalSwapMap M i j hij) := by
  intro B₁ B₂ heq; have hval := congrArg Subtype.val heq; dsimp only [vicinalSwapMap] at hval
  by_cases h1 : i ∈ B₁.val <;> by_cases h2 : i ∈ B₂.val <;> simp only [h1, h2, ↓reduceDIte] at hval
  · exact Subtype.ext hval
  · exact (hval ▸ B₁.property.2 : j ∈ insert i (B₂.val \ {j})).elim (fun h ↦ absurd
      (h ▸ B₂.property.2) h2)
      fun ⟨_, hnj⟩ ↦ absurd rfl hnj
  · exact (hval.symm ▸ B₂.property.2 : j ∈ insert i (B₁.val \ {j})).elim (fun h ↦ absurd
      (h ▸ B₁.property.2) h1)
      fun ⟨_, hnj⟩ ↦ absurd rfl hnj
  · have hsdiff : B₁.val \ {j} = B₂.val \ {j} := by
      simpa [Set.insert_sdiff_self_of_notMem (fun h : i ∈ B₁.val \ {j} ↦ h1 h.1),
        Set.insert_sdiff_self_of_notMem (fun h : i ∈ B₂.val \ {j} ↦ h2 h.1)] using
        congrArg (· \ {i}) hval
    exact Subtype.ext (by simpa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem B₁.property.2,
      Set.insert_eq_of_mem B₂.property.2] using congrArg (insert j) hsdiff)

private lemma finite_setOf_isBase_mem [M.Finite] (x : α) :
    {B : Set α | M.IsBase B ∧ x ∈ B}.Finite :=
  M.ground_finite.powerset.subset fun _ hB ↦ hB.1.subset_ground

/-- Basis-degree monotonicity: if `M.VicinalLe i j` in a finite matroid, then at least as many
bases contain `i` as contain `j`. -/
theorem VicinalLe.card_bases_le [M.Finite] (hij : M.VicinalLe i j) :
    Nat.card {B : Set α | M.IsBase B ∧ j ∈ B} ≤ Nat.card {B : Set α | M.IsBase B ∧ i ∈ B} := by
  classical
  have _ : Finite {B : Set α // M.IsBase B ∧ i ∈ B} := finite_setOf_isBase_mem (M := M) i
  exact Nat.card_le_card_of_injective (vicinalSwapMap M i j hij)
    (vicinalSwapMap_injective M i j hij)

/-- `Set.ncard` form of basis-degree monotonicity for `Matroid.VicinalLe`. -/
theorem VicinalLe.ncard_bases_le [M.Finite] (hij : M.VicinalLe i j) :
    {B : Set α | M.IsBase B ∧ j ∈ B}.ncard ≤ {B : Set α | M.IsBase B ∧ i ∈ B}.ncard := by
  simpa only [Nat.card_coe_set_eq] using hij.card_bases_le

/-- If `M.VicinalLe i j` and `i`, `j` lie in equally many bases of a finite matroid `M`, then
`M.VicinalLe j i` also holds. -/
theorem VicinalLe.symm_of_card_bases_eq [M.Finite] (hij : M.VicinalLe i j)
    (heq : Nat.card {B : Set α | M.IsBase B ∧ i ∈ B} =
      Nat.card {B : Set α | M.IsBase B ∧ j ∈ B}) : M.VicinalLe j i := by
  classical
  have _ : Finite {B : Set α // M.IsBase B ∧ i ∈ B} := finite_setOf_isBase_mem (M := M) i
  have hsurj := ((vicinalSwapMap_injective M i j hij).bijective_of_nat_card_le heq.le).2
  rw [vicinalLe_iff_exchange]
  refine ⟨hij.ground_right, hij.ground_left, fun B' hB' hiB' hjB' ↦ ?_⟩
  obtain ⟨⟨B, hB, hjB⟩, hfeq⟩ := hsurj ⟨B', hB', hiB'⟩
  have hval := congrArg Subtype.val hfeq; dsimp only [vicinalSwapMap] at hval
  by_cases hiB : i ∈ B
  · simp only [hiB, ↓reduceDIte] at hval; exact absurd (hval ▸ hjB) hjB'
  · simp only [hiB, ↓reduceDIte] at hval
    have hBeq : insert j (B' \ {i}) = B := by
      rw [← hval, Set.insert_sdiff_self_of_notMem (fun h : i ∈ B \ {j} ↦ hiB h.1),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hjB]
    exact hBeq ▸ hB

/-- `Set.ncard` form of `Matroid.VicinalLe.symm_of_card_bases_eq`. -/
theorem VicinalLe.symm_of_ncard_bases_eq [M.Finite] (hij : M.VicinalLe i j)
    (heq : {B : Set α | M.IsBase B ∧ i ∈ B}.ncard = {B : Set α | M.IsBase B ∧ j ∈ B}.ncard) :
    M.VicinalLe j i :=
  hij.symm_of_card_bases_eq (by simpa only [Nat.card_coe_set_eq] using heq)

end Vicinal

end Matroid

namespace Equiv

private lemma swap_image_subset_of_iff {α : Type*} [DecidableEq α] {u v : α} {S : Set α}
    (hiff : u ∈ S ↔ v ∈ S) : Equiv.swap u v '' S ⊆ S := by
  rintro _ ⟨y, hyS, rfl⟩
  by_cases hyu : y = u; · subst hyu; simpa using hiff.mp hyS
  by_cases hyv : y = v; · subst hyv; simpa using hiff.mpr hyS
  rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]

private lemma swap_image_eq_self_of_iff {α : Type*} [DecidableEq α] {u v : α} {S : Set α}
    (hiff : u ∈ S ↔ v ∈ S) : Equiv.swap u v '' S = S :=
  Set.Subset.antisymm (swap_image_subset_of_iff hiff) fun x hxS ↦
    ⟨Equiv.swap u v x, swap_image_subset_of_iff hiff ⟨x, hxS, rfl⟩, by simp⟩

private lemma swap_image_eq_insert_sdiff {α : Type*} [DecidableEq α] {u v : α} {S : Set α}
    (hu : u ∈ S) (hv : v ∉ S) : Equiv.swap u v '' S = insert v (S \ {u}) := by
  ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hyS, hyx⟩ ↦ ?_, ?_⟩
  · by_cases hyu : y = u; · subst hyu; simp [← hyx]
    rw [Equiv.swap_apply_of_ne_of_ne hyu (fun h : y = v ↦ hv (h ▸ hyS))] at hyx
    exact Or.inr ⟨hyx ▸ hyS, hyx ▸ hyu⟩
  · rintro (hxv | ⟨hxS, hxu⟩)
    · exact ⟨u, hu, hxv ▸ Equiv.swap_apply_left u v⟩
    · exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxu (fun h : x = v ↦ hv (h ▸ hxS))⟩

/-- If `i` and `j` are vicinally equivalent, `Equiv.swap i j` preserves the bases of `M`. -/
theorem swap_isBase_iff_of_vicinalLe_and_vicinalLe {α : Type*} [DecidableEq α] {M : Matroid α}
    {i j : α} (hij : M.VicinalLe i j) (hji : M.VicinalLe j i) (B : Set α) :
    M.IsBase (Equiv.swap i j '' B) ↔ M.IsBase B := by
  have hfwd : ∀ (u v : α) (_ : M.VicinalLe u v) (_ : M.VicinalLe v u) (S : Set α),
      M.IsBase S → M.IsBase (Equiv.swap u v '' S) := fun u v huv hvu S hS ↦ by
    by_cases hiS : u ∈ S <;> by_cases hjS : v ∈ S
    · rwa [swap_image_eq_self_of_iff (iff_of_true hiS hjS)]
    · rw [swap_image_eq_insert_sdiff hiS hjS]
      exact (Matroid.vicinalLe_iff_exchange.mp hvu).2.2 S hS hiS hjS
    · rw [Equiv.swap_comm, swap_image_eq_insert_sdiff hjS hiS]
      exact (Matroid.vicinalLe_iff_exchange.mp huv).2.2 S hS hjS hiS
    · rwa [swap_image_eq_self_of_iff (iff_of_false hiS hjS)]
  refine ⟨fun h ↦ ?_, hfwd i j hij hji B⟩
  have h2 := hfwd i j hij hji (Equiv.swap i j '' B) h
  have hinvol : (fun x ↦ Equiv.swap i j (Equiv.swap i j x)) = id := funext fun x ↦ by simp
  rwa [Set.image_image, hinvol, Set.image_id] at h2

end Equiv

namespace Matroid

/-- Vicinal equivalence of `i` and `j` induces the automorphism `M.mapEquiv (swap i j) = M`. -/
theorem mapEquiv_swap_eq_of_vicinalLe {α : Type*} [DecidableEq α] {M : Matroid α} {i j : α}
    (hij : M.VicinalLe i j) (hji : M.VicinalLe j i) : M.mapEquiv (Equiv.swap i j) = M := by
  refine ext_isBase ?_ fun B _ ↦ ?_
  · rw [mapEquiv_ground_eq]
    exact Equiv.swap_image_eq_self_of_iff (iff_of_true hij.ground_left hij.ground_right)
  · rw [mapEquiv_isBase_iff, Equiv.symm_swap]
    exact Equiv.swap_isBase_iff_of_vicinalLe_and_vicinalLe hij hji B

/-- In a lower Schubert matroid `lowerSchubertMatroid T`, `i ≤ j → VicinalLe i j`. -/
theorem lowerSchubertMatroid_vicinalLe_of_le {n : ℕ} (T : Finset (Fin n)) {i j : Fin n}
    (hij : i ≤ j) : (lowerSchubertMatroid T).VicinalLe i j := by
  rw [vicinalLe_iff_exchange, lowerSchubertMatroid_ground]
  refine ⟨Set.mem_univ i, Set.mem_univ j, fun B hB hjB hiB ↦ ?_⟩
  let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
  have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
  have hcoe : insert i (B \ {j}) = ((insert i (Bf.erase j) : Finset (Fin n)) : Set (Fin n)) := by
    simp [Finset.coe_insert, Finset.coe_erase, hBf]
  rw [hcoe, lowerSchubertMatroid_isBase_coe_iff]
  exact (Finset.insert_erase_galeLe hij (Finset.mem_coe.mp (hBf.symm ▸ hjB))
    (fun h ↦ hiB (hBf ▸ Finset.mem_coe.mpr h))).trans
    ((lowerSchubertMatroid_isBase_coe_iff T Bf).mp (hBf ▸ hB))

/-- Every lower Schubert matroid has a total vicinal preorder. -/
theorem isVicinalTotal_lowerSchubertMatroid {n : ℕ} (T : Finset (Fin n)) :
    (lowerSchubertMatroid T).IsVicinalTotal := fun i j _ _ ↦
  (le_total i j).elim (fun h ↦ Or.inl (lowerSchubertMatroid_vicinalLe_of_le T h))
    (fun h ↦ Or.inr (lowerSchubertMatroid_vicinalLe_of_le T h))

/-! ### Section 4: Klivans' Theorem and Deza–Onn Characterization -/

section Klivans

variable {α : Type*} {M : Matroid α}

/-- Every finite matroid `M` with a total vicinal preorder admits a bijection `φ : M.E ≃ Fin n`
that is order-preserving with respect to `M.VicinalLe`. -/
theorem exists_vicinal_equiv [M.Finite] (htot : M.IsVicinalTotal) :
    ∃ (n : ℕ) (φ : M.E ≃ Fin n), ∀ x y : M.E, φ x ≤ φ y → M.VicinalLe x.val y.val := by
  classical
  have hft : Fintype M.E := M.ground_finite.fintype
  let n := @Fintype.card M.E hft; let ψ : M.E ≃ Fin n := @Fintype.equivFin M.E hft
  let r : M.E → M.E → Prop :=
      fun x y ↦ M.VicinalLe x.val y.val ∧ (M.VicinalLe y.val x.val → ψ x ≤ ψ y)
  have htr : IsTrans M.E r := ⟨fun _ _ _ hxy hyz ↦
    ⟨hxy.1.trans hyz.1, fun hzx ↦ (hxy.2 (hyz.1.trans hzx)).trans (hyz.2 (hzx.trans hxy.1))⟩⟩
  have hasym : Std.Antisymm r := ⟨fun _ _ hxy hyx ↦
    ψ.injective (le_antisymm (hxy.2 hyx.1) (hyx.2 hxy.1))⟩
  have htot_r : Std.Total r := ⟨fun x y ↦
    if hxy : M.VicinalLe x.val y.val then
      if hyx : M.VicinalLe y.val x.val then
        (le_total (ψ x) (ψ y)).elim (fun h ↦ Or.inl ⟨hxy, fun _ ↦ h⟩)
          (fun h ↦ Or.inr ⟨hyx, fun _ ↦ h⟩)
      else Or.inl ⟨hxy, fun h ↦ absurd h hyx⟩
    else Or.inr ⟨(htot x.property y.property).resolve_left hxy, fun h ↦ absurd h hxy⟩⟩
  let u : Finset M.E := @Finset.univ M.E hft
  let l : List M.E := @Finset.sort M.E u r (Classical.decRel r) htr hasym htot_r
  have hlen : l.length = n := by
    dsimp only [l, u, n]
    rw [@Finset.length_sort M.E u r (Classical.decRel r) htr hasym htot_r, Finset.card_univ]
  have hnodup : l.Nodup := @Finset.sort_nodup M.E u r (Classical.decRel r) htr hasym htot_r
  let e : Fin n ≃ M.E := Equiv.ofBijective (fun i : Fin n ↦ l[i.val]'(by omega))
    ⟨fun i j hij ↦ Fin.ext ((hnodup.getElem_inj_iff (i := i.val) (j := j.val)).mp hij), fun x ↦
      let ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp
        ((@Finset.mem_sort M.E u r (Classical.decRel r) htr hasym htot_r x).mpr
          (@Finset.mem_univ M.E hft x))
      ⟨⟨k, hlen.symm ▸ hk⟩, hkx⟩⟩
  refine ⟨n, e.symm, fun x y hxy ↦ (eq_or_lt_of_le hxy).elim
    (fun heq ↦ e.symm.injective heq ▸ VicinalLe.refl x.property) fun hlt ↦ ?_⟩
  have hpair := @Finset.pairwise_sort M.E u r (Classical.decRel r) htr hasym htot_r
  have hr := List.pairwise_iff_getElem.mp hpair (e.symm x).val (e.symm y).val
    (hlen.symm ▸ (e.symm x).isLt) (hlen.symm ▸ (e.symm y).isLt) (Fin.lt_def.mp hlt)
  change r (e (e.symm x)) (e (e.symm y)) at hr; simp only [Equiv.apply_symm_apply] at hr
  exact hr.1

private lemma card_eq_rank_of_isBase_fin {n : ℕ} {N : Matroid (Fin n)} {B : Finset (Fin n)}
    (hB : N.IsBase (B : Set (Fin n))) : B.card = N.rank :=
  Set.ncard_coe_finset B ▸ hB.ncard_eq_rank

private lemma exists_min_orderEmb_ne {α : Type*} [LinearOrder α] {A B : Finset α} {k : ℕ}
    (hAk : A.card = k) (hBk : B.card = k) (hne : A ≠ B) :
    ∃ i₀ : Fin k, A.orderEmbOfFin hAk i₀ ≠ B.orderEmbOfFin hBk i₀ ∧
      ∀ j : Fin k, j < i₀ → A.orderEmbOfFin hAk j = B.orderEmbOfFin hBk j := by
  have hdiff : ∃ i : Fin k, A.orderEmbOfFin hAk i ≠ B.orderEmbOfFin hBk i := by
    by_contra hall; push Not at hall; apply hne
    rw [← Finset.image_orderEmbOfFin_univ A hAk, ← Finset.image_orderEmbOfFin_univ B hBk]
    exact Finset.image_congr fun i _ ↦ hall i
  let S := Finset.univ.filter fun i : Fin k ↦ A.orderEmbOfFin hAk i ≠ B.orderEmbOfFin hBk i
  have hSne : S.Nonempty :=
    let ⟨i, hi⟩ := hdiff; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj ↦ ?_⟩
  by_contra hne'
  exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))
    (not_le_of_gt hj)

private lemma orderEmb_notMem_of_lt_prefix {α : Type*} [LinearOrder α] {A B : Finset α} {k : ℕ}
    (hAk : A.card = k) (hBk : B.card = k) {i₀ : Fin k}
    (hpref : ∀ j : Fin k, j < i₀ → A.orderEmbOfFin hAk j = B.orderEmbOfFin hBk j)
    (hlt : B.orderEmbOfFin hBk i₀ < A.orderEmbOfFin hAk i₀) :
    B.orderEmbOfFin hBk i₀ ∉ A := fun hmem ↦ by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ A hAk).symm ▸ hmem)
  rcases lt_or_ge j i₀ with hjlt | hi₀le
  · exact absurd ((hpref j hjlt).symm.trans hj) ((B.orderEmbOfFin hBk).strictMono hjlt).ne
  · exact absurd hj (lt_of_lt_of_le hlt ((A.orderEmbOfFin hAk).monotone hi₀le)).ne'

private lemma sum_val_insert_erase {n : ℕ} {B : Finset (Fin n)} {x y : Fin n}
    (hy : y ∈ B) (hx : x ∉ B) :
    (∑ z ∈ insert x (B.erase y), z.val) + y.val = (∑ z ∈ B, z.val) + x.val := by
  have h1 := Finset.sum_insert (s := B.erase y) (fun h ↦ hx (Finset.mem_of_mem_erase h))
    (f := Fin.val)
  have h2 := Finset.add_sum_erase B (fun z : Fin n ↦ z.val) hy
  omega

/-- If the bases of `N : Matroid (Fin n)` form a Gale lower set, they are closed under
`Finset.galeSup`. -/
theorem isBase_galeSup_of_isLowerSet {n : ℕ} (N : Matroid (Fin n))
    (hlow : ∀ B C : Finset (Fin n), N.IsBase (B : Set (Fin n)) → C.GaleLe B →
      N.IsBase (C : Set (Fin n)))
    {A B : Finset (Fin n)} (hA : N.IsBase (A : Set (Fin n))) (hB : N.IsBase (B : Set (Fin n))) :
    N.IsBase ((A.galeSup B : Finset (Fin n)) : Set (Fin n)) := by
  suffices h : ∀ (d : ℕ) (A B : Finset (Fin n)),
      2 * (∑ x : Fin n, x.val) - ((∑ a ∈ A, a.val) + ∑ b ∈ B, b.val) ≤ d →
      N.IsBase (A : Set (Fin n)) → N.IsBase (B : Set (Fin n)) →
      N.IsBase ((A.galeSup B : Finset (Fin n)) : Set (Fin n)) from h _ A B le_rfl hA hB
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    have step : ∀ {X Y : Finset (Fin n)} {k : ℕ} (hX : N.IsBase (X : Set (Fin n)))
        (hY : N.IsBase (Y : Set (Fin n))) (hXk : X.card = k) (hYk : Y.card = k) {i₀ : Fin k},
        2 * (∑ x : Fin n, x.val) - ((∑ a ∈ X, a.val) + ∑ b ∈ Y, b.val) ≤ d →
        (∀ j : Fin k, j < i₀ → X.orderEmbOfFin hXk j = Y.orderEmbOfFin hYk j) →
        Y.orderEmbOfFin hYk i₀ < X.orderEmbOfFin hXk i₀ →
        N.IsBase ((X.galeSup Y : Finset (Fin n)) : Set (Fin n)) :=
      fun {X Y k} hX hY hXk hYk {i₀} hd hpref hlt ↦ by
        let a := X.orderEmbOfFin hXk; let b := Y.orderEmbOfFin hYk
        have hb_notMem : b i₀ ∉ X := orderEmb_notMem_of_lt_prefix hXk hYk hpref hlt
        obtain ⟨x, hxXY, hxBase⟩ := hY.exchange hX
          ⟨Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem Y hYk i₀),
            fun h ↦ hb_notMem (Finset.mem_coe.mp h)⟩
        have hxY : x ∉ Y := fun h ↦ hxXY.2 (Finset.mem_coe.mpr h)
        obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp
          ((Finset.image_orderEmbOfFin_univ X hXk).symm ▸ Finset.mem_coe.mp hxXY.1)
        have hi₀le : i₀ ≤ j := by
          by_contra hjlt
          exact hxY (hjx ▸ (hpref j (lt_of_not_ge hjlt)) ▸ Finset.orderEmbOfFin_mem Y hYk j)
        have hbx : b i₀ < x := lt_of_lt_of_le hlt (hjx ▸ a.monotone hi₀le)
        let Y' : Finset (Fin n) := insert x (Y.erase (b i₀))
        have hY'base : N.IsBase (Y' : Set (Fin n)) :=
          (show (Y' : Set (Fin n)) = insert x ((Y : Set (Fin n)) \ {b i₀}) by
            simp [Y', Finset.coe_insert, Finset.coe_erase]) ▸ hxBase
        have hsum : (∑ z ∈ Y', z.val) + (b i₀).val = (∑ z ∈ Y, z.val) + x.val :=
          sum_val_insert_erase (Finset.orderEmbOfFin_mem Y hYk i₀) hxY
        have hbx' : (b i₀).val < x.val := hbx
        have hUX := Finset.sum_le_sum_of_subset (Finset.subset_univ X) (f := Fin.val)
        have hUY' := Finset.sum_le_sum_of_subset (Finset.subset_univ Y') (f := Fin.val)
        exact hlow (X.galeSup Y') (X.galeSup Y) (ih _ (by omega) X Y' le_rfl hX hY'base)
          ((Finset.GaleLe.refl X).galeSup_galeLe_galeSup
            (Finset.galeLe_insert_erase hbx.le (Finset.orderEmbOfFin_mem Y hYk i₀) hxY)
            (hXk.trans hYk.symm))
    intro A B hle hA hB; by_cases hAB : A = B; · subst hAB; simpa using hA
    have hcard : A.card = B.card :=
      (card_eq_rank_of_isBase_fin hA).trans (card_eq_rank_of_isBase_fin hB).symm
    obtain ⟨i₀, hi₀_mem, hpref⟩ := exists_min_orderEmb_ne rfl hcard.symm hAB
    rcases lt_or_gt_of_ne hi₀_mem with hlt | hgt
    · rw [Finset.galeSup_comm]
      exact step hB hA hcard.symm rfl (by simpa only [Nat.add_comm] using hle)
        (fun j hj ↦ (hpref j hj).symm) hlt
    · exact step hA hB rfl hcard.symm hle hpref hgt

/-- **Principal-ideal characterization**: any matroid `N : Matroid (Fin n)` with ground set
`Set.univ` whose bases form a Gale lower set equals `lowerSchubertMatroid T` for a unique `T`. -/
theorem existsUnique_lowerSchubertMatroid_of_isLowerSet {n : ℕ} (N : Matroid (Fin n))
    (hNE : N.E = Set.univ)
    (hlow : ∀ B C : Finset (Fin n), N.IsBase (B : Set (Fin n)) → C.GaleLe B →
      N.IsBase (C : Set (Fin n))) :
    ∃! T : Finset (Fin n), N = lowerSchubertMatroid T := by
  classical
  let ℬ := Finset.univ.filter fun B : Finset (Fin n) ↦ N.IsBase (B : Set (Fin n))
  have hℬ_ne : ℬ.Nonempty := let ⟨B, hB⟩ := N.exists_isBase; ⟨(Set.toFinite B).toFinset,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Set.toFinite B).coe_toFinset.symm ▸ hB⟩⟩
  have hmax : ∀ S : Finset (Finset (Fin n)), S.Nonempty → (∀ B ∈ S, N.IsBase (B : Set (Fin n))) →
      ∃ T : Finset (Fin n), N.IsBase (T : Set (Fin n)) ∧ ∀ B ∈ S, B.GaleLe T := by
    intro S hSne; induction hSne using Finset.Nonempty.cons_induction with
    | singleton B => intro hS; exact ⟨B, hS B (Finset.mem_singleton_self B), fun C hC ↦
        (Finset.mem_singleton.mp hC) ▸ Finset.GaleLe.refl B⟩
    | cons B S _ _ ih =>
      intro hS; obtain ⟨T₀, hT₀, hle⟩ := ih fun C hC ↦ hS C (Finset.mem_cons_of_mem hC)
      have hB := hS B (Finset.mem_cons_self B S)
      have hcard := (card_eq_rank_of_isBase_fin hB).trans (card_eq_rank_of_isBase_fin hT₀).symm
      refine ⟨B.galeSup T₀, isBase_galeSup_of_isLowerSet N hlow hB hT₀, fun C hC ↦
        (Finset.mem_cons.mp hC).elim (fun h ↦ by subst h; exact Finset.galeLe_galeSup_left hcard)
          (fun h ↦ (hle C h).trans (Finset.galeLe_galeSup_right hcard))⟩
  obtain ⟨T, hTbase, hTmax⟩ := hmax ℬ hℬ_ne fun B hB ↦ (Finset.mem_filter.mp hB).2
  have hNT : N = lowerSchubertMatroid T :=
    ext_isBase (by rw [hNE, lowerSchubertMatroid_ground]) fun B _ ↦ by
      let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
      have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
      rw [← hBf, lowerSchubertMatroid_isBase_coe_iff]
      exact ⟨fun h ↦ hTmax Bf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), hlow T Bf hTbase⟩
  refine ⟨T, hNT, fun T' hNT' ↦ Finset.GaleLe.antisymm
    ((lowerSchubertMatroid_isBase_coe_iff T T').mp
      ((hNT.symm.trans hNT') ▸ lowerSchubertMatroid_isBase_self T'))
    ((lowerSchubertMatroid_isBase_coe_iff T' T).mp
      ((hNT.symm.trans hNT') ▸ lowerSchubertMatroid_isBase_self T))⟩

private lemma isLowerSet_of_vicinalMono {n : ℕ} (N : Matroid (Fin n))
    (hmono : ∀ x y : Fin n, x ≤ y → N.VicinalLe x y)
    (B C : Finset (Fin n)) (hB : N.IsBase (B : Set (Fin n))) (hCB : C.GaleLe B) :
    N.IsBase (C : Set (Fin n)) := by
  suffices h : ∀ (d : ℕ) (B : Finset (Fin n)), (∑ b ∈ B, b.val) - (∑ c ∈ C, c.val) ≤ d →
      C.GaleLe B → N.IsBase (B : Set (Fin n)) → N.IsBase (C : Set (Fin n)) from
    h _ B le_rfl hCB hB
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B hle hCB hB; by_cases hCeq : C = B; · exact hCeq ▸ hB
    have hcard : C.card = B.card := hCB.card_eq
    obtain ⟨r₀, hr₀_ne, hpref⟩ := exists_min_orderEmb_ne rfl hcard.symm hCeq
    let c := C.orderEmbOfFin rfl; let b := B.orderEmbOfFin hcard.symm
    have hr₀_lt : c r₀ < b r₀ := lt_of_le_of_ne (hCB.orderEmbOfFin_le r₀) hr₀_ne
    have hc_notMem : c r₀ ∉ B :=
      orderEmb_notMem_of_lt_prefix hcard.symm rfl (fun j hj ↦ (hpref j hj).symm) hr₀_lt
    let B' : Finset (Fin n) := insert (c r₀) (B.erase (b r₀))
    have hB'base : N.IsBase (B' : Set (Fin n)) :=
      (show (B' : Set (Fin n)) = insert (c r₀) ((B : Set (Fin n)) \ {b r₀}) by
        simp [B', Finset.coe_insert, Finset.coe_erase]) ▸
      (vicinalLe_iff_exchange.mp (hmono (c r₀) (b r₀) hr₀_lt.le)).2.2 (B : Set (Fin n)) hB
        (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem B hcard.symm r₀))
        (fun h ↦ hc_notMem (Finset.mem_coe.mp h))
    have hB'card : B'.card = C.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hc_notMem (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B hcard.symm r₀)]
      have hpos := Finset.card_pos.mpr ⟨b r₀, Finset.orderEmbOfFin_mem B hcard.symm r₀⟩; omega
    let g : Fin C.card → Fin n := fun r ↦ if r = r₀ then c r₀ else b r
    have hg_strict : StrictMono g := fun r₁ r₂ hlt ↦ by
      dsimp only [g]; split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hlt.ne
      · exact lt_of_lt_of_le hr₀_lt (b.monotone (h1 ▸ hlt.le))
      · change b r₁ < c r₀; rw [← hpref r₁ (h2 ▸ hlt)]; exact c.strictMono (h2 ▸ hlt)
      · exact b.strictMono hlt
    have hg_eq : ⇑(B'.orderEmbOfFin hB'card) = g := (Finset.orderEmbOfFin_unique hB'card
      (fun r ↦ by
        dsimp only [g]; split_ifs with hr
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hr (b.injective h),
            Finset.orderEmbOfFin_mem B hcard.symm r⟩)) hg_strict).symm
    have hCB' : C.GaleLe B' :=
      (Finset.galeLe_iff_orderEmbOfFin rfl hB'card).mpr fun r ↦ by
        rw [hg_eq]; dsimp only [g]; split_ifs with hr
        exacts [hr ▸ le_rfl, hCB.orderEmbOfFin_le r]
    have hsum : (∑ x ∈ B', x.val) + (b r₀).val = (∑ x ∈ B, x.val) + (c r₀).val :=
      sum_val_insert_erase (Finset.orderEmbOfFin_mem B hcard.symm r₀) hc_notMem
    have hr₀_lt' : (c r₀).val < (b r₀).val := hr₀_lt
    have hsum_le : ∑ x ∈ C, x.val ≤ ∑ x ∈ B', x.val := by
      rw [← Finset.image_orderEmbOfFin_univ C rfl,
        Finset.sum_image (fun i _ j _ h ↦ c.injective h),
        ← Finset.image_orderEmbOfFin_univ B' hB'card,
        Finset.sum_image (fun i _ j _ h ↦ (B'.orderEmbOfFin hB'card).injective h)]
      exact Finset.sum_le_sum fun r _ ↦ Fin.le_def.mp
        ((Finset.galeLe_iff_orderEmbOfFin rfl hB'card).mp hCB' r)
    exact ih _ (lt_of_lt_of_le (by omega) hle) B' le_rfl hCB' hB'base

/-- **Unique defining basis for a compatible linear order**: any `VicinalLe`-monotone bijection
`φ : M.E ≃ Fin n` induces `M.Iso (lowerSchubertMatroid T)` for a unique `T : Finset (Fin n)`. -/
theorem existsUnique_lowerSchubertMatroid_of_vicinalMono {n : ℕ} (φ : M.E ≃ Fin n)
    (hφ : ∀ x y : M.E, φ x ≤ φ y → M.VicinalLe x.val y.val) :
    ∃! T : Finset (Fin n), ∃ e : M.Iso (lowerSchubertMatroid T),
      ∀ x : M.E, (e.toEquiv x : Fin n) = φ x := by
  let N : Matroid (Fin n) := (M.restrictSubtype M.E).mapEquiv φ
  have hNE : N.E = Set.univ := by
    rw [mapEquiv_ground_eq, restrictSubtype_ground]; exact Set.image_univ_of_surjective φ.surjective
  let f : M.E ≃ N.E :=
    { toFun := fun x ↦ ⟨φ x, hNE ▸ Set.mem_univ _⟩, invFun := fun y ↦ φ.symm y.val,
      left_inv := fun x ↦ φ.symm_apply_apply x,
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val) }
  let e₀ : M.Iso N := Iso.ofForallIndep f fun I ↦ by
    have himg : ((↑) '' (f '' I) : Set (Fin n)) = φ '' I := by
      ext a; exact ⟨by rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x, hxI, rfl⟩,
        by rintro ⟨x, hxI, rfl⟩; exact ⟨⟨φ x, hNE ▸ Set.mem_univ _⟩, ⟨x, hxI, rfl⟩, rfl⟩⟩
    rw [himg, mapEquiv_indep_iff, Equiv.symm_image_image, restrictSubtype_indep_iff]
  have hmono : ∀ a b : Fin n, a ≤ b → N.VicinalLe a b := fun a b hab ↦ by
    simpa [e₀, f] using (hφ (φ.symm a) (φ.symm b) (by simpa using hab)).iso e₀
  obtain ⟨T, hNT, hTuniq⟩ := existsUnique_lowerSchubertMatroid_of_isLowerSet N hNE
    (isLowerSet_of_vicinalMono N hmono)
  have hex : ∃ e : M.Iso N, ∀ x : M.E, (e.toEquiv x : Fin n) = φ x := ⟨e₀, fun _ ↦ rfl⟩
  rw [hNT] at hex
  refine ⟨T, hex, fun T' ⟨e', he'⟩ ↦
    hTuniq T' (ext_isBase (by rw [hNE, lowerSchubertMatroid_ground]) fun B _ ↦ ?_)⟩
  let e'' : N.Iso (lowerSchubertMatroid T') := e₀.symm.trans e'
  have himg_eq : ∀ S : Set (Fin n), e''.image S = S := fun S ↦ by
    ext a; rw [e''.image_def]; constructor
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      have h1 : (e''.toEquiv x : Fin n) = x.val :=
          (he' (φ.symm x.val)).trans (φ.apply_symm_apply x.val)
      rwa [h1]
    · intro ha; exact ⟨e''.toEquiv ⟨a, hNE ▸ Set.mem_univ _⟩,
        ⟨⟨a, hNE ▸ Set.mem_univ _⟩, ha, rfl⟩, (he' (φ.symm a)).trans (φ.apply_symm_apply a)⟩
  rw [← e''.isBase_image_iff (hNE ▸ Set.subset_univ _), himg_eq B]

/-- **Klivans' theorem**: a finite matroid is shifted iff its vicinal preorder is total. -/
theorem isShifted_iff_isVicinalTotal [M.Finite] : M.IsShifted ↔ M.IsVicinalTotal := by
  refine ⟨fun ⟨n, T, ⟨e⟩⟩ ↦ (isVicinalTotal_lowerSchubertMatroid T).iso e.symm, fun htot ↦ ?_⟩
  obtain ⟨n, φ, hφ⟩ := exists_vicinal_equiv htot
  obtain ⟨T, ⟨e, _⟩, _⟩ := existsUnique_lowerSchubertMatroid_of_vicinalMono φ hφ
  exact ⟨n, T, ⟨e⟩⟩

/-- **Vicinal totality via mutual basis exchange**: `M.IsVicinalTotal` holds iff for all bases
`B₁, B₂` and `b₁ ∈ B₁ \ B₂`, `b₂ ∈ B₂ \ B₁`, one of the two single-element swaps is a base. -/
theorem isVicinalTotal_iff_basis_exchange :
    M.IsVicinalTotal ↔ ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ → ∀ b₁ ∈ B₁ \ B₂, ∀ b₂ ∈ B₂ \ B₁,
      M.IsBase (insert b₂ (B₁ \ {b₁})) ∨ M.IsBase (insert b₁ (B₂ \ {b₂})) :=
  ⟨fun htot B₁ B₂ hB₁ hB₂ b₁ hb₁ b₂ hb₂ ↦
    (htot (hB₁.subset_ground hb₁.1) (hB₂.subset_ground hb₂.1)).elim
      (fun h12 ↦ Or.inr ((vicinalLe_iff_exchange.mp h12).2.2 B₂ hB₂ hb₂.1 hb₁.2))
      (fun h21 ↦ Or.inl ((vicinalLe_iff_exchange.mp h21).2.2 B₁ hB₁ hb₁.1 hb₂.2)),
    fun hexch i j hi hj ↦ by
      by_contra hnot; push Not at hnot; have hn1 := hnot.1; have hn2 := hnot.2
      rw [vicinalLe_iff_exchange] at hn1 hn2; push Not at hn1 hn2
      obtain ⟨B₁, hB₁, hjB₁, hiB₁, hnotB₁⟩ := hn1 hi hj
      obtain ⟨B₂, hB₂, hiB₂, hjB₂, hnotB₂⟩ := hn2 hj hi
      exact (hexch B₁ B₂ hB₁ hB₂ j ⟨hjB₁, hjB₂⟩ i ⟨hiB₂, hiB₁⟩).elim hnotB₁ hnotB₂⟩

/-- **Deza–Onn basis-exchange characterization**: a finite matroid `M` is shifted iff for all
bases `B₁, B₂` and `b₁ ∈ B₁ \ B₂`, `b₂ ∈ B₂ \ B₁`, at least one single-element swap is a base. -/
theorem isShifted_iff_basis_exchange [M.Finite] :
    M.IsShifted ↔ ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ → ∀ b₁ ∈ B₁ \ B₂, ∀ b₂ ∈ B₂ \ B₁,
      M.IsBase (insert b₂ (B₁ \ {b₁})) ∨ M.IsBase (insert b₁ (B₂ \ {b₂})) := by
  rw [isShifted_iff_isVicinalTotal, isVicinalTotal_iff_basis_exchange]

end Klivans

/-! ### Section 5: Concrete Shifted and Non-Shifted Witnesses -/

section Witnesses

/-- Concrete positive witness: `lowerSchubertMatroid ({1, 3} : Finset (Fin 4))` is shifted of
rank `2`, has `{0, 2}` as a base, and does not have `{2, 3}` as a base. -/
theorem lowerSchubertMatroid_twoFour_witness :
    let T : Finset (Fin 4) := {1, 3}
    (lowerSchubertMatroid T).IsShifted ∧ (lowerSchubertMatroid T).rank = 2 ∧
      (lowerSchubertMatroid T).IsBase ({0, 2} : Set (Fin 4)) ∧
      ¬ (lowerSchubertMatroid T).IsBase ({2, 3} : Set (Fin 4)) := by
  intro T
  refine ⟨isShifted_lowerSchubertMatroid T, by rw [lowerSchubertMatroid_rank]; decide, ?_, ?_⟩
  · rw [show ({0, 2} : Set (Fin 4)) = (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) by simp,
      lowerSchubertMatroid_isBase_coe_iff, Finset.galeLe_iff_card_filter_le]
    refine ⟨by decide, fun x ↦ ?_⟩; fin_cases x <;> decide
  · rw [show ({2, 3} : Set (Fin 4)) = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp,
      lowerSchubertMatroid_isBase_coe_iff, Finset.galeLe_iff_card_filter_le]
    intro ⟨_, h⟩; exact absurd (h 1) (by decide)

/-- Concrete non-shifted matroid `U_{1,2} ⊕ U_{1,2}` realized on `Fin 4` as the disjoint sum of
`unifOn {0, 1} 1` and `unifOn {2, 3} 1`. -/
def u12DisjointSum : Matroid (Fin 4) :=
  (unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1) (by
    rw [unifOn_ground, unifOn_ground, Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩; fin_cases x <;> simp at hx1 hx2)

/-- Ground set of `Matroid.u12DisjointSum`. -/
@[simp] theorem u12DisjointSum_ground : u12DisjointSum.E = Set.univ := by
  rw [u12DisjointSum, disjointSum_ground_eq, unifOn_ground, unifOn_ground]
  ext x; fin_cases x <;> simp

/-- Rank of `Matroid.u12DisjointSum`. -/
@[simp] theorem u12DisjointSum_rank : u12DisjointSum.rank = 2 := by
  have hrk : u12DisjointSum.eRank = 2 := by
    rw [u12DisjointSum, disjointSum_eRank, unifOn_eRank_eq, unifOn_eRank_eq,
      Set.encard_pair (by decide), Set.encard_pair (by decide)]; norm_num
  rw [rank_def, hrk]; rfl

/-- Base characterization of `Matroid.u12DisjointSum`. -/
theorem u12DisjointSum_isBase_iff (B : Set (Fin 4)) :
    u12DisjointSum.IsBase B ↔ (B ∩ {0, 1}).ncard = 1 ∧ (B ∩ {2, 3}).ncard = 1 := by
  rw [u12DisjointSum, disjointSum_isBase_iff, unifOn_ground, unifOn_ground,
    unifOn_isBase_iff_of_le (by rw [Set.encard_pair (by decide)]; norm_num),
    unifOn_isBase_iff_of_le (by rw [Set.encard_pair (by decide)]; norm_num),
    show ({0, 1} : Set (Fin 4)) ∪ {2, 3} = Set.univ by ext x; fin_cases x <;> simp,
    and_iff_left (Set.subset_univ B), ← (Set.toFinite (B ∩ {0, 1})).cast_ncard_eq,
    ← (Set.toFinite (B ∩ {2, 3})).cast_ncard_eq]
  simp only [Set.inter_subset_right, true_and, Nat.cast_inj]

/-- `Matroid.u12DisjointSum` is not shifted. -/
theorem not_isShifted_u12DisjointSum : ¬ u12DisjointSum.IsShifted := by
  intro hsh; rw [isShifted_iff_basis_exchange] at hsh
  have hb : ∀ (a b S₁ S₂ : Fin 4), ({a, b} : Set (Fin 4)) ∩ {0, 1} = {S₁} →
      ({a, b} : Set (Fin 4)) ∩ {2, 3} = {S₂} → u12DisjointSum.IsBase {a, b} :=
    fun a b S₁ S₂ h1 h2 ↦ (u12DisjointSum_isBase_iff _).mpr
      ⟨by rw [h1, Set.ncard_singleton], by rw [h2, Set.ncard_singleton]⟩
  have hex := hsh {0, 2} {1, 3}
    (hb 0 2 0 2 (by ext x; fin_cases x <;> simp) (by ext x; fin_cases x <;> simp))
    (hb 1 3 1 3 (by ext x; fin_cases x <;> simp) (by ext x; fin_cases x <;> simp))
    2 (by simp) 1 (by simp)
  rw [show insert (1 : Fin 4) (({0, 2} : Set (Fin 4)) \ {2}) = {0, 1} by
        ext x; fin_cases x <;> simp,
    show insert (2 : Fin 4) (({1, 3} : Set (Fin 4)) \ {1}) = {2, 3} by
      ext x; fin_cases x <;> simp,
    u12DisjointSum_isBase_iff, u12DisjointSum_isBase_iff, Set.inter_self, Set.inter_self,
    Set.ncard_pair (by decide), Set.ncard_pair (by decide)] at hex
  exact hex.elim (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.2 (by decide))

private lemma ncard_preimage_inj_fin2 {p : Fin 2 → Fin 4} (hp : Function.Injective p)
    {S : Set (Fin 4)} (hS : Set.range p = S) (B : Set (Fin 4)) :
    (p ⁻¹' B).ncard = (B ∩ S).ncard := by
  rw [← Set.ncard_image_of_injective (p ⁻¹' B) hp, Set.image_preimage_eq_inter_range, hS]

/-- Bundled isomorphism between `Matroid.u12DisjointSum` and `(unif 1 2).sum (unif 1 2)`. -/
def u12DisjointSumIsoSum : u12DisjointSum.Iso ((unif 1 2).sum (unif 1 2)) :=
  let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
  let f : u12DisjointSum.E ≃ ((unif 1 2).sum (unif 1 2)).E :=
    { toFun := fun x ↦ ⟨e4.symm x.val,
          by rw [sum_ground, unif_ground]; rcases e4.symm x.val with a | b <;> simp⟩
      invFun := fun y ↦ ⟨e4 y.val, by simp⟩
      left_inv := fun x ↦ Subtype.ext (e4.apply_symm_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e4.symm_apply_apply y.val) }
  { toEquiv := f, mapEquiv_restrictSubtype' := ext_isBase (by simp) fun J _ ↦ by
      have hbase : ∀ B : Set u12DisjointSum.E, u12DisjointSum.IsBase ((↑) '' B) ↔
          ((unif 1 2).sum (unif 1 2)).IsBase ((↑) '' (f '' B)) := fun B ↦ by
        have himg : ((↑) '' (f '' B) : Set (Fin 2 ⊕ Fin 2)) =
            e4.symm '' ((↑) '' B : Set (Fin 4)) := by
          ext y; exact ⟨by rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hxB, rfl⟩, rfl⟩,
            by rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩; exact ⟨f x, ⟨x, hxB, rfl⟩, rfl⟩⟩
        have h12 : (1 : ℕ∞) ≤ (Set.univ : Set (Fin 2)).encard := by simp
        rw [himg, u12DisjointSum_isBase_iff, sum_isBase_iff, unif_def,
          unifOn_isBase_iff_of_le h12, unifOn_isBase_iff_of_le h12,
          and_iff_right (Set.subset_univ _), and_iff_right (Set.subset_univ _),
          ← (Set.toFinite (Sum.inl ⁻¹' (e4.symm '' ((↑) '' B : Set (Fin 4))))).cast_ncard_eq,
          ← (Set.toFinite (Sum.inr ⁻¹' (e4.symm '' ((↑) '' B : Set (Fin 4))))).cast_ncard_eq,
          show Sum.inl ⁻¹' (e4.symm '' ((↑) '' B : Set (Fin 4))) =
              (fun a : Fin 2 ↦ e4 (Sum.inl a)) ⁻¹' ((↑) '' B : Set (Fin 4)) by ext a; simp,
          show Sum.inr ⁻¹' (e4.symm '' ((↑) '' B : Set (Fin 4))) =
              (fun b : Fin 2 ↦ e4 (Sum.inr b)) ⁻¹' ((↑) '' B : Set (Fin 4)) by ext b; simp,
          ncard_preimage_inj_fin2 (fun _ _ h ↦ Sum.inl.inj (e4.injective h))
            (by ext x; fin_cases x <;> simp [e4, finSumFinEquiv] : _ = ({0, 1} : Set (Fin 4))) _,
          ncard_preimage_inj_fin2 (fun _ _ h ↦ Sum.inr.inj (e4.injective h))
            (by ext x; fin_cases x <;> simp [e4, finSumFinEquiv] : _ = ({2, 3} : Set (Fin 4))) _]
        simp only [Nat.cast_inj]
      rw [mapEquiv_isBase_iff, restrictSubtype_ground_isBase_iff,
        restrictSubtype_ground_isBase_iff, hbase (f.symm '' J), f.image_symm_image] }

/-- The direct sum `(unif 1 2).sum (unif 1 2)` is not shifted. -/
theorem not_isShifted_unif_sum_unif : ¬ ((unif 1 2).sum (unif 1 2)).IsShifted := by
  rw [← u12DisjointSumIsoSum.isShifted_iff]; exact not_isShifted_u12DisjointSum

end Witnesses

end Matroid
