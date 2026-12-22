module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Necklace
public import Mathlib.Data.List.Rotate

import Mathlib.Data.Fintype.Prod

/-!
# Cyclic Complexity of Infinite Words

This module defines the length-`n` cyclic factor language `InfiniteWord.cyclicFactorLanguage` and
cyclic complexity `InfiniteWord.cyclicComplexity` of a right-infinite word `w : ℕ → α` as the
necklace quotient image of its length-`n` contiguous factors in `Necklace α n`, proving the basic
quotient/rotation bridges, comparison inequalities against subword complexity and Burnside–Moreau
bounds, finite-window/periodic evaluation formulas, the Cassaigne–Fici–Sciortino–Zamboni strict
periodicity theorem `cyclicComplexity w n = 1 ↔ ∀ i, w (i + n) = w i`, and non-monotonicity and
sharpness witnesses.

## Main declarations

* `List.exists_rotate_eq_iff_exists_append`, `List.rotate_ofFn_wordRotate`,
  `List.rotate_ofFn_eq_ofFn_iff`: equivalence between left list rotations and conjugate
  factorizations and compatibility with `wordRotate`.
* `Necklace.mk_eq_mk_iff_exists_rotate_ofFn`, `Necklace.mk_eq_mk_iff_exists_append_ofFn`,
  `Necklace.mk_eq_mk_iff_isRotated_ofFn`, `Necklace.map`, `Necklace.map_mk`, `Necklace.map_id`,
  `Necklace.map_comp`, `Necklace.map_injective`: list-rotation characterizations of necklace
  equality and functoriality of `Necklace` under alphabet maps.
* `InfiniteWord.tupleSlice`, `InfiniteWord.necklaceOfList`, `InfiniteWord.cyclicFactorLanguage`,
  `InfiniteWord.cyclicComplexity`, `InfiniteWord.cyclicComplexity_zero`,
  `InfiniteWord.cyclicComplexity_one`, `InfiniteWord.cyclicComplexity_pos`: tuple slices,
  necklace projections of fixed-length lists, cyclic factor languages, and cyclic complexity.
* `InfiniteWord.cyclicComplexity_le_oneSidedComplexity`,
  `InfiniteWord.oneSidedComplexity_le_mul_cyclicComplexity`,
  `InfiniteWord.cyclicComplexity_le_card_necklace`,
  `InfiniteWord.mul_cyclicComplexity_le_sum_totient_pow`, `InfiniteWord.cyclicFactorLanguage_comp`,
  `InfiniteWord.cyclicComplexity_comp_of_injective`: subword-complexity sandwich, Moreau–MacMahon
  upper bound, and alphabet functoriality.
* `InfiniteWord.cyclicFactorLanguage_eq_image_range_of_subset`,
  `InfiniteWord.cyclicComplexity_eq_ncard_range_of_subset`,
  `InfiniteWord.oneSidedLanguageOfLength_subset_of_periodic`,
  `InfiniteWord.cyclicComplexity_eq_ncard_range_of_periodic`: bounded-window and periodic formulas.
* `InfiniteWord.infSlice_eq_cons`, `InfiniteWord.infSlice_succ_eq_append`,
  `InfiniteWord.cyclicComplexity_eq_one_iff`,
  `InfiniteWord.isPeriodicOneSided_iff_exists_cyclicComplexity_eq_one`: the
  Cassaigne–Fici–Sciortino–Zamboni strict periodicity characterization.
* `InfiniteWord.altBinaryWord`, `InfiniteWord.impulseBinaryWord`: binary witnesses for
  non-monotonicity, linear-factor sharpness, and separation of strict vs eventual periodicity.

## References

* Jeffrey Shallit, *Proof of a conjecture of Krawchuk and Rampersad*, arXiv:2301.11473 (2023)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### List rotations, conjugate factorizations, and necklace classes -/

namespace List

/-- Two lists differ by a left cyclic rotation `List.rotate` if and only if they are conjugate
factorizations `u = x ++ y` and `v = y ++ x`. -/
theorem exists_rotate_eq_iff_exists_append {α : Type*} (u v : List α) :
    (∃ k : ℕ, u.rotate k = v) ↔ ∃ x y : List α, u = x ++ y ∧ v = y ++ x := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨u.take (k % u.length), u.drop (k % u.length),
      (List.take_append_drop _ _).symm, List.rotate_eq_drop_append_take_mod⟩
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨x.length, List.rotate_append_length_eq x y⟩

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Left cyclic rotation by `k` steps of `List.ofFn (wordRotate n k v)` recovers `List.ofFn v`. -/
theorem rotate_ofFn_wordRotate {α : Type*} (n k : ℕ) (v : Fin n → α) :
    (List.ofFn (wordRotate n k v)).rotate k = List.ofFn v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim v Fin.elim0]
  have : NeZero n := ⟨hn.ne'⟩
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  have hj : j < n := by simpa using hj₂
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn, wordRotate_apply]
  simp only [List.length_ofFn]
  congr 1
  apply ((TauCeti.cyclicShiftPerm n) ^ k).symm_apply_eq.mpr
  ext
  exact (cyclicShiftPerm_pow_apply_val k ⟨j, hj⟩).symm

/-- `List.rotate` on `List.ofFn u` equals `List.ofFn v` if and only if `wordRotate n k v = u`. -/
theorem rotate_ofFn_eq_ofFn_iff {α : Type*} {n : ℕ} (k : ℕ) (u v : Fin n → α) :
    (List.ofFn u).rotate k = List.ofFn v ↔ wordRotate n k v = u := by
  constructor
  · intro h
    rw [← rotate_ofFn_wordRotate n k v] at h
    exact (List.ofFn_injective (List.rotate_injective k h)).symm
  · intro h
    subst h
    exact rotate_ofFn_wordRotate n k v

end List

namespace Necklace

/-- Two tuples `u, v : Fin n → α` determine the same necklace if and only if `List.ofFn v` is a
left cyclic list rotation of `List.ofFn u`. -/
theorem mk_eq_mk_iff_exists_rotate_ofFn {α : Type*} {n : ℕ} (u v : Fin n → α) :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, (List.ofFn u).rotate k = List.ofFn v := by
  rw [eq_comm, Necklace.mk_eq_mk_iff]
  refine exists_congr fun k ↦ ?_
  exact (List.rotate_ofFn_eq_ofFn_iff k u v).symm

/-- Two tuples `u, v : Fin n → α` determine the same necklace if and only if `List.ofFn u` and
`List.ofFn v` are conjugate factorizations `x ++ y` and `y ++ x`. -/
theorem mk_eq_mk_iff_exists_append_ofFn {α : Type*} {n : ℕ} (u v : Fin n → α) :
    Necklace.mk u = Necklace.mk v ↔
      ∃ x y : List α, List.ofFn u = x ++ y ∧ List.ofFn v = y ++ x :=
  (mk_eq_mk_iff_exists_rotate_ofFn u v).trans (List.exists_rotate_eq_iff_exists_append _ _)

/-- Two tuples `u, v : Fin n → α` determine the same necklace if and only if
`List.ofFn u ~r List.ofFn v`. -/
theorem mk_eq_mk_iff_isRotated_ofFn {α : Type*} {n : ℕ} (u v : Fin n → α) :
    Necklace.mk u = Necklace.mk v ↔ List.ofFn u ~r List.ofFn v := by
  rw [mk_eq_mk_iff_exists_rotate_ofFn, List.isRotated_iff_mod]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Nat.le_refl _, by simp⟩
    · refine ⟨k % (List.ofFn u).length, Nat.le_of_lt (Nat.mod_lt _ (by simpa using hn)), ?_⟩
      rwa [List.rotate_mod]
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- Functorial action of an alphabet map `f : α → β` on `n`-bead necklaces. -/
def map {α β : Type*} {n : ℕ} (f : α → β) : Necklace α n → Necklace β n :=
  Quotient.lift (fun v ↦ Necklace.mk (f ∘ v)) fun _ _ huv ↦ by
    obtain ⟨k, hk⟩ := necklaceSetoid_rel_iff.mp huv
    apply Quotient.sound
    refine ⟨k, funext fun i ↦ ?_⟩
    rw [← hk]
    simp [wordRotate_apply]

/-- Defining equation for `Necklace.map`. -/
theorem map_def {α β : Type*} {n : ℕ} (f : α → β) (q : Necklace α n) :
    Necklace.map f q =
      Quotient.lift (fun v ↦ Necklace.mk (f ∘ v))
        (fun _ _ huv ↦ by
          obtain ⟨k, hk⟩ := necklaceSetoid_rel_iff.mp huv
          apply Quotient.sound
          refine ⟨k, funext fun i ↦ ?_⟩
          rw [← hk]
          simp [wordRotate_apply]) q := by
  rfl

/-- Evaluation of `Necklace.map f` on a necklace class `Necklace.mk v`. -/
@[simp, grind =]
theorem map_mk {α β : Type*} {n : ℕ} (f : α → β) (v : Fin n → α) :
    Necklace.map f (Necklace.mk v) = Necklace.mk (f ∘ v) := by
  rfl

/-- `Necklace.map id` is the identity on `Necklace α n`. -/
@[simp]
theorem map_id {α : Type*} {n : ℕ} : Necklace.map (id : α → α) (n := n) = id := by
  ext q
  induction q using Quotient.ind with
  | _ v => rfl

/-- Composition compatibility of `Necklace.map`. -/
theorem map_comp {α β γ : Type*} {n : ℕ} (g : β → γ) (f : α → β) (q : Necklace α n) :
    Necklace.map (g ∘ f) q = Necklace.map g (Necklace.map f q) := by
  induction q using Quotient.ind with
  | _ v => rfl

/-- If `f : α → β` is injective, then `Necklace.map f : Necklace α n → Necklace β n` is
injective. -/
theorem map_injective {α β : Type*} {n : ℕ} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Necklace.map f (n := n)) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.ind with
  | _ u =>
    induction q₂ using Quotient.ind with
    | _ v =>
      change Necklace.map f (Necklace.mk u) = Necklace.map f (Necklace.mk v) at hq
      change Necklace.mk u = Necklace.mk v
      simp only [map_mk, Necklace.mk_eq_mk_iff] at hq
      rw [Necklace.mk_eq_mk_iff]
      obtain ⟨k, hk⟩ := hq
      refine ⟨k, funext fun i ↦ hf ?_⟩
      simpa [wordRotate_apply] using congrFun hk i

end Necklace

/-! ### Cyclic factor languages and cyclic complexity -/

namespace InfiniteWord

section CyclicComplexityDefs

variable {α : Type*}

/-- The length-`n` tuple slice `Fin n → α` of a right-infinite word `w : ℕ → α` starting at `i`. -/
def tupleSlice (w : ℕ → α) (i n : ℕ) : Fin n → α :=
  fun k ↦ w (i + k.val)

/-- Defining equation for `tupleSlice`. -/
theorem tupleSlice_def (w : ℕ → α) (i n : ℕ) : tupleSlice w i n = fun k ↦ w (i + k.val) := by
  rfl

/-- Coordinate evaluation of `tupleSlice`. -/
@[simp, grind =]
theorem tupleSlice_apply (w : ℕ → α) (i n : ℕ) (k : Fin n) :
    tupleSlice w i n k = w (i + k.val) := by
  rfl

/-- At length `0`, `tupleSlice w i 0` is `Fin.elim0`. -/
@[simp]
theorem tupleSlice_zero (w : ℕ → α) (i : ℕ) : tupleSlice w i 0 = Fin.elim0 :=
  Subsingleton.elim _ _

/-- Postcomposing `w` with `f` commutes with `tupleSlice`. -/
@[simp]
theorem tupleSlice_comp {β : Type*} (f : α → β) (w : ℕ → α) (i n : ℕ) :
    tupleSlice (f ∘ w) i n = f ∘ tupleSlice w i n := by
  rfl

/-- The list conversion of `tupleSlice w i n` equals `infSlice w i n`. -/
@[simp]
theorem ofFn_tupleSlice (w : ℕ → α) (i n : ℕ) :
    List.ofFn (tupleSlice w i n) = infSlice w i n := by
  rfl

/-- Projection of a finite list `u : List α` of length `hu : u.length = n` to `Necklace α n`. -/
def necklaceOfList {n : ℕ} (u : List α) (hu : u.length = n) : Necklace α n :=
  Necklace.mk (fun k : Fin n ↦ u[k.val]'(hu.symm ▸ k.isLt))

/-- Defining equation for `necklaceOfList`. -/
theorem necklaceOfList_def {n : ℕ} (u : List α) (hu : u.length = n) :
    necklaceOfList u hu = Necklace.mk (fun k : Fin n ↦ u[k.val]'(hu.symm ▸ k.isLt)) := by
  rfl

/-- `necklaceOfList` on `List.ofFn v` recovers `Necklace.mk v`. -/
@[simp]
theorem necklaceOfList_ofFn {n : ℕ} (v : Fin n → α) (hv : (List.ofFn v).length = n) :
    necklaceOfList (List.ofFn v) hv = Necklace.mk v := by
  rw [necklaceOfList_def]
  refine congrArg Necklace.mk (funext fun k ↦ ?_)
  simp [List.getElem_ofFn]

/-- `necklaceOfList` on `infSlice w i n` equals `Necklace.mk (tupleSlice w i n)`. -/
@[simp]
theorem necklaceOfList_infSlice (w : ℕ → α) (i n : ℕ) (h : (infSlice w i n).length = n) :
    necklaceOfList (infSlice w i n) h = Necklace.mk (tupleSlice w i n) := by
  rw [necklaceOfList_def]
  refine congrArg Necklace.mk (funext fun k ↦ ?_)
  simp [getElem_infSlice, tupleSlice_apply]

/-- Equality of `necklaceOfList` images is equivalent to existence of a left cyclic list
rotation. -/
theorem necklaceOfList_eq_iff_exists_rotate {n : ℕ} {u v : List α} (hu : u.length = n)
    (hv : v.length = n) :
    necklaceOfList u hu = necklaceOfList v hv ↔ ∃ k : ℕ, u.rotate k = v := by
  let tu : Fin n → α := fun k ↦ u[k.val]'(hu.symm ▸ k.isLt)
  let tv : Fin n → α := fun k ↦ v[k.val]'(hv.symm ▸ k.isLt)
  have htu : List.ofFn tu = u := List.ext_getElem (by simp [hu]) fun j _ _ ↦ by
    simp [tu, List.getElem_ofFn]
  have htv : List.ofFn tv = v := List.ext_getElem (by simp [hv]) fun j _ _ ↦ by
    simp [tv, List.getElem_ofFn]
  rw [necklaceOfList_def, necklaceOfList_def]
  change Necklace.mk tu = Necklace.mk tv ↔ _
  rw [Necklace.mk_eq_mk_iff_exists_rotate_ofFn, htu, htv]

/-- Equality of `necklaceOfList` images is equivalent to conjugate factorization `u = x ++ y` and
`v = y ++ x`. -/
theorem necklaceOfList_eq_iff_exists_append {n : ℕ} {u v : List α} (hu : u.length = n)
    (hv : v.length = n) :
    necklaceOfList u hu = necklaceOfList v hv ↔
      ∃ x y : List α, u = x ++ y ∧ v = y ++ x :=
  (necklaceOfList_eq_iff_exists_rotate hu hv).trans (List.exists_rotate_eq_iff_exists_append u v)

/-- Equality of `necklaceOfList` images is equivalent to `u ~r v`. -/
theorem necklaceOfList_eq_iff_isRotated {n : ℕ} {u v : List α} (hu : u.length = n)
    (hv : v.length = n) :
    necklaceOfList u hu = necklaceOfList v hv ↔ u ~r v := by
  let tu : Fin n → α := fun k ↦ u[k.val]'(hu.symm ▸ k.isLt)
  let tv : Fin n → α := fun k ↦ v[k.val]'(hv.symm ▸ k.isLt)
  have htu : List.ofFn tu = u := List.ext_getElem (by simp [hu]) fun j _ _ ↦ by
    simp [tu, List.getElem_ofFn]
  have htv : List.ofFn tv = v := List.ext_getElem (by simp [hv]) fun j _ _ ↦ by
    simp [tv, List.getElem_ofFn]
  rw [necklaceOfList_def, necklaceOfList_def]
  change Necklace.mk tu = Necklace.mk tv ↔ _
  rw [Necklace.mk_eq_mk_iff_isRotated_ofFn, htu, htv]

/-- The length-`n` cyclic factor language `C_n(w) ⊆ Necklace α n` of a right-infinite word
`w : ℕ → α`. -/
def cyclicFactorLanguage (w : ℕ → α) (n : ℕ) : Set (Necklace α n) :=
  {q | ∃ i : ℕ, Necklace.mk (tupleSlice w i n) = q}

/-- Defining equation for `cyclicFactorLanguage`. -/
theorem cyclicFactorLanguage_def (w : ℕ → α) (n : ℕ) :
    cyclicFactorLanguage w n = {q | ∃ i : ℕ, Necklace.mk (tupleSlice w i n) = q} := by
  rfl

/-- Membership characterization for `cyclicFactorLanguage`. -/
@[simp, grind =]
theorem mem_cyclicFactorLanguage_iff {w : ℕ → α} {n : ℕ} {q : Necklace α n} :
    q ∈ cyclicFactorLanguage w n ↔ ∃ i : ℕ, Necklace.mk (tupleSlice w i n) = q := by
  rfl

/-- The cyclic factor language `cyclicFactorLanguage w n` is always nonempty. -/
theorem cyclicFactorLanguage_nonempty (w : ℕ → α) (n : ℕ) :
    (cyclicFactorLanguage w n).Nonempty :=
  ⟨Necklace.mk (tupleSlice w 0 n), 0, rfl⟩

/-- `cyclicFactorLanguage w n` equals the `necklaceOfList` image of `oneSidedLanguageOfLength w n`.
-/
theorem cyclicFactorLanguage_eq_image_oneSidedLanguageOfLength (w : ℕ → α) (n : ℕ) :
    cyclicFactorLanguage w n =
      {q | ∃ (u : List α) (hu : u ∈ oneSidedLanguageOfLength w n),
        necklaceOfList u (length_eq_of_mem_oneSidedLanguageOfLength hu) = q} := by
  ext q
  simp only [mem_cyclicFactorLanguage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨infSlice w i n, ⟨i, rfl⟩, necklaceOfList_infSlice w i n _⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, rfl⟩ := hu
    exact ⟨i, (necklaceOfList_infSlice w i n _).symm⟩

/-- At length `0`, `cyclicFactorLanguage w 0` is the singleton `{Necklace.mk Fin.elim0}`. -/
@[simp]
theorem cyclicFactorLanguage_zero (w : ℕ → α) :
    cyclicFactorLanguage w 0 = {Necklace.mk Fin.elim0} := by
  ext q
  simp [Subsingleton.elim q (Necklace.mk Fin.elim0)]

/-- Over any finite alphabet `α`, `cyclicFactorLanguage w n` is finite. -/
theorem cyclicFactorLanguage_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (cyclicFactorLanguage w n).Finite := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact Set.toFinite _

/-- The **cyclic complexity** `c_w(n)` of a right-infinite word `w : ℕ → α`, defined as
`(cyclicFactorLanguage w n).ncard` (returning `0` if `cyclicFactorLanguage w n` is infinite). -/
noncomputable def cyclicComplexity (w : ℕ → α) (n : ℕ) : ℕ :=
  (cyclicFactorLanguage w n).ncard

/-- Defining equation for `cyclicComplexity`. -/
theorem cyclicComplexity_def (w : ℕ → α) (n : ℕ) :
    cyclicComplexity w n = (cyclicFactorLanguage w n).ncard := by
  rfl

/-- Cyclic complexity at length `0` is `1`. -/
@[simp]
theorem cyclicComplexity_zero (w : ℕ → α) : cyclicComplexity w 0 = 1 := by
  rw [cyclicComplexity_def, cyclicFactorLanguage_zero, Set.ncard_singleton]

/-- Cyclic complexity at length `1` equals subword complexity at length `1` over any alphabet. -/
theorem cyclicComplexity_one (w : ℕ → α) :
    cyclicComplexity w 1 = oneSidedComplexity w 1 := by
  let ι : Necklace α 1 → List α := fun q ↦ [Necklace.equivOne α q]
  have hι : Function.Injective ι := by
    intro q₁ q₂ h
    exact (Necklace.equivOne α).injective (List.singleton_inj.mp h)
  have him : ι '' cyclicFactorLanguage w 1 = oneSidedLanguageOfLength w 1 := by
    ext u
    simp only [Set.mem_image, mem_cyclicFactorLanguage_iff, mem_oneSidedLanguageOfLength_iff,
      infSlice_one]
    constructor
    · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Necklace.mk (tupleSlice w i 1), ⟨i, rfl⟩, rfl⟩
  rw [cyclicComplexity_def, oneSidedComplexity_def, ← him, Set.ncard_image_of_injective _ hι]

/-- Cyclic complexity is strictly positive over any finite alphabet. -/
theorem cyclicComplexity_pos [Finite α] (w : ℕ → α) (n : ℕ) :
    0 < cyclicComplexity w n :=
  (Set.ncard_pos (cyclicFactorLanguage_finite w n)).mpr (cyclicFactorLanguage_nonempty w n)

end CyclicComplexityDefs

/-! ### Comparison bounds, functoriality, and bounded-window formulas -/

section BoundsAndWindows

variable {α : Type*}

/-- Over any finite alphabet, cyclic complexity is at most subword complexity: `c_w(n) ≤ p_w(n)`. -/
theorem cyclicComplexity_le_oneSidedComplexity [Finite α] (w : ℕ → α) (n : ℕ) :
    cyclicComplexity w n ≤ oneSidedComplexity w n := by
  classical
  let π : List α → Necklace α n := fun u ↦
    if h : u.length = n then necklaceOfList u h else Necklace.mk (tupleSlice w 0 n)
  have him : cyclicFactorLanguage w n = π '' oneSidedLanguageOfLength w n := by
    ext q
    simp only [Set.mem_image, mem_cyclicFactorLanguage_iff, mem_oneSidedLanguageOfLength_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨infSlice w i n, ⟨i, rfl⟩, ?_⟩
      simp [π, length_infSlice]
    · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      simp [π, length_infSlice]
  rw [cyclicComplexity_def, oneSidedComplexity_def, him]
  exact Set.ncard_image_le (oneSidedLanguageOfLength_finite w n)

/-- Over any finite alphabet and `n ≥ 1`, `p_w(n) ≤ n * c_w(n)`. -/
theorem oneSidedComplexity_le_mul_cyclicComplexity [Finite α] (w : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) : oneSidedComplexity w n ≤ n * cyclicComplexity w n := by
  classical
  let s : Finset (Necklace α n) := (cyclicFactorLanguage_finite w n).toFinset
  let rep : Necklace α n → List α := fun q ↦
    if h : q ∈ cyclicFactorLanguage w n then infSlice w h.choose n else []
  have hrep_len : ∀ q ∈ s, (rep q).length = n := fun q hq ↦ by
    have hmem : q ∈ cyclicFactorLanguage w n := (Set.Finite.mem_toFinset _).mp hq
    simp only [rep, hmem, ↓reduceDIte, length_infSlice]
  have hrep_mk : ∀ q (hq : q ∈ s), necklaceOfList (rep q) (hrep_len q hq) = q := fun q hq ↦ by
    have hmem : q ∈ cyclicFactorLanguage w n := (Set.Finite.mem_toFinset _).mp hq
    have hrep_eq : rep q = infSlice w hmem.choose n := by simp only [rep, hmem, ↓reduceDIte]
    have hlen' : (infSlice w hmem.choose n).length = n := length_infSlice w hmem.choose n
    calc
      necklaceOfList (rep q) (hrep_len q hq)
          = necklaceOfList (infSlice w hmem.choose n) hlen' := by
            congr 1
      _ = Necklace.mk (tupleSlice w hmem.choose n) := necklaceOfList_infSlice w hmem.choose n hlen'
      _ = q := hmem.choose_spec
  let Φ : ℕ × Necklace α n → List α := fun p ↦ (rep p.2).rotate p.1
  have hsub : oneSidedLanguageOfLength w n ⊆ ↑((Finset.range n ×ˢ s).image Φ) := by
    rintro u ⟨j, rfl⟩
    let q : Necklace α n := Necklace.mk (tupleSlice w j n)
    have hqs : q ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨j, rfl⟩
    have hnk : necklaceOfList (rep q) (hrep_len q hqs) =
        necklaceOfList (infSlice w j n) (length_infSlice w j n) := by
      rw [hrep_mk q hqs, necklaceOfList_infSlice]
    obtain ⟨m, hm⟩ := (necklaceOfList_eq_iff_exists_rotate (hrep_len q hqs)
      (length_infSlice w j n)).mp hnk
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m % n, q), ?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hn), hqs⟩
    · dsimp [Φ]
      rwa [← List.rotate_mod (rep q) m, hrep_len q hqs] at hm
  calc
    oneSidedComplexity w n = (oneSidedLanguageOfLength w n).ncard := rfl
    _ ≤ (↑((Finset.range n ×ˢ s).image Φ) : Set (List α)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range n ×ˢ s).image Φ).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range n ×ˢ s).card := Finset.card_image_le
    _ = n * s.card := by rw [Finset.card_product, Finset.card_range]
    _ = n * cyclicComplexity w n := by
      rw [cyclicComplexity_def, Set.ncard_eq_toFinset_card _ (cyclicFactorLanguage_finite w n)]

/-- Cyclic complexity at length `n` is bounded by the total number of `n`-bead necklaces over `α`.
-/
theorem cyclicComplexity_le_card_necklace [Fintype α] (w : ℕ → α) (n : ℕ) :
    cyclicComplexity w n ≤ Fintype.card (Necklace α n) := by
  rw [cyclicComplexity_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := Necklace α n)]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- Burnside–Moreau–MacMahon upper bound for cyclic complexity:
`n * c_w(n) ≤ ∑ d ∈ n.divisors, φ(n / d) * |α| ^ d` for `n ≥ 1`. -/
theorem mul_cyclicComplexity_le_sum_totient_pow [Fintype α] (w : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) :
    n * cyclicComplexity w n ≤
      ∑ d ∈ n.divisors, Nat.totient (n / d) * Fintype.card α ^ d := by
  calc
    n * cyclicComplexity w n ≤ n * Fintype.card (Necklace α n) :=
      Nat.mul_le_mul_left n (cyclicComplexity_le_card_necklace w n)
    _ = Fintype.card (Necklace α n) * n := Nat.mul_comm _ _
    _ = ∑ d ∈ n.divisors, Nat.totient (n / d) * Fintype.card α ^ d := card_necklace_mul_eq hn

/-- Alphabet map functoriality on cyclic factor languages:
`C_n(f ∘ w) = Necklace.map f '' C_n(w)`. -/
theorem cyclicFactorLanguage_comp {β : Type*} (f : α → β) (w : ℕ → α) (n : ℕ) :
    cyclicFactorLanguage (f ∘ w) n = Necklace.map f '' cyclicFactorLanguage w n := by
  ext q
  simp only [mem_cyclicFactorLanguage_iff, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Necklace.mk (tupleSlice w i n), ⟨i, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- Cyclic complexity is invariant under postcomposition with an injective alphabet renaming. -/
theorem cyclicComplexity_comp_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    (w : ℕ → α) (n : ℕ) :
    cyclicComplexity (f ∘ w) n = cyclicComplexity w n := by
  rw [cyclicComplexity_def, cyclicFactorLanguage_comp,
    Set.ncard_image_of_injective _ (Necklace.map_injective hf), cyclicComplexity_def]

/-- If every length-`n` factor of `w` occurs within indices `0 ≤ i < M`, then
`cyclicFactorLanguage w n` equals the image of `Finset.range M` under
`fun i ↦ Necklace.mk (tupleSlice w i n)`. -/
theorem cyclicFactorLanguage_eq_image_range_of_subset (w : ℕ → α) (n M : ℕ)
    (h : oneSidedLanguageOfLength w n ⊆ {u | ∃ i < M, infSlice w i n = u}) :
    cyclicFactorLanguage w n =
      (fun i ↦ Necklace.mk (tupleSlice w i n)) '' ↑(Finset.range M) := by
  ext q
  simp only [mem_cyclicFactorLanguage_iff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : infSlice w j n ∈ oneSidedLanguageOfLength w n := ⟨j, rfl⟩
    obtain ⟨i, hiM, hi⟩ := h hj
    refine ⟨i, hiM, ?_⟩
    have hnk : necklaceOfList (infSlice w i n) (length_infSlice w i n) =
        necklaceOfList (infSlice w j n) (length_infSlice w j n) := by
      congr 1
    simpa [necklaceOfList_infSlice] using hnk
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- Bounded-window evaluation of cyclic complexity. -/
theorem cyclicComplexity_eq_ncard_range_of_subset [DecidableEq α] (w : ℕ → α) (n M : ℕ)
    (h : oneSidedLanguageOfLength w n ⊆ {u | ∃ i < M, infSlice w i n = u}) :
    cyclicComplexity w n =
      ((Finset.range M).image (fun i ↦ Necklace.mk (tupleSlice w i n))).card := by
  rw [cyclicComplexity_def, cyclicFactorLanguage_eq_image_range_of_subset w n M h,
    ← Finset.coe_image, Set.ncard_coe_finset]

/-- If `w` is strictly `p`-periodic (`1 ≤ p`), every length-`n` factor of `w` already occurs at
an index `i < p`. -/
theorem oneSidedLanguageOfLength_subset_of_periodic (w : ℕ → α) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i : ℕ, w (i + p) = w i) (n : ℕ) :
    oneSidedLanguageOfLength w n ⊆ {u | ∃ i < p, infSlice w i n = u} := by
  have hmul : ∀ q r : ℕ, w (r + q * p) = w r := fun q ↦ by
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  rintro u ⟨j, rfl⟩
  refine ⟨j % p, Nat.mod_lt j hp, ?_⟩
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_infSlice, getElem_infSlice]
  have hdiv := Nat.div_add_mod j p
  have hdecomp : j + k = (j % p + k) + (j / p) * p := by
    calc
      j + k = (p * (j / p) + j % p) + k := by rw [hdiv]
      _ = (j % p + k) + (j / p) * p := by rw [Nat.mul_comm p (j / p)]; omega
  rw [hdecomp, hmul]

/-- Periodic evaluation of cyclic complexity along `Finset.range p`. -/
theorem cyclicComplexity_eq_ncard_range_of_periodic [DecidableEq α] (w : ℕ → α) {p : ℕ}
    (hp : 1 ≤ p) (hper : ∀ i : ℕ, w (i + p) = w i) (n : ℕ) :
    cyclicComplexity w n =
      ((Finset.range p).image (fun i ↦ Necklace.mk (tupleSlice w i n))).card :=
  cyclicComplexity_eq_ncard_range_of_subset w n p
    (oneSidedLanguageOfLength_subset_of_periodic w hp hper n)

end BoundsAndWindows

/-! ### Cassaigne–Fici–Sciortino–Zamboni strict periodicity theorem -/

section Periodicity

variable {α : Type*}

/-- Left sliding-window decomposition: for `n ≥ 1`,
`infSlice w i n = w i :: infSlice w (i + 1) (n - 1)`. -/
theorem infSlice_eq_cons (w : ℕ → α) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    infSlice w i n = w i :: infSlice w (i + 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : 1 + m - 1 = m := by omega
  rw [hm, infSlice_add, infSlice_one, List.singleton_append]

/-- Right sliding-window decomposition: for `n ≥ 1`,
`infSlice w (i + 1) n = infSlice w (i + 1) (n - 1) ++ [w (i + n)]`. -/
theorem infSlice_succ_eq_append (w : ℕ → α) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    infSlice w (i + 1) n = infSlice w (i + 1) (n - 1) ++ [w (i + n)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : 1 + m - 1 = m := by omega
  rw [hm, Nat.add_comm 1 m, infSlice_add, infSlice_one, Nat.add_assoc, Nat.add_comm 1 m]

/-- **Cassaigne–Fici–Sciortino–Zamboni periodicity characterization**: over an arbitrary alphabet
`α` and for any `n ≥ 1`, `cyclicComplexity w n = 1` if and only if `w` is strictly `n`-periodic
(`∀ i, w (i + n) = w i`). -/
theorem cyclicComplexity_eq_one_iff (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    cyclicComplexity w n = 1 ↔ ∀ i : ℕ, w (i + n) = w i := by
  classical
  constructor
  · intro hc i
    rw [cyclicComplexity_def, Set.ncard_eq_one] at hc
    obtain ⟨q₀, hq₀⟩ := hc
    have h₁ : Necklace.mk (tupleSlice w i n) ∈ cyclicFactorLanguage w n := ⟨i, rfl⟩
    have h₂ : Necklace.mk (tupleSlice w (i + 1) n) ∈ cyclicFactorLanguage w n := ⟨i + 1, rfl⟩
    rw [hq₀, Set.mem_singleton_iff] at h₁ h₂
    have hnk : necklaceOfList (infSlice w i n) (length_infSlice w i n) =
        necklaceOfList (infSlice w (i + 1) n) (length_infSlice w (i + 1) n) := by
      simp only [necklaceOfList_infSlice]
      exact h₁.trans h₂.symm
    obtain ⟨k, hk⟩ := (necklaceOfList_eq_iff_exists_rotate (length_infSlice w i n)
      (length_infSlice w (i + 1) n)).mp hnk
    have hperm : (infSlice w i n).Perm (infSlice w (i + 1) n) := by
      rw [← hk]
      exact (List.rotate_perm _ k).symm
    let u : List α := infSlice w (i + 1) (n - 1)
    have hL : infSlice w i n = w i :: u := infSlice_eq_cons w i hn
    have hR : infSlice w (i + 1) n = u ++ [w (i + n)] := infSlice_succ_eq_append w i hn
    rw [hL, hR] at hperm
    have hcnt := hperm.count_eq (w (i + n))
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt
    by_cases heq : w i = w (i + n)
    · exact heq.symm
    · have hbeq : (w i == w (i + n)) = false := beq_false_of_ne heq
      rw [hbeq] at hcnt
      simp at hcnt
  · intro hper
    have hconst : ∀ i : ℕ,
        Necklace.mk (tupleSlice w i n) = Necklace.mk (tupleSlice w 0 n) := fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hstep : (infSlice w i n).rotate 1 = infSlice w (i + 1) n := by
          rw [infSlice_eq_cons w i hn, infSlice_succ_eq_append w i hn, hper i]
          simp
        have hnk : necklaceOfList (infSlice w i n) (length_infSlice w i n) =
            necklaceOfList (infSlice w (i + 1) n) (length_infSlice w (i + 1) n) :=
          (necklaceOfList_eq_iff_exists_rotate (length_infSlice w i n)
            (length_infSlice w (i + 1) n)).mpr ⟨1, hstep⟩
        simp only [necklaceOfList_infSlice] at hnk
        exact hnk.symm.trans ih
    have hset : cyclicFactorLanguage w n = {Necklace.mk (tupleSlice w 0 n)} := by
      ext q
      simp only [mem_cyclicFactorLanguage_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi.symm.trans (hconst i), fun hq ↦ ⟨0, hq.symm⟩⟩
    rw [cyclicComplexity_def, hset, Set.ncard_singleton]

/-- A right-infinite word `w : ℕ → α` is strictly periodic if and only if `cyclicComplexity w n = 1`
for some `n ≥ 1`. -/
theorem isPeriodicOneSided_iff_exists_cyclicComplexity_eq_one (w : ℕ → α) :
    IsPeriodicOneSided w ↔ ∃ n : ℕ, 1 ≤ n ∧ cyclicComplexity w n = 1 := by
  rw [isPeriodicOneSided_iff]
  refine ⟨fun ⟨p, hp, hper⟩ ↦ ⟨p, hp, (cyclicComplexity_eq_one_iff w hp).mpr hper⟩,
    fun ⟨n, hn, hc⟩ ↦ ⟨n, hn, (cyclicComplexity_eq_one_iff w hn).mp hc⟩⟩

end Periodicity

/-! ### Non-monotonicity and sharpness witnesses -/

section Witnesses

/-- The alternating binary word `010101⋯ : ℕ → Fin 2`. -/
def altBinaryWord (i : ℕ) : Fin 2 :=
  if i % 2 = 1 then 1 else 0

/-- Defining equation for `altBinaryWord`. -/
theorem altBinaryWord_def (i : ℕ) :
    altBinaryWord i = if i % 2 = 1 then 1 else 0 := by
  rfl

private lemma altBinaryWord_periodic (i : ℕ) : altBinaryWord (i + 2) = altBinaryWord i := by
  simp [altBinaryWord]

/-- `cyclicComplexity altBinaryWord 1 = 2`. -/
theorem cyclicComplexity_altBinaryWord_one : cyclicComplexity altBinaryWord 1 = 2 := by
  rw [cyclicComplexity_eq_ncard_range_of_periodic altBinaryWord (p := 2) (by omega)
    altBinaryWord_periodic 1]
  decide

/-- `cyclicComplexity altBinaryWord 2 = 1`. -/
theorem cyclicComplexity_altBinaryWord_two : cyclicComplexity altBinaryWord 2 = 1 :=
  (cyclicComplexity_eq_one_iff altBinaryWord (n := 2) (by omega)).mpr altBinaryWord_periodic

/-- `cyclicComplexity altBinaryWord` is not monotone (`c(1) = 2 > 1 = c(2)`). -/
theorem not_monotone_cyclicComplexity_altBinaryWord :
    ¬ Monotone (cyclicComplexity altBinaryWord) := by
  intro hmono
  have hle := hmono (show (1 : ℕ) ≤ 2 by omega)
  rw [cyclicComplexity_altBinaryWord_one, cyclicComplexity_altBinaryWord_two] at hle
  omega

/-- Sharpness witness for `p_w(n) ≤ n * c_w(n)`: `oneSidedComplexity altBinaryWord 2 = 2`. -/
theorem oneSidedComplexity_altBinaryWord_two : oneSidedComplexity altBinaryWord 2 = 2 := by
  have hlang : oneSidedLanguageOfLength altBinaryWord 2 =
      {([0, 1] : List (Fin 2)), ([1, 0] : List (Fin 2))} := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hsub := oneSidedLanguageOfLength_subset_of_periodic altBinaryWord (p := 2) (by omega)
        altBinaryWord_periodic 2 (show infSlice altBinaryWord i 2 ∈
          oneSidedLanguageOfLength altBinaryWord 2 from ⟨i, rfl⟩)
      rcases hsub with ⟨j, hj, hju⟩
      have h0 : infSlice altBinaryWord 0 2 = [0, 1] := by decide
      have h1 : infSlice altBinaryWord 1 2 = [1, 0] := by decide
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · left; exact hju.symm.trans h0
      · right; exact hju.symm.trans h1
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  rw [oneSidedComplexity_def, hlang, Set.ncard_pair (by decide)]

/-- The binary impulse word `1000⋯ : ℕ → Fin 2`. -/
def impulseBinaryWord (i : ℕ) : Fin 2 :=
  if i = 0 then 1 else 0

/-- Defining equation for `impulseBinaryWord`. -/
theorem impulseBinaryWord_def (i : ℕ) :
    impulseBinaryWord i = if i = 0 then 1 else 0 := by
  rfl

/-- `impulseBinaryWord` is eventually periodic. -/
theorem isEventuallyPeriodicOneSided_impulseBinaryWord :
    IsEventuallyPeriodicOneSided impulseBinaryWord :=
  ⟨1, Nat.zero_lt_one, 1, fun i hi ↦ by simp [impulseBinaryWord, (show i ≠ 0 by omega)]⟩

/-- For every `n ≥ 1`, `cyclicComplexity impulseBinaryWord n = 2`. -/
theorem cyclicComplexity_impulseBinaryWord {n : ℕ} (hn : 1 ≤ n) :
    cyclicComplexity impulseBinaryWord n = 2 := by
  have hlang : cyclicFactorLanguage impulseBinaryWord n =
      {Necklace.mk (tupleSlice impulseBinaryWord 0 n),
        Necklace.mk (tupleSlice impulseBinaryWord 1 n)} := by
    ext q
    simp only [mem_cyclicFactorLanguage_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with _ | i
      · left; rfl
      · right
        congr 1
        funext k
        simp [impulseBinaryWord]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hne : Necklace.mk (tupleSlice impulseBinaryWord 0 n) ≠
      Necklace.mk (tupleSlice impulseBinaryWord 1 n) := by
    intro heq
    rw [Necklace.mk_eq_mk_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have h0 : (1 : Fin 2) ∈ List.ofFn (tupleSlice impulseBinaryWord 1 n) := by
      have hk0 : ∃ j : Fin n, tupleSlice impulseBinaryWord 1 n j = 1 := by
        have := congrFun hk (((TauCeti.cyclicShiftPerm n) ^ k) ⟨0, hn⟩)
        rw [wordRotate_apply, Equiv.symm_apply_apply] at this
        refine ⟨((TauCeti.cyclicShiftPerm n) ^ k) ⟨0, hn⟩, this.symm.trans ?_⟩
        simp [impulseBinaryWord]
      obtain ⟨j, hj⟩ := hk0
      exact List.mem_ofFn.mpr ⟨j, hj⟩
    rw [List.mem_ofFn] at h0
    obtain ⟨j, hj⟩ := h0
    simp [impulseBinaryWord] at hj
  rw [cyclicComplexity_def, hlang, Set.ncard_pair hne]

end Witnesses

end InfiniteWord
