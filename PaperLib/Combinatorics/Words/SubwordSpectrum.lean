module

public import PaperLib.Combinatorics.Words.SubwordPoset
public import Mathlib.Data.List.Sublists

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# $k$-Spectra of Finite Words and Dress--Erdős Subword Reconstruction

This module formalizes the $k$-spectrum $\mathrm{ScatFact}_k(w)$ and full $k$-spectrum
$\mathrm{ScatFact}_{\le k}(w)$ of a finite word $w \in \alpha^*$, their basic functorial and
symmetry properties under reversal, letterwise maps, and subword inclusion, the canonical bridge
to `Subword α`, and the Dress--Erdős word reconstruction theorem.

## Main declarations

- `List.kSpectrum`, `List.fullKSpectrum`: the finite set of length-$k$ scattered factors (sublists)
  of `w : List α`, and the finite set of scattered factors of length at most $k$.
- `Subword.kSpectrum`, `Subword.kSpectrum_toSubword`: the length-$k$ spectrum of `w : Subword α`
  extracted from `Subword.subwordFinsetIic w`.
- `List.mem_kSpectrum_iff`, `List.kSpectrum_reverse`, `List.kSpectrum_map`,
  `List.card_kSpectrum_le_pow`, `List.mem_kSpectrum_iff_mem_kSpectrum_of_le`: membership, symmetry,
  alphabet-power upper bound, and transitivity between spectra of different lengths.
- `List.eq_of_kSpectrum_eq_of_length_eq`, `List.eq_of_succ_kSpectrum_eq_of_length_le`,
  `Subword.eq_of_kSpectrum_eq_of_length_eq`: Dress--Erdős reconstruction showing that equal-length
  words $w, w'$ of length $n$ with $m \le n \le 2m - 1$ (in particular $k + 1 \le n \le 2k$) are
  uniquely determined by their $m$-spectrum.

## References

* Joel D. Day, Pamela Fleischmann, Florin Manea, Dirk Nowotka, *k-Spectra of weakly-c-Balanced
  Words*, arXiv:1904.09125 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section Basic

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The $k$-spectrum of a finite word $w \in \alpha^*$: the finite set of all scattered factors
(sublists) of $w$ having length $k$. -/
def kSpectrum (w : List α) (k : ℕ) : Finset (List α) :=
  (w.sublistsLen k).toFinset

/-- Definitional unfolding of `List.kSpectrum`. -/
lemma kSpectrum_def (w : List α) (k : ℕ) :
    w.kSpectrum k = (w.sublistsLen k).toFinset :=
  rfl

/-- A word $u$ belongs to the $k$-spectrum of $w$ if and only if $u$ is a sublist of $w$ of
length $k$. -/
@[simp, grind =]
lemma mem_kSpectrum_iff {u w : List α} {k : ℕ} :
    u ∈ w.kSpectrum k ↔ u <+ w ∧ u.length = k := by
  rw [kSpectrum_def, mem_toFinset, mem_sublistsLen]

/-- Every element of `w.kSpectrum k` has length `k`. -/
lemma length_of_mem_kSpectrum {u w : List α} {k : ℕ} (hu : u ∈ w.kSpectrum k) :
    u.length = k :=
  (mem_kSpectrum_iff.mp hu).2

/-- Every element of `w.kSpectrum k` is a sublist of `w`. -/
lemma sublist_of_mem_kSpectrum {u w : List α} {k : ℕ} (hu : u ∈ w.kSpectrum k) :
    u <+ w :=
  (mem_kSpectrum_iff.mp hu).1

/-- The $0$-spectrum of any word consists solely of the empty word. -/
@[simp]
lemma kSpectrum_zero (w : List α) : w.kSpectrum 0 = {[]} := by
  ext u
  rw [mem_kSpectrum_iff, Finset.mem_singleton, length_eq_zero_iff]
  exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨nil_sublist w, rfl⟩⟩

/-- The $k$-spectrum of a word shorter than $k$ is empty. -/
lemma kSpectrum_of_length_lt {w : List α} {k : ℕ} (hk : w.length < k) :
    w.kSpectrum k = ∅ := by
  ext u
  simp only [mem_kSpectrum_iff, Finset.notMem_empty, iff_false, not_and]
  intro hsub hlen
  have hle := hsub.length_le
  omega

/-- The $|w|$-spectrum of $w$ is the singleton `{w}`. -/
@[simp]
lemma kSpectrum_self (w : List α) : w.kSpectrum w.length = {w} := by
  ext u
  simp only [mem_kSpectrum_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hsub, hlen⟩ ↦ hsub.eq_of_length hlen, by rintro rfl; exact ⟨Sublist.refl _, rfl⟩⟩

/-- For `k ≤ n`, the $k$-spectrum of `replicate n a` is `{replicate k a}`. -/
lemma kSpectrum_replicate (a : α) {n k : ℕ} (hk : k ≤ n) :
    (replicate n a).kSpectrum k = {replicate k a} := by
  ext u
  rw [mem_kSpectrum_iff, Finset.mem_singleton, sublist_replicate_iff]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hlen⟩
    simp only [length_replicate] at hlen
    subst hlen
    rfl
  · rintro rfl
    exact ⟨⟨k, hk, rfl⟩, length_replicate⟩

/-- Monotonicity of `List.kSpectrum` under sublist inclusion. -/
lemma kSpectrum_subset_of_sublist {u w : List α} (h : u <+ w) (k : ℕ) :
    u.kSpectrum k ⊆ w.kSpectrum k := by
  intro x hx
  rw [mem_kSpectrum_iff] at hx ⊢
  exact ⟨hx.1.trans h, hx.2⟩

/-- Cardinality monotonicity of `List.kSpectrum` under sublist inclusion. -/
lemma card_kSpectrum_le_of_sublist {u w : List α} (h : u <+ w) (k : ℕ) :
    (u.kSpectrum k).card ≤ (w.kSpectrum k).card :=
  Finset.card_le_card (kSpectrum_subset_of_sublist h k)

/-- The $k$-spectrum of $w^R$ is the reversal image of the $k$-spectrum of $w$. -/
lemma kSpectrum_reverse (w : List α) (k : ℕ) :
    w.reverse.kSpectrum k = (w.kSpectrum k).image List.reverse := by
  ext u
  simp only [mem_kSpectrum_iff, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hlen⟩
    refine ⟨u.reverse, ⟨?_, ?_⟩, reverse_reverse u⟩
    · simpa only [reverse_reverse] using hsub.reverse
    · simpa only [length_reverse] using hlen
  · rintro ⟨v, ⟨hsub, hlen⟩, rfl⟩
    exact ⟨hsub.reverse, by simpa only [length_reverse] using hlen⟩

/-- Reversing a word preserves the cardinality of its $k$-spectrum. -/
@[simp]
lemma card_kSpectrum_reverse (w : List α) (k : ℕ) :
    (w.reverse.kSpectrum k).card = (w.kSpectrum k).card := by
  rw [kSpectrum_reverse, Finset.card_image_of_injective _ reverse_injective]

/-- Letterwise mapping commutes with taking the $k$-spectrum. -/
lemma kSpectrum_map (f : α → β) (w : List α) (k : ℕ) :
    (w.map f).kSpectrum k = (w.kSpectrum k).image (List.map f) := by
  ext u
  simp only [mem_kSpectrum_iff, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hlen⟩
    obtain ⟨v, hvsub, rfl⟩ := sublist_map_iff.mp hsub
    exact ⟨v, ⟨hvsub, by simpa only [length_map] using hlen⟩, rfl⟩
  · rintro ⟨v, ⟨hvsub, hlen⟩, rfl⟩
    exact ⟨hvsub.map f, by simpa only [length_map] using hlen⟩

/-- An injective letterwise map preserves the cardinality of the $k$-spectrum. -/
lemma card_kSpectrum_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) (k : ℕ) :
    ((w.map f).kSpectrum k).card = (w.kSpectrum k).card := by
  rw [kSpectrum_map, Finset.card_image_of_injective _ (map_injective_iff.mpr hf)]

end Basic

end List
end

namespace List

private lemma exists_sublist_of_length_le {α : Type*} {u w : List α} {k : ℕ}
    (hsub : u <+ w) (huk : u.length ≤ k) (hkw : k ≤ w.length) :
    ∃ v : List α, u <+ v ∧ v <+ w ∧ v.length = k := by
  induction hsub generalizing k with
  | slnil =>
    have hk0 : k = 0 := by simp at hkw; omega
    subst hk0
    exact ⟨[], Sublist.refl [], Sublist.refl [], rfl⟩
  | @cons u' w' a hsub' ih =>
    by_cases hk : k ≤ w'.length
    · obtain ⟨v, huv, hvw, hvlen⟩ := ih huk hk
      exact ⟨v, huv, hvw.cons a, hvlen⟩
    · have hk' : k = w'.length + 1 := by simp at hkw; omega
      exact ⟨a :: w', hsub'.cons a, Sublist.refl (a :: w'), by simp [hk']⟩
  | @cons_cons u' w' a hsub' ih =>
    have h1 : 1 ≤ k := by simp at huk; omega
    obtain ⟨v, huv, hvw, hvlen⟩ :=
      ih (k := k - 1) (by simp at huk; omega) (by simp at hkw; omega)
    exact ⟨a :: v, huv.cons_cons a, hvw.cons_cons a, by simp [hvlen]; omega⟩

end List

@[expose] public section

namespace List

section Basic2

variable {α : Type*} [DecidableEq α]

/-- If `k' ≤ k ≤ w.length`, a word of length `k'` is in `w.kSpectrum k'` iff it is a sublist of
some word in `w.kSpectrum k`. -/
lemma mem_kSpectrum_iff_mem_kSpectrum_of_le {u w : List α} {k' k : ℕ}
    (hk' : k' ≤ k) (hk : k ≤ w.length) (hu : u.length = k') :
    u ∈ w.kSpectrum k' ↔ ∃ v ∈ w.kSpectrum k, u <+ v := by
  constructor
  · intro hmem
    obtain ⟨v, huv, hvw, hvlen⟩ :=
      exists_sublist_of_length_le (sublist_of_mem_kSpectrum hmem) (by omega) hk
    exact ⟨v, mem_kSpectrum_iff.mpr ⟨hvw, hvlen⟩, huv⟩
  · rintro ⟨v, hvmem, huv⟩
    exact mem_kSpectrum_iff.mpr ⟨huv.trans (sublist_of_mem_kSpectrum hvmem), hu⟩

/-- The full $k$-spectrum of $w$: all scattered factors of $w$ of length at most $k$. -/
def fullKSpectrum (w : List α) (k : ℕ) : Finset (List α) :=
  (Finset.range (k + 1)).biUnion w.kSpectrum

/-- Definitional unfolding of `List.fullKSpectrum`. -/
lemma fullKSpectrum_def (w : List α) (k : ℕ) :
    w.fullKSpectrum k = (Finset.range (k + 1)).biUnion w.kSpectrum :=
  rfl

/-- A word $u$ belongs to `w.fullKSpectrum k` iff `u <+ w` and `u.length ≤ k`. -/
@[simp, grind =]
lemma mem_fullKSpectrum_iff {u w : List α} {k : ℕ} :
    u ∈ w.fullKSpectrum k ↔ u <+ w ∧ u.length ≤ k := by
  simp only [fullKSpectrum_def, Finset.mem_biUnion, Finset.mem_range, mem_kSpectrum_iff]
  constructor
  · rintro ⟨m, hm, hsub, rfl⟩
    exact ⟨hsub, Nat.lt_succ_iff.mp hm⟩
  · rintro ⟨hsub, hle⟩
    exact ⟨u.length, Nat.lt_succ_iff.mpr hle, hsub, rfl⟩

/-- Every element of `w.kSpectrum k` induces an element of `Fin k → α`, bounding its cardinality
by `(Fintype.card α) ^ k` when `α` is finite. -/
lemma card_kSpectrum_le_pow [Fintype α] (w : List α) (k : ℕ) :
    (w.kSpectrum k).card ≤ (Fintype.card α) ^ k := by
  classical
  let encode : {u : List α // u ∈ w.kSpectrum k} → (Fin k → α) :=
    fun u i ↦ u.val[i.val]'(by rw [length_of_mem_kSpectrum u.property]; exact i.isLt)
  have hinj : Function.Injective encode := by
    intro ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ heq
    have hlen₁ := length_of_mem_kSpectrum h₁
    have hlen₂ := length_of_mem_kSpectrum h₂
    refine Subtype.ext (List.ext_get (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_)
    have heq_i := congr_fun heq ⟨i, hlen₁ ▸ hi₁⟩
    simpa [encode] using heq_i
  calc (w.kSpectrum k).card
      = Fintype.card {u : List α // u ∈ w.kSpectrum k} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin k → α) := Fintype.card_le_of_injective encode hinj
    _ = (Fintype.card α) ^ k := by simp

/-- Over a finite alphabet `α`, `(w.kSpectrum k).card = (Fintype.card α) ^ k` iff every word of
length `k` over `α` belongs to `w.kSpectrum k`. -/
lemma card_kSpectrum_eq_pow_iff [Fintype α] (w : List α) (k : ℕ) :
    (w.kSpectrum k).card = (Fintype.card α) ^ k ↔
      ∀ u : List α, u.length = k → u ∈ w.kSpectrum k := by
  classical
  let univK : Finset (List α) := (Finset.univ : Finset (Fin k → α)).image List.ofFn
  have hunivK_card : univK.card = (Fintype.card α) ^ k := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hsub : w.kSpectrum k ⊆ univK := by
    intro u hu
    rw [Finset.mem_image]
    have hlen : u.length = k := length_of_mem_kSpectrum hu
    refine ⟨fun i : Fin k ↦ u[i.val]'(by omega), Finset.mem_univ _, ?_⟩
    exact List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ by simp
  constructor
  · intro hcard u hu
    have heq : w.kSpectrum k = univK :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hunivK_card])
    rw [heq, Finset.mem_image]
    refine ⟨fun i : Fin k ↦ u[i.val]'(by omega), Finset.mem_univ _, ?_⟩
    exact List.ext_get (by simp [hu]) fun i hi₁ hi₂ ↦ by simp
  · intro hall
    have heq : w.kSpectrum k = univK := by
      refine Finset.Subset.antisymm hsub fun u hu ↦ ?_
      rw [Finset.mem_image] at hu
      rcases hu with ⟨f, _, rfl⟩
      exact hall (List.ofFn f) (List.length_ofFn)
    rw [heq, hunivK_card]

end Basic2

end List
end

namespace List

private lemma count_true_add_count_false (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons b xs ih => cases b <;> simp <;> omega

private lemma exists_sublist_count_true_eq (l : List Bool) :
    ∀ k t : ℕ, k ≤ l.length → t ≤ l.count true → t ≤ k → k - t ≤ l.count false →
      ∃ u : List Bool, u <+ l ∧ u.length = k ∧ u.count true = t := by
  induction l with
  | nil =>
    intro k t hk _ _ _
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨[], Sublist.refl [], rfl, rfl⟩
  | cons b xs ih =>
    intro k t hk hct htk hcf
    cases b
    · by_cases hlt : t < k
      · obtain ⟨u, hu, hulen, huc⟩ :=
          ih (k - 1) t (by simp at hk; omega) (by simpa using hct) (by omega)
            (by simp at hcf; omega)
        exact ⟨false :: u, hu.cons_cons false, by simp [hulen]; omega, by simpa using huc⟩
      · have htk' : t = k := by omega
        subst htk'
        obtain ⟨u, hu, hulen, huc⟩ :=
          ih t t (by simp at hk; have := count_true_add_count_false xs; simp at hct; omega)
            (by simpa using hct) le_rfl (by simp)
        exact ⟨u, hu.cons false, hulen, huc⟩
    · by_cases ht0 : t = 0
      · subst ht0
        obtain ⟨u, hu, hulen, huc⟩ :=
          ih k 0 (by simp at hk; have := count_true_add_count_false xs; simp at hcf; omega)
            (Nat.zero_le _) (Nat.zero_le _) (by simpa using hcf)
        exact ⟨u, hu.cons true, hulen, huc⟩
      · obtain ⟨u, hu, hulen, huc⟩ :=
          ih (k - 1) (t - 1) (by simp at hk; omega) (by simp at hct; omega) (by omega)
            (by simp at hcf; omega)
        exact ⟨true :: u, hu.cons_cons true, by simp [hulen]; omega, by simp [huc]; omega⟩

private lemma exists_sublist_count_true_min {l : List Bool} {m : ℕ} (hm : m ≤ l.length) :
    ∃ u ∈ l.kSpectrum m, u.count true = min (l.count true) m := by
  have hsum := count_true_add_count_false l
  obtain ⟨u, husub, hulen, huc⟩ :=
    exists_sublist_count_true_eq l m (min (l.count true) m) hm (min_le_left _ _) (min_le_right _ _)
      (by omega)
  exact ⟨u, mem_kSpectrum_iff.mpr ⟨husub, hulen⟩, huc⟩

private lemma count_eq_of_kSpectrum_eq_bool {m : ℕ} {w w' : List Bool}
    (hm_len : m ≤ w.length) (hlen : w.length = w'.length)
    (hupper : w.length ≤ 2 * m - 1) (hspec : w.kSpectrum m = w'.kSpectrum m) :
    w.count true = w'.count true ∧ w.count false = w'.count false := by
  have hmin_true : min (w.count true) m = min (w'.count true) m := by
    apply le_antisymm
    · obtain ⟨u, hu, huc⟩ := exists_sublist_count_true_min hm_len
      rw [hspec, mem_kSpectrum_iff] at hu
      have h1 : u.count true ≤ w'.count true := hu.1.count_le true
      have h2 : u.count true ≤ m := by rw [← hu.2]; exact List.count_le_length
      omega
    · obtain ⟨u, hu, huc⟩ := exists_sublist_count_true_min (hlen ▸ hm_len)
      rw [← hspec, mem_kSpectrum_iff] at hu
      have h1 : u.count true ≤ w.count true := hu.1.count_le true
      have h2 : u.count true ≤ m := by rw [← hu.2]; exact List.count_le_length
      omega
  have hflip_spec : (w.map Bool.not).kSpectrum m = (w'.map Bool.not).kSpectrum m := by
    rw [kSpectrum_map, hspec, ← kSpectrum_map]
  have hmin_false : min (w.count false) m = min (w'.count false) m := by
    have hct_flip : ∀ l : List Bool, (l.map Bool.not).count true = l.count false := by
      intro l; induction l with | nil => simp | cons b xs ih => cases b <;> simp [ih]
    have h1 : min ((w.map Bool.not).count true) m = min ((w'.map Bool.not).count true) m := by
      apply le_antisymm
      · obtain ⟨u, hu, huc⟩ :=
          exists_sublist_count_true_min (l := w.map Bool.not) (by simpa using hm_len)
        rw [hflip_spec, mem_kSpectrum_iff] at hu
        have ha : u.count true ≤ (w'.map Bool.not).count true := hu.1.count_le true
        have hb : u.count true ≤ m := by rw [← hu.2]; exact List.count_le_length
        omega
      · obtain ⟨u, hu, huc⟩ :=
          exists_sublist_count_true_min (l := w'.map Bool.not) (by simpa [hlen] using hm_len)
        rw [← hflip_spec, mem_kSpectrum_iff] at hu
        have ha : u.count true ≤ (w.map Bool.not).count true := hu.1.count_le true
        have hb : u.count true ≤ m := by rw [← hu.2]; exact List.count_le_length
        omega
    simpa [hct_flip] using h1
  have hw := count_true_add_count_false w
  have hw' := count_true_add_count_false w'
  omega

private def gapList : List Bool → List ℕ
  | [] => [0]
  | true :: l => 0 :: gapList l
  | false :: l =>
    match gapList l with
    | [] => [1]
    | n :: ns => (n + 1) :: ns

private def ofGapList : List ℕ → List Bool
  | [] => []
  | [n] => replicate n false
  | n :: m :: ns => replicate n false ++ true :: ofGapList (m :: ns)

private lemma gapList_ne_nil (l : List Bool) : gapList l ≠ [] := by
  cases l with
  | nil => simp [gapList]
  | cons b xs =>
    cases b
    · simp only [gapList]
      cases gapList xs <;> simp
    · simp [gapList]

private lemma gapList_length (l : List Bool) : (gapList l).length = l.count true + 1 := by
  induction l with
  | nil => simp [gapList]
  | cons b xs ih =>
    cases b
    · simp only [gapList, count_cons_of_ne (by decide : false ≠ true)]
      cases h : gapList xs with
      | nil => exact (gapList_ne_nil xs h).elim
      | cons n ns => simp [h] at ih; simp [ih]
    · simp [gapList, ih]

private lemma gapList_sum (l : List Bool) : (gapList l).sum = l.count false := by
  induction l with
  | nil => simp [gapList]
  | cons b xs ih =>
    cases b
    · simp only [gapList, count_cons_self]
      cases h : gapList xs with
      | nil => exact (gapList_ne_nil xs h).elim
      | cons n ns =>
        rw [h] at ih
        simp only [List.sum_cons] at ih ⊢
        omega
    · simp only [gapList, List.sum_cons, Nat.zero_add,
        count_cons_of_ne (by decide : true ≠ false)]
      exact ih

private lemma ofGapList_gapList (l : List Bool) : ofGapList (gapList l) = l := by
  induction l with
  | nil => simp [gapList, ofGapList]
  | cons b xs ih =>
    cases b
    · simp only [gapList]
      cases h : gapList xs with
      | nil => exact (gapList_ne_nil xs h).elim
      | cons n ns =>
        rw [h] at ih
        cases ns with
        | nil =>
          simp only [ofGapList, replicate_succ] at ih ⊢
          exact congrArg (false :: ·) ih
        | cons m ms =>
          simp only [ofGapList, replicate_succ, List.cons_append] at ih ⊢
          exact congrArg (false :: ·) ih
    · simp only [gapList]
      cases h : gapList xs with
      | nil => exact (gapList_ne_nil xs h).elim
      | cons n ns =>
        rw [h] at ih
        simp only [ofGapList, List.replicate_zero, List.nil_append]
        exact congrArg (true :: ·) ih

private lemma ofGapList_count_true {g : List ℕ} (hg : g ≠ []) :
    (ofGapList g).count true = g.length - 1 := by
  match g with
  | [] => exact (hg rfl).elim
  | [n] =>
    simp [ofGapList, count_replicate]
  | n :: m :: ns =>
    have ih := ofGapList_count_true (g := m :: ns) (by simp)
    simp only [ofGapList, count_append, count_replicate, beq_iff_eq, Bool.false_eq_true,
      ite_false, count_cons_self, List.length_cons] at ih ⊢
    omega

private lemma ofGapList_count_false (g : List ℕ) : (ofGapList g).count false = g.sum := by
  match g with
  | [] => simp [ofGapList]
  | [n] => simp [ofGapList]
  | n :: m :: ns =>
    have ih := ofGapList_count_false (m :: ns)
    simp only [ofGapList, count_append, count_replicate, beq_self_eq_true, ite_true,
      count_cons_of_ne (by decide : true ≠ false), List.sum_cons] at ih ⊢
    omega

private lemma ofGapList_sublist_of_forall₂ {c g : List ℕ} (h : List.Forall₂ (· ≤ ·) c g) :
    ofGapList c <+ ofGapList g := by
  induction h with
  | nil => simp [ofGapList]
  | @cons a b cs gs hab hrest ih =>
    cases cs with
    | nil =>
      cases hrest
      simp only [ofGapList]
      exact (replicate_sublist_replicate _).mpr hab
    | cons c₂ cs' =>
      cases hrest with
      | cons _ _ =>
        simp only [ofGapList]
        exact (replicate_sublist_replicate _ |>.mpr hab).append (ih.cons_cons true)

private lemma sublist_replicate_false_cons_true {a b : ℕ} {u v : List Bool}
    (hsub : replicate a false ++ true :: u <+ replicate b false ++ true :: v)
    (hct : u.count true = v.count true) : a ≤ b ∧ u <+ v := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨x, y, hxy, hx, hy⟩ := hsub
  have hx_false : ∀ z ∈ x, z = false := fun z hz ↦ eq_of_mem_replicate (hx.subset hz)
  have hx_le : x.length ≤ a := by
    by_contra hlt
    have hlt' : a < x.length := by omega
    have h1 : (replicate a false ++ true :: u)[a]? = some true := by
      rw [getElem?_pos _ _ (by simp), getElem_append_right (by simp)]
      simp
    have h2 : (x ++ y)[a]? = some x[a] := by
      rw [getElem?_pos _ _ (by simp; omega), getElem_append_left hlt']
    have hxy_a := congrArg (fun l : List Bool ↦ l[a]?) hxy
    rw [h1, h2, Option.some.injEq] at hxy_a
    have hxa_f : x[a] = false := hx_false x[a] (getElem_mem hlt')
    rw [hxa_f] at hxy_a
    exact Bool.noConfusion hxy_a
  have hx_eq : x = replicate x.length false :=
    eq_replicate_iff.mpr ⟨rfl, hx_false⟩
  have hy_eq : replicate (a - x.length) false ++ true :: u = y := by
    have hrep : replicate x.length false ++ replicate (a - x.length) false =
        replicate a false := by
      rw [← replicate_add, Nat.add_sub_cancel' hx_le]
    have hsplit : x ++ (replicate (a - x.length) false ++ true :: u) =
        replicate a false ++ true :: u := by
      calc x ++ (replicate (a - x.length) false ++ true :: u)
          = (x ++ replicate (a - x.length) false) ++ true :: u := (List.append_assoc _ _ _).symm
        _ = (replicate x.length false ++ replicate (a - x.length) false) ++ true :: u := by
            rw [← hx_eq]
        _ = replicate a false ++ true :: u := by rw [hrep]
    have hxy' : x ++ (replicate (a - x.length) false ++ true :: u) = x ++ y :=
      hsplit.trans hxy
    exact List.append_cancel_left hxy'
  rw [← hy_eq] at hy
  have hax : a - x.length = 0 := by
    by_contra hpos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hm, replicate_succ, cons_append] at hy
    cases hy with
    | cons _ hy' =>
      have hc := hy'.count_le true
      simp only [List.count_cons_of_ne (by decide : false ≠ true), List.count_append,
        List.count_replicate, beq_iff_eq, Bool.false_eq_true, ite_false,
        List.count_cons_self, hct] at hc
      omega
  rw [hax, replicate_zero, nil_append] at hy
  have hxa : x.length = a := by omega
  have ha_le : a ≤ b := by simpa [hxa] using hx.length_le
  refine ⟨ha_le, ?_⟩
  cases hy with
  | cons _ hy' =>
    have hc := hy'.count_le true
    simp only [List.count_cons_self, hct] at hc
    omega
  | cons_cons _ hy' => exact hy'

private lemma forall₂_of_ofGapList_sublist :
    ∀ {c g : List ℕ}, c.length = g.length → ofGapList c <+ ofGapList g → List.Forall₂ (· ≤ ·) c g
  | [], [], _, _ => List.Forall₂.nil
  | [a], [b], _, hsub => by
    simp only [ofGapList, sublist_replicate_iff] at hsub
    obtain ⟨k, hkb, hk⟩ := hsub
    have hak : a = k := by simpa using congrArg List.length hk
    exact List.Forall₂.cons (hak ▸ hkb) List.Forall₂.nil
  | a :: a₂ :: cs, b :: b₂ :: gs, hlen, hsub => by
    simp only [ofGapList] at hsub
    have hlen' : (a₂ :: cs).length = (b₂ :: gs).length := Nat.succ.inj hlen
    have hct : (ofGapList (a₂ :: cs)).count true = (ofGapList (b₂ :: gs)).count true := by
      rw [ofGapList_count_true (by simp), ofGapList_count_true (by simp), hlen']
    obtain ⟨hab, hrest⟩ := sublist_replicate_false_cons_true hsub hct
    exact List.Forall₂.cons hab (forall₂_of_ofGapList_sublist hlen' hrest)

private lemma forall₂_le_getElem :
    ∀ {l₁ l₂ : List ℕ}, List.Forall₂ (· ≤ ·) l₁ l₂ →
      ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length), l₁[k] ≤ l₂[k]
  | [], _, _, _, hk₁, _ => by simp at hk₁
  | _, [], h, _, _, hk₂ => by cases h; simp at hk₂
  | _ :: _, _ :: _, List.Forall₂.cons hab _, 0, _, _ => hab
  | _ :: xs, _ :: ys, List.Forall₂.cons _ hrest, k + 1, hk₁, hk₂ =>
    forall₂_le_getElem hrest k (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)

private lemma forall₂_le_of_getElem :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      (∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length), l₁[k] ≤ l₂[k]) →
      List.Forall₂ (· ≤ ·) l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, h =>
    List.Forall₂.cons (h 0 (by simp) (by simp))
      (forall₂_le_of_getElem (by simpa using hlen) fun k hk₁ hk₂ ↦
        h (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂))

private lemma exists_forall₂_sum_eq (g : List ℕ) :
    ∀ s : ℕ, s ≤ g.sum →
      ∃ c : List ℕ, c.length = g.length ∧ List.Forall₂ (· ≤ ·) c g ∧ c.sum = s := by
  induction g with
  | nil =>
    intro s hs
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0
    exact ⟨[], rfl, List.Forall₂.nil, rfl⟩
  | cons x xs ih =>
    intro s hs
    have hs' : s - min x s ≤ xs.sum := by simp at hs; omega
    obtain ⟨c', hlen', hf', hsum'⟩ := ih (s - min x s) hs'
    refine ⟨min x s :: c', by simp [hlen'], List.Forall₂.cons (min_le_left _ _) hf', ?_⟩
    simp only [List.sum_cons, hsum']
    omega

private lemma sum_set_add {g : List ℕ} {i : ℕ} (hi : i < g.length) :
    (g.set i 0).sum + g[i] = g.sum := by
  induction g generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.sum_cons, Nat.add_comm]
    | succ i' =>
      have ih' := ih (i := i') (by simp at hi; omega)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      omega

private lemma exists_forall₂_sum_eq_at {g : List ℕ} {s i : ℕ}
    (hs : s ≤ g.sum) (hi : i < g.length) :
    ∃ c : List ℕ, c.length = g.length ∧ List.Forall₂ (· ≤ ·) c g ∧ c.sum = s ∧
      c[i]! = min g[i] s := by
  let g0 := g.set i 0
  have hg0_len : g0.length = g.length := List.length_set
  have hg0_sum : g0.sum + g[i] = g.sum := sum_set_add hi
  have hs0 : s - min g[i] s ≤ g0.sum := by omega
  obtain ⟨c0, hlen0, hf0, hsum0⟩ := exists_forall₂_sum_eq g0 (s - min g[i] s) hs0
  have hilen : i < c0.length := by omega
  have hc0_zero : c0[i] = 0 := by
    have hget := forall₂_le_getElem hf0 i hilen (by omega)
    have hg0i : g0[i]'(by omega) = 0 := by simp [g0]
    omega
  let c := c0.set i (min g[i] s)
  have hclen : c.length = g.length := by simp [c, hlen0, hg0_len]
  refine ⟨c, hclen, ?_, ?_, ?_⟩
  · refine forall₂_le_of_getElem hclen fun k hk₁ hk₂ ↦ ?_
    by_cases hki : k = i
    · subst hki
      have hc_k : c[k]'hk₁ = min g[k] s := by simp [c]
      rw [hc_k]
      exact min_le_left _ _
    · have hc_k : c[k]'hk₁ = c0[k]'(by omega) := List.getElem_set_ne (Ne.symm hki) _
      have hg0_k : g0[k]'(by omega) = g[k]'hk₂ := List.getElem_set_ne (Ne.symm hki) _
      have hf0k := forall₂_le_getElem hf0 k (by omega) (by omega)
      omega
  · have hci_lt : i < c.length := by omega
    have hset := sum_set_add (g := c) (i := i) hci_lt
    have hc_set0 : c.set i 0 = c0 := by
      refine List.ext_getElem (by simp [c]) fun k hk₁ hk₂ ↦ ?_
      by_cases hki : k = i
      · subst hki
        have hself : (c.set k 0)[k]'hk₁ = 0 := List.getElem_set_self (by omega)
        rw [hself, hc0_zero]
      · have h1 : (c.set i 0)[k]'hk₁ = c[k]'(by simpa using hk₁) :=
          List.getElem_set_ne (Ne.symm hki) _
        have h2 : c[k]'(by simpa using hk₁) = c0[k]'hk₂ :=
          List.getElem_set_ne (Ne.symm hki) _
        exact h1.trans h2
    have hci : c[i]'hci_lt = min g[i] s := by simp [c]
    rw [hc_set0, hci, hsum0] at hset
    omega
  · rw [getElem!_pos c i (by omega)]
    simp [c]

private lemma gapList_eq_of_lt_s {g g' : List ℕ} {s : ℕ}
    (hlen : g.length = g'.length) (hsum : g.sum = g'.sum) (hs : s ≤ g.sum)
    (hspec : (ofGapList g).kSpectrum (g.length - 1 + s) =
      (ofGapList g').kSpectrum (g.length - 1 + s)) :
    ∀ i : ℕ, (hi : i < g.length) → g[i] < s ∨ g'[i]'(hlen ▸ hi) < s →
      g[i] = g'[i]'(hlen ▸ hi) := by
  intro i hi hlt
  by_contra hne
  rcases Nat.lt_trichotomy g[i] (g'[i]'(hlen ▸ hi)) with hlt1 | heq | hgt1
  · have hgi_lt : g[i] < s := by rcases hlt with h | h <;> omega
    obtain ⟨c, hclen, hcf, hcsum, hci⟩ :=
      exists_forall₂_sum_eq_at (g := g') (s := s) (i := i) (by omega) (hlen ▸ hi)
    have huc_sub : ofGapList c <+ ofGapList g' := ofGapList_sublist_of_forall₂ hcf
    have hc_ne : c ≠ [] := by
      intro hnil; simp [hnil] at hclen; omega
    have huc_len : (ofGapList c).length = g.length - 1 + s := by
      have h1 := count_true_add_count_false (ofGapList c)
      rw [ofGapList_count_true hc_ne, ofGapList_count_false, hclen, ← hlen, hcsum] at h1
      omega
    have hmem : ofGapList c ∈ (ofGapList g').kSpectrum (g.length - 1 + s) :=
      mem_kSpectrum_iff.mpr ⟨huc_sub, huc_len⟩
    rw [← hspec, mem_kSpectrum_iff] at hmem
    have hcf_g := forall₂_of_ofGapList_sublist (hclen.trans hlen.symm) hmem.1
    have hci_lt : i < c.length := by omega
    have hci_le : c[i]'hci_lt ≤ g[i] := forall₂_le_getElem hcf_g i hci_lt hi
    rw [getElem!_pos c i hci_lt] at hci
    omega
  · exact hne heq
  · have hg'i_lt : g'[i]'(hlen ▸ hi) < s := by rcases hlt with h | h <;> omega
    obtain ⟨c, hclen, hcf, hcsum, hci⟩ :=
      exists_forall₂_sum_eq_at (g := g) (s := s) (i := i) hs hi
    have huc_sub : ofGapList c <+ ofGapList g := ofGapList_sublist_of_forall₂ hcf
    have hc_ne : c ≠ [] := by
      intro hnil; simp [hnil] at hclen; omega
    have huc_len : (ofGapList c).length = g.length - 1 + s := by
      have h1 := count_true_add_count_false (ofGapList c)
      rw [ofGapList_count_true hc_ne, ofGapList_count_false, hclen, hcsum] at h1
      omega
    have hmem : ofGapList c ∈ (ofGapList g).kSpectrum (g.length - 1 + s) :=
      mem_kSpectrum_iff.mpr ⟨huc_sub, huc_len⟩
    rw [hspec, mem_kSpectrum_iff] at hmem
    have hcf_g' := forall₂_of_ofGapList_sublist (hclen.trans hlen) hmem.1
    have hci_lt : i < c.length := by omega
    have hci_le : c[i]'hci_lt ≤ g'[i]'(hlen ▸ hi) := forall₂_le_getElem hcf_g' i hci_lt (hlen ▸ hi)
    rw [getElem!_pos c i hci_lt] at hci
    omega

private def splitAtNthTrue : ℕ → List Bool → List Bool × List Bool
  | 0, l => ([], l)
  | _, [] => ([], [])
  | r + 1, false :: l =>
    let pq := splitAtNthTrue (r + 1) l
    (false :: pq.1, pq.2)
  | 1, true :: l => ([], true :: l)
  | r + 2, true :: l =>
    let pq := splitAtNthTrue (r + 1) l
    (true :: pq.1, pq.2)

private lemma splitAtNthTrue_append (r : ℕ) (l : List Bool) :
    (splitAtNthTrue r l).1 ++ (splitAtNthTrue r l).2 = l := by
  match r, l with
  | 0, _ => simp [splitAtNthTrue]
  | _ + 1, [] => simp [splitAtNthTrue]
  | r + 1, false :: l =>
    simpa [splitAtNthTrue] using congrArg (false :: ·) (splitAtNthTrue_append (r + 1) l)
  | 1, true :: l => simp [splitAtNthTrue]
  | r + 2, true :: l =>
    simpa [splitAtNthTrue] using congrArg (true :: ·) (splitAtNthTrue_append (r + 1) l)

private lemma splitAtNthTrue_spec {r : ℕ} {l : List Bool} (hr1 : 1 ≤ r) (hr2 : r ≤ l.count true) :
    (splitAtNthTrue r l).1.count true = r - 1 ∧
      ∃ q', (splitAtNthTrue r l).2 = true :: q' ∧
        q'.count true = l.count true - r ∧
        (splitAtNthTrue r l).1.count false = ((gapList l).take r).sum := by
  match r, l with
  | 1, [] => simp at hr2
  | r + 2, [] => simp at hr2
  | r + 1, false :: l =>
    have ih := splitAtNthTrue_spec (r := r + 1) (l := l) (by omega) (by simpa using hr2)
    rcases ih with ⟨hc, q', hq', hq'c, hcf⟩
    refine ⟨by simpa [splitAtNthTrue] using hc, q', ?_, ?_, ?_⟩
    · simpa [splitAtNthTrue] using hq'
    · simpa using hq'c
    · simp only [splitAtNthTrue, count_cons_self, gapList]
      cases hg : gapList l with
      | nil => exact (gapList_ne_nil l hg).elim
      | cons n ns =>
        simp only [hg] at hcf
        simp [List.take_succ_cons, List.sum_cons, hcf]
        omega
  | 1, true :: l =>
    refine ⟨by simp [splitAtNthTrue], l, rfl, by simp, ?_⟩
    simp [splitAtNthTrue, gapList]
  | r + 2, true :: l =>
    have ih := splitAtNthTrue_spec (r := r + 1) (l := l) (by omega) (by simp at hr2; omega)
    rcases ih with ⟨hc, q', hq', hq'c, hcf⟩
    refine ⟨?_, q', ?_, ?_, ?_⟩
    · simp only [splitAtNthTrue, count_cons_self, hc]
      omega
    · simpa [splitAtNthTrue] using hq'
    · simp at hq'c ⊢; omega
    · simp [splitAtNthTrue, gapList, hcf]

private lemma not_sublist_of_false_gt_left {u₁ u₂ l₁ l₂ : List Bool}
    (hsub : u₁ ++ u₂ <+ l₁ ++ (true :: l₂)) (hfalse : l₁.count false < u₁.count false) :
    u₂.count true ≤ l₂.count true := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨x, y, hxy, hx, hy⟩ := hsub
  have hx_false : x.count false ≤ l₁.count false := hx.count_le false
  have hx_len : x.length < u₁.length := by
    by_contra hge
    have hle : u₁.length ≤ x.length := by omega
    have hu₁_pref : u₁ <+: x := by
      have : x <+: u₁ ++ u₂ := ⟨y, hxy.symm⟩
      exact List.prefix_of_prefix_length_le (List.prefix_append u₁ u₂) this hle
    have := hu₁_pref.sublist.count_le false
    omega
  have hx_pref : x <+: u₁ :=
    List.prefix_of_prefix_length_le ⟨y, hxy.symm⟩ (List.prefix_append u₁ u₂) (by omega)
  obtain ⟨z, hz⟩ := hx_pref
  have hy_eq : z ++ u₂ = y := by
    have : x ++ (z ++ u₂) = x ++ y := by
      rw [← List.append_assoc, hz, hxy]
    exact List.append_cancel_left this
  rw [← hy_eq] at hy
  have hz_false : 0 < z.count false := by
    have h1 := congrArg (List.count false) hz
    simp only [List.count_append] at h1
    omega
  have hmem_false : false ∈ z := List.count_pos_iff.mp hz_false
  obtain ⟨z₁, z₂, rfl⟩ := List.append_of_mem hmem_false
  rw [List.append_assoc, List.cons_append] at hy
  have hpost : false :: (z₂ ++ u₂) <+ true :: l₂ :=
    Sublist.trans (sublist_append_right z₁ _) hy
  cases hpost with
  | cons _ hsub' =>
    have hsub_u2 : u₂ <+ false :: (z₂ ++ u₂) := (sublist_append_right z₂ u₂).cons false
    exact (hsub_u2.trans hsub').count_le true

private lemma not_sublist_of_false_gt_right {u₁ u₂ l₁ l₂ : List Bool}
    (hsub : u₁ ++ u₂ <+ l₁ ++ (true :: l₂)) (hfalse : l₂.count false < u₂.count false) :
    u₁.count true ≤ l₁.count true := by
  have hrev := hsub.reverse
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at hrev
  have hfalse' : l₂.reverse.count false < u₂.reverse.count false := by
    simpa [List.count_reverse] using hfalse
  have h := not_sublist_of_false_gt_left hrev hfalse'
  simpa [List.count_reverse] using h

private lemma exists_sublist_with_min_false (p : List Bool) :
    ∀ k a : ℕ, a ≤ p.count false → a ≤ k → k ≤ p.length →
      ∃ u : List Bool, u <+ p ∧ u.length = k ∧ a ≤ u.count false := by
  intro k a ha hak hklen
  have hsum := count_true_add_count_false p
  let t := min (k - a) (p.count true)
  have ht1 : t ≤ p.count true := min_le_right _ _
  have ht2 : t ≤ k := by have : t ≤ k - a := min_le_left _ _; omega
  have ht3 : k - t ≤ p.count false := by
    rcases le_total (k - a) (p.count true) with hle | hle
    · have ht_eq : t = k - a := min_eq_left hle
      omega
    · have ht_eq : t = p.count true := min_eq_right hle
      omega
  obtain ⟨u, husub, hulen, huct⟩ := exists_sublist_count_true_eq p k t hklen ht1 ht2 ht3
  have hu_sum := count_true_add_count_false u
  have hau : a ≤ u.count false := by
    have : t ≤ k - a := min_le_left _ _
    omega
  exact ⟨u, husub, hulen, hau⟩

private lemma sum_le_sum_of_forall_getElem :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      (∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), l₁[i] ≤ l₂[i]) →
      l₁.sum ≤ l₂.sum
  | [], [], _, _ => le_rfl
  | x :: xs, y :: ys, hlen, hle => by
    have h0 : x ≤ y := hle 0 (by simp) (by simp)
    have ih := sum_le_sum_of_forall_getElem (l₁ := xs) (l₂ := ys) (by simpa using hlen)
      fun i hi₁ hi₂ ↦ hle (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂)
    simp only [List.sum_cons]
    omega

private lemma eq_take_add_singleton (l : List ℕ) {k : ℕ} (hk : k + 1 = l.length) :
    l = l.take k ++ [l[k]!] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  by_cases h : i < k
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · have hik : i = k := by omega
    subst i
    rw [List.getElem_append_right (by simp)]
    have hk_lt : k < l.length := by omega
    simp [show k - min k l.length = 0 by omega, getElem!_pos l k hk_lt]

private lemma take_eq_take_of_forall_lt {l₁ l₂ : List ℕ} {k : ℕ}
    (hk₁ : k ≤ l₁.length) (hk₂ : k ≤ l₂.length)
    (h : ∀ i < k, l₁[i]! = l₂[i]!) : l₁.take k = l₂.take k := by
  refine List.ext_getElem (by simp [hk₁, hk₂]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_take] at hi₁
  have hik : i < k := by omega
  simp only [List.getElem_take]
  have hget := h i hik
  rwa [getElem!_pos l₁ i (by omega), getElem!_pos l₂ i (by omega)] at hget

private lemma take_succ_eq_take_append {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]!] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_take] at hi₁
  by_cases h : i < k
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
  · have hik : i = k := by omega
    subst i
    rw [List.getElem_append_right (by simp), List.getElem_take]
    simp [show k - min k l.length = 0 by omega, getElem!_pos l k hk]

private lemma le_sum_of_mem_nat : ∀ {a : ℕ} {l : List ℕ}, a ∈ l → a ≤ l.sum
  | _, [], h => by simp at h
  | _, _ :: _, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp [List.sum_cons]
    · have ih := le_sum_of_mem_nat hmem
      simp only [List.sum_cons]
      omega

private lemma dress_erdos_arith_contra {m T F r A A' len : ℕ}
    (hTF : T + F = len) (hup : len ≤ 2 * m - 1)
    (hrT : r ≤ T) (hAA' : A' < A) (hAF : A ≤ F)
    (nh6a : ¬ A' + 1 + (T - r + 1) ≤ m) (nh6b : ¬ r + (F - A + 1) ≤ m) : False := by
  omega

private lemma eq_of_kSpectrum_eq_bool_dir {m T F : ℕ}
    (v v' : List Bool) (hvlen : v.length = v'.length) (hvup : v.length ≤ 2 * m - 1)
    (hvT : v.count true = T) (hv'T : v'.count true = T)
    (hvF : v.count false = F) (hv'F : v'.count false = F)
    (hvspec : v.kSpectrum m = v'.kSpectrum m)
    (hvsmall : ∀ i < (gapList v).length,
      (gapList v)[i]! < m - T ∨ (gapList v')[i]! < m - T →
        (gapList v)[i]! = (gapList v')[i]!)
    {j : ℕ} (hj_lt : j < (gapList v).length)
    (hvpref : ∀ i < j, (gapList v)[i]! = (gapList v')[i]!)
    (hj_gt : (gapList v')[j]! < (gapList v)[j]!) : False := by
  set s := m - T
  have hgv_len : (gapList v).length = T + 1 := by rw [gapList_length, hvT]
  have hgv'_len : (gapList v').length = T + 1 := by rw [gapList_length, hv'T]
  have hgv_sum : (gapList v).sum = F := by rw [gapList_sum, hvF]
  have hgv'_sum : (gapList v').sum = F := by rw [gapList_sum, hv'F]
  have hj_lt_T : j < T := by
    by_contra hjT
    have hj_eq : j = T := by omega
    subst j
    have hsum_eq : (gapList v).sum = ((gapList v).take T).sum + (gapList v)[T]! := by
      have hv_split := eq_take_add_singleton (gapList v) hgv_len.symm
      conv_lhs => rw [hv_split, List.sum_append, List.sum_singleton]
    have hsum'_eq : (gapList v').sum = ((gapList v').take T).sum + (gapList v')[T]! := by
      have hv'_split := eq_take_add_singleton (gapList v') hgv'_len.symm
      conv_lhs => rw [hv'_split, List.sum_append, List.sum_singleton]
    have htake : (gapList v).take T = (gapList v').take T :=
      take_eq_take_of_forall_lt (by omega) (by omega) hvpref
    have htake_sum : ((gapList v).take T).sum = ((gapList v').take T).sum :=
      congrArg List.sum htake
    omega
  have hj_small : s ≤ (gapList v')[j]! ∧ s ≤ (gapList v)[j]! := by
    by_contra hnot
    have heq := hvsmall j hj_lt (by omega)
    omega
  set r := j + 1
  have hr1 : 1 ≤ r := by omega
  have hrT : r ≤ T := by omega
  have hex_pq : ∃ p q : List Bool, p ++ q = v ∧ p.count true = r - 1 ∧
      ∃ q' : List Bool, q = true :: q' ∧ q'.count true = v.count true - r ∧
        p.count false = ((gapList v).take r).sum := by
    have hsp := splitAtNthTrue_spec (r := r) (l := v) hr1 (by omega)
    exact ⟨(splitAtNthTrue r v).1, (splitAtNthTrue r v).2, splitAtNthTrue_append r v,
      hsp.1, hsp.2⟩
  obtain ⟨p, q, hpq_eq, hp_true, q', hq_eq, hq'_true, hp_false⟩ := hex_pq
  have hex_pq' : ∃ p' q2' : List Bool, p' ++ q2' = v' ∧ p'.count true = r - 1 ∧
      ∃ q2'' : List Bool, q2' = true :: q2'' ∧ q2''.count true = v'.count true - r ∧
        p'.count false = ((gapList v').take r).sum := by
    have hsp' := splitAtNthTrue_spec (r := r) (l := v') hr1 (by omega)
    exact ⟨(splitAtNthTrue r v').1, (splitAtNthTrue r v').2, splitAtNthTrue_append r v',
      hsp'.1, hsp'.2⟩
  obtain ⟨p', q2', hp'q'_eq, hp'_true, q2'', hq'_eq, hq2''_true, hp'_false⟩ := hex_pq'
  set A := p.count false
  set A' := p'.count false
  have htake_diff : A - A' = (gapList v)[j]! - (gapList v')[j]! ∧ A' < A := by
    have htake_eq : (gapList v).take j = (gapList v').take j :=
      take_eq_take_of_forall_lt (by omega) (by omega) hvpref
    have htake_r : (gapList v).take r = (gapList v).take j ++ [(gapList v)[j]!] :=
      take_succ_eq_take_append (by omega)
    have htake'_r : (gapList v').take r = (gapList v').take j ++ [(gapList v')[j]!] :=
      take_succ_eq_take_append (by omega)
    rw [hp_false, htake_r, List.sum_append, List.sum_singleton]
    rw [hp'_false, htake'_r, htake_eq, List.sum_append, List.sum_singleton]
    omega
  have hA'_ge_s : s ≤ A' := by
    have htake'_r : (gapList v').take r = (gapList v').take j ++ [(gapList v')[j]!] :=
      take_succ_eq_take_append (by omega)
    have hsum_take : (gapList v')[j]! ≤ ((gapList v').take r).sum := by
      rw [htake'_r, List.sum_append, List.sum_singleton]
      exact Nat.le_add_left _ _
    omega
  have hFA_ge_s : s ≤ F - A := by
    have hex_h : ∃ h, j < h ∧ h < T + 1 ∧ (gapList v)[h]! < (gapList v')[h]! := by
      by_contra hno
      push Not at hno
      have hge : ∀ i < T + 1, (gapList v')[i]! ≤ (gapList v)[i]! := by
        intro i hi
        rcases Nat.lt_trichotomy i j with h1 | rfl | h1
        · exact le_of_eq (hvpref i h1).symm
        · exact le_of_lt hj_gt
        · exact hno i h1 hi
      have hsum_diff : ((gapList v').drop r).sum ≤ ((gapList v).drop r).sum := by
        have hdrop_len : ((gapList v').drop r).length = ((gapList v).drop r).length := by
          simp [hgv_len, hgv'_len]
        refine sum_le_sum_of_forall_getElem hdrop_len fun k hk₁ hk₂ ↦ ?_
        simp only [List.length_drop, hgv'_len] at hk₁
        have hrk1 : r + k < (gapList v').length := by omega
        have hrk2 : r + k < (gapList v).length := by omega
        rw [List.getElem_drop, List.getElem_drop]
        have h1 := hge (r + k) (by omega)
        rwa [getElem!_pos (gapList v') (r + k) hrk1, getElem!_pos (gapList v) (r + k) hrk2] at h1
      have hfull_v : (gapList v).sum = ((gapList v).take r).sum + ((gapList v).drop r).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hfull_v' : (gapList v').sum = ((gapList v').take r).sum + ((gapList v').drop r).sum :=
        by rw [← List.sum_append, List.take_append_drop]
      omega
    obtain ⟨h, hjh, hhT, hgh⟩ := hex_h
    have hs_gh : s ≤ (gapList v)[h]! := by
      by_contra hnot
      have heq := hvsmall h (by omega) (by omega)
      omega
    have hdrop_sum : ((gapList v).drop r).sum = F - A := by
      have h1 : (gapList v).sum = ((gapList v).take r).sum + ((gapList v).drop r).sum := by
        rw [← List.sum_append, List.take_append_drop]
      omega
    have hmem_drop : (gapList v)[h]! ∈ (gapList v).drop r := by
      have : (gapList v)[h]! = ((gapList v).drop r)[h - r]'(by simp [hgv_len]; omega) := by
        simp [getElem!_pos, (by omega : h < (gapList v).length), List.getElem_drop,
          show r + (h - r) = h by omega]
      rw [this]
      exact List.getElem_mem _
    have hle_sum : (gapList v)[h]! ≤ ((gapList v).drop r).sum :=
      le_sum_of_mem_nat hmem_drop
    omega
  have hp_len : p.length = (r - 1) + A := by
    have := count_true_add_count_false p; omega
  have hp'_len : p'.length = (r - 1) + A' := by
    have := count_true_add_count_false p'; omega
  have hA_le_F : A ≤ F := by
    have h1 : p.count false ≤ v.count false := by
      have : p <+ v := hpq_eq ▸ List.sublist_append_left p q
      exact this.count_le false
    omega
  have hA'_le_F : A' ≤ F := by omega
  have hq'_len_sub : q'.length = (T - r) + (F - A) := by
    have h1 := count_true_add_count_false q'
    have h2 : p.length + q.length = v.length := by rw [← List.length_append, hpq_eq]
    have hv_sum := count_true_add_count_false v
    have hq_len1 : q'.length + 1 = q.length := by rw [hq_eq, List.length_cons]
    omega
  have hq2''_false : q2''.count false = F - A' := by
    have h1 := count_true_add_count_false q2''
    have h2 : p'.length + q2'.length = v'.length := by rw [← List.length_append, hp'q'_eq]
    have hv'_sum := count_true_add_count_false v'
    have hq2'_len1 : q2''.length + 1 = q2'.length := by rw [hq'_eq, List.length_cons]
    omega
  have hq2''_len : q2''.length = (T - r) + (F - A') := by
    have := count_true_add_count_false q2''; omega
  by_cases h6a : A' + 1 + (T - r + 1) ≤ m
  · have hm_p : m - (T - r + 1) ≤ p.length := by omega
    obtain ⟨u₁, hu₁sub, hu₁len, hu₁false⟩ :=
      exists_sublist_with_min_false p (m - (T - r + 1)) (A' + 1) (by omega) (by omega) hm_p
    have hrep_sub : replicate (T - r + 1) true <+ q := by
      rw [List.replicate_sublist_iff, hq_eq, List.count_cons_self, hq'_true]
      omega
    let w_test := u₁ ++ replicate (T - r + 1) true
    have hw_mem : w_test ∈ v.kSpectrum m := by
      rw [mem_kSpectrum_iff]
      refine ⟨?_, ?_⟩
      · rw [← hpq_eq]
        exact hu₁sub.append hrep_sub
      · simp [w_test, hu₁len]; omega
    rw [hvspec, mem_kSpectrum_iff, ← hp'q'_eq, hq'_eq] at hw_mem
    have hlt_false : p'.count false < u₁.count false := by omega
    have hcontra := not_sublist_of_false_gt_left hw_mem.1 hlt_false
    simp only [count_replicate, beq_self_eq_true, ite_true, hq2''_true] at hcontra
    omega
  · by_cases h6b : r + (F - A + 1) ≤ m
    · have hm_q'' : m - r ≤ q2''.length := by omega
      obtain ⟨u₂, hu₂sub, hu₂len, hu₂false⟩ :=
        exists_sublist_with_min_false q2'' (m - r) (F - A + 1) (by omega) (by omega) hm_q''
      have hrep_sub : replicate r true <+ p' ++ [true] := by
        rw [List.replicate_sublist_iff, List.count_append, List.count_singleton_self, hp'_true]
        exact Nat.le_of_eq (Nat.sub_add_cancel hr1).symm
      let w_test := replicate r true ++ u₂
      have hw_mem : w_test ∈ v'.kSpectrum m := by
        rw [mem_kSpectrum_iff]
        refine ⟨?_, ?_⟩
        · have hsplit : v' = (p' ++ [true]) ++ q2'' := by
            rw [← hp'q'_eq, hq'_eq, List.append_assoc]; rfl
          rw [hsplit]
          exact hrep_sub.append hu₂sub
        · simp [w_test, hu₂len]; omega
      rw [← hvspec, mem_kSpectrum_iff] at hw_mem
      have hq'_false : q'.count false = F - A := by
        have := count_true_add_count_false q'
        omega
      have hsub_test : replicate r true ++ u₂ <+ p ++ (true :: q') := by
        simpa [w_test, ← hpq_eq, hq_eq] using hw_mem.1
      have hlt_false : q'.count false < u₂.count false := by omega
      have hcontra := not_sublist_of_false_gt_right
        (u₁ := replicate r true) (u₂ := u₂) (l₁ := p) (l₂ := q') hsub_test hlt_false
      simp only [count_replicate, beq_self_eq_true, ite_true] at hcontra
      omega
    · have hv_sum := count_true_add_count_false v
      exact dress_erdos_arith_contra (by omega) hvup hrT
        htake_diff.2 hA_le_F h6a h6b

private lemma eq_of_kSpectrum_eq_bool {m : ℕ} {w w' : List Bool}
    (hm : 1 ≤ m) (hlen : w.length = w'.length) (hm_len : m ≤ w.length)
    (hupper : w.length ≤ 2 * m - 1) (hspec : w.kSpectrum m = w'.kSpectrum m) :
    w = w' := by
  by_cases hm1 : m = 1
  · subst hm1
    have hlen1 : w.length = 1 := by omega
    have hwmem : w ∈ w'.kSpectrum 1 := by rw [← hspec, ← hlen1]; simp
    exact (mem_kSpectrum_iff.mp hwmem).1.eq_of_length (by omega)
  obtain ⟨hc_true, hc_false⟩ := count_eq_of_kSpectrum_eq_bool hm_len hlen hupper hspec
  -- WLOG `w.count true ≤ m - 1` by mapping `Bool.not` if needed.
  suffices hmain : ∀ u u' : List Bool, u.length = u'.length → m ≤ u.length →
      u.length ≤ 2 * m - 1 → u.count true = u'.count true → u.count false = u'.count false →
      u.count true ≤ m - 1 → u.kSpectrum m = u'.kSpectrum m → u = u' by
    have hsum := count_true_add_count_false w
    by_cases hT : w.count true ≤ m - 1
    · exact hmain w w' hlen hm_len hupper hc_true hc_false hT hspec
    · have hF : w.count false ≤ m - 1 := by omega
      have hflip_spec : (w.map Bool.not).kSpectrum m = (w'.map Bool.not).kSpectrum m := by
        rw [kSpectrum_map, hspec, ← kSpectrum_map]
      have hct_not : ∀ l : List Bool, (l.map Bool.not).count true = l.count false := by
        intro l; induction l with | nil => simp | cons b xs ih => cases b <;> simp [ih]
      have hcf_not : ∀ l : List Bool, (l.map Bool.not).count false = l.count true := by
        intro l; induction l with | nil => simp | cons b xs ih => cases b <;> simp [ih]
      have heq := hmain (w.map Bool.not) (w'.map Bool.not) (by simpa using hlen)
        (by simpa using hm_len) (by simpa using hupper) (by simpa [hct_not] using hc_false)
        (by simpa [hcf_not] using hc_true) (by simpa [hct_not] using hF) hflip_spec
      have hnot_inj : Function.Injective Bool.not := fun a b h ↦ by
        cases a <;> cases b <;> simp_all
      exact List.map_injective_iff.mpr hnot_inj heq
  intro u u' hulen hum hu_upper hct hcf hT huspec
  set T := u.count true
  set F := u.count false
  set s := m - T
  have hs_pos : 1 ≤ s := by omega
  have hu_sum := count_true_add_count_false u
  have hs_le_F : s ≤ F := by omega
  by_cases hT0 : T = 0
  · have hu_rep : u = replicate F false :=
      eq_replicate_iff.mpr ⟨by omega, fun x hx ↦ by
        cases x
        · rfl
        · have : 0 < u.count true := List.count_pos_iff.mpr hx; omega⟩
    have hu'_rep : u' = replicate F false :=
      eq_replicate_iff.mpr ⟨by omega, fun x hx ↦ by
        cases x
        · rfl
        · have : 0 < u'.count true := List.count_pos_iff.mpr hx; omega⟩
    exact hu_rep.trans hu'_rep.symm
  let g := gapList u
  let g' := gapList u'
  have hg_len : g.length = T + 1 := gapList_length u
  have hg'_len : g'.length = T + 1 := by simp [g', gapList_length, ← hct, T]
  have hglen_eq : g.length = g'.length := hg_len.trans hg'_len.symm
  have hg_sum : g.sum = F := gapList_sum u
  have hg'_sum : g'.sum = F := by simp [g', gapList_sum, ← hcf, F]
  have hog : ofGapList g = u := ofGapList_gapList u
  have hog' : ofGapList g' = u' := ofGapList_gapList u'
  have hs_le_g : s ≤ g.sum := by rw [hg_sum]; exact hs_le_F
  have hsmall := gapList_eq_of_lt_s hglen_eq (hg_sum.trans hg'_sum.symm) hs_le_g
    (by rwa [hog, hog', hg_len, show T + 1 - 1 + s = m by omega])
  by_contra hne
  have hg_ne : g ≠ g' := fun h ↦ hne (by rw [← hog, ← hog', h])
  have hex_diff : ∃ j : ℕ, j < g.length ∧ g[j]? ≠ g'[j]? := by
    by_contra hall
    push Not at hall
    apply hg_ne
    exact List.ext_getElem hglen_eq fun j hj₁ hj₂ ↦ by
      have := hall j hj₁
      rwa [getElem?_pos g j hj₁, getElem?_pos g' j hj₂, Option.some.injEq] at this
  let j := Nat.find hex_diff
  have hj_spec : j < g.length ∧ g[j]? ≠ g'[j]? := Nat.find_spec hex_diff
  have hj_lt : j < g.length := hj_spec.1
  have hj_lt' : j < g'.length := hglen_eq ▸ hj_lt
  have hj_ne : g[j] ≠ g'[j] := by
    intro heq
    apply hj_spec.2
    rw [getElem?_pos g j hj_lt, getElem?_pos g' j hj_lt', heq]
  have hpref : ∀ i (hi : i < j),
      g[i]'(hi.trans hj_lt) = g'[i]'(hglen_eq ▸ hi.trans hj_lt) := by
    intro i hi
    have hnot : ¬ (i < g.length ∧ g[i]? ≠ g'[i]?) := Nat.find_min hex_diff hi
    push Not at hnot
    have hi_g : i < g.length := hi.trans hj_lt
    have hi_g' : i < g'.length := hglen_eq ▸ hi_g
    have heq? := hnot hi_g
    rw [getElem?_pos g i hi_g, getElem?_pos g' i hi_g'] at heq?
    exact Option.some.inj heq?
  rcases Nat.lt_trichotomy g'[j] g[j] with hlt | heq | hgt
  · refine eq_of_kSpectrum_eq_bool_dir u u' hulen hu_upper rfl hct.symm rfl hcf.symm
      huspec ?_ hj_lt ?_ ?_
    · intro i hi hlt_s
      rw [getElem!_pos g i hi, getElem!_pos g' i (hglen_eq ▸ hi)] at hlt_s ⊢
      exact hsmall i hi hlt_s
    · intro i hi
      have hi_g : i < g.length := hi.trans hj_lt
      rw [getElem!_pos g i hi_g, getElem!_pos g' i (hglen_eq ▸ hi_g)]
      exact hpref i hi
    · rw [getElem!_pos g' j hj_lt', getElem!_pos g j hj_lt]
      exact hlt
  · exact hj_ne heq.symm
  · refine eq_of_kSpectrum_eq_bool_dir u' u hulen.symm (by omega) hct.symm rfl
      hcf.symm rfl huspec.symm ?_ hj_lt' ?_ ?_
    · intro i hi hlt_s
      have hi' : i < g.length := hglen_eq.symm ▸ hi
      rw [getElem!_pos g' i hi, getElem!_pos g i hi'] at hlt_s ⊢
      exact (hsmall i hi' hlt_s.symm).symm
    · intro i hi
      have hi_g : i < g.length := hi.trans hj_lt
      rw [getElem!_pos g' i (hglen_eq ▸ hi_g), getElem!_pos g i hi_g]
      exact (hpref i hi).symm
    · rw [getElem!_pos g j hj_lt, getElem!_pos g' j hj_lt']
      exact hgt

end List

@[expose] public section

namespace List

section DressErdos

/-- **Dress--Erdős Word Reconstruction Theorem**: any two equal-length words `w, w' : List α` of
length `n` with `m ≤ n ≤ 2 * m - 1` (`1 ≤ m`) are uniquely determined by their `m`-spectra. -/
theorem eq_of_kSpectrum_eq_of_length_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) {w w' : List α} (hlen : w.length = w'.length)
    (hm_len : m ≤ w.length) (hupper : w.length ≤ 2 * m - 1)
    (hspec : w.kSpectrum m = w'.kSpectrum m) :
    w = w' := by
  by_contra hne
  have hex : ∃ i : ℕ, ∃ (hi₁ : i < w.length) (hi₂ : i < w'.length), w[i] ≠ w'[i] := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_get hlen fun i hi₁ hi₂ ↦ hall i hi₁ hi₂
  obtain ⟨i, hi₁, hi₂, hdiff⟩ := hex
  let f : α → Bool := fun x ↦ decide (x = w[i])
  have hf_spec : (w.map f).kSpectrum m = (w'.map f).kSpectrum m := by
    rw [kSpectrum_map, hspec, ← kSpectrum_map]
  have heq_map := eq_of_kSpectrum_eq_bool hm (by simpa using hlen)
    (by simpa using hm_len) (by simpa using hupper) hf_spec
  have hget := congrArg (fun l : List Bool ↦ l[i]?) heq_map
  rw [getElem?_pos _ _ (by simpa using hi₁), getElem?_pos _ _ (by simpa using hi₂)] at hget
  simp only [List.getElem_map, f, Option.some.injEq] at hget
  have h2 : decide (w'[i] = w[i]) = false := decide_eq_false hdiff.symm
  rw [decide_true, h2] at hget
  exact Bool.noConfusion hget

/-- Dress--Erdős reconstruction at spectrum length `k + 1` for words of equal length at most
`2 * k` (`k + 1 ≤ |w| = |w'| ≤ 2 * k`). -/
theorem eq_of_succ_kSpectrum_eq_of_length_le {α : Type*} [DecidableEq α] {k : ℕ}
    {w w' : List α} (hlen : w.length = w'.length)
    (hk_len : k + 1 ≤ w.length) (hupper : w.length ≤ 2 * k)
    (hspec : w.kSpectrum (k + 1) = w'.kSpectrum (k + 1)) :
    w = w' :=
  eq_of_kSpectrum_eq_of_length_eq (by omega) hlen hk_len (by omega) hspec

/-- Sharpness of the Dress--Erdős bound `n ≤ 2 * m - 1`: for `m = 1` and `n = 2`, `[false, true]`
and `[true, false]` have equal `1`-spectra yet are distinct. -/
theorem kSpectrum_one_bool_sharpness :
    ([false, true] : List Bool).kSpectrum 1 = ([true, false] : List Bool).kSpectrum 1 ∧
      ([false, true] : List Bool) ≠ [true, false] := by
  decide

end DressErdos

end List

namespace Subword

section Spectrum

variable {α : Type*} [DecidableEq α]

/-- The $k$-spectrum of `w : Subword α`: all subwords of `w` of length `k`, extracted from
`w.subwordFinsetIic`. -/
def kSpectrum (w : Subword α) (k : ℕ) : Finset (Subword α) :=
  w.subwordFinsetIic.filter fun u ↦ u.length = k

/-- Definitional unfolding of `Subword.kSpectrum`. -/
lemma kSpectrum_def (w : Subword α) (k : ℕ) :
    w.kSpectrum k = w.subwordFinsetIic.filter fun u ↦ u.length = k :=
  rfl

/-- Membership in `Subword.kSpectrum`. -/
@[simp, grind =]
lemma mem_kSpectrum_iff {u w : Subword α} {k : ℕ} :
    u ∈ w.kSpectrum k ↔ u ≤ w ∧ u.length = k := by
  simp [kSpectrum_def]

/-- Bridge between `Subword.kSpectrum` and `List.kSpectrum`. -/
lemma kSpectrum_toSubword (w : List α) (k : ℕ) :
    (toSubword w).kSpectrum k = (w.kSpectrum k).map toSubword.toEmbedding := by
  ext u
  cases u using Subword.rec with
  | ofList l =>
    simp [mem_kSpectrum_iff, List.mem_kSpectrum_iff]

/-- Cardinality of `Subword.kSpectrum` equals cardinality of `List.kSpectrum`. -/
@[simp]
lemma card_kSpectrum_toSubword (w : List α) (k : ℕ) :
    ((toSubword w).kSpectrum k).card = (w.kSpectrum k).card := by
  rw [kSpectrum_toSubword, Finset.card_map]

/-- The full $k$-spectrum of `w : Subword α`: all subwords of `w` of length at most `k`. -/
def fullKSpectrum (w : Subword α) (k : ℕ) : Finset (Subword α) :=
  w.subwordFinsetIic.filter fun u ↦ u.length ≤ k

/-- Definitional unfolding of `Subword.fullKSpectrum`. -/
lemma fullKSpectrum_def (w : Subword α) (k : ℕ) :
    w.fullKSpectrum k = w.subwordFinsetIic.filter fun u ↦ u.length ≤ k :=
  rfl

/-- Membership in `Subword.fullKSpectrum`. -/
@[simp, grind =]
lemma mem_fullKSpectrum_iff {u w : Subword α} {k : ℕ} :
    u ∈ w.fullKSpectrum k ↔ u ≤ w ∧ u.length ≤ k := by
  simp [fullKSpectrum_def]

/-- Bridge between `Subword.fullKSpectrum` and `List.fullKSpectrum`. -/
lemma fullKSpectrum_toSubword (w : List α) (k : ℕ) :
    (toSubword w).fullKSpectrum k = (w.fullKSpectrum k).map toSubword.toEmbedding := by
  ext u
  cases u using Subword.rec with
  | ofList l =>
    simp [mem_fullKSpectrum_iff, List.mem_fullKSpectrum_iff]

end Spectrum

/-- **Dress--Erdős Word Reconstruction** stated directly on `Subword α`. -/
theorem eq_of_kSpectrum_eq_of_length_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) {w w' : Subword α} (hlen : w.length = w'.length)
    (hm_len : m ≤ w.length) (hupper : w.length ≤ 2 * m - 1)
    (hspec : w.kSpectrum m = w'.kSpectrum m) :
    w = w' := by
  have hspec' : (ofSubword w).kSpectrum m = (ofSubword w').kSpectrum m := by
    have hmap : ((ofSubword w).kSpectrum m).map toSubword.toEmbedding =
        ((ofSubword w').kSpectrum m).map toSubword.toEmbedding := by
      simpa only [← kSpectrum_toSubword, toSubword_ofSubword] using hspec
    ext u
    have hmem := congrArg (fun S : Finset (Subword α) ↦ toSubword u ∈ S) hmap
    simpa [Finset.mem_map, toSubword_inj] using hmem
  have heq := List.eq_of_kSpectrum_eq_of_length_eq hm
    (by simpa using hlen) (by simpa using hm_len) (by simpa using hupper) hspec'
  exact ofSubword_inj.mp heq

end Subword
