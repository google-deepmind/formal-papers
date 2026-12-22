module

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicSum

/-!
# Mixed-Monotone Multiple Sums and Strict-Endpoint Bridges

This module develops proper prefix-sum sets of integer compositions, mixed weak/strict
monotonicity predicates on finite tuples, fixed-endpoint strict-monotone sum bridges to
`MultipleZeta.qHarmonicSum`, and generic mixed-monotone product sums over commutative semirings:
* proper prefix-sum sets `MultipleZeta.prefixSumSet` of compositions $\mathbf{s}$ together with
  empty, singleton, right-append, all-ones, and strict-bounds APIs;
* the mixed monotonicity predicate `MultipleZeta.MixedMono` requiring monotonicity everywhere and
  strict increase at positions $i + 1 \in I$, with adjacent-coordinate characterization,
  decidability, and specializations to empty and all-ones constraint sets;
* bridge identities relating fixed-endpoint and summed strict-monotone product sums to
  `MultipleZeta.qHarmonicSum`;
* the mixed-monotone product sum `MultipleZeta.mixedMonoSum` over a commutative semiring $K$,
  boundary evaluations, splitting recurrences (`MultipleZeta.mixedMonoSum_succ_of_notMem` and
  `MultipleZeta.mixedMonoSum_succ_of_mem`) by membership of the final step in $I$, width casting,
  and a concrete evaluation witness over $\mathbb{Q}$.

## Main declarations

- `MultipleZeta.prefixSumSet`: set of proper prefix sums
  $\{\sum_{i=1}^m s_i : 1 \le m < |\mathbf{s}|\}$
- `MultipleZeta.MixedMono`: mixed weak/strict monotonicity on `Fin w → α` indexed by
  `I : Finset ℕ`
- `MultipleZeta.sum_strictMono_last_eq_mul_qHarmonicSum`,
  `MultipleZeta.sum_Icc_strictMono_last_eq_qHarmonicSum`: bridges between strict-monotone
  last-coordinate sums and `MultipleZeta.qHarmonicSum`
- `MultipleZeta.mixedMonoSum`: mixed-monotone product sum
  $\sum_{j : \mathrm{MixedMono}\,I\,j} \prod_i f(j_i + 1)$ over a commutative semiring $K$
- `MultipleZeta.mixedMonoSum_succ_of_notMem`, `MultipleZeta.mixedMonoSum_succ_of_mem`:
  upper-bound step recurrences for `MultipleZeta.mixedMonoSum`
- `MultipleZeta.mixedMonoSum_cast`: width-cast congruence for `MultipleZeta.mixedMonoSum`
- `MultipleZeta.mixedMonoSum_one_two_witness`: concrete evaluation witness for `[1, 2]` over
  $\mathbb{Q}$

## References

* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Finset

section PrefixSumAndMixedMono

/-- The set of proper prefix sums $I(\mathbf{s}) = \{\sum_{i=1}^m s_i : 1 \le m < |\mathbf{s}|\}$
of a list `s : List ℕ`. -/
def prefixSumSet (s : List ℕ) : Finset ℕ :=
  (Finset.Ico 1 s.length).image fun m ↦ (s.take m).sum

/-- Explicit definition of `MultipleZeta.prefixSumSet`. -/
theorem prefixSumSet_def (s : List ℕ) :
    prefixSumSet s = (Finset.Ico 1 s.length).image fun m ↦ (s.take m).sum := by
  unfold prefixSumSet; rfl

/-- Membership characterization for `MultipleZeta.prefixSumSet`. -/
@[simp, grind =] theorem mem_prefixSumSet (s : List ℕ) (x : ℕ) :
    x ∈ prefixSumSet s ↔ ∃ m, 1 ≤ m ∧ m < s.length ∧ (s.take m).sum = x := by
  rw [prefixSumSet_def, Finset.mem_image]; simp [Finset.mem_Ico, and_assoc]

/-- The proper prefix-sum set of the empty list is empty. -/
@[simp, grind =] theorem prefixSumSet_nil : prefixSumSet [] = ∅ := by simp [prefixSumSet_def]

/-- The proper prefix-sum set of a singleton list is empty. -/
@[simp, grind =] theorem prefixSumSet_singleton (a : ℕ) : prefixSumSet [a] = ∅ := by
  simp [prefixSumSet_def]

/-- Independence of `prefixSumSet (s ++ [a])` from the appended last entry `a`. -/
theorem prefixSumSet_append_singleton_eq (s : List ℕ) (a : ℕ) :
    prefixSumSet (s ++ [a]) = (Finset.Ico 1 (s.length + 1)).image fun m ↦ (s.take m).sum := by
  rw [prefixSumSet_def, List.length_append, List.length_singleton]
  refine Finset.image_congr fun m hm ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Ico] at hm
  rw [List.take_append_of_le_length (by omega)]

/-- Right-appending a singleton preserves `prefixSumSet` regardless of the last entry's value. -/
theorem prefixSumSet_append_singleton_congr (s : List ℕ) (a b : ℕ) :
    prefixSumSet (s ++ [a]) = prefixSumSet (s ++ [b]) := by
  rw [prefixSumSet_append_singleton_eq, prefixSumSet_append_singleton_eq]

/-- Right-appending a singleton to a nonempty list `s` inserts `s.sum` into `prefixSumSet s`. -/
theorem prefixSumSet_append_singleton {s : List ℕ} (hs : s ≠ []) (a : ℕ) :
    prefixSumSet (s ++ [a]) = insert s.sum (prefixSumSet s) := by
  have hlen : 1 ≤ s.length := List.length_pos_of_ne_nil hs
  have hIco : Finset.Ico 1 (s.length + 1) = insert s.length (Finset.Ico 1 s.length) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [prefixSumSet_append_singleton_eq, hIco, Finset.image_insert, List.take_length,
    prefixSumSet_def]

/-- For the all-ones list `List.replicate r 1`, the proper prefix-sum set is `Finset.Ico 1 r`. -/
theorem prefixSumSet_replicate_one (r : ℕ) :
    prefixSumSet (List.replicate r 1) = Finset.Ico 1 r := by
  ext x; rw [mem_prefixSumSet, Finset.mem_Ico]
  simp only [List.length_replicate, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]
  refine ⟨?_, fun hx ↦ ⟨x, hx.1, hx.2, min_eq_left hx.2.le⟩⟩
  rintro ⟨m, hm1, hmr, rfl⟩; rw [min_eq_left hmr.le]; exact ⟨hm1, hmr⟩

/-- Every element of `prefixSumSet s` lies strictly between `0` and `s.sum` when all entries of
`s` are positive. -/
theorem pos_and_lt_sum_of_mem_prefixSumSet {s : List ℕ} (hs : ∀ si ∈ s, 1 ≤ si) {x : ℕ}
    (hx : x ∈ prefixSumSet s) : 1 ≤ x ∧ x < s.sum := by
  rw [mem_prefixSumSet] at hx; rcases hx with ⟨m, hm1, hmlt, rfl⟩
  have h0 : 1 ≤ s[0]'(by omega) := hs _ (List.getElem_mem _)
  have hm : 1 ≤ s[m]'hmlt := hs _ (List.getElem_mem _)
  have hsum_take : s[0]'(by omega) ≤ (s.take m).sum := by
    have hlt : 0 < (s.take m).length := by simp; omega
    rw [← List.getElem_take (h := hlt)]; exact List.le_sum_of_mem (List.getElem_mem _)
  have hsum_drop : s[m]'hmlt ≤ (s.drop m).sum := by
    have hlt : 0 < (s.drop m).length := by simp [hmlt]
    have hget : (s.drop m)[0]'hlt = s[m]'hmlt := by simp
    rw [← hget]; exact List.le_sum_of_mem (List.getElem_mem _)
  have hsplit : (s.take m).sum + (s.drop m).sum = s.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

/-- A tuple `j : Fin w → α` satisfies `MixedMono I j` if it is monotone and strictly increases
at step `i ↦ i + 1` whenever the 1-based position `i + 1` lies in `I`. -/
def MixedMono (I : Finset ℕ) {w : ℕ} {α : Type*} [Preorder α] (j : Fin w → α) : Prop :=
  Monotone j ∧
    ∀ (i : ℕ) (hi : i + 1 < w), i + 1 ∈ I → j ⟨i, Nat.lt_of_succ_lt hi⟩ < j ⟨i + 1, hi⟩

/-- Explicit definition of `MultipleZeta.MixedMono`. -/
theorem mixedMono_def (I : Finset ℕ) {w : ℕ} {α : Type*} [Preorder α] (j : Fin w → α) :
    MixedMono I j ↔
      Monotone j ∧
        ∀ (i : ℕ) (hi : i + 1 < w), i + 1 ∈ I → j ⟨i, Nat.lt_of_succ_lt hi⟩ < j ⟨i + 1, hi⟩ := by
  unfold MixedMono; rfl

/-- Adjacent-coordinate characterization of `MultipleZeta.MixedMono`. -/
theorem mixedMono_iff_forall_succ (I : Finset ℕ) {w : ℕ} {α : Type*} [Preorder α]
    (j : Fin w → α) :
    MixedMono I j ↔
      ∀ (i : ℕ) (hi : i + 1 < w),
        j ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ j ⟨i + 1, hi⟩ ∧
          (i + 1 ∈ I → j ⟨i, Nat.lt_of_succ_lt hi⟩ < j ⟨i + 1, hi⟩) := by
  cases w with
  | zero =>
    rw [mixedMono_def]
    refine ⟨fun _ i hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ ↦ ⟨fun a ↦ Fin.elim0 a, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ w =>
    rw [mixedMono_def, Fin.monotone_iff_le_succ]
    exact ⟨fun ⟨hm, hs⟩ i hi ↦ ⟨hm ⟨i, Nat.lt_of_succ_lt_succ hi⟩, hs i hi⟩,
      fun h ↦ ⟨fun i ↦ (h i (Nat.succ_lt_succ i.isLt)).1, fun i hi ↦ (h i hi).2⟩⟩

/-- Decidability of `MultipleZeta.MixedMono` over preorders with decidable `≤` and `<`. -/
instance instDecidableMixedMono (I : Finset ℕ) {w : ℕ} {α : Type*} [Preorder α]
    [DecidableRel (α := α) (· ≤ ·)] [DecidableRel (α := α) (· < ·)] (j : Fin w → α) :
    Decidable (MixedMono I j) :=
  match w with
  | 0 =>
    decidable_of_iff True (by
      rw [mixedMono_def]
      exact ⟨fun _ ↦ ⟨fun a ↦ Fin.elim0 a, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
        fun _ ↦ trivial⟩)
  | v + 1 =>
    decidable_of_iff
      (∀ i : Fin v, j i.castSucc ≤ j i.succ ∧ ((i : ℕ) + 1 ∈ I → j i.castSucc < j i.succ))
      (by
        rw [mixedMono_iff_forall_succ]
        exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_of_succ_lt_succ hi⟩,
          fun h i ↦ h i (Nat.succ_lt_succ i.isLt)⟩)

/-- With an empty strict-step set, `MixedMono ∅ j` reduces to `Monotone j`. -/
@[simp, grind =] theorem mixedMono_empty_iff {w : ℕ} {α : Type*} [Preorder α] (j : Fin w → α) :
    MixedMono ∅ j ↔ Monotone j := by simp [mixedMono_def]

/-- On `prefixSumSet (List.replicate r 1) = Finset.Ico 1 r`, `MixedMono` reduces to
`StrictMono`. -/
theorem mixedMono_prefixSumSet_replicate_one_iff {r : ℕ} {α : Type*} [Preorder α]
    (j : Fin r → α) :
    MixedMono (prefixSumSet (List.replicate r 1)) j ↔ StrictMono j := by
  cases r with
  | zero =>
    rw [mixedMono_def]
    refine ⟨fun _ a ↦ Fin.elim0 a,
      fun _ ↦ ⟨fun a ↦ Fin.elim0 a, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ r =>
    rw [prefixSumSet_replicate_one, mixedMono_iff_forall_succ, Fin.strictMono_iff_lt_succ]
    constructor
    · intro h i; have hi : (i : ℕ) + 1 < r + 1 := Nat.succ_lt_succ i.isLt
      exact (h i hi).2 (Finset.mem_Ico.mpr ⟨Nat.succ_pos _, hi⟩)
    · intro h i hi; have hlt := h ⟨i, Nat.lt_of_succ_lt_succ hi⟩; exact ⟨hlt.le, fun _ ↦ hlt⟩

end PrefixSumAndMixedMono

section BridgeLemmas

private lemma strictMono_snoc_aux {α : Type*} [Preorder α] {r : ℕ} {init : Fin r → α}
    {last : α} (hinit : StrictMono init) (hlast : ∀ i : Fin r, init i < last) :
    StrictMono (Fin.snoc init last) := fun i₁ i₂ ↦ by
  refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁ <;>
    refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact (lt_irrefl _ hi).elim
  · exact absurd hi (not_lt_of_ge (Fin.le_last _))
  · simpa using hlast i₁'
  · simpa using hinit (Fin.castSucc_lt_castSucc_iff.mp hi)

private def strictMonoLastSplitEquiv (n k r : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    {u : Fin (r + 1) → Fin n // StrictMono u ∧ (u (Fin.last r) : ℕ) + 1 = k} ≃
      {u' : Fin r → Fin (k - 1) // StrictMono u'} where
  toFun u :=
    ⟨fun i ↦ ⟨(u.val i.castSucc : ℕ), by
        have hlt := Fin.lt_def.mp (u.property.1 (Fin.castSucc_lt_last i)); have hlast :=
            u.property.2; omega⟩,
      fun _ _ hij ↦ u.property.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
  invFun u' :=
    ⟨Fin.snoc (fun i ↦ ⟨(u'.val i : ℕ), by have := (u'.val i).isLt; omega⟩) ⟨k - 1, by omega⟩,
      strictMono_snoc_aux (fun _ _ hij ↦ u'.property hij) (fun i ↦ (u'.val i).isLt),
      by simp only [Fin.snoc_last]; omega⟩
  left_inv u := Subtype.ext (funext fun i ↦ Fin.lastCases
    (by simp only [Fin.snoc_last]; have hlast := u.property.2; exact Fin.ext (by dsimp; omega))
    (fun i' ↦ by simp) i)
  right_inv u' := Subtype.ext (funext fun i ↦ by simp)

/-- Fixed-endpoint inner sum over strictly monotone tuples of length `s.length` with final
value `k` expressed via `qHarmonicSum` of `s.dropLast` at upper bound `k - 1`. -/
theorem sum_strictMono_last_eq_mul_qHarmonicSum {K : Type*} [Field K] (q : K) (n : ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {s : List ℕ} (hs_ne : s ≠ [])
    (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    ∑ u : {u : Fin s.length → Fin n // StrictMono u ∧
        (u ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs_ne) Nat.one_pos⟩ : ℕ) + 1
          = k},
      ∏ i : Fin s.length,
        q ^ (((u.val i : ℕ) + 1) * (s[i] - 1)) / QAnalogue.qInt q ((u.val i : ℕ) + 1) ^ s[i] =
    (q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
      qHarmonicSum q (k - 1) s.dropLast (s.dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1) := by
  have hlen_pos : 0 < s.length := List.length_pos_of_ne_nil hs_ne
  have hdrop_len : s.dropLast.length = s.length - 1 := List.length_dropLast
  have hr : s.length = s.dropLast.length + 1 := by omega
  let r := s.dropLast.length
  let eCast : {u : Fin s.length → Fin n //
      StrictMono u ∧ (u ⟨s.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ : ℕ) + 1 = k} ≃
      {u : Fin (r + 1) → Fin n // StrictMono u ∧ (u (Fin.last r) : ℕ) + 1 = k} :=
    ⟨fun u ↦ ⟨u.val ∘ Fin.cast hr.symm, u.property.1.comp (Fin.cast_strictMono hr.symm),
        by simpa [Fin.last, r, hdrop_len] using u.property.2⟩,
      fun u ↦ ⟨u.val ∘ Fin.cast hr, u.property.1.comp (Fin.cast_strictMono hr),
        by simpa [Fin.last, r, hdrop_len] using u.property.2⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ by simp),
      fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩
  let e := eCast.trans (strictMonoLastSplitEquiv n k r hk1 hkn)
  rw [← e.symm.sum_comp]
  have hterm : ∀ u' : {u' : Fin r → Fin (k - 1) // StrictMono u'},
      (∏ i : Fin s.length,
          q ^ ((((e.symm u').val i : ℕ) + 1) * (s[i] - 1)) /
            QAnalogue.qInt q (((e.symm u').val i : ℕ) + 1) ^ s[i]) =
        (q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
          ∏ i : Fin s.dropLast.length,
            q ^ ((((u'.val i : ℕ) + 1 : ℕ) : ℤ) * ((s.dropLast[i] : ℤ) - 1)) /
              QAnalogue.qInt q ((u'.val i : ℕ) + 1) ^ s.dropLast[i] := by
    intro u'
    let eIdx : Fin (r + 1) ≃ Fin s.length :=
      ⟨Fin.cast hr.symm, Fin.cast hr, fun _ ↦ by simp, fun _ ↦ by simp⟩
    rw [← Fintype.prod_equiv eIdx _
        (fun i ↦ q ^ ((((e.symm u').val i : ℕ) + 1) * (s[i] - 1)) /
          QAnalogue.qInt q (((e.symm u').val i : ℕ) + 1) ^ s[i]) (fun _ ↦ rfl),
      Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · have hval : ((e.symm u').val (eIdx (Fin.last r)) : ℕ) + 1 = k := by
        have h : ((e.symm u').val (eIdx (Fin.last r)) : ℕ) = k - 1 := by
          dsimp [e, eCast, eIdx, strictMonoLastSplitEquiv]; rw [Fin.snoc_last]
        omega
      rw [hval, show s[eIdx (Fin.last r)] = s.getLast hs_ne from by
        rw [List.getLast_eq_getElem]; simp [eIdx, r, hdrop_len]]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hval : ((e.symm u').val (eIdx i.castSucc) : ℕ) = (u'.val i : ℕ) := by
        dsimp [e, eCast, eIdx, strictMonoLastSplitEquiv]; rw [Fin.snoc_castSucc]
      have hs_get : s[eIdx i.castSucc] = s.dropLast[i] :=
        (List.getElem_dropLast (i := (i : ℕ)) (h := by omega)).symm
      have hpos_i : 1 ≤ s.dropLast[i] := hs_pos _ (List.mem_of_mem_dropLast (List.getElem_mem _))
      rw [hval, hs_get, ← zpow_natCast q, Nat.cast_mul, Nat.cast_sub hpos_i, Nat.cast_one]
  rw [Finset.sum_congr rfl (fun u' _ ↦ hterm u'), ← Finset.mul_sum,
    qHarmonicSum_eq_sum_strictMono q (k - 1) (List.length_map _).symm]
  congr 1; refine Finset.sum_congr rfl fun u' _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.getElem_fin, List.getElem_map]

/-- Summing fixed-endpoint strict-monotone sums over `k ∈ Finset.Icc 1 n` recovers
`qHarmonicSum q n s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1)`. -/
theorem sum_Icc_strictMono_last_eq_qHarmonicSum {K : Type*} [Field K] (q : K) (n : ℕ)
    {s : List ℕ} (hs_ne : s ≠ []) (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    ∑ k ∈ Finset.Icc 1 n,
      ∑ u : {u : Fin s.length → Fin n // StrictMono u ∧
          (u ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs_ne) Nat.one_pos⟩ : ℕ) + 1
            = k},
        ∏ i : Fin s.length,
          q ^ (((u.val i : ℕ) + 1) * (s[i] - 1)) / QAnalogue.qInt q ((u.val i : ℕ) + 1) ^ s[i] =
    qHarmonicSum q n s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1) := by
  have hcongr : ∀ k ∈ Finset.Icc 1 n,
      (∑ u : {u : Fin s.length → Fin n // StrictMono u ∧
          (u ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs_ne) Nat.one_pos⟩ : ℕ) + 1
            = k},
        ∏ i : Fin s.length,
          q ^ (((u.val i : ℕ) + 1) * (s[i] - 1)) / QAnalogue.qInt q ((u.val i : ℕ) + 1) ^ s[i]) =
      (q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
        qHarmonicSum q (k - 1) s.dropLast (s.dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1) :=
    fun k hk ↦ sum_strictMono_last_eq_mul_qHarmonicSum q n
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hs_ne hs_pos
  have hs_split : s = s.dropLast ++ [s.getLast hs_ne] := (List.dropLast_append_getLast hs_ne).symm
  have ht_split : s.map (fun (si : ℕ) ↦ (si : ℤ) - 1) =
      s.dropLast.map (fun (si : ℕ) ↦ (si : ℤ) - 1) ++ [(s.getLast hs_ne : ℤ) - 1] := by
    conv_lhs => rw [hs_split]; rw [List.map_append, List.map_singleton]
  rw [Finset.sum_congr rfl hcongr]
  conv_rhs => rw [ht_split]; arg 3; rw [hs_split]
  rw [qHarmonicSum_append_singleton q n (List.length_map _).symm]
  have hpos_last : 1 ≤ s.getLast hs_ne := hs_pos _ (List.getLast_mem hs_ne)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← zpow_natCast q, Nat.cast_mul, Nat.cast_sub hpos_last, Nat.cast_one]

end BridgeLemmas

section MixedMonotoneSums

private lemma monotone_snoc_aux {α : Type*} [Preorder α] {r : ℕ} {init : Fin r → α}
    {last : α} (hinit : Monotone init) (hlast : ∀ i : Fin r, init i ≤ last) :
    Monotone (Fin.snoc init last) := fun i₁ i₂ ↦ by
  refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁ <;>
    refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · exact absurd hi (not_le_of_gt (Fin.castSucc_lt_last i₂'))
  · simpa using hlast i₁'
  · simpa using hinit (Fin.castSucc_le_castSucc_iff.mp hi)

/-- Mixed-monotone product sum
$\sum_{j : \mathrm{MixedMono}\,I\,j} \prod_{i=1}^w f(j_i + 1)$ over a commutative semiring `K`,
summing over tuples `j : Fin w → Fin n` satisfying `MixedMono I j`. -/
def mixedMonoSum {K : Type*} [CommSemiring K] (I : Finset ℕ) (w n : ℕ) (f : ℕ → K) : K :=
  ∑ j : {j : Fin w → Fin n // MixedMono I j}, ∏ i : Fin w, f ((j.val i : ℕ) + 1)

/-- Explicit definition of `MultipleZeta.mixedMonoSum`. -/
theorem mixedMonoSum_def {K : Type*} [CommSemiring K] (I : Finset ℕ) (w n : ℕ) (f : ℕ → K) :
    mixedMonoSum I w n f =
      ∑ j : {j : Fin w → Fin n // MixedMono I j}, ∏ i : Fin w, f ((j.val i : ℕ) + 1) := by
  unfold mixedMonoSum; rfl

/-- When the width is `w + 1 ≥ 1` and the upper bound is `n = 0`, `mixedMonoSum` vanishes. -/
theorem mixedMonoSum_succ_zero {K : Type*} [CommSemiring K] (I : Finset ℕ) (w : ℕ)
    (f : ℕ → K) : mixedMonoSum I (w + 1) 0 f = 0 := by
  have : IsEmpty {j : Fin (w + 1) → Fin 0 // MixedMono I j} :=
    ⟨fun j ↦ Fin.elim0 (j.val ⟨0, Nat.succ_pos w⟩)⟩
  simp [mixedMonoSum_def]

/-- When the tuple length is `w = 0`, `mixedMonoSum` evaluates to `1`. -/
theorem mixedMonoSum_zero_len {K : Type*} [CommSemiring K] (I : Finset ℕ) (n : ℕ)
    (f : ℕ → K) : mixedMonoSum I 0 n f = 1 := by
  let e : {j : Fin 0 → Fin n // MixedMono I j} ≃ Unit :=
    ⟨fun _ ↦ (),
      fun _ ↦ ⟨Fin.elim0, (mixedMono_def I Fin.elim0).mpr
        ⟨fun a ↦ Fin.elim0 a, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩,
      fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ ↦ rfl⟩
  rw [mixedMonoSum_def, ← e.symm.sum_comp]; simp

private def mixedMonoFinSuccSplitNotMem (I I' : Finset ℕ) (w₀ n : ℕ) (hw : w₀ ∉ I)
    (hI : ∀ x < w₀, x ∈ I ↔ x ∈ I') :
    {j : Fin (w₀ + 1) → Fin (n + 1) // MixedMono I j} ≃
      {j : Fin (w₀ + 1) → Fin n // MixedMono I j} ⊕
        {j' : Fin w₀ → Fin (n + 1) // MixedMono I' j'} where
  toFun j :=
    if h : (j.val (Fin.last w₀) : ℕ) < n then
      have hj := (mixedMono_def I j.val).mp j.property
      Sum.inl ⟨fun i ↦ ⟨(j.val i : ℕ), lt_of_le_of_lt (hj.1 (Fin.le_last i)) h⟩,
        (mixedMono_def I _).mpr ⟨hj.1, fun i hi hiI ↦ hj.2 i hi hiI⟩⟩
    else
      have hj := (mixedMono_def I j.val).mp j.property
      Sum.inr ⟨Fin.init j.val, (mixedMono_def I' _).mpr
        ⟨fun _ _ hij ↦ hj.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
          fun i hi hiI' ↦ hj.2 i (Nat.lt_succ_of_lt hi) ((hI (i + 1) hi).mpr hiI')⟩⟩
  invFun
    | Sum.inl j =>
      have hj := (mixedMono_def I j.val).mp j.property
      ⟨fun i ↦ ⟨(j.val i : ℕ), Nat.lt_succ_of_lt (j.val i).isLt⟩,
        (mixedMono_def I _).mpr ⟨hj.1, fun i hi hiI ↦ hj.2 i hi hiI⟩⟩
    | Sum.inr j' =>
      have hj' := (mixedMono_def I' j'.val).mp j'.property
      ⟨Fin.snoc j'.val ⟨n, Nat.lt_succ_self n⟩,
        (mixedMono_def I _).mpr
          ⟨monotone_snoc_aux hj'.1 (fun i ↦ Nat.le_of_lt_succ (j'.val i).isLt),
            fun i hi hiI ↦ by
              have hi_lt : i + 1 < w₀ := (Nat.lt_succ_iff_lt_or_eq.mp hi).resolve_right
                fun heq ↦ absurd (heq ▸ hiI) hw
              have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (w₀ + 1)) =
                  (⟨i, Nat.lt_of_succ_lt hi_lt⟩ : Fin w₀).castSucc := rfl
              have h2 : (⟨i + 1, hi⟩ : Fin (w₀ + 1)) = (⟨i + 1, hi_lt⟩ : Fin w₀).castSucc := rfl
              rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hj'.2 i hi_lt ((hI (i + 1) hi_lt).mp hiI)⟩⟩
  left_inv j := by
    dsimp only; split_ifs with h
    · rfl
    · refine Subtype.ext ?_
      have hlast : j.val (Fin.last w₀) = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by have hlt := (j.val (Fin.last w₀)).isLt; dsimp; omega)
      calc Fin.snoc (Fin.init j.val) ⟨n, Nat.lt_succ_self n⟩
        _ = Fin.snoc (Fin.init j.val) (j.val (Fin.last w₀)) := by rw [hlast]
        _ = j.val := Fin.snoc_init_self j.val
  right_inv
    | Sum.inl j => by
      dsimp only; split_ifs with h
      · rfl
      · exact absurd (j.val (Fin.last w₀)).isLt h
    | Sum.inr j' => by simp

private def mixedMonoFinSuccSplitMem (I I' : Finset ℕ) (w₀ n : ℕ) (hw_pos : 1 ≤ w₀)
    (hw : w₀ ∈ I) (hI : ∀ x < w₀, x ∈ I ↔ x ∈ I') :
    {j : Fin (w₀ + 1) → Fin (n + 1) // MixedMono I j} ≃
      {j : Fin (w₀ + 1) → Fin n // MixedMono I j} ⊕
        {j' : Fin w₀ → Fin n // MixedMono I' j'} where
  toFun j :=
    if h : (j.val (Fin.last w₀) : ℕ) < n then
      have hj := (mixedMono_def I j.val).mp j.property
      Sum.inl ⟨fun i ↦ ⟨(j.val i : ℕ), lt_of_le_of_lt (hj.1 (Fin.le_last i)) h⟩,
        (mixedMono_def I _).mpr ⟨hj.1, fun i hi hiI ↦ hj.2 i hi hiI⟩⟩
    else
      have hj := (mixedMono_def I j.val).mp j.property
      have hlast_eq : (j.val (Fin.last w₀) : ℕ) = n := by
        have hlt := (j.val (Fin.last w₀)).isLt; omega
      have hpred :
          (j.val ⟨w₀ - 1, Nat.lt_succ_of_lt (Nat.sub_lt hw_pos Nat.one_pos)⟩ : ℕ) < n := by
        have hlt :
            (j.val ⟨w₀ - 1, Nat.lt_succ_of_lt (Nat.sub_lt hw_pos Nat.one_pos)⟩ : ℕ) <
              (j.val ⟨w₀ - 1 + 1, by omega⟩ : ℕ) :=
          Fin.lt_def.mp
            (hj.2 (w₀ - 1) (by omega) (by simpa [Nat.sub_add_cancel hw_pos] using hw))
        have hfin : (⟨w₀ - 1 + 1, by omega⟩ : Fin (w₀ + 1)) = Fin.last w₀ :=
          Fin.ext (Nat.sub_add_cancel hw_pos)
        rw [hfin] at hlt; omega
      Sum.inr ⟨fun i ↦ ⟨(j.val i.castSucc : ℕ), lt_of_le_of_lt (Fin.le_def.mp (hj.1
          (Fin.le_def.mpr (by dsimp; omega)))) hpred⟩,
        (mixedMono_def I' _).mpr
          ⟨fun _ _ hij ↦ hj.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
            fun i hi hiI' ↦ hj.2 i (Nat.lt_succ_of_lt hi) ((hI (i + 1) hi).mpr hiI')⟩⟩
  invFun
    | Sum.inl j =>
      have hj := (mixedMono_def I j.val).mp j.property
      ⟨fun i ↦ ⟨(j.val i : ℕ), Nat.lt_succ_of_lt (j.val i).isLt⟩,
        (mixedMono_def I _).mpr ⟨hj.1, fun i hi hiI ↦ hj.2 i hi hiI⟩⟩
    | Sum.inr j' =>
      have hj' := (mixedMono_def I' j'.val).mp j'.property
      ⟨Fin.snoc (fun i ↦ ⟨(j'.val i : ℕ), Nat.lt_succ_of_lt
          (j'.val i).isLt⟩) ⟨n, Nat.lt_succ_self n⟩,
        (mixedMono_def I _).mpr
          ⟨monotone_snoc_aux (fun _ _ hij ↦ hj'.1 hij)
              (fun i ↦ Fin.mk_le_mk.mpr (Nat.le_of_lt (j'.val i).isLt)),
            fun i hi hiI ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | heq
              · have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (w₀ + 1)) =
                    (⟨i, Nat.lt_of_succ_lt hi_lt⟩ : Fin w₀).castSucc := rfl
                have h2 : (⟨i + 1, hi⟩ : Fin (w₀ + 1)) =
                    (⟨i + 1, hi_lt⟩ : Fin w₀).castSucc := rfl
                rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hj'.2 i hi_lt ((hI (i + 1) hi_lt).mp hiI)
              · have hiw : i < w₀ := by omega
                have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (w₀ + 1)) =
                    (⟨i, hiw⟩ : Fin w₀).castSucc := rfl
                have h2 : (⟨i + 1, hi⟩ : Fin (w₀ + 1)) = Fin.last w₀ := Fin.ext heq
                rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]; exact (j'.val ⟨i, hiw⟩).isLt⟩⟩
  left_inv j := by
    dsimp only; split_ifs with h
    · rfl
    · refine Subtype.ext (funext fun i ↦ Fin.lastCases ?_ (fun i' ↦ by simp) i)
      have hlast : j.val (Fin.last w₀) = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by have hlt := (j.val (Fin.last w₀)).isLt; dsimp; omega)
      simp [hlast]
  right_inv
    | Sum.inl j => by
      dsimp only; split_ifs with h
      · rfl
      · exact absurd (j.val (Fin.last w₀)).isLt h
    | Sum.inr j' => by
      dsimp only; split_ifs with h
      · exfalso; simp only [Fin.snoc_last, Fin.val_mk, lt_self_iff_false] at h
      · exact congrArg Sum.inr (Subtype.ext (funext fun i ↦ Fin.ext (by simp)))

/-- Step recurrence for `mixedMonoSum` at upper bound `n + 1` when `w₀ ∉ I`: tuples ending at
`n + 1` drop to length `w₀` with upper bound `n + 1`. -/
theorem mixedMonoSum_succ_of_notMem {K : Type*} [CommSemiring K] (I I' : Finset ℕ)
    (w₀ n : ℕ) (f : ℕ → K) (hw : w₀ ∉ I) (hI : ∀ x < w₀, x ∈ I ↔ x ∈ I') :
    mixedMonoSum I (w₀ + 1) (n + 1) f =
      mixedMonoSum I (w₀ + 1) n f + f (n + 1) * mixedMonoSum I' w₀ (n + 1) f := by
  rw [mixedMonoSum_def, mixedMonoSum_def,
    ← (mixedMonoFinSuccSplitNotMem I I' w₀ n hw hI).symm.sum_comp, Fintype.sum_sum_type]
  congr 1; rw [mixedMonoSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Fin.prod_univ_castSucc, mul_comm]; simp [mixedMonoFinSuccSplitNotMem]

/-- Step recurrence for `mixedMonoSum` at upper bound `n + 1` when `w₀ ∈ I` (`1 ≤ w₀`): tuples
ending at `n + 1` require the penultimate entry to be strictly less than `n + 1`. -/
theorem mixedMonoSum_succ_of_mem {K : Type*} [CommSemiring K] (I I' : Finset ℕ)
    (w₀ n : ℕ) (f : ℕ → K) (hw_pos : 1 ≤ w₀) (hw : w₀ ∈ I) (hI : ∀ x < w₀, x ∈ I ↔ x ∈ I') :
    mixedMonoSum I (w₀ + 1) (n + 1) f =
      mixedMonoSum I (w₀ + 1) n f + f (n + 1) * mixedMonoSum I' w₀ n f := by
  rw [mixedMonoSum_def, mixedMonoSum_def,
    ← (mixedMonoFinSuccSplitMem I I' w₀ n hw_pos hw hI).symm.sum_comp, Fintype.sum_sum_type]
  congr 1; rw [mixedMonoSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp only [mixedMonoFinSuccSplitMem, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_mk]

/-- Width-cast congruence for `MultipleZeta.mixedMonoSum`. -/
theorem mixedMonoSum_cast {K : Type*} [CommSemiring K] {w₁ w₂ : ℕ} (hw : w₁ = w₂)
    (I : Finset ℕ) (n : ℕ) (f : ℕ → K) :
    mixedMonoSum I w₁ n f = mixedMonoSum I w₂ n f := by subst hw; rfl

end MixedMonotoneSums

section Witnesses

/-- Concrete evaluation witness over $\mathbb{Q}$ for `MultipleZeta.mixedMonoSum`:
for $\mathbf{s} = [1, 2]$ ($I(\mathbf{s}) = \{1\}$, weight $3$) and upper bound $n = 2$,
the unique tuple $1 \le j_1 < j_2 \le j_3 \le 2$ is $(1, 2, 2)$, giving value $4$. -/
theorem mixedMonoSum_one_two_witness :
    mixedMonoSum (prefixSumSet [1, 2]) 3 2 (fun k ↦ (k : ℚ)) = 4 := by
  have hI : prefixSumSet [1, 2] = {1} := by
    rw [show ([1, 2] : List ℕ) = [1] ++ [2] from rfl,
      prefixSumSet_append_singleton (by decide) 2, prefixSumSet_singleton, List.sum_singleton]
    rfl
  let f : ℕ → ℚ := fun k ↦ (k : ℚ)
  have hnot2 : (2 : ℕ) ∉ ({1} : Finset ℕ) := by decide
  have hmem1 : (1 : ℕ) ∈ ({1} : Finset ℕ) := by decide
  have hlt1 : ∀ x < 1, x ∈ ({1} : Finset ℕ) ↔ x ∈ (∅ : Finset ℕ) := fun x hx ↦ by
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]; omega
  have h10 : mixedMonoSum (∅ : Finset ℕ) 1 0 f = 0 := mixedMonoSum_succ_zero ∅ 0 f
  have h11 : mixedMonoSum (∅ : Finset ℕ) 1 1 f = f 1 := by
    rw [mixedMonoSum_succ_of_notMem ∅ ∅ 0 0 f (by simp) (fun _ h ↦ absurd h (Nat.not_lt_zero _)),
      h10, mixedMonoSum_zero_len]; norm_num [f]
  have h21 : mixedMonoSum ({1} : Finset ℕ) 2 1 f = 0 := by
    rw [mixedMonoSum_succ_of_mem {1} ∅ 1 0 f le_rfl hmem1 hlt1,
      mixedMonoSum_succ_zero, h10, mul_zero, add_zero]
  have h22 : mixedMonoSum ({1} : Finset ℕ) 2 2 f = f 2 * f 1 := by
    rw [mixedMonoSum_succ_of_mem {1} ∅ 1 1 f le_rfl hmem1 hlt1, h21, h11, zero_add]
  have h31 : mixedMonoSum ({1} : Finset ℕ) 3 1 f = 0 := by
    rw [mixedMonoSum_succ_of_notMem {1} {1} 2 0 f hnot2 (fun _ _ ↦ Iff.rfl),
      mixedMonoSum_succ_zero, h21, mul_zero, add_zero]
  rw [hI, mixedMonoSum_succ_of_notMem {1} {1} 2 1 f hnot2 (fun _ _ ↦ Iff.rfl),
    h31, h22, zero_add]
  norm_num [f]

end Witnesses

end MultipleZeta
