module

public import PaperLib.GroupTheory.Coxeter.AbsoluteOrder

import PaperLib.GroupTheory.Coxeter.ParabolicHurwitz

/-!
# Dyer's Deletion Theorem for Reflection Length

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by an arbitrary type `B` (with no finiteness or decidable-equality assumption on `B`), and
let `cs.reflectionLength : W → ℕ` denote reflection length with respect to the full reflection set
$T = \{w s_i w^{-1} \mid w \in W,\; i \in B\}$.

Following Dyer (2001), *On minimal lengths of expressions of Coxeter group elements as products of
reflections*, Proc. Amer. Math. Soc. **129** (2001), 2591–2595, this module establishes two core
results:

1. **Dyer's monotone reflection-prefix lemma**: every reduced reflection tuple `t : Fin m → W` for
   `w⁻¹` is Hurwitz-equivalent under `PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom` to a
   reduced reflection tuple `r : Fin m → W` for `w⁻¹` whose right partial products
   $u_k = w r_1 \cdots r_k$ ($0 \le k \le m$) satisfy $u_0 = w$, $u_m = 1$, and
   $\ell(u_{k+1}) < \ell(u_k)$ for all $0 \le k < m$, together with the dual statement for left
   partial products $v_k = q_k \cdots q_1 w$ of reduced reflection tuples for `w`.
2. **Dyer's deletion theorem**: for every word `ω : List B` (reduced or not), the reflection length
   `cs.reflectionLength (cs.wordProd ω)` equals the minimum number of letters `ω.length - ω'.length`
   that must be deleted from `ω` so that the remaining subword `ω'` spells `1 : W`, in both
   `List.Sublist` form and indexed-position `Finset (Fin ω.length)` form via
   `CoxeterSystem.subwordAtIndices`.

## Main declarations

* **Monotone reflection-prefix factorizations**:
  `CoxeterSystem.exists_hurwitzEquiv_right_length_strictAnti`,
  `CoxeterSystem.exists_isReducedReflectionTuple_inv_length_strictAnti`,
  `CoxeterSystem.exists_hurwitzEquiv_left_length_strictAnti`,
  `CoxeterSystem.exists_isReducedReflectionTuple_left_length_strictAnti`.
* **Indexed subwords**:
  `CoxeterSystem.subwordAtIndices`, `CoxeterSystem.subwordAtIndices_def`,
  `CoxeterSystem.length_subwordAtIndices`, `CoxeterSystem.subwordAtIndices_empty`,
  `CoxeterSystem.subwordAtIndices_singleton`, `CoxeterSystem.subwordAtIndices_eq_map_filter`,
  `CoxeterSystem.subwordAtIndices_univ`, `CoxeterSystem.subwordAtIndices_union_of_lt`,
  `CoxeterSystem.subwordAtIndices_sublist_of_subset`, `CoxeterSystem.subwordAtIndices_sublist`,
  `CoxeterSystem.exists_finset_of_sublist`.
* **Dyer's deletion theorem (`List.Sublist` and `Finset` formulations)**:
  `CoxeterSystem.reflectionLength_wordProd_mul_inv_le_of_sublist`,
  `CoxeterSystem.reflectionLength_wordProd_le_of_sublist_eq_one`,
  `CoxeterSystem.exists_sublist_wordProd_eq_one_and_length`,
  `CoxeterSystem.reflectionLength_wordProd_le_iff_exists_sublist`,
  `CoxeterSystem.nonempty_sublist_deletion_set`,
  `CoxeterSystem.reflectionLength_wordProd_eq_sInf`,
  `CoxeterSystem.reflectionLength_wordProd_mul_inv_le_of_finset`,
  `CoxeterSystem.reflectionLength_wordProd_le_of_subwordAtIndices_eq_one`,
  `CoxeterSystem.exists_finset_wordProd_subwordAtIndices_eq_one`,
  `CoxeterSystem.reflectionLength_wordProd_le_iff_exists_finset`,
  `CoxeterSystem.nonempty_finset_deletion_set`,
  `CoxeterSystem.reflectionLength_wordProd_eq_sInf_finset`.
* **Concrete non-vacuity witnesses on $S_3$**:
  `CoxeterSystem.exists_dyerDeletion_witness_permThree`.

## References

* Junjie Liao, *Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and
  Catalan Forms*, arXiv:2609.17027 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

open TauCeti (BraidGroup)
open TauCeti.BraidGroup
open PaperLib.GroupTheory.Braid.HurwitzAction

/-! ### 1. Dyer's Monotone Reflection-Prefix Lemma -/

section MonotonePrefixHelpers

variable {G : Type*} [Group G]

private lemma monodromyProd_cast_eq {m n : ℕ} (h : m = n) (t : Fin m → G) :
    monodromyProd (t ∘ Fin.cast h.symm) = monodromyProd t := by
  subst h; rfl

private lemma monodromyProd_rev_inv_eq {n : ℕ} (t : Fin n → G) :
    monodromyProd (fun i : Fin n ↦ (t i.rev)⁻¹) = (monodromyProd t)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsnoc : (fun i : Fin (n + 1) ↦ (t i.rev)⁻¹) =
        Fin.snoc (fun i : Fin n ↦ (t i.rev.succ)⁻¹) (t 0)⁻¹ := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, Fin.rev_last]
      · rw [Fin.snoc_castSucc, Fin.rev_castSucc]
    rw [hsnoc, monodromyProd_snoc, monodromyProd_succ, mul_inv_rev, ih (fun j : Fin n ↦ t j.succ)]

private def rightPrefixProd {m : ℕ} (w : G) (r : Fin m → G) (k : Fin (m + 1)) : G :=
  w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt))

private lemma rightPrefixProd_zero {m : ℕ} (w : G) (r : Fin m → G) :
    rightPrefixProd w r 0 = w := by
  simp [rightPrefixProd]

private lemma rightPrefixProd_last {m : ℕ} (w : G) (r : Fin m → G) :
    rightPrefixProd w r (Fin.last m) = w * monodromyProd r := by
  have hid : r ∘ Fin.castLE (Nat.le_of_lt_succ (Fin.last m).isLt) = r := by
    ext j; simp
  rw [rightPrefixProd, hid]

private lemma rightPrefixProd_succ {m : ℕ} (w : G) (r : Fin m → G) (i : Fin m) :
    rightPrefixProd w r i.succ = rightPrefixProd w r i.castSucc * r i := by
  have hsnoc : r ∘ Fin.castLE (Nat.le_of_lt_succ i.succ.isLt) =
      Fin.snoc (r ∘ Fin.castLE (Nat.le_of_lt_succ i.castSucc.isLt)) (r i) := by
    ext j
    refine Fin.lastCases ?_ (fun x ↦ ?_) j
    · rw [Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc]; rfl
  rw [rightPrefixProd, rightPrefixProd, hsnoc, monodromyProd_snoc, mul_assoc]

private lemma rightPrefixProd_eq_of_adj_pair {m : ℕ} (w : G) {r₁ r₂ : Fin m → G}
    (idx : Fin (m - 1))
    (h_ne : ∀ j : Fin m, j ≠ strand idx → j ≠ strandSucc idx → r₁ j = r₂ j)
    (h_mul : r₁ (strand idx) * r₁ (strandSucc idx) = r₂ (strand idx) * r₂ (strandSucc idx))
    (k : Fin (m + 1)) (hk : k ≠ (strand idx).succ) :
    rightPrefixProd w r₁ k = rightPrefixProd w r₂ k := by
  have hidx_lt : idx.val + 1 < m := by have := idx.isLt; omega
  rcases lt_or_ge k.val (idx.val + 1) with hle | hge
  · have hk_le : k.val ≤ idx.val := by omega
    have hfun : r₁ ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt) =
        r₂ ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt) := by
      ext j
      simp only [Function.comp_apply]
      refine h_ne _ ?_ ?_ <;> simp [Fin.ext_iff] <;> omega
    rw [rightPrefixProd, rightPrefixProd, hfun]
  · have hk_ne_succ : k.val ≠ idx.val + 1 := fun heq ↦ hk (Fin.ext (by simpa using heq))
    have hk_ge2 : idx.val + 2 ≤ k.val := by omega
    have hbase0 : rightPrefixProd w r₁ (strand idx).castSucc =
        rightPrefixProd w r₂ (strand idx).castSucc := by
      have hfun : r₁ ∘ Fin.castLE (Nat.le_of_lt_succ (strand idx).castSucc.isLt) =
          r₂ ∘ Fin.castLE (Nat.le_of_lt_succ (strand idx).castSucc.isLt) := by
        ext j
        have hj : j.val < idx.val := by simpa using j.isLt
        simp only [Function.comp_apply]
        refine h_ne _ ?_ ?_ <;> simp [Fin.ext_iff] <;> omega
      rw [rightPrefixProd, rightPrefixProd, hfun]
    have hcs : (strandSucc idx).castSucc = (strand idx).succ := Fin.ext (by simp)
    have hbase2 : rightPrefixProd w r₁ (strandSucc idx).succ =
        rightPrefixProd w r₂ (strandSucc idx).succ := by
      rw [rightPrefixProd_succ, hcs, rightPrefixProd_succ, mul_assoc, h_mul, hbase0, ← mul_assoc,
        ← rightPrefixProd_succ, ← hcs, ← rightPrefixProd_succ]
    suffices hstep : ∀ d : ℕ, ∀ hd : idx.val + 2 + d ≤ m,
        rightPrefixProd w r₁ ⟨idx.val + 2 + d, Nat.lt_succ_of_le hd⟩ =
          rightPrefixProd w r₂ ⟨idx.val + 2 + d, Nat.lt_succ_of_le hd⟩ by
      have hkeq : k = ⟨idx.val + 2 + (k.val - (idx.val + 2)), by omega⟩ := Fin.ext (by simp; omega)
      rw [hkeq]
      exact hstep (k.val - (idx.val + 2)) (by omega)
    intro d
    induction d with
    | zero =>
      intro hd
      have heq : (⟨idx.val + 2 + 0, Nat.lt_succ_of_le hd⟩ : Fin (m + 1)) =
          (strandSucc idx).succ := Fin.ext (by simp)
      rw [heq, hbase2]
    | succ d ih =>
      intro hd
      let j : Fin m := ⟨idx.val + 2 + d, by omega⟩
      have hsucc : (⟨idx.val + 2 + (d + 1), Nat.lt_succ_of_le hd⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext (by simp [j]; omega)
      have hcast : j.castSucc = ⟨idx.val + 2 + d, by omega⟩ := Fin.ext rfl
      have hrj : r₁ j = r₂ j := by
        refine h_ne j ?_ ?_ <;> simp [Fin.ext_iff, j] <;> omega
      rw [hsucc, rightPrefixProd_succ, rightPrefixProd_succ, hcast, ih (by omega), hrj]

private lemma strictAnti_fin_of_lt_succ {m : ℕ} {f : Fin (m + 1) → ℕ}
    (h : ∀ k : Fin m, f k.succ < f k.castSucc) : StrictAnti f := by
  intro a b hab
  have hab' : a.val < b.val := hab
  suffices H : ∀ d : ℕ, ∀ hd : a.val + 1 + d ≤ m,
      f ⟨a.val + 1 + d, Nat.lt_succ_of_le hd⟩ < f a by
    have hb_eq : b = ⟨a.val + 1 + (b.val - (a.val + 1)), by omega⟩ := Fin.ext (by simp; omega)
    rw [hb_eq]
    exact H (b.val - (a.val + 1)) (by omega)
  intro d
  induction d with
  | zero =>
    intro hd
    have h0 := h ⟨a.val, by omega⟩
    have hs : (⟨a.val, by omega⟩ : Fin m).succ = ⟨a.val + 1 + 0, Nat.lt_succ_of_le hd⟩ :=
      Fin.ext (by simp)
    have hc : (⟨a.val, by omega⟩ : Fin m).castSucc = a := Fin.ext rfl
    rwa [hs, hc] at h0
  | succ d ih =>
    intro hd
    have hk := h ⟨a.val + 1 + d, by omega⟩
    have hs : (⟨a.val + 1 + d, by omega⟩ : Fin m).succ =
        ⟨a.val + 1 + (d + 1), Nat.lt_succ_of_le hd⟩ := Fin.ext (by simp; omega)
    have hc : (⟨a.val + 1 + d, by omega⟩ : Fin m).castSucc = ⟨a.val + 1 + d, by omega⟩ :=
      Fin.ext rfl
    rw [hs, hc] at hk
    exact hk.trans (ih (by omega))

end MonotonePrefixHelpers

section MonotonePrefix

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Dyer's monotone reflection-prefix lemma (right partial-product form)**: for every `w : W` and
every reduced reflection tuple `t : Fin m → W` for `w⁻¹`, there exists a tuple `r : Fin m → W` in
the Hurwitz braid orbit of `t` (hence also a reduced reflection tuple for `w⁻¹`) whose partial
products $u_k = w r_0 \cdots r_{k-1}$ (`0 ≤ k ≤ m`) satisfy $u_0 = w$, $u_m = 1$, and
`cs.length (u k.succ) < cs.length (u k.castSucc)` for all `k : Fin m`. -/
theorem exists_hurwitzEquiv_right_length_strictAnti {w : W} {m : ℕ} {t : Fin m → W}
    (ht : cs.IsReducedReflectionTuple w⁻¹ t) :
    ∃ r : Fin m → W,
      HurwitzEquiv t r ∧
        cs.IsReducedReflectionTuple w⁻¹ r ∧
        w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ (0 : Fin (m + 1)).isLt)) = w ∧
        w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ (Fin.last m).isLt)) = 1 ∧
        (∀ k : Fin m,
          cs.length (w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.succ.isLt))) <
            cs.length (w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt)))) ∧
        StrictAnti fun k : Fin (m + 1) ↦
          cs.length (w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt))) := by
  classical
  let Φ : (Fin m → W) → ℕ := fun r' ↦ ∑ k : Fin (m + 1), cs.length (rightPrefixProd w r' k)
  have hex : ∃ N : ℕ, ∃ r' : Fin m → W, HurwitzEquiv t r' ∧ Φ r' = N :=
    ⟨Φ t, t, HurwitzEquiv.refl t, rfl⟩
  obtain ⟨r, hr_equiv, hr_Φ⟩ := Nat.find_spec hex
  have hr_red : cs.IsReducedReflectionTuple w⁻¹ r := ht.of_hurwitzEquiv hr_equiv
  have hr_min : ∀ r' : Fin m → W, HurwitzEquiv t r' → Φ r ≤ Φ r' := fun r' hr' ↦ by
    rw [hr_Φ]
    exact Nat.find_min' hex ⟨r', hr', rfl⟩
  have hu_last : rightPrefixProd w r (Fin.last m) = 1 := by
    rw [rightPrefixProd_last, (cs.isReducedReflectionTuple_iff.mp hr_red).2.1, mul_inv_cancel]
  have hstep : ∀ k : Fin m,
      cs.length (rightPrefixProd w r k.succ) < cs.length (rightPrefixProd w r k.castSucc) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
      cs.length (rightPrefixProd w r j.castSucc) ≤ cs.length (rightPrefixProd w r j.succ)
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let i : Fin m := S.max' hS_ne
    have hi_le : cs.length (rightPrefixProd w r i.castSucc) ≤
        cs.length (rightPrefixProd w r i.succ) := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hi_lt_m : i.val + 1 < m := by
      by_contra hge
      have him : i.succ = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      have hlen_succ : cs.length (rightPrefixProd w r i.succ) = 0 := by
        rw [him, hu_last, cs.length_one]
      have hu_succ_eq : rightPrefixProd w r i.succ = 1 := by rw [him, hu_last]
      have hu_cast_eq : rightPrefixProd w r i.castSucc = 1 :=
        cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hlen_succ ▸ hi_le))
      have hri_one : r i = 1 := by
        have hrec := rightPrefixProd_succ w r i
        rw [hu_succ_eq, hu_cast_eq, one_mul] at hrec
        exact hrec.symm
      have hri_refl : cs.IsReflection (r i) := (cs.isReflectionTuple_iff.mp
        (cs.isReducedReflectionTuple_iff.mp hr_red).1) i
      exact Nat.not_odd_zero (cs.length_one ▸ hri_one ▸ hri_refl.odd_length)
    let idx : Fin (m - 1) := ⟨i.val, by omega⟩
    have hs_eq : strand idx = i := Fin.ext (by simp [idx])
    let i' : Fin m := strandSucc idx
    have hi_lt_i' : i < i' := by
      rw [← hs_eq]
      change (strand idx : ℕ) < (strandSucc idx : ℕ)
      simp
    have hi'_notMem : i' ∉ S := fun hm ↦ (S.le_max' i' hm).not_gt hi_lt_i'
    have hdrop_next : cs.length (rightPrefixProd w r i'.succ) <
        cs.length (rightPrefixProd w r i'.castSucc) := by
      simpa [S] using hi'_notMem
    have hi'_cast : i'.castSucc = i.succ := Fin.ext (by simp [i', idx])
    let x : W := rightPrefixProd w r i.succ
    let a : W := r i
    let b : W := r i'
    have ha : cs.IsReflection a :=
      (cs.isReflectionTuple_iff.mp (cs.isReducedReflectionTuple_iff.mp hr_red).1) i
    have hb : cs.IsReflection b :=
      (cs.isReflectionTuple_iff.mp (cs.isReducedReflectionTuple_iff.mp hr_red).1) i'
    have hab : a ≠ b := fun heq ↦
      hi_lt_i'.ne (hr_red.injective heq)
    have hxa_eq : x * a = rightPrefixProd w r i.castSucc := by
      dsimp only [x, a]
      rw [rightPrefixProd_succ, mul_assoc, ha.mul_self, mul_one]
    have hxb_eq : x * b = rightPrefixProd w r i'.succ := by
      dsimp only [x, b]
      rw [← hi'_cast, ← rightPrefixProd_succ]
    have hxa_lt : cs.length (x * a) < cs.length x := by
      rw [hxa_eq]
      refine lt_of_le_of_ne hi_le fun heq ↦ ?_
      exact ha.length_mul_left_ne (rightPrefixProd w r i.castSucc)
        (by rw [← rightPrefixProd_succ]; exact heq.symm)
    have hxb_lt : cs.length (x * b) < cs.length x := by
      rw [hxb_eq]
      simpa only [x, hi'_cast] using hdrop_next
    have hsum_lt_of_better (r' : Fin m → W) (hr'_equiv : HurwitzEquiv t r')
        (h_eq : ∀ k : Fin (m + 1), k ≠ i.succ → rightPrefixProd w r' k = rightPrefixProd w r k)
        (h_lt : cs.length (rightPrefixProd w r' i.succ) <
          cs.length (rightPrefixProd w r i.succ)) : False := by
      have hΦ_lt : Φ r' < Φ r := by
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i.succ, Finset.mem_univ _, h_lt⟩
        rcases eq_or_ne k i.succ with rfl | hne
        · exact h_lt.le
        · rw [h_eq k hne]
      exact (hr_min r' hr'_equiv).not_gt hΦ_lt
    rcases cs.exists_mul_mul_length_lt_of_isReflection_ne ha hb hab hxa_lt hxb_lt with
      hxab_lt | hxba_lt
    · let r' : Fin m → W := hurwitzHom m W (sigma idx)⁻¹ r
      have hr'_equiv : HurwitzEquiv t r' :=
        hr_equiv.trans (hurwitzEquiv_iff.mpr ⟨(sigma idx)⁻¹, rfl⟩)
      have hr'_s : r' (strand idx) = b := by
        dsimp only [r', b, i']
        rw [hurwitzHom_inv_sigma_apply, hurwitzGenInvFun_strand]
      have hr'_ss : r' (strandSucc idx) = b * a * b := by
        dsimp only [r', a, b, i']
        rw [hurwitzHom_inv_sigma_apply, hurwitzGenInvFun_strandSucc, hs_eq, hb.inv]
      have hr'_mul : r' (strand idx) * r' (strandSucc idx) =
          r (strand idx) * r (strandSucc idx) := by
        rw [hr'_s, hr'_ss, hs_eq, show r (strandSucc idx) = b from rfl, ← mul_assoc, ← mul_assoc,
          hb.mul_self, one_mul]
      have hr'_ne : ∀ j : Fin m, j ≠ strand idx → j ≠ strandSucc idx → r' j = r j :=
        fun j hj1 hj2 ↦ by
          dsimp only [r']
          rw [hurwitzHom_inv_sigma_apply, hurwitzGenInvFun_of_ne idx r hj1 hj2]
      have h_eq : ∀ k : Fin (m + 1), k ≠ i.succ → rightPrefixProd w r' k = rightPrefixProd w r k :=
        fun k hk ↦ rightPrefixProd_eq_of_adj_pair w idx hr'_ne hr'_mul k (by rwa [hs_eq])
      have hu'_succ : rightPrefixProd w r' i.succ = x * a * b := by
        have hcast_eq : rightPrefixProd w r' i.castSucc = rightPrefixProd w r i.castSucc :=
          h_eq i.castSucc (by simp [Fin.ext_iff])
        have hr'i : r' i = b := by rw [← hs_eq, hr'_s]
        rw [rightPrefixProd_succ, hcast_eq, hr'i, ← hxa_eq]
      exact hsum_lt_of_better r' hr'_equiv h_eq (by rwa [hu'_succ])
    · let r' : Fin m → W := hurwitzHom m W (sigma idx) r
      have hr'_equiv : HurwitzEquiv t r' :=
        hr_equiv.trans (hurwitzEquiv_iff.mpr ⟨sigma idx, rfl⟩)
      have hr'_s : r' (strand idx) = a * b * a := by
        dsimp only [r', a, b, i']
        rw [hurwitzHom_sigma_apply, hurwitzGenFun_strand, hs_eq, ha.inv]
      have hr'_ss : r' (strandSucc idx) = a := by
        dsimp only [r', a]
        rw [hurwitzHom_sigma_apply, hurwitzGenFun_strandSucc, hs_eq]
      have hr'_mul : r' (strand idx) * r' (strandSucc idx) =
          r (strand idx) * r (strandSucc idx) := by
        rw [hr'_s, hr'_ss, hs_eq, show r (strandSucc idx) = b from rfl, mul_assoc, ha.mul_self,
          mul_one]
      have hr'_ne : ∀ j : Fin m, j ≠ strand idx → j ≠ strandSucc idx → r' j = r j :=
        fun j hj1 hj2 ↦ by
          dsimp only [r']
          rw [hurwitzHom_sigma_apply, hurwitzGenFun_of_ne idx r hj1 hj2]
      have h_eq : ∀ k : Fin (m + 1), k ≠ i.succ → rightPrefixProd w r' k = rightPrefixProd w r k :=
        fun k hk ↦ rightPrefixProd_eq_of_adj_pair w idx hr'_ne hr'_mul k (by rwa [hs_eq])
      have hu'_succ : rightPrefixProd w r' i.succ = x * b * a := by
        have hcast_eq : rightPrefixProd w r' i.castSucc = rightPrefixProd w r i.castSucc :=
          h_eq i.castSucc (by simp [Fin.ext_iff])
        have hr'i : r' i = a * b * a := by rw [← hs_eq, hr'_s]
        calc
          rightPrefixProd w r' i.succ = rightPrefixProd w r i.castSucc * (a * b * a) := by
            rw [rightPrefixProd_succ, hcast_eq, hr'i]
          _ = (x * a) * (a * b * a) := by rw [hxa_eq]
          _ = x * (a * a) * b * a := by group
          _ = x * b * a := by rw [ha.mul_self, mul_one]
      exact hsum_lt_of_better r' hr'_equiv h_eq (by rwa [hu'_succ])
  have hanti : StrictAnti fun k : Fin (m + 1) ↦ cs.length (rightPrefixProd w r k) :=
    strictAnti_fin_of_lt_succ hstep
  exact ⟨r, hr_equiv, hr_red, rightPrefixProd_zero w r, hu_last, hstep, hanti⟩

/-- Every `w : W` admits a reduced reflection tuple `r : Fin (cs.reflectionLength w) → W` for `w⁻¹`
whose right partial products $u_k = w r_0 \cdots r_{k-1}$ satisfy $u_0 = w$, $u_m = 1$, and
strictly decrease in Coxeter length at every step. -/
theorem exists_isReducedReflectionTuple_inv_length_strictAnti (w : W) :
    ∃ r : Fin (cs.reflectionLength w) → W,
      cs.IsReducedReflectionTuple w⁻¹ r ∧
        w * monodromyProd
            (r ∘ Fin.castLE (Nat.le_of_lt_succ (0 : Fin (cs.reflectionLength w + 1)).isLt)) = w ∧
        w * monodromyProd
            (r ∘ Fin.castLE (Nat.le_of_lt_succ (Fin.last (cs.reflectionLength w)).isLt)) = 1 ∧
        (∀ k : Fin (cs.reflectionLength w),
          cs.length (w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.succ.isLt))) <
            cs.length (w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt)))) ∧
        StrictAnti fun k : Fin (cs.reflectionLength w + 1) ↦
          cs.length (w * monodromyProd (r ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt))) := by
  obtain ⟨t₀, ht₀⟩ := cs.exists_isReducedReflectionTuple w⁻¹
  have hlen : cs.reflectionLength w⁻¹ = cs.reflectionLength w := cs.reflectionLength_inv w
  let t : Fin (cs.reflectionLength w) → W := t₀ ∘ Fin.cast hlen.symm
  have ht : cs.IsReducedReflectionTuple w⁻¹ t := by
    rw [cs.isReducedReflectionTuple_iff] at ht₀ ⊢
    refine ⟨cs.isReflectionTuple_iff.mpr fun i ↦
        (cs.isReflectionTuple_iff.mp ht₀.1) (Fin.cast hlen.symm i),
      (monodromyProd_cast_eq hlen t₀).trans ht₀.2.1, hlen.symm⟩
  obtain ⟨r, -, hr_red, hu0, hulast, hstep, hanti⟩ :=
    cs.exists_hurwitzEquiv_right_length_strictAnti ht
  exact ⟨r, hr_red, hu0, hulast, hstep, hanti⟩

/-- **Dyer's monotone reflection-prefix lemma (left partial-product dual)**: every reduced
reflection tuple `t : Fin m → W` for `w` is Hurwitz-equivalent to a reduced reflection tuple
`q : Fin m → W` for `w` whose left partial products
$v_k = q_{k-1} \cdots q_0 w = (q_0 \cdots q_{k-1})^{-1} w$ satisfy $v_0 = w$, $v_m = 1$, and
`cs.length (v k.succ) < cs.length (v k.castSucc)` for all `k : Fin m`. -/
theorem exists_hurwitzEquiv_left_length_strictAnti {w : W} {m : ℕ} {t : Fin m → W}
    (ht : cs.IsReducedReflectionTuple w t) :
    ∃ q : Fin m → W,
      HurwitzEquiv t q ∧
        cs.IsReducedReflectionTuple w q ∧
        monodromyProd
            (fun j : Fin (0 : Fin (m + 1)).val ↦
              q (Fin.castLE (Nat.le_of_lt_succ (0 : Fin (m + 1)).isLt) j.rev)) * w = w ∧
        monodromyProd
            (fun j : Fin (Fin.last m).val ↦
              q (Fin.castLE (Nat.le_of_lt_succ (Fin.last m).isLt) j.rev)) * w = 1 ∧
        (∀ k : Fin m,
          cs.length
              (monodromyProd
                (fun j : Fin k.succ.val ↦
                  q (Fin.castLE (Nat.le_of_lt_succ k.succ.isLt) j.rev)) * w) <
            cs.length
              (monodromyProd
                (fun j : Fin k.castSucc.val ↦
                  q (Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt) j.rev)) * w)) ∧
        StrictAnti fun k : Fin (m + 1) ↦
          cs.length
            (monodromyProd
              (fun j : Fin k.val ↦ q (Fin.castLE (Nat.le_of_lt_succ k.isLt) j.rev)) * w) := by
  have ht' : cs.IsReducedReflectionTuple w⁻¹⁻¹ t := by rwa [inv_inv]
  obtain ⟨q, hq_equiv, -, hu0, hulast, hstep, -⟩ :=
    cs.exists_hurwitzEquiv_right_length_strictAnti ht'
  have hq_red : cs.IsReducedReflectionTuple w q := ht.of_hurwitzEquiv hq_equiv
  have hq_refl : ∀ i : Fin m, cs.IsReflection (q i) :=
    cs.isReflectionTuple_iff.mp (cs.isReducedReflectionTuple_iff.mp hq_red).1
  have hv_eq : ∀ k : Fin (m + 1),
      monodromyProd (fun j : Fin k.val ↦ q (Fin.castLE (Nat.le_of_lt_succ k.isLt) j.rev)) * w =
        (w⁻¹ * monodromyProd (q ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt)))⁻¹ := fun k ↦ by
    have hfun : (fun j : Fin k.val ↦ q (Fin.castLE (Nat.le_of_lt_succ k.isLt) j.rev)) =
        fun j : Fin k.val ↦ ((q ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt)) j.rev)⁻¹ := by
      ext j
      exact ((hq_refl _).inv).symm
    rw [hfun, monodromyProd_rev_inv_eq, mul_inv_rev, inv_inv]
  have hv0 : monodromyProd
      (fun j : Fin (0 : Fin (m + 1)).val ↦
        q (Fin.castLE (Nat.le_of_lt_succ (0 : Fin (m + 1)).isLt) j.rev)) * w = w := by
    rw [hv_eq 0, hu0, inv_inv]
  have hvlast : monodromyProd
      (fun j : Fin (Fin.last m).val ↦
        q (Fin.castLE (Nat.le_of_lt_succ (Fin.last m).isLt) j.rev)) * w = 1 := by
    rw [hv_eq (Fin.last m), hulast, inv_one]
  have hvstep : ∀ k : Fin m,
      cs.length
          (monodromyProd
            (fun j : Fin k.succ.val ↦
              q (Fin.castLE (Nat.le_of_lt_succ k.succ.isLt) j.rev)) * w) <
        cs.length
          (monodromyProd
            (fun j : Fin k.castSucc.val ↦
              q (Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt) j.rev)) * w) := fun k ↦ by
    rw [hv_eq k.succ, hv_eq k.castSucc, cs.length_inv, cs.length_inv]
    exact hstep k
  exact ⟨q, hq_equiv, hq_red, hv0, hvlast, hvstep, strictAnti_fin_of_lt_succ hvstep⟩

/-- Every `w : W` admits a reduced reflection tuple `q : Fin (cs.reflectionLength w) → W` for `w`
whose left partial products $v_k = q_{k-1} \cdots q_0 w$ satisfy $v_0 = w$, $v_m = 1$, and strictly
decrease in Coxeter length at every step. -/
theorem exists_isReducedReflectionTuple_left_length_strictAnti (w : W) :
    ∃ q : Fin (cs.reflectionLength w) → W,
      cs.IsReducedReflectionTuple w q ∧
        monodromyProd
            (fun j : Fin (0 : Fin (cs.reflectionLength w + 1)).val ↦
              q (Fin.castLE
                (Nat.le_of_lt_succ (0 : Fin (cs.reflectionLength w + 1)).isLt) j.rev)) * w = w ∧
        monodromyProd
            (fun j : Fin (Fin.last (cs.reflectionLength w)).val ↦
              q (Fin.castLE
                (Nat.le_of_lt_succ (Fin.last (cs.reflectionLength w)).isLt) j.rev)) * w = 1 ∧
        (∀ k : Fin (cs.reflectionLength w),
          cs.length
              (monodromyProd
                (fun j : Fin k.succ.val ↦
                  q (Fin.castLE (Nat.le_of_lt_succ k.succ.isLt) j.rev)) * w) <
            cs.length
              (monodromyProd
                (fun j : Fin k.castSucc.val ↦
                  q (Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt) j.rev)) * w)) ∧
        StrictAnti fun k : Fin (cs.reflectionLength w + 1) ↦
          cs.length
            (monodromyProd
              (fun j : Fin k.val ↦ q (Fin.castLE (Nat.le_of_lt_succ k.isLt) j.rev)) * w) := by
  obtain ⟨t, ht⟩ := cs.exists_isReducedReflectionTuple w
  obtain ⟨q, -, hq_red, hv0, hvlast, hvstep, hvanti⟩ :=
    cs.exists_hurwitzEquiv_left_length_strictAnti ht
  exact ⟨q, hq_red, hv0, hvlast, hvstep, hvanti⟩

end MonotonePrefix

/-! ### 2. Indexed Subwords -/

section IndexedSubword

variable {B : Type*}

private lemma eq_of_pairwise_lt_of_mem {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => exact (List.not_mem_nil ((hmem b).mpr List.mem_cons_self)).elim
  | cons a s ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil ((hmem a).mp List.mem_cons_self)).elim
    | cons b t =>
      obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, ht⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have h1 : b ≤ a := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hat
          · exact le_rfl
          · exact (hb a hat).le
        have h2 : a ≤ b := by
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbs
          · exact le_rfl
          · exact (ha b hbs).le
        exact le_antisymm h2 h1
      subst hab
      congr 1
      refine ih hs ht fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      exact ⟨fun hxs ↦ (hx.mp (Or.inr hxs)).resolve_left fun hxa ↦ (ha x hxs).ne' hxa,
        fun hxt ↦ (hx.mpr (Or.inr hxt)).resolve_left fun hxa ↦ (hb x hxt).ne' hxa⟩

private lemma sort_eq_filter_finRange {n : ℕ} (S : Finset (Fin n)) :
    S.sort (· ≤ ·) = (List.finRange n).filter (· ∈ S) := by
  refine eq_of_pairwise_lt_of_mem (Finset.sortedLT_sort S).pairwise
    ((List.pairwise_lt_finRange n).filter _) fun x ↦ ?_
  simp

/-- The subword of `ω : List B` obtained by retaining the positions in `S : Finset (Fin ω.length)`
in increasing index order. -/
def subwordAtIndices (ω : List B) (S : Finset (Fin ω.length)) : List B :=
  (S.sort (· ≤ ·)).map fun i ↦ ω[i.val]

theorem subwordAtIndices_def (ω : List B) (S : Finset (Fin ω.length)) :
    subwordAtIndices ω S = (S.sort (· ≤ ·)).map fun i ↦ ω[i.val] :=
  (rfl)

@[simp, grind =]
theorem length_subwordAtIndices (ω : List B) (S : Finset (Fin ω.length)) :
    (subwordAtIndices ω S).length = S.card := by
  simp [subwordAtIndices]

@[simp, grind =]
theorem subwordAtIndices_empty (ω : List B) : subwordAtIndices ω ∅ = [] := by
  simp [subwordAtIndices]

@[simp, grind =]
theorem subwordAtIndices_singleton (ω : List B) (i : Fin ω.length) :
    subwordAtIndices ω {i} = [ω[i.val]] := by
  simp [subwordAtIndices]

/-- Filter characterization of `subwordAtIndices`: filtering `List.finRange ω.length` by membership
in `S` and indexing into `ω`. -/
theorem subwordAtIndices_eq_map_filter (ω : List B) (S : Finset (Fin ω.length)) :
    subwordAtIndices ω S = ((List.finRange ω.length).filter (· ∈ S)).map fun i ↦ ω[i.val] := by
  rw [subwordAtIndices_def, sort_eq_filter_finRange]

@[simp, grind =]
theorem subwordAtIndices_univ (ω : List B) : subwordAtIndices ω Finset.univ = ω := by
  rw [subwordAtIndices_eq_map_filter]
  simp only [Finset.mem_univ, decide_true, List.filter_true]
  exact List.map_get_finRange ω

/-- If every index in `S₁` lies strictly before every index in `S₂`, `subwordAtIndices` converts
`S₁ ∪ S₂` into list concatenation. -/
theorem subwordAtIndices_union_of_lt {ω : List B} {S₁ S₂ : Finset (Fin ω.length)}
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    subwordAtIndices ω (S₁ ∪ S₂) = subwordAtIndices ω S₁ ++ subwordAtIndices ω S₂ := by
  rw [subwordAtIndices_eq_map_filter, subwordAtIndices_eq_map_filter,
    subwordAtIndices_eq_map_filter, ← List.map_append]
  congr 1
  refine eq_of_pairwise_lt_of_mem ((List.pairwise_lt_finRange _).filter _) ?_ fun x ↦ ?_
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange _).filter _, (List.pairwise_lt_finRange _).filter _, ?_⟩
    intro a ha b hb
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    exact h a ha b hb
  · simp [Finset.mem_union]

/-- Monotonicity of `subwordAtIndices` from index-set inclusion to `List.Sublist`. -/
theorem subwordAtIndices_sublist_of_subset {ω : List B} {S₁ S₂ : Finset (Fin ω.length)}
    (h : S₁ ⊆ S₂) : (subwordAtIndices ω S₁).Sublist (subwordAtIndices ω S₂) := by
  rw [subwordAtIndices_eq_map_filter, subwordAtIndices_eq_map_filter]
  apply List.Sublist.map
  suffices H : ∀ l : List (Fin ω.length),
      (l.filter (· ∈ S₁)).Sublist (l.filter (· ∈ S₂)) from H (List.finRange ω.length)
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    by_cases hx₁ : x ∈ S₁
    · simp [hx₁, h hx₁, ih]
    · by_cases hx₂ : x ∈ S₂
      · simp only [List.filter_cons, hx₁, hx₂, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte]
        exact ih.cons x
      · simp [hx₁, hx₂, ih]

/-- Every `subwordAtIndices ω S` is a sublist of `ω`. -/
theorem subwordAtIndices_sublist (ω : List B) (S : Finset (Fin ω.length)) :
    (subwordAtIndices ω S).Sublist ω := by
  simpa using subwordAtIndices_sublist_of_subset (ω := ω) (Finset.subset_univ S)

private lemma subwordAtIndices_cons_map_succEmb (a : B) (τ : List B) (S : Finset (Fin τ.length)) :
    subwordAtIndices (a :: τ) (S.map (Fin.succEmb τ.length)) = subwordAtIndices τ S := by
  let emb : Fin τ.length ↪ Fin (a :: τ).length := Fin.succEmb τ.length
  have hsort : (S.map emb).sort (· ≤ ·) = (S.sort (· ≤ ·)).map emb :=
    (Finset.map_sort emb S (· ≤ ·) (· ≤ ·) fun _ _ _ _ ↦ Fin.succ_le_succ_iff.symm).symm
  change subwordAtIndices (a :: τ) (S.map emb) = subwordAtIndices τ S
  rw [subwordAtIndices_def, hsort, List.map_map, subwordAtIndices_def]
  rfl

private lemma subwordAtIndices_cons_insert_zero (a : B) (τ : List B) (S : Finset (Fin τ.length)) :
    subwordAtIndices (a :: τ) (insert (0 : Fin (a :: τ).length) (S.map (Fin.succEmb τ.length))) =
      a :: subwordAtIndices τ S := by
  let S' : Finset (Fin (a :: τ).length) := S.map (Fin.succEmb τ.length)
  have h0_notMem : (0 : Fin (a :: τ).length) ∉ S' := by
    intro hm
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm
    exact Fin.succ_ne_zero x hx
  have hsort_ins : (insert (0 : Fin (a :: τ).length) S').sort (· ≤ ·) =
      (0 : Fin (a :: τ).length) :: S'.sort (· ≤ ·) :=
    Finset.sort_insert (· ≤ ·) (fun b _ ↦ Fin.zero_le b) h0_notMem
  change subwordAtIndices (a :: τ) (insert (0 : Fin (a :: τ).length) S') = a :: subwordAtIndices τ S
  rw [subwordAtIndices_def, hsort_ins, List.map_cons, ← subwordAtIndices_def,
    subwordAtIndices_cons_map_succEmb]
  rfl

/-- Every sublist `ω'` of `ω` is realized as `subwordAtIndices ω S` for some index set
`S : Finset (Fin ω.length)` of cardinality `ω'.length`. -/
theorem exists_finset_of_sublist {ω' ω : List B} (h : ω'.Sublist ω) :
    ∃ S : Finset (Fin ω.length), S.card = ω'.length ∧ subwordAtIndices ω S = ω' := by
  suffices H : ∃ S : Finset (Fin ω.length), subwordAtIndices ω S = ω' by
    obtain ⟨S, hS⟩ := H
    exact ⟨S, (length_subwordAtIndices ω S).symm.trans (congrArg List.length hS), hS⟩
  induction h with
  | slnil => exact ⟨∅, subwordAtIndices_empty []⟩
  | cons a _ ih =>
    obtain ⟨S', hS'⟩ := ih
    exact ⟨S'.map (Fin.succEmb _),
      (subwordAtIndices_cons_map_succEmb a _ S').trans hS'⟩
  | cons_cons a _ ih =>
    obtain ⟨S', hS'⟩ := ih
    exact ⟨insert 0 (S'.map (Fin.succEmb _)),
      (subwordAtIndices_cons_insert_zero a _ S').trans (congrArg (a :: ·) hS')⟩

end IndexedSubword

/-! ### 3. Dyer's Deletion Theorem -/

section DyerDeletion

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Dyer's deletion bound for subwords**: for every subword `ω'` of `ω : List B`, the reflection
length of `cs.wordProd ω * (cs.wordProd ω')⁻¹` is at most the number `ω.length - ω'.length` of
deleted positions. -/
theorem reflectionLength_wordProd_mul_inv_le_of_sublist {ω' ω : List B} (h : ω'.Sublist ω) :
    cs.reflectionLength (cs.wordProd ω * (cs.wordProd ω')⁻¹) ≤ ω.length - ω'.length := by
  induction h with
  | slnil => simp
  | @cons ω₁ τ a h' ih =>
    have hlen : ω₁.length ≤ τ.length := h'.length_le
    rw [cs.wordProd_cons, mul_assoc]
    have hmul := cs.reflectionLength_mul_le (cs.simple a) (cs.wordProd τ * (cs.wordProd ω₁)⁻¹)
    rw [cs.reflectionLength_of_isReflection (cs.isReflection_simple a)] at hmul
    simp only [List.length_cons]
    omega
  | @cons_cons τ' τ a h' ih =>
    have hconj : (cs.simple a * cs.wordProd τ) * (cs.simple a * cs.wordProd τ')⁻¹ =
        cs.simple a * (cs.wordProd τ * (cs.wordProd τ')⁻¹) * (cs.simple a)⁻¹ := by
      group
    rw [cs.wordProd_cons, cs.wordProd_cons, hconj, cs.reflectionLength_conj]
    simpa using ih

/-- If a subword `ω'` of `ω : List B` spells `1`, then `cs.reflectionLength (cs.wordProd ω)` is at
most `ω.length - ω'.length`. -/
theorem reflectionLength_wordProd_le_of_sublist_eq_one {ω' ω : List B} (h : ω'.Sublist ω)
    (h1 : cs.wordProd ω' = 1) :
    cs.reflectionLength (cs.wordProd ω) ≤ ω.length - ω'.length := by
  simpa [h1] using cs.reflectionLength_wordProd_mul_inv_le_of_sublist h

/-- **Existence of an optimal identity-spelling subword**: for every word `ω : List B` (reduced or
not), there exists a subword `ω'` of `ω` obtained by deleting exactly
`cs.reflectionLength (cs.wordProd ω)` letters (`ω'.length + cs.reflectionLength (cs.wordProd ω) =
ω.length`) such that `cs.wordProd ω' = 1`. -/
theorem exists_sublist_wordProd_eq_one_and_length (ω : List B) :
    ∃ ω' : List B,
      ω'.Sublist ω ∧
        ω'.length + cs.reflectionLength (cs.wordProd ω) = ω.length ∧
        cs.wordProd ω' = 1 := by
  set w := cs.wordProd ω
  set m := cs.reflectionLength w
  obtain ⟨r, hr_red, hu0, hulast, hstep, -⟩ :=
    cs.exists_isReducedReflectionTuple_inv_length_strictAnti w
  have hr_refl : ∀ i : Fin m, cs.IsReflection (r i) :=
    cs.isReflectionTuple_iff.mp (cs.isReducedReflectionTuple_iff.mp hr_red).1
  suffices H : ∀ k : ℕ, ∀ hk : k ≤ m,
      ∃ ω_k : List B,
        ω_k.Sublist ω ∧
          ω_k.length + k = ω.length ∧
          cs.wordProd ω_k = rightPrefixProd w r ⟨k, Nat.lt_succ_of_le hk⟩ by
    obtain ⟨ω', hsub, hlen, hprod⟩ := H m le_rfl
    have hlast_eq : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hlast_eq, rightPrefixProd, hulast] at hprod
    exact ⟨ω', hsub, hlen, hprod⟩
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨ω, List.Sublist.refl ω, Nat.add_zero _, ?_⟩
    have hzero_eq : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [hzero_eq, rightPrefixProd, hu0]
  | succ k ih =>
    intro hk1
    let idx : Fin m := ⟨k, hk1⟩
    obtain ⟨ω_k, hsub, hlen, hprod⟩ := ih (Nat.le_of_succ_le hk1)
    have hcast_eq : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk1)⟩ : Fin (m + 1)) =
        idx.castSucc := Fin.ext rfl
    have hsucc_eq : (⟨k + 1, Nat.lt_succ_of_le hk1⟩ : Fin (m + 1)) = idx.succ := Fin.ext rfl
    rw [hcast_eq] at hprod
    have hrec := rightPrefixProd_succ w r idx
    have hdrop : cs.length (cs.wordProd ω_k * r idx) < cs.length (cs.wordProd ω_k) := by
      rw [hprod, ← hrec]
      exact hstep idx
    have hinv : cs.IsRightInversion (cs.wordProd ω_k) (r idx) := ⟨hr_refl idx, hdrop⟩
    obtain ⟨j, hj, hj_prod⟩ := cs.strongExchange_right hinv
    refine ⟨ω_k.eraseIdx j, (List.eraseIdx_sublist ω_k j).trans hsub, ?_, ?_⟩
    · have hj_len := List.length_eraseIdx_add_one hj
      omega
    · rw [← hj_prod, hprod, ← hrec, hsucc_eq]

/-- **Dyer's deletion threshold equivalence (`List.Sublist` form)**: for every word `ω : List B`
and every `k : ℕ`, `cs.reflectionLength (cs.wordProd ω) ≤ k` holds if and only if `ω` contains a
subword `ω'` obtained by deleting at most `k` letters (`ω.length ≤ ω'.length + k`) that spells
`1`. -/
theorem reflectionLength_wordProd_le_iff_exists_sublist {ω : List B} {k : ℕ} :
    cs.reflectionLength (cs.wordProd ω) ≤ k ↔
      ∃ ω' : List B, ω'.Sublist ω ∧ ω.length ≤ ω'.length + k ∧ cs.wordProd ω' = 1 := by
  constructor
  · intro hlek
    obtain ⟨ω', hsub, hlen, h1⟩ := cs.exists_sublist_wordProd_eq_one_and_length ω
    exact ⟨ω', hsub, by omega, h1⟩
  · rintro ⟨ω', hsub, hlen, h1⟩
    have hle := cs.reflectionLength_wordProd_le_of_sublist_eq_one hsub h1
    omega

/-- The set of deletion counts `d : ℕ` for which `ω : List B` has a subword `ω'` of length
`ω.length - d` (`ω'.length + d = ω.length`) spelling `1` is nonempty. -/
theorem nonempty_sublist_deletion_set (ω : List B) :
    {d : ℕ |
      ∃ ω' : List B, ω'.Sublist ω ∧ ω'.length + d = ω.length ∧ cs.wordProd ω' = 1}.Nonempty :=
  ⟨cs.reflectionLength (cs.wordProd ω), cs.exists_sublist_wordProd_eq_one_and_length ω⟩

/-- **Dyer's deletion theorem (`List.Sublist` infimum form)**: for every word `ω : List B`, the
reflection length `cs.reflectionLength (cs.wordProd ω)` equals the least number `d` of deleted
letters yielding a subword `ω'` of `ω` that spells `1`. -/
theorem reflectionLength_wordProd_eq_sInf (ω : List B) :
    cs.reflectionLength (cs.wordProd ω) =
      sInf {d : ℕ |
        ∃ ω' : List B, ω'.Sublist ω ∧ ω'.length + d = ω.length ∧ cs.wordProd ω' = 1} := by
  refine le_antisymm ?_ (Nat.sInf_le (cs.exists_sublist_wordProd_eq_one_and_length ω))
  refine le_csInf (cs.nonempty_sublist_deletion_set ω) ?_
  rintro d ⟨ω', hsub, hd, h1⟩
  have hle := cs.reflectionLength_wordProd_le_of_sublist_eq_one hsub h1
  omega

/-- Indexed-subword deletion bound: for every `ω : List B` and `S : Finset (Fin ω.length)`,
`cs.reflectionLength (cs.wordProd ω * (cs.wordProd (subwordAtIndices ω S))⁻¹) ≤ ω.length - S.card`.
-/
theorem reflectionLength_wordProd_mul_inv_le_of_finset (ω : List B) (S : Finset (Fin ω.length)) :
    cs.reflectionLength (cs.wordProd ω * (cs.wordProd (subwordAtIndices ω S))⁻¹) ≤
      ω.length - S.card := by
  simpa [length_subwordAtIndices] using
    cs.reflectionLength_wordProd_mul_inv_le_of_sublist (subwordAtIndices_sublist ω S)

/-- If retaining the index set `S : Finset (Fin ω.length)` yields a subword spelling `1`, then
`cs.reflectionLength (cs.wordProd ω) ≤ ω.length - S.card`. -/
theorem reflectionLength_wordProd_le_of_subwordAtIndices_eq_one {ω : List B}
    {S : Finset (Fin ω.length)} (h1 : cs.wordProd (subwordAtIndices ω S) = 1) :
    cs.reflectionLength (cs.wordProd ω) ≤ ω.length - S.card := by
  simpa [h1] using cs.reflectionLength_wordProd_mul_inv_le_of_finset ω S

/-- **Existence of an optimal retained index set (`Finset` form of Dyer's deletion theorem)**: for
every word `ω : List B`, there exists `S : Finset (Fin ω.length)` with
`S.card + cs.reflectionLength (cs.wordProd ω) = ω.length` such that
`cs.wordProd (subwordAtIndices ω S) = 1`. -/
theorem exists_finset_wordProd_subwordAtIndices_eq_one (ω : List B) :
    ∃ S : Finset (Fin ω.length),
      S.card + cs.reflectionLength (cs.wordProd ω) = ω.length ∧
        cs.wordProd (subwordAtIndices ω S) = 1 := by
  obtain ⟨ω', hsub, hlen, h1⟩ := cs.exists_sublist_wordProd_eq_one_and_length ω
  obtain ⟨S, hcard, hS⟩ := exists_finset_of_sublist hsub
  exact ⟨S, hcard ▸ hlen, hS.symm ▸ h1⟩

/-- **Dyer's deletion threshold equivalence (`Finset` form)**: for every word `ω : List B` and
`k : ℕ`, `cs.reflectionLength (cs.wordProd ω) ≤ k` holds if and only if there exists a retained
index set `S : Finset (Fin ω.length)` with `ω.length ≤ S.card + k` and
`cs.wordProd (subwordAtIndices ω S) = 1`. -/
theorem reflectionLength_wordProd_le_iff_exists_finset {ω : List B} {k : ℕ} :
    cs.reflectionLength (cs.wordProd ω) ≤ k ↔
      ∃ S : Finset (Fin ω.length),
        ω.length ≤ S.card + k ∧ cs.wordProd (subwordAtIndices ω S) = 1 := by
  rw [cs.reflectionLength_wordProd_le_iff_exists_sublist]
  constructor
  · rintro ⟨ω', hsub, hlen, h1⟩
    obtain ⟨S, hcard, hS⟩ := exists_finset_of_sublist hsub
    exact ⟨S, hcard ▸ hlen, hS.symm ▸ h1⟩
  · rintro ⟨S, hlen, h1⟩
    exact ⟨subwordAtIndices ω S, subwordAtIndices_sublist ω S,
      by rwa [length_subwordAtIndices], h1⟩

/-- The set of deletion counts `d : ℕ` realized by retained index sets `S : Finset (Fin ω.length)`
with `S.card + d = ω.length` and `cs.wordProd (subwordAtIndices ω S) = 1` is nonempty. -/
theorem nonempty_finset_deletion_set (ω : List B) :
    {d : ℕ |
      ∃ S : Finset (Fin ω.length),
        S.card + d = ω.length ∧ cs.wordProd (subwordAtIndices ω S) = 1}.Nonempty :=
  ⟨cs.reflectionLength (cs.wordProd ω), cs.exists_finset_wordProd_subwordAtIndices_eq_one ω⟩

/-- **Dyer's deletion theorem (`Finset` infimum form)**: for every word `ω : List B`,
`cs.reflectionLength (cs.wordProd ω)` equals the infimum of `d : ℕ` over all retained index sets
`S : Finset (Fin ω.length)` with `S.card + d = ω.length` and
`cs.wordProd (subwordAtIndices ω S) = 1`. -/
theorem reflectionLength_wordProd_eq_sInf_finset (ω : List B) :
    cs.reflectionLength (cs.wordProd ω) =
      sInf {d : ℕ |
        ∃ S : Finset (Fin ω.length),
          S.card + d = ω.length ∧ cs.wordProd (subwordAtIndices ω S) = 1} := by
  have hset : {d : ℕ |
      ∃ S : Finset (Fin ω.length),
        S.card + d = ω.length ∧ cs.wordProd (subwordAtIndices ω S) = 1} =
      {d : ℕ |
        ∃ ω' : List B, ω'.Sublist ω ∧ ω'.length + d = ω.length ∧ cs.wordProd ω' = 1} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hd, h1⟩
      exact ⟨subwordAtIndices ω S, subwordAtIndices_sublist ω S,
        by rwa [length_subwordAtIndices], h1⟩
    · rintro ⟨ω', hsub, hd, h1⟩
      obtain ⟨S, hcard, hS⟩ := exists_finset_of_sublist hsub
      exact ⟨S, hcard ▸ hd, hS.symm ▸ h1⟩
  rw [hset, ← cs.reflectionLength_wordProd_eq_sInf]

end DyerDeletion

/-! ### 4. Concrete Non-Vacuity Witnesses on `TauCeti.permCoxeterSystem 3` -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses on `TauCeti.permCoxeterSystem 3` ($S_3$):
1. For `ω₁ = [0, 1, 0]` (the longest element $w_0$, a non-simple reflection),
   `cs.reflectionLength (cs.wordProd ω₁) = 1`, and retaining `S₁ = {0, 2}` deletes the single
   middle position `1` to yield `subwordAtIndices ω₁ S₁ = [0, 0]` with `cs.wordProd [0, 0] = 1`.
2. For `ω₂ = [0, 1]` ($3$-cycle Coxeter element), `cs.reflectionLength (cs.wordProd ω₂) = 2`,
   requiring both positions to be deleted (`subwordAtIndices ω₂ ∅ = []`).
3. For the non-reduced word `ω₃ = [0, 1, 1, 0, 1]` of length `5` spelling `cs.simple 1`,
   `cs.reflectionLength (cs.wordProd ω₃) = 1`, and retaining `S₃ = {0, 1, 2, 3}` deletes one
   position to yield `[0, 1, 1, 0]` with `cs.wordProd [0, 1, 1, 0] = 1`.
4. For $w = s_0 s_1$, the reduced reflection tuple `t = ![s₀, s₀ * s₁ * s₀]` for $w^{-1} = s_1 s_0$
   fails to have monotone prefix lengths ($\ell(w) = 2 < 3 = \ell(w s_0)$), showing that passing to
   a Hurwitz-equivalent tuple in `exists_hurwitzEquiv_right_length_strictAnti` is genuinely
   nontrivial. -/
theorem exists_dyerDeletion_witness_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let ω₁ : List (Fin 2) := [0, 1, 0]
    let S₁ : Finset (Fin ω₁.length) := {0, 2}
    let ω₂ : List (Fin 2) := [0, 1]
    let ω₃ : List (Fin 2) := [0, 1, 1, 0, 1]
    let S₃ : Finset (Fin ω₃.length) := {0, 1, 2, 3}
    let w := cs.wordProd ω₂
    let t : Fin 2 → Equiv.Perm (Fin 3) :=
      ![cs.simple 0, cs.simple 0 * cs.simple 1 * cs.simple 0]
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsReflection (cs.wordProd ω₁) ∧
      cs.reflectionLength (cs.wordProd ω₁) = 1 ∧
      subwordAtIndices ω₁ S₁ = [0, 0] ∧
      S₁.card + cs.reflectionLength (cs.wordProd ω₁) = ω₁.length ∧
      cs.wordProd (subwordAtIndices ω₁ S₁) = 1 ∧
      cs.reflectionLength (cs.wordProd ω₂) = 2 ∧
      ¬ cs.IsReduced ω₃ ∧
      cs.reflectionLength (cs.wordProd ω₃) = 1 ∧
      S₃.card + cs.reflectionLength (cs.wordProd ω₃) = ω₃.length ∧
      cs.wordProd (subwordAtIndices ω₃ S₃) = 1 ∧
      cs.IsReducedReflectionTuple w⁻¹ t ∧
      cs.length w < cs.length (w * t 0) := by
  intro cs ω₁ S₁ ω₂ ω₃ S₃ w t
  have hw₁_refl : cs.IsReflection (cs.wordProd ω₁) :=
    ⟨cs.simple 0, 1, by simp [ω₁, cs.wordProd_cons, mul_assoc]⟩
  have hrl_ω₁ : cs.reflectionLength (cs.wordProd ω₁) = 1 :=
    cs.reflectionLength_of_isReflection hw₁_refl
  have hsub_S₁ : subwordAtIndices ω₁ S₁ = [0, 0] := by
    rw [subwordAtIndices_eq_map_filter]; decide
  have hcard_S₁ : S₁.card + cs.reflectionLength (cs.wordProd ω₁) = ω₁.length := by
    rw [hrl_ω₁]; decide
  have hprod_S₁ : cs.wordProd (subwordAtIndices ω₁ S₁) = 1 := by
    rw [hsub_S₁]; simp [cs.wordProd_cons]
  have hc : cs.IsCoxeterElement (cs.wordProd ω₂) :=
    cs.isCoxeterElement_iff.mpr ⟨ω₂, by decide, fun i ↦ by fin_cases i <;> decide, rfl⟩
  have hrl_ω₂ : cs.reflectionLength (cs.wordProd ω₂) = 2 := by
    simpa using cs.reflectionLength_eq_card_of_isCoxeterElement hc
  have hw₃_eq : cs.wordProd ω₃ = cs.simple 1 := by
    simp [ω₃, cs.wordProd_cons, ← mul_assoc]
  have hnot_red_ω₃ : ¬ cs.IsReduced ω₃ := by
    intro hred
    have hlen := hred.eq
    rw [hw₃_eq, cs.length_simple] at hlen
    simp [ω₃] at hlen
  have hrl_ω₃ : cs.reflectionLength (cs.wordProd ω₃) = 1 := by
    rw [hw₃_eq]
    exact cs.reflectionLength_of_isReflection (cs.isReflection_simple 1)
  have hcard_S₃ : S₃.card + cs.reflectionLength (cs.wordProd ω₃) = ω₃.length := by
    rw [hrl_ω₃]; decide
  have hsub_S₃ : subwordAtIndices ω₃ S₃ = [0, 1, 1, 0] := by
    rw [subwordAtIndices_eq_map_filter]; decide
  have hprod_S₃ : cs.wordProd (subwordAtIndices ω₃ S₃) = 1 := by
    rw [hsub_S₃]; simp [cs.wordProd_cons, ← mul_assoc]
  have ht_red : cs.IsReducedReflectionTuple w⁻¹ t := by
    rw [cs.isReducedReflectionTuple_iff]
    refine ⟨cs.isReflectionTuple_iff.mpr fun k ↦ ?_, ?_, ?_⟩
    · fin_cases k
      · exact cs.isReflection_simple 0
      · exact ⟨cs.simple 0, 1, by simp [t, mul_assoc]⟩
    · simp [t, w, ω₂, cs.wordProd_cons, ← mul_assoc]
    · rw [cs.reflectionLength_inv, hrl_ω₂]
  have hw_red : cs.IsReduced ω₂ := cs.isReduced_of_nodup (by decide)
  have hlen_w : cs.length w = 2 := by
    have h := hw_red.eq; simpa [w, ω₂] using h
  have hlen_wt0 : cs.length (w * t 0) = 3 := by
    have hs0 : strand (n := 3) 0 = 0 := Fin.ext (by simp)
    have hss0 : strandSucc (n := 3) 0 = 1 := Fin.ext (by simp)
    have hs1 : strand (n := 3) 1 = 1 := Fin.ext (by simp)
    have hss1 : strandSucc (n := 3) 1 = 2 := Fin.ext (by simp)
    dsimp only [cs, w, t, ω₂]
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
    simp only [Matrix.cons_val_zero, TauCeti.permCoxeterSystem_wordProd,
      TauCeti.permCoxeterSystem_simple, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, transposition_eq_swap, hs0, hss0, hs1, hss1]
    decide
  exact ⟨inferInstance, hw₁_refl, hrl_ω₁, hsub_S₁, hcard_S₁, hprod_S₁, hrl_ω₂, hnot_red_ω₃,
    hrl_ω₃, hcard_S₃, hprod_S₃, ht_red, by omega⟩

end Witnesses

end CoxeterSystem
