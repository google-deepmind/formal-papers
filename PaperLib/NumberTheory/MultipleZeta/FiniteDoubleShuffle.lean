module

public import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra

/-!
# Finite Multiple Zeta Stuffle and Modulo-$p$ Shuffle Relations

This module builds on `PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra` and
`PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli` to establish the double-shuffle relations
for truncated multiple harmonic sums and Kaneko--Zagier finite multiple zeta values in
$\mathcal{A}$:
1. The **harmonic stuffle relation** for truncated multiple harmonic sums over any semifield $K$
   (`MultipleZeta.truncatedMultipleHarmonicSum_mul`) and for classical finite multiple zeta values
   in $\mathcal{A}$ (`MultipleZeta.hoffmanEval_finiteMultipleZeta_stuffle`).
2. The **modulo-$p$ finite shuffle relation** for truncated multiple harmonic sums over
   $\mathbb{Z}/p\mathbb{Z}$ (`MultipleZeta.truncatedMultipleHarmonicSum_zmod_wordShuffle`) and the
   Kaneko--Zagier finite multiple zeta shuffle relation
   $\zeta_{\mathcal{A}}(f \mathbin{\mathrm{sh}} g) = \zeta_{\mathcal{A}}(f\,\rho(g))$ in
   $\mathcal{A}$ (`MultipleZeta.hoffmanEval_finiteMultipleZeta_shuffle`).

Power-series extensions to $\mathfrak{H}[[t]]$ and the Ihara--Kaneko--Zagier (IKZ) automorphisms
are developed in `PaperLib.NumberTheory.MultipleZeta.HoffmanSeries`.

## Main declarations

- `MultipleZeta.truncatedMultipleHarmonicSum_mul`,
  `MultipleZeta.hoffmanEval_finiteMultipleZeta_stuffle`:
  stuffle relation for truncated multiple harmonic sums over any semifield and for finite multiple
  zeta values in $\mathcal{A}$.
- `MultipleZeta.truncatedMultipleHarmonicSum_zmod_wordShuffle`,
  `MultipleZeta.hoffmanEval_finiteMultipleZeta_shuffle`:
  modulo-$p$ shuffle identity and Kaneko--Zagier finite multiple zeta shuffle relation in
  $\mathcal{A}$.
-/

@[expose] public section

namespace MultipleZeta

/-! ### Section 1: Harmonic Stuffle Relation for Truncated Multiple Harmonic Sums -/

private lemma truncatedMultipleHarmonicList_zero_cons (K : Type*) [Semifield K] (a : ℕ)
    (k : List ℕ) : truncatedMultipleHarmonicList K 0 (a :: k) = 0 :=
  truncatedMultipleHarmonicSum_zero_of_pos K (Nat.succ_pos _) _

private lemma truncatedMultipleHarmonicList_zero_of_ne_nil (K : Type*) [Semifield K] {k : List ℕ}
    (hk : k ≠ []) : truncatedMultipleHarmonicList K 0 k = 0 := by
  cases k with
  | nil => exact absurd rfl hk
  | cons a ks => exact truncatedMultipleHarmonicList_zero_cons K a ks

private lemma truncatedMultipleHarmonicList_succ_concat (K : Type*) [Semifield K] (M : ℕ)
    (k : List ℕ) (a : ℕ) :
    truncatedMultipleHarmonicList K (M + 1) (k ++ [a]) =
      truncatedMultipleHarmonicList K M (k ++ [a]) +
        truncatedMultipleHarmonicList K M k / ((M + 1 : K) ^ a) := by
  rw [truncatedMultipleHarmonicList_succ_append_singleton, div_eq_mul_inv]

private lemma indexStuffle_concat_concat (u v : List ℕ+) (a b : ℕ+) :
    List.Perm (indexStuffle (u ++ [a]) (v ++ [b]))
      ((indexStuffle u (v ++ [b])).map (· ++ [a]) ++
        (indexStuffle (u ++ [a]) v).map (· ++ [b]) ++
        (indexStuffle u v).map (· ++ [a + b])) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [List.nil_append, indexStuffle_cons_cons, indexStuffle_nil_left,
        indexStuffle_nil_right, List.map_singleton, List.cons_append]
      exact List.Perm.swap [b, a] [a, b] [[a + b]]
    | cons d v ihv =>
      have h1 := ((List.Perm.refl [a :: d :: (v ++ [b])]).append (ihv.map (d :: ·))).append
        (List.Perm.refl [(a + d) :: (v ++ [b])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons, indexStuffle_nil_left,
        List.map_singleton] at h1 ⊢
      rw [h1]
      simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def, List.cons_append,
        ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
  | cons c u ihu =>
    induction v with
    | nil =>
      have h1 := (((ihu []).map (c :: ·)).append (List.Perm.refl [b :: c :: (u ++ [a])])).append
        (List.Perm.refl [(c + b) :: (u ++ [a])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons, indexStuffle_nil_right,
        List.map_singleton, List.map_append, List.map_map, Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    | cons d v ihv =>
      have h1 := (((ihu (d :: v)).map (c :: ·)).append (ihv.map (d :: ·))).append
        ((ihu v).map ((c + d) :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.cons_append, indexStuffle_cons_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add]
      abel

/-- **Harmonic stuffle relation for truncated multiple harmonic sums**: for every semifield $K$,
upper bound $M \in \mathbb{N}$, and positive integer tuples $u, v \in \mathrm{List}\,\mathbb{N}_+$,
$$H_M^{(K)}(u)\,H_M^{(K)}(v) = \sum_{w \in u * v} H_M^{(K)}(w).$$ -/
theorem truncatedMultipleHarmonicSum_mul (K : Type*) [Semifield K] (M : ℕ) (u v : List ℕ+) :
    truncatedMultipleHarmonicList K M (u.map PNat.val) *
        truncatedMultipleHarmonicList K M (v.map PNat.val) =
      ((indexStuffle u v).map fun w ↦
        truncatedMultipleHarmonicList K M (w.map PNat.val)).sum := by
  induction M generalizing u v with
  | zero =>
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons b vs => simp [indexStuffle_nil_left]
    | cons a us =>
      simp only [List.map_cons, truncatedMultipleHarmonicList_zero_cons, zero_mul]
      symm; refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      have hne : w ≠ [] := by
        cases v with
        | nil =>
          rw [indexStuffle_nil_right, List.mem_singleton] at hw; exact hw ▸ List.cons_ne_nil _ _
        | cons b vs =>
          simp only [indexStuffle_cons_cons, List.mem_append, List.mem_map] at hw
          rcases hw with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _
      exact truncatedMultipleHarmonicList_zero_of_ne_nil K (by simp [hne])
  | succ M ih =>
    induction u using List.reverseRecOn generalizing v with
    | nil => simp [indexStuffle_nil_left]
    | append_singleton u a _ =>
      induction v using List.reverseRecOn with
      | nil => simp [indexStuffle_nil_right]
      | append_singleton v b _ =>
        have hperm := indexStuffle_concat_concat u v a b
        rw [(hperm.map fun w ↦
          truncatedMultipleHarmonicList K (M + 1) (w.map PNat.val)).sum_eq]
        simp only [List.map_append, List.sum_append, List.map_map]
        have hstep (L : List (List ℕ+)) (c : ℕ+) :
            (L.map ((fun w : List ℕ+ ↦
                truncatedMultipleHarmonicList K (M + 1) (w.map PNat.val)) ∘ (· ++ [c]))).sum =
              (L.map fun w ↦ truncatedMultipleHarmonicList K M ((w ++ [c]).map PNat.val)).sum +
                (L.map fun w ↦ truncatedMultipleHarmonicList K M (w.map PNat.val)).sum /
                  ((M + 1 : K) ^ c.val) := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, ihL]
            have hw := truncatedMultipleHarmonicList_succ_concat K M (w.map PNat.val) c.val
            have hmap : (w ++ [c]).map PNat.val = w.map PNat.val ++ [c.val] := by simp
            rw [hmap, hw, add_div]; ring
        rw [hstep _ a, hstep _ b, hstep _ (a + b)]
        have hM_perm :
            ((indexStuffle (u ++ [a]) (v ++ [b])).map fun w ↦
              truncatedMultipleHarmonicList K M (w.map PNat.val)).sum =
            ((indexStuffle u (v ++ [b])).map fun w ↦
                truncatedMultipleHarmonicList K M ((w ++ [a]).map PNat.val)).sum +
              ((indexStuffle (u ++ [a]) v).map fun w ↦
                truncatedMultipleHarmonicList K M ((w ++ [b]).map PNat.val)).sum +
              ((indexStuffle u v).map fun w ↦
                truncatedMultipleHarmonicList K M ((w ++ [a + b]).map PNat.val)).sum := by
          simpa only [List.map_append, List.sum_append, List.map_map, Function.comp_def] using
            (hperm.map fun w ↦ truncatedMultipleHarmonicList K M (w.map PNat.val)).sum_eq
        rw [← ih u (v ++ [b]), ← ih (u ++ [a]) v, ← ih u v]
        have hM_eq := ih (u ++ [a]) (v ++ [b])
        rw [hM_perm] at hM_eq
        simp only [List.map_append, List.map_singleton] at hM_eq ⊢
        rw [truncatedMultipleHarmonicList_succ_concat,
          truncatedMultipleHarmonicList_succ_concat]
        have hpow : ((M + 1 : K) ^ (a + b).val) =
            ((M + 1 : K) ^ a.val) * ((M + 1 : K) ^ b.val) := by
          change ((M + 1 : K) ^ (a.val + b.val)) = _; rw [pow_add]
        rw [hpow, div_mul_eq_div_div, add_mul, mul_add, mul_add, hM_eq]; ring

/-- **Harmonic stuffle relation for finite multiple zeta values in $\mathcal{A}$**:
for all $f, g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{A}}(f * g) = \zeta_{\mathcal{A}}(f)\,\zeta_{\mathcal{A}}(g).$$ -/
theorem hoffmanEval_finiteMultipleZeta_stuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanEval finiteMultipleZetaList (hoffmanStuffle f g) =
      hoffmanEval finiteMultipleZetaList f * hoffmanEval finiteMultipleZetaList g := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hu1 := mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv1 := mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  rw [hoffmanStuffle_single, hoffmanEval_single, hoffmanEval_single,
    dite_eq_left hu1, dite_eq_left hv1, map_smul, smul_mul_smul_comm]
  congr 1
  rw [wordStuffle_of_isHoffmanOneWord hu1 hv1]
  simp only [List.map_map, Function.comp_def]
  have hmap_sum :
      hoffmanEval finiteMultipleZetaList
        (((indexStuffle ku kv).map fun ms ↦
          MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum) =
      ((indexStuffle ku kv).map fun ms ↦ finiteMultipleZetaList (ms.map PNat.val)).sum := by
    induction indexStuffle ku kv with
    | nil => simp
    | cons ms rest ihr =>
      simp only [List.map_cons, List.sum_cons, map_add, ihr]; congr 1
      rw [hoffmanPosIndexEquiv_apply]
      exact hoffmanEval_wordOfIndex _ fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [hmap_sum]
  change ((indexStuffle ku kv).map fun ms ↦ finiteMultipleZetaList (ms.map PNat.val)).sum =
    finiteMultipleZetaList (ku.map PNat.val) * finiteMultipleZetaList (kv.map PNat.val)
  symm
  rw [finiteMultipleZetaList_def, finiteMultipleZetaList_def, finiteMultipleZeta_def,
    finiteMultipleZeta_def, ← map_mul]
  have hsum_mk (L : List (List ℕ+)) :
      (L.map fun ms ↦ finiteMultipleZetaList (ms.map PNat.val)).sum =
      mkKanekoZagier fun p ↦
        let : Fact p.val.Prime := ⟨p.property⟩
        (L.map fun ms ↦
          truncatedMultipleHarmonicList (ZMod p.val) (p.val - 1) (ms.map PNat.val)).sum := by
    induction L with
    | nil => exact mkKanekoZagier.map_zero.symm
    | cons ms rest ihr =>
      rw [List.map_cons, List.sum_cons, ihr, finiteMultipleZetaList_def, finiteMultipleZeta_def,
        ← map_add]
      rfl
  rw [hsum_mk]; congr 1; ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_mul (ZMod p.val) (p.val - 1) ku kv

/-! ### Section 2: Modulo-$p$ Shuffle Relation for Truncated Multiple Harmonic Sums -/

private def partialHarmonicCoeffList (p : ℕ) [Fact p.Prime] :
    List HoffmanLetter → ℕ → ZMod p
  | [], n => if n = 0 then 1 else 0
  | .x :: rest, n => if n = 0 then 0 else ((n : ZMod p)⁻¹) * partialHarmonicCoeffList p rest n
  | .y :: rest, n => ∑ m ∈ Finset.range n, ((n : ZMod p)⁻¹) * partialHarmonicCoeffList p rest m

private def partialHarmonicCoeff (p : ℕ) [Fact p.Prime] (w : HoffmanWord) (n : ℕ) : ZMod p :=
  partialHarmonicCoeffList p w.toList n

private lemma partialHarmonicCoeff_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    partialHarmonicCoeff p 1 n = if n = 0 then 1 else 0 := rfl

private lemma partialHarmonicCoeff_x_mul (p : ℕ) [Fact p.Prime] (u : HoffmanWord) (n : ℕ) :
    partialHarmonicCoeff p (FreeMonoid.of .x * u) n =
      if n = 0 then 0 else ((n : ZMod p)⁻¹) * partialHarmonicCoeff p u n := rfl

private lemma partialHarmonicCoeff_y_mul (p : ℕ) [Fact p.Prime] (u : HoffmanWord) (n : ℕ) :
    partialHarmonicCoeff p (FreeMonoid.of .y * u) n =
      ∑ m ∈ Finset.range n, ((n : ZMod p)⁻¹) * partialHarmonicCoeff p u m := rfl

private lemma partialHarmonicCoeff_zero_of_ne_one (p : ℕ) [Fact p.Prime] {w : HoffmanWord}
    (hw : w ≠ 1) : partialHarmonicCoeff p w 0 = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact absurd rfl hw
  | of_mul a u _ => cases a <;> simp [partialHarmonicCoeff_x_mul, partialHarmonicCoeff_y_mul]

private lemma partialHarmonicCoeff_x_pow_mul (p : ℕ) [Fact p.Prime] (k : ℕ) (u : HoffmanWord)
    {n : ℕ} (hn : n ≠ 0) :
    partialHarmonicCoeff p (FreeMonoid.of .x ^ k * u) n =
      (((n : ZMod p) ^ k)⁻¹) * partialHarmonicCoeff p u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, partialHarmonicCoeff_x_mul, ite_eq_right hn, ih, ← mul_assoc,
      pow_succ', mul_inv]

private def EndsWithYOrOne (w : HoffmanWord) : Prop :=
  w = 1 ∨ w.toList.getLast? = some .y

private lemma endsWithYOrOne_of_isHoffmanOneWord_rev {w : HoffmanWord} (hw : IsHoffmanOneWord w) :
    EndsWithYOrOne (FreeMonoid.ofList w.toList.reverse) := by
  rcases hw with rfl | hy
  · exact Or.inl rfl
  · right; rw [FreeMonoid.toList_ofList, List.getLast?_reverse]; exact hy

private lemma endsWithYOrOne_of_mul_tail {a : HoffmanLetter} {u : HoffmanWord}
    (h : EndsWithYOrOne (FreeMonoid.of a * u)) :
    (a = .y ∧ u = 1) ∨ (u ≠ 1 ∧ EndsWithYOrOne u) := by
  rcases h with h1 | hlast
  · exfalso; have := congr_arg FreeMonoid.toList h1; simp at this
  · rw [FreeMonoid.toList_of_mul] at hlast
    cases hu : u.toList with
    | nil =>
      rw [hu, List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨hlast, FreeMonoid.toListEquiv.injective hu⟩
    | cons b bs =>
      rw [hu, List.getLast?_cons_cons] at hlast
      refine Or.inr ⟨fun h1 ↦ List.cons_ne_nil b bs (by rw [← hu, h1]; rfl), Or.inr ?_⟩
      rwa [hu]

private lemma listShuffle_reverse (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  have hconcat (x y : List HoffmanLetter) (c d : HoffmanLetter) :
      List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
        ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
          (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
    induction x generalizing y with
    | nil =>
      induction y with
      | nil =>
        simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
          listShuffle_nil_right, List.map_singleton, List.cons_append]
        exact List.Perm.swap [d, c] [c, d] []
      | cons e y ihy =>
        have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_left, List.map_singleton] at h1 ⊢
        rw [h1]
        simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
          ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      | cons f y ihy =>
        have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add]
        abel
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (hconcat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [listShuffle_cons_cons]
      have hA : List.Perm ((listShuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((listShuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((listShuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((listShuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      exact h1.trans (hA.append hB)

private lemma rev_wordOfIndex_concat (ks : List ℕ+) (a : ℕ+) :
    FreeMonoid.ofList (hoffmanWordOfIndex ((ks ++ [a]).map PNat.val)).toList.reverse =
      FreeMonoid.of .x ^ (a.val - 1) * (FreeMonoid.of .y *
        FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) := by
  have hrep : (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList =
      List.replicate (a.val - 1) .x := by
    induction (a.val - 1) with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ihm, List.replicate_succ]; rfl
  apply FreeMonoid.ext
  simp only [List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
    hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one, FreeMonoid.toList_mul,
    List.reverse_append, FreeMonoid.toList_of, hrep, List.singleton_append,
    List.reverse_cons, List.reverse_replicate, List.append_assoc]

private lemma partialHarmonicCoeff_rev_wordOfIndex (p : ℕ) [Fact p.Prime] (ks : List ℕ+) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      partialHarmonicCoeff p
        (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m =
      truncatedMultipleHarmonicList (ZMod p) n (ks.map PNat.val) := by
  induction ks using List.reverseRecOn generalizing n with
  | nil =>
    simp only [List.map_nil, hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.reverse_nil,
      FreeMonoid.ofList_nil, truncatedMultipleHarmonicList_nil]
    rw [Finset.sum_eq_single 0]
    · simp [partialHarmonicCoeff_one]
    · intro m _ hm; simp [partialHarmonicCoeff_one, hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  | append_singleton ks a ih =>
    rw [rev_wordOfIndex_concat]
    induction n with
    | zero =>
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      have hne : FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * (FreeMonoid.of .y *
          FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) ≠ 1 :=
        fun h1 ↦ by have := congr_arg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      rw [partialHarmonicCoeff_zero_of_ne_one p hne]
      exact (truncatedMultipleHarmonicList_zero_of_ne_nil (ZMod p) (by simp)).symm
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, List.map_append, List.map_singleton,
        truncatedMultipleHarmonicList_succ_concat]
      congr 1
      rw [partialHarmonicCoeff_x_pow_mul p (a.val - 1) _ (Nat.succ_ne_zero n),
        partialHarmonicCoeff_y_mul, ← Finset.mul_sum, ← mul_assoc, ih n]
      have ha : a.val - 1 + 1 = a.val := Nat.sub_add_cancel a.pos
      rw [← mul_inv, ← pow_succ, ha, div_eq_mul_inv, mul_comm]
      push_cast; rfl

private lemma sum_antidiag_range_left {R : Type*} [Semiring R] (n : ℕ) (f g : ℕ → R) :
    (∑ x ∈ Finset.antidiagonal n, (∑ m ∈ Finset.range x.1, f m) * g x.2) =
      ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r, f y.1 * g y.2 := by
  have h1 : (∑ x ∈ Finset.antidiagonal n, (∑ m ∈ Finset.range x.1, f m) * g x.2) =
      ∑ x ∈ Finset.antidiagonal n, ∑ m ∈ Finset.range x.1, f m * g x.2 :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul (Finset.range x.1) f (g x.2)
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ ⟨a.2 + a.1.2, (a.2, a.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, m⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ha ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨i₁, j₁⟩, m₁⟩ ha₁ ⟨⟨i₂, j₂⟩, m₂⟩ ha₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ha₁ ha₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl⟩
    have hi : i₁ = i₂ := by omega
    subst hi; rfl
  · rintro ⟨r, ⟨m, j⟩⟩ hb
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hb
    refine ⟨⟨(n - j, j), m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range]; omega
    · refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · intro _ _; rfl

private lemma sum_antidiag_range_right {R : Type*} [Semiring R] (n : ℕ) (f g : ℕ → R) :
    (∑ x ∈ Finset.antidiagonal n, f x.1 * ∑ m ∈ Finset.range x.2, g m) =
      ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r, f y.1 * g y.2 := by
  have h1 : (∑ x ∈ Finset.antidiagonal n, f x.1 * ∑ m ∈ Finset.range x.2, g m) =
      ∑ x ∈ Finset.antidiagonal n, ∑ m ∈ Finset.range x.2, f x.1 * g m :=
    Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum (Finset.range x.2) g (f x.1)
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ ⟨a.1.1 + a.2, (a.1.1, a.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, m⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ha ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨i₁, j₁⟩, m₁⟩ ha₁ ⟨⟨i₂, j₂⟩, m₂⟩ ha₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ha₁ ha₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl⟩
    have hj : j₁ = j₂ := by omega
    subst hj; rfl
  · rintro ⟨r, ⟨i, m⟩⟩ hb
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hb
    refine ⟨⟨(i, n - i), m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range]; omega
    · refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · intro _ _; rfl

private lemma mul_partialHarmonicCoeff_x (p : ℕ) [Fact p.Prime] {w : HoffmanWord}
    (hcw : EndsWithYOrOne (FreeMonoid.of .x * w)) {k : ℕ} (hk : k < p) :
    (k : ZMod p) * partialHarmonicCoeff p (FreeMonoid.of .x * w) k =
      partialHarmonicCoeff p w k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hw_ne : w ≠ 1 := by
      rcases endsWithYOrOne_of_mul_tail hcw with ⟨hx, _⟩ | ⟨hne, _⟩
      · exact HoffmanLetter.noConfusion hx
      · exact hne
    rw [Nat.cast_zero, zero_mul, partialHarmonicCoeff_zero_of_ne_one p hw_ne]
  · have hk_nz : (k : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h0) (by omega)
    rw [partialHarmonicCoeff_x_mul, ite_eq_right hk0, ← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]

private lemma mul_partialHarmonicCoeff_y (p : ℕ) [Fact p.Prime] (w : HoffmanWord)
    {k : ℕ} (hk : k < p) :
    (k : ZMod p) * partialHarmonicCoeff p (FreeMonoid.of .y * w) k =
      ∑ m ∈ Finset.range k, partialHarmonicCoeff p w m := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk_nz : (k : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h0) (by omega)
    rw [partialHarmonicCoeff_y_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]

private lemma sum_antidiagonal_partialHarmonicCoeff_eq_shuffle (p : ℕ) [Fact p.Prime]
    {u v : HoffmanWord} (hu : EndsWithYOrOne u) (hv : EndsWithYOrOne v) {n : ℕ} (hn : n < p) :
    ∑ ij ∈ Finset.antidiagonal n,
        partialHarmonicCoeff p u ij.1 * partialHarmonicCoeff p v ij.2 =
      ((wordShuffle u v).map fun w ↦ partialHarmonicCoeff p w n).sum := by
  induction u using FreeMonoid.inductionOn' generalizing v n with
  | one =>
    rw [wordShuffle_one_left, List.map_singleton, List.sum_singleton, Finset.sum_eq_single (0, n)]
    · simp [partialHarmonicCoeff_one]
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := fun h0 ↦ hne <| by
        subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
      simp [partialHarmonicCoeff_one, hi]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing n with
    | one =>
      rw [wordShuffle_one_right, List.map_singleton, List.sum_singleton,
        Finset.sum_eq_single (n, 0)]
      · simp [partialHarmonicCoeff_one]
      · rintro ⟨i, j⟩ hij hne
        have hj : j ≠ 0 := fun h0 ↦ hne <| by
          subst h0; rw [Finset.mem_antidiagonal, add_zero] at hij; exact Prod.ext hij rfl
        simp [partialHarmonicCoeff_one, hj]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h
    | of_mul b v ihv =>
      rw [wordShuffle_of_mul, List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hn0 : n = 0
      · subst hn0
        have hne_au : FreeMonoid.of a * u ≠ 1 := fun h ↦ by
          have := congr_arg FreeMonoid.toList h; simp at this
        have hz (c : HoffmanLetter) (L : List HoffmanWord) :
            (L.map ((fun w ↦ partialHarmonicCoeff p w 0) ∘ (FreeMonoid.of c * ·))).sum = 0 :=
          List.sum_eq_zero fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
            exact partialHarmonicCoeff_zero_of_ne_one p fun h ↦ by
              have := congr_arg FreeMonoid.toList h; simp at this
        rw [hz, hz, add_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          partialHarmonicCoeff_zero_of_ne_one p hne_au, zero_mul]
      · have hn_nz : (n : ZMod p) ≠ 0 := by
          intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h0) (by omega)
        apply mul_left_cancel₀ hn_nz
        rw [Finset.mul_sum, mul_add]
        have hstep_x (L : List HoffmanWord) :
            (n : ZMod p) *
                (L.map ((fun w ↦ partialHarmonicCoeff p w n) ∘ (FreeMonoid.of .x * ·))).sum =
               (L.map fun w ↦ partialHarmonicCoeff p w n).sum := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL,
              partialHarmonicCoeff_x_mul, ite_eq_right hn0, ← mul_assoc, mul_inv_cancel₀ hn_nz,
              one_mul]
        have hstep_y (L : List HoffmanWord) :
            (n : ZMod p) *
                (L.map ((fun w ↦ partialHarmonicCoeff p w n) ∘ (FreeMonoid.of .y * ·))).sum =
              ∑ m ∈ Finset.range n, (L.map fun w ↦ partialHarmonicCoeff p w m).sum := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL,
              partialHarmonicCoeff_y_mul, Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
        have hlhs :
            (∑ x ∈ Finset.antidiagonal n,
              (n : ZMod p) * (partialHarmonicCoeff p (FreeMonoid.of a * u) x.1 *
                partialHarmonicCoeff p (FreeMonoid.of b * v) x.2)) =
            (∑ x ∈ Finset.antidiagonal n,
              ((x.1 : ZMod p) * partialHarmonicCoeff p (FreeMonoid.of a * u) x.1) *
                partialHarmonicCoeff p (FreeMonoid.of b * v) x.2) +
            (∑ x ∈ Finset.antidiagonal n,
              partialHarmonicCoeff p (FreeMonoid.of a * u) x.1 *
                ((x.2 : ZMod p) * partialHarmonicCoeff p (FreeMonoid.of b * v) x.2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hadd : (x.1 : ZMod p) + (x.2 : ZMod p) = (n : ZMod p) := by
            rw [← Nat.cast_add, Finset.mem_antidiagonal.mp hx]
          rw [← hadd]; ring
        rw [hlhs]
        have hu' : EndsWithYOrOne u :=
          (endsWithYOrOne_of_mul_tail hu).elim (fun h ↦ h.2 ▸ Or.inl rfl) (fun h ↦ h.2)
        have hv' : EndsWithYOrOne v :=
          (endsWithYOrOne_of_mul_tail hv).elim (fun h ↦ h.2 ▸ Or.inl rfl) (fun h ↦ h.2)
        congr 1
        · cases a with
          | x =>
            rw [hstep_x, ← ihu hu' hv hn]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [mul_partialHarmonicCoeff_x p hu (by have := Finset.mem_antidiagonal.mp hx; omega)]
          | y =>
            rw [hstep_y]
            calc
              (∑ x ∈ Finset.antidiagonal n,
                ((x.1 : ZMod p) * partialHarmonicCoeff p (FreeMonoid.of .y * u) x.1) *
                  partialHarmonicCoeff p (FreeMonoid.of b * v) x.2)
                = ∑ x ∈ Finset.antidiagonal n,
                    (∑ m ∈ Finset.range x.1, partialHarmonicCoeff p u m) *
                      partialHarmonicCoeff p (FreeMonoid.of b * v) x.2 :=
                  Finset.sum_congr rfl fun x hx ↦ by
                    rw [mul_partialHarmonicCoeff_y p u
                      (by have := Finset.mem_antidiagonal.mp hx; omega)]
              _ = ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r,
                    partialHarmonicCoeff p u y.1 *
                      partialHarmonicCoeff p (FreeMonoid.of b * v) y.2 :=
                  sum_antidiag_range_left n _ _
              _ = _ := Finset.sum_congr rfl fun r hr ↦
                  ihu hu' hv (lt_trans (Finset.mem_range.mp hr) hn)
        · cases b with
          | x =>
            rw [hstep_x, ← ihv hv' hn]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [mul_partialHarmonicCoeff_x p hv (by have := Finset.mem_antidiagonal.mp hx; omega)]
          | y =>
            rw [hstep_y]
            calc
              (∑ x ∈ Finset.antidiagonal n,
                partialHarmonicCoeff p (FreeMonoid.of a * u) x.1 *
                  ((x.2 : ZMod p) * partialHarmonicCoeff p (FreeMonoid.of .y * v) x.2))
                = ∑ x ∈ Finset.antidiagonal n,
                    partialHarmonicCoeff p (FreeMonoid.of a * u) x.1 *
                      ∑ m ∈ Finset.range x.2, partialHarmonicCoeff p v m :=
                  Finset.sum_congr rfl fun x hx ↦ by
                    rw [mul_partialHarmonicCoeff_y p v
                      (by have := Finset.mem_antidiagonal.mp hx; omega)]
              _ = ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r,
                    partialHarmonicCoeff p (FreeMonoid.of a * u) y.1 *
                      partialHarmonicCoeff p v y.2 :=
                  sum_antidiag_range_right n _ _
              _ = _ := Finset.sum_congr rfl fun r hr ↦
                  ihv hv' (lt_trans (Finset.mem_range.mp hr) hn)

private lemma truncatedMultipleHarmonicList_concat_eq_sum (K : Type*) [Semifield K]
    (M : ℕ) (k : List ℕ) (a : ℕ) :
    truncatedMultipleHarmonicList K M (k ++ [a]) =
      ∑ j ∈ Finset.Icc 1 M, truncatedMultipleHarmonicList K (j - 1) k / ((j : K) ^ a) := by
  induction M with
  | zero => simp [truncatedMultipleHarmonicList_zero_of_ne_nil]
  | succ M ih =>
    rw [truncatedMultipleHarmonicList_succ_concat, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos M), Nat.add_sub_cancel]
    push_cast; rfl

private lemma sum_partialHarmonicCoeff_mul_harmonic_eq (p : ℕ) [hp_fact : Fact p.Prime]
    (ks ls : List ℕ+) :
    ∑ m ∈ Finset.range p,
        partialHarmonicCoeff p
          (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m *
        truncatedMultipleHarmonicList (ZMod p) (p - 1 - m) (ls.map PNat.val) =
      ((-1 : ZMod p) ^ (ks.map PNat.val).sum) *
        truncatedMultipleHarmonicList (ZMod p) (p - 1) ((ls ++ ks.reverse).map PNat.val) := by
  have hp_pos : 1 ≤ p := hp_fact.out.pos
  induction ks using List.reverseRecOn generalizing ls with
  | nil =>
    simp only [List.map_nil, hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.reverse_nil,
      FreeMonoid.ofList_nil, List.sum_nil, pow_zero, one_mul, List.append_nil]
    rw [Finset.sum_eq_single 0]
    · simp [partialHarmonicCoeff_one]
    · intro m _ hm; simp [partialHarmonicCoeff_one, hm]
    · intro h; exact absurd (Finset.mem_range.mpr hp_pos) h
  | append_singleton ks a ih =>
    rw [rev_wordOfIndex_concat]
    let rk : HoffmanWord :=
      FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse
    let Hl (M : ℕ) : ZMod p := truncatedMultipleHarmonicList (ZMod p) M (ls.map PNat.val)
    have hterm_eval :
        (∑ m ∈ Finset.range p,
          partialHarmonicCoeff p (FreeMonoid.of .x ^ (a.val - 1) * (FreeMonoid.of .y * rk)) m *
            Hl (p - 1 - m)) =
        ∑ m ∈ Finset.range p, ∑ k ∈ Finset.range m,
          partialHarmonicCoeff p rk k * ((((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0
        have hne : FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * (FreeMonoid.of .y * rk) ≠ 1 :=
          fun h1 ↦ by have := congr_arg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
        simp [partialHarmonicCoeff_zero_of_ne_one p hne]
      · rw [partialHarmonicCoeff_x_pow_mul p (a.val - 1) _ hm0, partialHarmonicCoeff_y_mul,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : (((m : ZMod p) ^ (a.val - 1))⁻¹) * ((m : ZMod p)⁻¹) =
            (((m : ZMod p) ^ a.val)⁻¹) := by
          rw [← mul_inv, ← pow_succ, Nat.sub_add_cancel a.pos]
        calc
          _ = partialHarmonicCoeff p rk k *
              (((((m : ZMod p) ^ (a.val - 1))⁻¹) * ((m : ZMod p)⁻¹)) * Hl (p - 1 - m)) := by ring
          _ = _ := by rw [hpow]
    have hswap :
        (∑ m ∈ Finset.range p, ∑ k ∈ Finset.range m,
          partialHarmonicCoeff p rk k * ((((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m))) =
        ∑ k ∈ Finset.range p, partialHarmonicCoeff p rk k *
          ∑ m ∈ Finset.Ico (k + 1) p, (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m) := by
      have hpull :
          (∑ k ∈ Finset.range p, partialHarmonicCoeff p rk k *
            ∑ m ∈ Finset.Ico (k + 1) p, (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m)) =
          ∑ k ∈ Finset.range p, ∑ m ∈ Finset.Ico (k + 1) p,
            partialHarmonicCoeff p rk k * ((((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m)) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum (Finset.Ico (k + 1) p) _ _
      rw [hpull, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨m, k⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
        exact ⟨by omega, by omega, hx.1⟩
      · rintro ⟨m₁, k₁⟩ _ ⟨m₂, k₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
      · rintro ⟨k, m⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy
        exact ⟨⟨m, k⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨hy.2.2, by omega⟩,
          rfl⟩
    have hinner (k : ℕ) (hk : k < p) :
        (∑ m ∈ Finset.Ico (k + 1) p, (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m)) =
        ((-1 : ZMod p) ^ a.val) *
          truncatedMultipleHarmonicList (ZMod p) (p - 1 - k) ((ls ++ [a]).map PNat.val) := by
      have hbij :
          (∑ m ∈ Finset.Ico (k + 1) p, (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m)) =
          ∑ j ∈ Finset.Icc 1 (p - 1 - k),
            ((-1 : ZMod p) ^ a.val) * (Hl (j - 1) / ((j : ZMod p) ^ a.val)) := by
        refine Finset.sum_bij (fun m _ ↦ p - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨p - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          have hsub1 : p - 1 - m = p - m - 1 := by omega
          have hcast : ((p - m : ℕ) : ZMod p) = -1 * (m : ZMod p) := by
            rw [Nat.cast_sub (le_of_lt hm.2), CharP.cast_eq_zero, zero_sub, neg_one_mul]
          have hneg_inv : (((-1 : ZMod p) ^ a.val)⁻¹) = (-1 : ZMod p) ^ a.val := by
            rw [← inv_pow, inv_neg, inv_one]
          have hsq : ((-1 : ZMod p) ^ a.val) * ((-1 : ZMod p) ^ a.val) = 1 := by
            rw [← mul_pow]; simp
          change (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m) = _
          rw [hsub1, hcast, mul_pow, div_eq_mul_inv, mul_inv, hneg_inv]
          calc
            (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - m - 1)
              = 1 * (Hl (p - m - 1) * (((m : ZMod p) ^ a.val)⁻¹)) := by ring
            _ = (((-1 : ZMod p) ^ a.val) * ((-1 : ZMod p) ^ a.val)) *
                (Hl (p - m - 1) * (((m : ZMod p) ^ a.val)⁻¹)) := congrArg (· * _) hsq.symm
            _ = _ := by ring
      rw [hbij, ← Finset.mul_sum, List.map_append, List.map_singleton,
        truncatedMultipleHarmonicList_concat_eq_sum]
    change (∑ m ∈ Finset.range p,
        partialHarmonicCoeff p (FreeMonoid.of .x ^ (a.val - 1) * (FreeMonoid.of .y * rk)) m *
          Hl (p - 1 - m)) = _
    rw [hterm_eval, hswap]
    have hsum_eq :
        (∑ k ∈ Finset.range p, partialHarmonicCoeff p rk k *
          ∑ m ∈ Finset.Ico (k + 1) p, (((m : ZMod p) ^ a.val)⁻¹) * Hl (p - 1 - m)) =
        ((-1 : ZMod p) ^ a.val) * ∑ k ∈ Finset.range p, partialHarmonicCoeff p rk k *
          truncatedMultipleHarmonicList (ZMod p) (p - 1 - k) ((ls ++ [a]).map PNat.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hinner k (Finset.mem_range.mp hk)]; ring
    rw [hsum_eq, ih (ls ++ [a])]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.append_assoc,
      pow_add]
    ring

private lemma hoffmanWordOfIndex_length (ks : List ℕ+) :
    (hoffmanWordOfIndex (ks.map PNat.val)).toList.length = (ks.map PNat.val).sum := by
  induction ks with
  | nil => simp
  | cons a ks ih =>
    simp only [List.map_cons, hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.length_append, List.length_singleton, List.sum_cons, ih]
    have hrep : (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList.length = a.val - 1 := by
      induction (a.val - 1) with
      | zero => rfl
      | succ m ihm => simp [pow_succ', FreeMonoid.toList_mul, ihm]
    rw [hrep]; have := a.pos; omega

/-- **Modulo-$p$ shuffle relation for truncated multiple harmonic sums**: for every prime $p$ and
all positive integer indices $k, l \in \mathrm{List}\,\mathbb{N}_+$,
$$\sum_{w \in u \mathbin{\mathrm{sh}} v} H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(w) =
  (-1)^{|v|} H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(k \mathbin{+\!+} l^{\mathrm{rev}})$$
where $u = \mathrm{hoffmanWordOfIndex}(k)$ and $v = \mathrm{hoffmanWordOfIndex}(l)$. -/
theorem truncatedMultipleHarmonicSum_zmod_wordShuffle (p : ℕ) [hp_fact : Fact p.Prime]
    (ks ls : List ℕ+) :
    ((wordShuffle (hoffmanPosIndexEquiv ks).val (hoffmanPosIndexEquiv ls).val).map fun w ↦
        if hw : IsHoffmanOneWord w then
          truncatedMultipleHarmonicList (ZMod p) (p - 1)
            ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val)
        else 0).sum =
      ((-1 : ZMod p) ^ (hoffmanPosIndexEquiv ls).val.toList.length) *
        truncatedMultipleHarmonicList (ZMod p) (p - 1) ((ks ++ ls.reverse).map PNat.val) := by
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp_fact.out.pos
  let ru : HoffmanWord := FreeMonoid.ofList (hoffmanPosIndexEquiv ks).val.toList.reverse
  let rv : HoffmanWord := FreeMonoid.ofList (hoffmanPosIndexEquiv ls).val.toList.reverse
  have hlhs_step1 :
      ((wordShuffle (hoffmanPosIndexEquiv ks).val (hoffmanPosIndexEquiv ls).val).map fun w ↦
          if hw : IsHoffmanOneWord w then
            truncatedMultipleHarmonicList (ZMod p) (p - 1)
              ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val)
          else 0).sum =
        ∑ n ∈ Finset.range p, ((wordShuffle ru rv).map fun w ↦ partialHarmonicCoeff p w n).sum := by
    have hperm :
        List.Perm
          ((wordShuffle (hoffmanPosIndexEquiv ks).val (hoffmanPosIndexEquiv ls).val).map
            fun w ↦ FreeMonoid.ofList w.toList.reverse)
          (wordShuffle ru rv) := by
      rw [wordShuffle_def, wordShuffle_def]
      simpa only [List.map_map, Function.comp_def] using
        (listShuffle_reverse (hoffmanPosIndexEquiv ks).val.toList
          (hoffmanPosIndexEquiv ls).val.toList).map FreeMonoid.ofList
    have hsum_comm (L : List HoffmanWord) :
        (L.map fun w ↦ ∑ n ∈ Finset.range p, partialHarmonicCoeff p w n).sum =
          ∑ n ∈ Finset.range p, (L.map fun w ↦ partialHarmonicCoeff p w n).sum := by
      induction L with | nil => simp | cons w ws ihL => simp [ihL, Finset.sum_add_distrib]
    rw [← hsum_comm, ← (hperm.map _).sum_eq, List.map_map]
    congr 1; refine List.map_congr_left fun w hw ↦ ?_
    have hw1 :=
      isHoffmanOneWord_of_mem_wordShuffle (hoffmanPosIndexEquiv ks).property
          (hoffmanPosIndexEquiv ls).property hw
    rw [dite_eq_left hw1]
    have hword : hoffmanWordOfIndex ((hoffmanPosIndexEquiv.symm ⟨w, hw1⟩).map PNat.val) = w :=
      congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
    dsimp only [Function.comp_apply]
    have hrev_sum := partialHarmonicCoeff_rev_wordOfIndex p (hoffmanPosIndexEquiv.symm ⟨w, hw1⟩)
      (p - 1)
    rw [hword, hp_sub] at hrev_sum; exact hrev_sum.symm
  rw [hlhs_step1]
  have hrev_u : EndsWithYOrOne ru :=
    endsWithYOrOne_of_isHoffmanOneWord_rev (hoffmanPosIndexEquiv ks).property
  have hrev_v : EndsWithYOrOne rv :=
    endsWithYOrOne_of_isHoffmanOneWord_rev (hoffmanPosIndexEquiv ls).property
  have hlhs_step2 :
      (∑ n ∈ Finset.range p, ((wordShuffle ru rv).map fun w ↦ partialHarmonicCoeff p w n).sum) =
        ∑ m ∈ Finset.range p, partialHarmonicCoeff p rv m *
          truncatedMultipleHarmonicList (ZMod p) (p - 1 - m) (ks.map PNat.val) := by
    have h1 :
        (∑ n ∈ Finset.range p, ((wordShuffle ru rv).map fun w ↦ partialHarmonicCoeff p w n).sum) =
          ∑ n ∈ Finset.range p, ∑ ij ∈ Finset.antidiagonal n,
            partialHarmonicCoeff p ru ij.1 * partialHarmonicCoeff p rv ij.2 :=
      Finset.sum_congr rfl fun n hn ↦
        (sum_antidiagonal_partialHarmonicCoeff_eq_shuffle p hrev_u hrev_v
          (Finset.mem_range.mp hn)).symm
    have h2 :
        (∑ n ∈ Finset.range p, ∑ ij ∈ Finset.antidiagonal n,
            partialHarmonicCoeff p ru ij.1 * partialHarmonicCoeff p rv ij.2) =
          ∑ m ∈ Finset.range p, partialHarmonicCoeff p rv m *
            ∑ i ∈ Finset.range (p - 1 - m + 1), partialHarmonicCoeff p ru i := by
      have hpull :
          (∑ m ∈ Finset.range p, partialHarmonicCoeff p rv m *
              ∑ i ∈ Finset.range (p - 1 - m + 1), partialHarmonicCoeff p ru i) =
            ∑ m ∈ Finset.range p, ∑ i ∈ Finset.range (p - 1 - m + 1),
              partialHarmonicCoeff p rv m * partialHarmonicCoeff p ru i :=
        Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum (Finset.range (p - 1 - m + 1)) _ _
      rw [hpull, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2.2, x.2.1⟩) ?_ ?_ ?_ (fun _ _ ↦ by ring)
      · rintro ⟨n, ⟨i, j⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, by omega⟩
      · rintro ⟨n₁, ⟨i₁, j₁⟩⟩ hx₁ ⟨n₂, ⟨i₂, j₂⟩⟩ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx₁ hx₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, rfl⟩; have hn : n₁ = n₂ := by omega
        subst hn; rfl
      · rintro ⟨m, i⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        refine ⟨⟨i + m, (i, m)⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial⟩
    rw [h1, h2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [show ru = FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse from rfl,
      partialHarmonicCoeff_rev_wordOfIndex]
  rw [hlhs_step2]
  change ∑ m ∈ Finset.range p,
      partialHarmonicCoeff p
        (FreeMonoid.ofList (hoffmanWordOfIndex (ls.map PNat.val)).toList.reverse) m *
      truncatedMultipleHarmonicList (ZMod p) (p - 1 - m) (ks.map PNat.val) = _
  rw [sum_partialHarmonicCoeff_mul_harmonic_eq p ls ks, hoffmanPosIndexEquiv_apply,
    hoffmanWordOfIndex_length]

/-- **Kaneko--Zagier finite multiple zeta shuffle relation in $\mathcal{A}$**:
for all $f, g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{A}}(f \mathbin{\mathrm{sh}} g) = \zeta_{\mathcal{A}}(f\,\rho(g)).$$ -/
theorem hoffmanEval_finiteMultipleZeta_shuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanEval finiteMultipleZetaList (hoffmanShuffle f g) =
      hoffmanEval finiteMultipleZetaList (f * hoffmanSignedRev g) := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g, Finsupp.sum,
      Finsupp.sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hu1 := mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv1 := mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  have hku : (hoffmanPosIndexEquiv ku).val = u :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨u, hu1⟩)
  have hkv : (hoffmanPosIndexEquiv kv).val = v :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)
  rw [hoffmanShuffle_single, hoffmanSignedRev_single, ite_eq_left hv1,
    MonoidAlgebra.single_mul_single, map_smul, hoffmanEval_single]
  have huv_rev :
      u * hoffmanOneWordRev v = hoffmanWordOfIndex ((ku ++ kv.reverse).map PNat.val) := by
    rw [← hku, ← hkv, hoffmanPosIndexEquiv_apply, hoffmanPosIndexEquiv_apply,
      hoffmanOneWordRev_wordOfIndex, List.map_append, hoffmanWordOfIndex_append, List.map_reverse]
  rw [huv_rev, dite_eq_left (isHoffmanOneWord_wordOfIndex _)]
  have hsymm_uv : hoffmanPosIndexEquiv.symm
      ⟨hoffmanWordOfIndex ((ku ++ kv.reverse).map PNat.val), isHoffmanOneWord_wordOfIndex _⟩ =
      ku ++ kv.reverse :=
    (congrArg hoffmanPosIndexEquiv.symm (Subtype.ext rfl)).trans (Equiv.symm_apply_apply _ _)
  rw [hsymm_uv, ← mul_assoc, mul_smul (f.coeff u * g.coeff v)]; congr 1
  have hmap_sum : hoffmanEval finiteMultipleZetaList
        (((wordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
      ((wordShuffle u v).map fun w ↦ if hw : IsHoffmanOneWord w then
          finiteMultipleZetaList ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val)
        else 0).sum := by
    induction wordShuffle u v with
    | nil => simp
    | cons w ws ihw =>
      simp only [List.map_cons, List.sum_cons, map_add, ihw, hoffmanEval_single, one_smul]
  rw [hmap_sum]
  have hsum_mk (L : List HoffmanWord) :
      (L.map fun w ↦ if hw : IsHoffmanOneWord w then
          finiteMultipleZetaList ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val) else 0).sum =
      mkKanekoZagier fun p ↦ let : Fact p.val.Prime := ⟨p.property⟩
        (L.map fun w ↦ if hw : IsHoffmanOneWord w then
            truncatedMultipleHarmonicList (ZMod p.val) (p.val - 1)
              ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val) else 0).sum := by
    induction L with
    | nil => exact mkKanekoZagier.map_zero.symm
    | cons w ws ihL =>
      rw [List.map_cons, List.sum_cons, ihL]
      by_cases hw : IsHoffmanOneWord w
      · rw [dite_eq_left hw, finiteMultipleZetaList_def, finiteMultipleZeta_def, ← map_add]
        congr 1; ext p
        simp only [Pi.add_apply, List.map_cons, List.sum_cons, dite_eq_left hw,
          truncatedMultipleHarmonicList_def]
      · rw [dite_eq_right hw, zero_add]; congr 1; ext p
        simp only [List.map_cons, List.sum_cons, dite_eq_right hw, zero_add]
  rw [hsum_mk, ← hku, ← hkv]
  have hsmul_neg : (((-1 : ℚ) ^ (hoffmanPosIndexEquiv kv).val.toList.length) •
        finiteMultipleZetaList ((ku ++ kv.reverse).map PNat.val)) =
      mkKanekoZagier fun p ↦ let : Fact p.val.Prime := ⟨p.property⟩
        ((-1 : ZMod p.val) ^ (hoffmanPosIndexEquiv kv).val.toList.length) *
          truncatedMultipleHarmonicList (ZMod p.val) (p.val - 1)
            ((ku ++ kv.reverse).map PNat.val) := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one, finiteMultipleZetaList_def,
      finiteMultipleZeta_def, ← map_one mkKanekoZagier, ← map_neg mkKanekoZagier,
      ← map_pow mkKanekoZagier, ← map_mul]; rfl
  rw [hsmul_neg]; congr 1; ext p; let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_zmod_wordShuffle p.val ku kv

end MultipleZeta
