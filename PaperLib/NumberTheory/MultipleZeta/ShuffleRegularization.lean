module

public import PaperLib.NumberTheory.MultipleZeta.RegularizedAsymptotics

/-!
# Convergent Shuffle Relation and Algebraic Shuffle Regularization

This module establishes the shuffle product formula for convergent ascending multiple zeta values
and constructs the Ihara--Kaneko--Zagier algebraic shuffle regularization homomorphism
$\zeta^{\mathrm{sh}} : \mathfrak{H} \to \mathcal{Z}$:

1. **Convergent MZV shuffle relation** (`MultipleZeta.hoffmanEval_mzv_shuffle`,
   `MultipleZeta.mzvEvalSubalg_shuffle`):
   for all $f, g \in \mathfrak{H}^0$, $\zeta(f \mathbin{\mathrm{sh}} g) = \zeta(f)\,\zeta(g)$,
   proved via partial multiple harmonic coefficients $c_w(n)$ for words ending in $y$ (reversed
   $\mathfrak{H}^1$ words), their finite Cauchy-shuffle convolution identity, and passage to the
   limit $N \to \infty$.
2. **Shuffle regularization homomorphism** (`MultipleZeta.shuffleReg`,
   `MultipleZeta.shuffleReg_shuffle`, `MultipleZeta.shuffleReg_unique`):
   $\zeta^{\mathrm{sh}} : \mathfrak{H} \to \mathcal{Z}$ extending `mzvEvalSubalg` on
   $\mathfrak{H}^0$, sending $1 \mapsto 1$, $x \mapsto 0$, and $y \mapsto 0$, and satisfying
   $\zeta^{\mathrm{sh}}(f \mathbin{\mathrm{sh}} g) = \zeta^{\mathrm{sh}}(f)\,
   \zeta^{\mathrm{sh}}(g)$ for all $f, g \in \mathfrak{H}$.
   Also exports the canonical projection `MultipleZeta.shuffleRegProj` and the trailing-$y$
   shuffle decomposition `MultipleZeta.mul_hoffmanY_pow_eq_sum_shuffleRegProj`.

The Ihara--Kaneko--Zagier comparison with harmonic regularization is proved in
`PaperLib.NumberTheory.MultipleZeta.ShuffleComparison`.

## Main declarations

- `MultipleZeta.hoffmanEval_mzv_shuffle`, `MultipleZeta.mzvEvalSubalg_shuffle`
- `MultipleZeta.shuffleRegProj`, `MultipleZeta.shuffleRegProj_mem_hoffmanZero`,
  `MultipleZeta.shuffleRegProj_of_mem_hoffmanZero`, `MultipleZeta.shuffleRegProj_shuffle`,
  `MultipleZeta.mul_hoffmanY_pow_eq_sum_shuffleRegProj`
- `MultipleZeta.shuffleReg`, `MultipleZeta.shuffleReg_def`,
  `MultipleZeta.shuffleReg_of_mem_hoffmanZero`, `MultipleZeta.shuffleReg_one`,
  `MultipleZeta.shuffleReg_hoffmanX`, `MultipleZeta.shuffleReg_hoffmanY`,
  `MultipleZeta.shuffleReg_shuffle`, `MultipleZeta.shuffleReg_unique`

## References

* Pierre J. Clavier, Dorian Perrot, *Generalisations of multiple zeta values to rooted forests*,
  arXiv:2202.00611 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

/-! ### Section 1: Real Partial Harmonic Coefficients and Convergent Shuffle -/

section ConvergentShuffle

private noncomputable def realPartialCoeffList : List HoffmanLetter → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | .x :: rest, n => if n = 0 then 0 else ((n : ℝ)⁻¹) * realPartialCoeffList rest n
  | .y :: rest, n => ∑ m ∈ Finset.range n, ((n : ℝ)⁻¹) * realPartialCoeffList rest m

private noncomputable def realPartialCoeff (w : HoffmanWord) (n : ℕ) : ℝ :=
  realPartialCoeffList w.toList n

private lemma realPartialCoeff_one (n : ℕ) :
    realPartialCoeff 1 n = if n = 0 then 1 else 0 := rfl

private lemma realPartialCoeff_x_mul (u : HoffmanWord) (n : ℕ) :
    realPartialCoeff (FreeMonoid.of .x * u) n =
      if n = 0 then 0 else ((n : ℝ)⁻¹) * realPartialCoeff u n := rfl

private lemma realPartialCoeff_y_mul (u : HoffmanWord) (n : ℕ) :
    realPartialCoeff (FreeMonoid.of .y * u) n =
      ∑ m ∈ Finset.range n, ((n : ℝ)⁻¹) * realPartialCoeff u m := rfl

private lemma realPartialCoeff_nonneg (w : HoffmanWord) (n : ℕ) :
    0 ≤ realPartialCoeff w n := by
  induction w using FreeMonoid.inductionOn' generalizing n with
  | one =>
    rw [realPartialCoeff_one]
    split_ifs <;> positivity
  | of_mul a u ih =>
    cases a with
    | x =>
      rw [realPartialCoeff_x_mul]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (ih n)
    | y =>
      rw [realPartialCoeff_y_mul]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (ih m)

private lemma realPartialCoeff_zero_of_ne_one {w : HoffmanWord} (hw : w ≠ 1) :
    realPartialCoeff w 0 = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact absurd rfl hw
  | of_mul a u _ => cases a <;> simp [realPartialCoeff_x_mul, realPartialCoeff_y_mul]

private lemma realPartialCoeff_x_pow_mul (k : ℕ) (u : HoffmanWord) {n : ℕ} (hn : n ≠ 0) :
    realPartialCoeff (FreeMonoid.of .x ^ k * u) n =
      (((n : ℝ) ^ k)⁻¹) * realPartialCoeff u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, realPartialCoeff_x_mul, ite_eq_right hn, ih, ← mul_assoc,
      pow_succ', mul_inv]

private def EndsWithYOrOneReal (w : HoffmanWord) : Prop :=
  w = 1 ∨ w.toList.getLast? = some .y

private lemma endsWithYOrOneReal_of_isHoffmanOneWord_rev {w : HoffmanWord}
    (hw : IsHoffmanOneWord w) :
    EndsWithYOrOneReal (FreeMonoid.ofList w.toList.reverse) := by
  rcases hw with rfl | hy
  · exact Or.inl rfl
  · right; rw [FreeMonoid.toList_ofList, List.getLast?_reverse]; exact hy

private lemma endsWithYOrOneReal_of_mul_tail {a : HoffmanLetter} {u : HoffmanWord}
    (h : EndsWithYOrOneReal (FreeMonoid.of a * u)) :
    (a = .y ∧ u = 1) ∨ (u ≠ 1 ∧ EndsWithYOrOneReal u) := by
  rcases h with h1 | hlast
  · exfalso; have := congrArg FreeMonoid.toList h1; simp at this
  · rw [FreeMonoid.toList_of_mul] at hlast
    cases hu : u.toList with
    | nil =>
      rw [hu, List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨hlast, FreeMonoid.toListEquiv.injective hu⟩
    | cons b bs =>
      rw [hu, List.getLast?_cons_cons] at hlast
      refine Or.inr ⟨fun h1 ↦ List.cons_ne_nil b bs (by rw [← hu, h1]; rfl), Or.inr ?_⟩
      rwa [hu]

private lemma mul_realPartialCoeff_x {w : HoffmanWord}
    (hcw : EndsWithYOrOneReal (FreeMonoid.of .x * w)) (k : ℕ) :
    (k : ℝ) * realPartialCoeff (FreeMonoid.of .x * w) k = realPartialCoeff w k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hw_ne : w ≠ 1 := by
      rcases endsWithYOrOneReal_of_mul_tail hcw with ⟨hx, _⟩ | ⟨hne, _⟩
      · exact HoffmanLetter.noConfusion hx
      · exact hne
    rw [Nat.cast_zero, zero_mul, realPartialCoeff_zero_of_ne_one hw_ne]
  · have hk_nz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [realPartialCoeff_x_mul, ite_eq_right hk0, ← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]

private lemma mul_realPartialCoeff_y (w : HoffmanWord) (k : ℕ) :
    (k : ℝ) * realPartialCoeff (FreeMonoid.of .y * w) k =
      ∑ m ∈ Finset.range k, realPartialCoeff w m := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk_nz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [realPartialCoeff_y_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]

private lemma sum_antidiag_range_left_real (n : ℕ) (f g : ℕ → ℝ) :
    (∑ x ∈ Finset.antidiagonal n, (∑ m ∈ Finset.range x.1, f m) * g x.2) =
      ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r, f y.1 * g y.2 := by
  have h1 : (∑ x ∈ Finset.antidiagonal n, (∑ m ∈ Finset.range x.1, f m) * g x.2) =
      ∑ x ∈ Finset.antidiagonal n, ∑ m ∈ Finset.range x.1, f m * g x.2 :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul (Finset.range x.1) f (g x.2)
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ ⟨a.2 + a.1.2, (a.2, a.1.2)⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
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

private lemma sum_antidiag_range_right_real (n : ℕ) (f g : ℕ → ℝ) :
    (∑ x ∈ Finset.antidiagonal n, f x.1 * ∑ m ∈ Finset.range x.2, g m) =
      ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r, f y.1 * g y.2 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap, Prod.fst_swap]
  simp_rw [mul_comm (f _), sum_antidiag_range_left_real]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma sum_antidiagonal_realPartialCoeff_eq_shuffle
    {u v : HoffmanWord} (hu : EndsWithYOrOneReal u) (hv : EndsWithYOrOneReal v) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, realPartialCoeff u ij.1 * realPartialCoeff v ij.2 =
      ((wordShuffle u v).map fun w ↦ realPartialCoeff w n).sum := by
  induction u using FreeMonoid.inductionOn' generalizing v n with
  | one =>
    rw [wordShuffle_one_left, List.map_singleton, List.sum_singleton, Finset.sum_eq_single (0, n)]
    · simp [realPartialCoeff_one]
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := fun h0 ↦ hne <| by
        subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
      simp [realPartialCoeff_one, hi]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing n with
    | one =>
      rw [wordShuffle_one_right, List.map_singleton, List.sum_singleton,
        Finset.sum_eq_single (n, 0)]
      · simp [realPartialCoeff_one]
      · rintro ⟨i, j⟩ hij hne
        have hj : j ≠ 0 := fun h0 ↦ hne <| by
          subst h0; rw [Finset.mem_antidiagonal, add_zero] at hij; exact Prod.ext hij rfl
        simp [realPartialCoeff_one, hj]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h
    | of_mul b v ihv =>
      rw [wordShuffle_of_mul, List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hn0 : n = 0
      · subst hn0
        have hne_au : FreeMonoid.of a * u ≠ 1 := fun h ↦ by
          have := congrArg FreeMonoid.toList h; simp at this
        have hz (c : HoffmanLetter) (L : List HoffmanWord) :
            (L.map ((fun w ↦ realPartialCoeff w 0) ∘ (FreeMonoid.of c * ·))).sum = 0 :=
          List.sum_eq_zero fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
            exact realPartialCoeff_zero_of_ne_one fun h ↦ by
              have := congrArg FreeMonoid.toList h; simp at this
        rw [hz, hz, add_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          realPartialCoeff_zero_of_ne_one hne_au, zero_mul]
      · have hn_nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        apply mul_left_cancel₀ hn_nz
        rw [Finset.mul_sum, mul_add]
        have hstep_x (L : List HoffmanWord) :
            (n : ℝ) * (L.map ((fun w ↦ realPartialCoeff w n) ∘ (FreeMonoid.of .x * ·))).sum =
              (L.map fun w ↦ realPartialCoeff w n).sum := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL,
              realPartialCoeff_x_mul, ite_eq_right hn0, ← mul_assoc, mul_inv_cancel₀ hn_nz,
              one_mul]
        have hstep_y (L : List HoffmanWord) :
            (n : ℝ) * (L.map ((fun w ↦ realPartialCoeff w n) ∘ (FreeMonoid.of .y * ·))).sum =
              ∑ m ∈ Finset.range n, (L.map fun w ↦ realPartialCoeff w m).sum := by
          induction L with
          | nil => simp
          | cons w ws ihL =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL,
              realPartialCoeff_y_mul, Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
        have hlhs :
            (∑ x ∈ Finset.antidiagonal n,
              (n : ℝ) * (realPartialCoeff (FreeMonoid.of a * u) x.1 *
                realPartialCoeff (FreeMonoid.of b * v) x.2)) =
            (∑ x ∈ Finset.antidiagonal n,
              ((x.1 : ℝ) * realPartialCoeff (FreeMonoid.of a * u) x.1) *
                realPartialCoeff (FreeMonoid.of b * v) x.2) +
            (∑ x ∈ Finset.antidiagonal n,
              realPartialCoeff (FreeMonoid.of a * u) x.1 *
                ((x.2 : ℝ) * realPartialCoeff (FreeMonoid.of b * v) x.2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hadd : (x.1 : ℝ) + (x.2 : ℝ) = (n : ℝ) := by
            exact_mod_cast Finset.mem_antidiagonal.mp hx
          rw [← hadd]; ring
        rw [hlhs]
        have hu' : EndsWithYOrOneReal u :=
          (endsWithYOrOneReal_of_mul_tail hu).elim (fun h ↦ h.2 ▸ Or.inl rfl) (fun h ↦ h.2)
        have hv' : EndsWithYOrOneReal v :=
          (endsWithYOrOneReal_of_mul_tail hv).elim (fun h ↦ h.2 ▸ Or.inl rfl) (fun h ↦ h.2)
        congr 1
        · cases a with
          | x =>
            rw [hstep_x, ← ihu hu' hv n]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_realPartialCoeff_x hu]
          | y =>
            rw [hstep_y]
            calc
              (∑ x ∈ Finset.antidiagonal n,
                ((x.1 : ℝ) * realPartialCoeff (FreeMonoid.of .y * u) x.1) *
                  realPartialCoeff (FreeMonoid.of b * v) x.2)
                = ∑ x ∈ Finset.antidiagonal n,
                    (∑ m ∈ Finset.range x.1, realPartialCoeff u m) *
                      realPartialCoeff (FreeMonoid.of b * v) x.2 :=
                  Finset.sum_congr rfl fun x _ ↦ by rw [mul_realPartialCoeff_y u]
              _ = ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r,
                    realPartialCoeff u y.1 *
                      realPartialCoeff (FreeMonoid.of b * v) y.2 :=
                  sum_antidiag_range_left_real n _ _
              _ = _ := Finset.sum_congr rfl fun r _ ↦ ihu hu' hv r
        · cases b with
          | x =>
            rw [hstep_x, ← ihv hv' n]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_realPartialCoeff_x hv]
          | y =>
            rw [hstep_y]
            calc
              (∑ x ∈ Finset.antidiagonal n,
                realPartialCoeff (FreeMonoid.of a * u) x.1 *
                  ((x.2 : ℝ) * realPartialCoeff (FreeMonoid.of .y * v) x.2))
                = ∑ x ∈ Finset.antidiagonal n,
                    realPartialCoeff (FreeMonoid.of a * u) x.1 *
                      ∑ m ∈ Finset.range x.2, realPartialCoeff v m :=
                  Finset.sum_congr rfl fun x _ ↦ by rw [mul_realPartialCoeff_y v]
              _ = ∑ r ∈ Finset.range n, ∑ y ∈ Finset.antidiagonal r,
                    realPartialCoeff (FreeMonoid.of a * u) y.1 *
                      realPartialCoeff v y.2 :=
                  sum_antidiag_range_right_real n _ _
              _ = _ := Finset.sum_congr rfl fun r _ ↦ ihv hv' r

private lemma listShuffle_reverse_real (u v : List HoffmanLetter) :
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

private lemma rev_wordOfIndex_concat_real (ks : List ℕ+) (a : ℕ+) :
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

private lemma sum_realPartialCoeff_rev_wordOfIndex (ks : List ℕ+) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      realPartialCoeff
        (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m =
      intervalMultipleHarmonicSum ℝ 0 (n + 1) (ks.map PNat.val) := by
  rw [← truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum ℝ n (ks.map PNat.val)]
  induction ks using List.reverseRecOn generalizing n with
  | nil =>
    simp only [List.map_nil, hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.reverse_nil,
      FreeMonoid.ofList_nil, truncatedMultipleHarmonicList_nil]
    rw [Finset.sum_eq_single 0]
    · simp [realPartialCoeff_one]
    · intro m _ hm; simp [realPartialCoeff_one, hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  | append_singleton ks a ih =>
    rw [rev_wordOfIndex_concat_real]
    induction n with
    | zero =>
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      have hne : FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) * (FreeMonoid.of .y *
          FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) ≠ 1 :=
        fun h1 ↦ by have := congrArg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      rw [realPartialCoeff_zero_of_ne_one hne]
      have hnil : List.map PNat.val (ks ++ [a]) ≠ [] := by simp
      cases hklist : List.map PNat.val (ks ++ [a]) with
      | nil => exact absurd hklist hnil
      | cons b bs =>
        rw [truncatedMultipleHarmonicList_def]
        exact (truncatedMultipleHarmonicSum_zero_of_pos ℝ (Nat.succ_pos _) _).symm
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, List.map_append, List.map_singleton,
        truncatedMultipleHarmonicList_succ_append_singleton]
      congr 1
      rw [realPartialCoeff_x_pow_mul (a.val - 1) _ (Nat.succ_ne_zero n),
        realPartialCoeff_y_mul, ← Finset.mul_sum, ← mul_assoc, ih n]
      have ha : a.val - 1 + 1 = a.val := Nat.sub_add_cancel a.pos
      rw [← mul_inv, ← pow_succ, ha, mul_comm]
      push_cast; rfl

private lemma hasSum_realPartialCoeff_of_admissible {w : HoffmanWord} (hw : IsHoffmanZeroWord w) :
    HasSum (realPartialCoeff (FreeMonoid.ofList w.toList.reverse))
      (hoffmanEval mzv (MonoidAlgebra.single w 1)) := by
  have hw1 : IsHoffmanOneWord w := isHoffmanZeroWord_imp_one hw
  let ks := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
  have hks_eq : hoffmanWordOfIndex (ks.map PNat.val) = w :=
    congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
  have hk_pos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  have hk_last : ∀ hne : ks.map PNat.val ≠ [], 2 ≤ (ks.map PNat.val).getLast hne := by
    intro hne
    rcases hw with rfl | ⟨_, hx⟩
    · exfalso
      have hks_nil : ks = [] := hoffmanPosIndexEquiv.injective
        (Subtype.ext (by simp [hoffmanPosIndexEquiv_apply, hks_eq]))
      exact hne (by simp [hks_nil])
    · have hne_ks : ks ≠ [] := fun h0 ↦ hne (by simp [h0])
      have hsplit : ks = ks.dropLast ++ [ks.getLast hne_ks] :=
        (List.dropLast_append_getLast hne_ks).symm
      rw [← hks_eq, hsplit, List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
        hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one] at hx
      by_contra hlt2
      have hk1 : (ks.getLast hne_ks).val = 1 := by
        have := (ks.getLast hne_ks).pos
        have hgl : (ks.map PNat.val).getLast hne = (ks.getLast hne_ks).val := by
          rw [List.getLast_map]
        omega
      rw [hk1, Nat.sub_self, pow_zero, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
      simp at hx
  have hnn : ∀ n : ℕ, 0 ≤ realPartialCoeff (FreeMonoid.ofList w.toList.reverse) n :=
    realPartialCoeff_nonneg _
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  rw [← hks_eq, hoffmanEval_wordOfIndex mzv hk_pos]
  have htend := tendsto_intervalMultipleHarmonicSum_mzv hk_pos hk_last
  have htend_succ :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1),
        realPartialCoeff
          (FreeMonoid.ofList (hoffmanWordOfIndex (ks.map PNat.val)).toList.reverse) m)
        atTop (𝓝 (mzv (ks.map PNat.val))) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr htend).congr fun N ↦ ?_
    exact (sum_realPartialCoeff_rev_wordOfIndex ks N).symm
  exact (tendsto_add_atTop_iff_nat 1).mp htend_succ

/-- **Shuffle product formula for convergent ascending MZVs**: for all $f, g \in \mathfrak{H}^0$,
$$\zeta(f \mathbin{\mathrm{sh}} g) = \zeta(f)\,\zeta(g).$$ -/
theorem hoffmanEval_mzv_shuffle {f g : HoffmanAlgebra}
    (hf : f ∈ HoffmanZero) (hg : g ∈ HoffmanZero) :
    hoffmanEval mzv (hoffmanShuffle f g) = hoffmanEval mzv f * hoffmanEval mzv g := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hu0 := mem_hoffmanZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv0 := mem_hoffmanZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  have hsmul_u : MonoidAlgebra.single u (f.coeff u) = f.coeff u • MonoidAlgebra.single u 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsmul_v : MonoidAlgebra.single v (g.coeff v) = g.coeff v • MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hoffmanShuffle_single, map_smul, hsmul_u, hsmul_v, map_smul, map_smul, smul_mul_smul_comm]
  congr 1
  let ru := FreeMonoid.ofList u.toList.reverse
  let rv := FreeMonoid.ofList v.toList.reverse
  have hsu := hasSum_realPartialCoeff_of_admissible hu0
  have hsv := hasSum_realPartialCoeff_of_admissible hv0
  have hsu_norm : Summable (fun n ↦ ‖realPartialCoeff ru n‖) :=
    hsu.summable.congr fun n ↦ (Real.norm_of_nonneg (realPartialCoeff_nonneg ru n)).symm
  have hsv_norm : Summable (fun n ↦ ‖realPartialCoeff rv n‖) :=
    hsv.summable.congr fun n ↦ (Real.norm_of_nonneg (realPartialCoeff_nonneg rv n)).symm
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsu_norm hsv_norm
  rw [← hsu.tsum_eq, ← hsv.tsum_eq, hcauchy]
  have hru_end : EndsWithYOrOneReal ru :=
    endsWithYOrOneReal_of_isHoffmanOneWord_rev (isHoffmanZeroWord_imp_one hu0)
  have hrv_end : EndsWithYOrOneReal rv :=
    endsWithYOrOneReal_of_isHoffmanOneWord_rev (isHoffmanZeroWord_imp_one hv0)
  have hcongr_sh :
      (∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
          realPartialCoeff ru ij.1 * realPartialCoeff rv ij.2) =
        ∑' n : ℕ, ((wordShuffle ru rv).map fun w ↦ realPartialCoeff w n).sum :=
    tsum_congr fun n ↦ sum_antidiagonal_realPartialCoeff_eq_shuffle hru_end hrv_end n
  rw [hcongr_sh]
  have hperm :
      List.Perm ((wordShuffle u v).map fun w ↦ FreeMonoid.ofList w.toList.reverse)
        (wordShuffle ru rv) := by
    rw [wordShuffle_def, wordShuffle_def]
    simpa only [List.map_map, Function.comp_def] using
      (listShuffle_reverse_real u.toList v.toList).map FreeMonoid.ofList
  have hperm_eq : ∀ n : ℕ,
      ((wordShuffle ru rv).map fun w ↦ realPartialCoeff w n).sum =
        ((wordShuffle u v).map fun w ↦
          realPartialCoeff (FreeMonoid.ofList w.toList.reverse) n).sum := fun n ↦ by
    rw [← (hperm.map (fun w ↦ realPartialCoeff w n)).sum_eq, List.map_map]; rfl
  simp_rw [hperm_eq]
  have hlist_tsum : ∀ (L : List HoffmanWord),
      (∀ w ∈ L, IsHoffmanZeroWord w) →
        (∑' n : ℕ, (L.map fun w ↦
            realPartialCoeff (FreeMonoid.ofList w.toList.reverse) n).sum) =
          hoffmanEval mzv ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) := by
    intro L hL
    induction L with
    | nil => simp
    | cons w ws ihL =>
      have hw0 : IsHoffmanZeroWord w := hL w List.mem_cons_self
      have hws0 : ∀ z ∈ ws, IsHoffmanZeroWord z := fun z hz ↦ hL z (List.mem_cons_of_mem w hz)
      have hsum_w := (hasSum_realPartialCoeff_of_admissible hw0).summable
      have hsum_ws : Summable (fun n : ℕ ↦
          (ws.map fun z ↦ realPartialCoeff (FreeMonoid.ofList z.toList.reverse) n).sum) := by
        have haux : ∀ (M : List HoffmanWord), (∀ z ∈ M, IsHoffmanZeroWord z) →
            Summable (fun n : ℕ ↦
              (M.map fun z ↦ realPartialCoeff (FreeMonoid.ofList z.toList.reverse) n).sum) := by
          intro M hM
          induction M with
          | nil => simp
          | cons z zs ihz =>
            simp only [List.map_cons, List.sum_cons]
            exact (hasSum_realPartialCoeff_of_admissible
              (hM z List.mem_cons_self)).summable.add
              (ihz fun q hq ↦ hM q (List.mem_cons_of_mem z hq))
        exact haux ws hws0
      simp only [List.map_cons, List.sum_cons, map_add]
      rw [hsum_w.tsum_add hsum_ws, (hasSum_realPartialCoeff_of_admissible hw0).tsum_eq, ihL hws0]
  exact (hlist_tsum (wordShuffle u v) fun w hw ↦
    isHoffmanZeroWord_of_mem_wordShuffle hu0 hv0 hw).symm

/-- Subalgebra-valued shuffle multiplicativity on $\mathfrak{H}^0$: for all
$f, g \in \mathfrak{H}^0$,
`mzvEvalSubalg (hoffmanShuffle f g) = mzvEvalSubalg f * mzvEvalSubalg g`. -/
theorem mzvEvalSubalg_shuffle {f g : HoffmanAlgebra}
    (hf : f ∈ HoffmanZero) (hg : g ∈ HoffmanZero) :
    mzvEvalSubalg (hoffmanShuffle f g) = mzvEvalSubalg f * mzvEvalSubalg g := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_mzvEvalSubalg (hoffmanShuffle_mem_hoffmanZero hf hg),
    coe_mzvEvalSubalg hf, coe_mzvEvalSubalg hg]
  exact hoffmanEval_mzv_shuffle hf hg

end ConvergentShuffle

/-! ### Section 2: Algebraic Shuffle Regularization Homomorphism -/

section ShuffleRegularization

private def swapLetter : HoffmanLetter → HoffmanLetter
  | .x => .y
  | .y => .x

private lemma swapLetter_involutive (a : HoffmanLetter) : swapLetter (swapLetter a) = a := by
  cases a <;> rfl

private def dualWord (w : HoffmanWord) : HoffmanWord :=
  FreeMonoid.ofList ((w.toList.map swapLetter).reverse)

private lemma dualWord_one : dualWord 1 = 1 := rfl

private lemma dualWord_involutive (w : HoffmanWord) : dualWord (dualWord w) = w := by
  apply FreeMonoid.ext
  simp only [dualWord, FreeMonoid.toList_ofList, List.map_reverse, List.reverse_reverse,
    List.map_map]
  have hcomp : swapLetter ∘ swapLetter = id := funext swapLetter_involutive
  rw [hcomp, List.map_id]

private lemma dualWord_mul (u v : HoffmanWord) :
    dualWord (u * v) = dualWord v * dualWord u := by
  apply FreeMonoid.ext
  simp [dualWord, FreeMonoid.toList_mul]

private lemma isHoffmanZeroWord_dualWord {w : HoffmanWord} (hw : IsHoffmanZeroWord w) :
    IsHoffmanZeroWord (dualWord w) := by
  rcases hw with rfl | ⟨hy, hx⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [dualWord, FreeMonoid.toList_ofList, List.head?_reverse, List.getLast?_map]
      rw [hx]; rfl
    · simp only [dualWord, FreeMonoid.toList_ofList, List.getLast?_reverse, List.head?_map]
      rw [hy]; rfl

private noncomputable def hoffmanDual : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (dualWord w) 1

private lemma hoffmanDual_single (w : HoffmanWord) (c : ℚ) :
    hoffmanDual (MonoidAlgebra.single w c) = MonoidAlgebra.single (dualWord w) c := by
  rw [hoffmanDual, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma hoffmanDual_involutive (f : HoffmanAlgebra) :
    hoffmanDual (hoffmanDual f) = f := by
  have hlin : hoffmanDual.comp hoffmanDual = LinearMap.id := by
    ext w
    simp [hoffmanDual_single, dualWord_involutive]
  exact LinearMap.congr_fun hlin f

private lemma hoffmanDual_one : hoffmanDual 1 = 1 := by
  change hoffmanDual (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [hoffmanDual_single, dualWord_one]

private lemma hoffmanDual_hoffmanX : hoffmanDual hoffmanX = hoffmanY := by
  rw [hoffmanX_def, hoffmanY_def, hoffmanDual_single]; rfl

private lemma hoffmanDual_hoffmanY : hoffmanDual hoffmanY = hoffmanX := by
  rw [hoffmanX_def, hoffmanY_def, hoffmanDual_single]; rfl

private lemma hoffmanDual_mul (f g : HoffmanAlgebra) :
    hoffmanDual (f * g) = hoffmanDual g * hoffmanDual f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, hoffmanDual_single, hoffmanDual_single, hoffmanDual_single,
    MonoidAlgebra.single_mul_single, dualWord_mul, mul_comm (f.coeff v) (g.coeff u)]

private lemma hoffmanDual_mem_hoffmanZero {f : HoffmanAlgebra} (hf : f ∈ HoffmanZero) :
    hoffmanDual f ∈ HoffmanZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [hoffmanDual_single]
  exact single_mem_hoffmanZero
    (isHoffmanZeroWord_dualWord (mem_hoffmanZero_iff.mp hf w (Finsupp.mem_support_iff.mp hw))) _

private lemma hoffmanDual_shuffle (f g : HoffmanAlgebra) :
    hoffmanDual (hoffmanShuffle f g) = hoffmanShuffle (hoffmanDual f) (hoffmanDual g) := by
  have hmap_sh : ∀ (u v : List HoffmanLetter),
      (listShuffle u v).map (List.map swapLetter) =
        listShuffle (u.map swapLetter) (v.map swapLetter) := by
    intro u v
    induction u generalizing v with
    | nil => simp
    | cons a u ihu =>
      induction v with
      | nil => simp
      | cons b v ihv =>
        simp only [List.map_cons, listShuffle_cons_cons, List.map_append, List.map_map]
        have h1 : (List.map swapLetter ∘ fun x ↦ a :: x) =
            (fun x ↦ swapLetter a :: x) ∘ List.map swapLetter := rfl
        have h2 : (List.map swapLetter ∘ fun x ↦ b :: x) =
            (fun x ↦ swapLetter b :: x) ∘ List.map swapLetter := rfl
        rw [h1, h2, ← List.map_map, ← List.map_map, ihu (b :: v), List.map_cons, ihv,
          List.map_cons]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hoffmanShuffle_single, hoffmanDual_single, hoffmanDual_single, hoffmanShuffle_single,
    map_smul]
  congr 1
  have hperm :
      List.Perm ((wordShuffle u v).map dualWord) (wordShuffle (dualWord u) (dualWord v)) := by
    rw [wordShuffle_def, wordShuffle_def]
    simp only [dualWord, FreeMonoid.toList_ofList, List.map_map, Function.comp_def]
    have h1 := (listShuffle_reverse_real (u.toList.map swapLetter)
      (v.toList.map swapLetter)).map FreeMonoid.ofList
    rw [← hmap_sh u.toList v.toList] at h1
    simpa only [List.map_map, Function.comp_def] using h1
  have hmap_dual (L : List HoffmanWord) :
      hoffmanDual ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
        ((L.map dualWord).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons w ws ih => simp [List.map_cons, List.sum_cons, map_add, hoffmanDual_single, ih]
  rw [hmap_dual]
  exact (hperm.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq

private def splitLeadingX : List HoffmanLetter → ℕ × List HoffmanLetter
  | [] => (0, [])
  | .y :: rest => (0, .y :: rest)
  | .x :: rest =>
      let p := splitLeadingX rest
      (p.1 + 1, p.2)

private lemma splitLeadingX_spec (l : List HoffmanLetter) :
    l = List.replicate (splitLeadingX l).1 .x ++ (splitLeadingX l).2 ∧
      ((splitLeadingX l).2 = [] ∨ ∃ v, (splitLeadingX l).2 = .y :: v) := by
  induction l with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons a rest ih =>
    cases a with
    | y => exact ⟨rfl, Or.inr ⟨rest, rfl⟩⟩
    | x =>
      simp only [splitLeadingX, List.replicate_succ, List.cons_append]
      exact ⟨congrArg (.x :: ·) ih.1, ih.2⟩

private noncomputable def regLeftElem (w : HoffmanWord) : HoffmanAlgebra :=
  let p := splitLeadingX w.toList
  match p.2 with
  | [] => if p.1 = 0 then 1 else 0
  | .x :: _ => 0
  | .y :: v =>
      ((-1 : ℚ) ^ p.1) •
        (hoffmanY *
          hoffmanShuffle (hoffmanX ^ p.1) (MonoidAlgebra.single (FreeMonoid.ofList v) 1))

private noncomputable def shuffleRegLeftProj : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift regLeftElem

private lemma shuffleRegLeftProj_single (w : HoffmanWord) (c : ℚ) :
    shuffleRegLeftProj (MonoidAlgebra.single w c) = c • regLeftElem w :=
  hoffmanLinearLift_single regLeftElem w c

private lemma hoffmanX_pow_single (m : ℕ) :
    hoffmanX ^ m = MonoidAlgebra.single (FreeMonoid.of .x ^ m) 1 := by
  rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]

private lemma toList_x_pow (m : ℕ) :
    (FreeMonoid.of HoffmanLetter.x ^ m).toList = List.replicate m .x := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ihm, List.replicate_succ]; rfl

private lemma splitLeadingX_replicate_x_append (m : ℕ) (t : List HoffmanLetter)
    (ht : t = [] ∨ ∃ v, t = .y :: v) :
    splitLeadingX (List.replicate m .x ++ t) = (m, t) := by
  induction m with
  | zero =>
    rw [List.replicate_zero, List.nil_append]
    rcases ht with rfl | ⟨v, rfl⟩ <;> rfl
  | succ m ihm =>
    rw [List.replicate_succ, List.cons_append, splitLeadingX, ihm]

private lemma splitLeadingX_x_pow_mul_y (m : ℕ) (v : HoffmanWord) :
    splitLeadingX ((FreeMonoid.of .x ^ m * (FreeMonoid.of .y * v) : HoffmanWord).toList) =
      (m, .y :: v.toList) := by
  have hl : (FreeMonoid.of .x ^ m * (FreeMonoid.of .y * v) : HoffmanWord).toList =
      List.replicate m .x ++ (.y :: v.toList) := by
    rw [FreeMonoid.toList_mul, toList_x_pow, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append]
  rw [hl]
  exact splitLeadingX_replicate_x_append m (.y :: v.toList) (Or.inr ⟨v.toList, rfl⟩)

private lemma splitLeadingX_x_pow (m : ℕ) :
    splitLeadingX ((FreeMonoid.of HoffmanLetter.x ^ m).toList) = (m, []) := by
  rw [toList_x_pow]
  simpa using splitLeadingX_replicate_x_append m [] (Or.inl rfl)

private lemma shuffleRegLeftProj_x_pow (m : ℕ) :
    shuffleRegLeftProj (hoffmanX ^ m) = if m = 0 then 1 else 0 := by
  rw [hoffmanX_pow_single, shuffleRegLeftProj_single, one_smul]
  dsimp only [regLeftElem]
  rw [splitLeadingX_x_pow]

private lemma shuffleRegLeftProj_x_pow_mul_y (m : ℕ) (v : HoffmanWord) :
    shuffleRegLeftProj (hoffmanX ^ m * (hoffmanY * MonoidAlgebra.single v 1)) =
      ((-1 : ℚ) ^ m) •
        (hoffmanY * hoffmanShuffle (hoffmanX ^ m) (MonoidAlgebra.single v 1)) := by
  rw [hoffmanX_pow_single, hoffmanY_def, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, one_mul, shuffleRegLeftProj_single, one_smul]
  dsimp only [regLeftElem]
  rw [splitLeadingX_x_pow_mul_y]
  simp only [← hoffmanX_pow_single, ← hoffmanY_def]

private lemma shuffleRegLeftProj_of_mem_hoffmanOne {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    shuffleRegLeftProj f = f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 := mem_hoffmanOne_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  rw [shuffleRegLeftProj_single]
  rcases hw1 with rfl | hy
  · change f.coeff 1 • (1 : HoffmanAlgebra) = MonoidAlgebra.single 1 (f.coeff 1)
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · cases hlist : w.toList with
    | nil => simp [hlist] at hy
    | cons a v =>
      simp only [hlist, List.head?_cons, Option.some.injEq] at hy
      subst hy
      have hw_eq : w = FreeMonoid.of .y * FreeMonoid.ofList v := by
        apply FreeMonoid.ext; simp [hlist, FreeMonoid.toList_mul]
      dsimp only [regLeftElem]
      rw [hlist]
      dsimp only [splitLeadingX]
      rw [pow_zero, one_smul, show hoffmanX ^ 0 = 1 from pow_zero _, hoffmanShuffle_one_left,
        hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul, ← hw_eq,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma hoffmanY_mul_mem_hoffmanOne (g : HoffmanAlgebra) : hoffmanY * g ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  rw [hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
  exact single_mem_hoffmanOne (isHoffmanOneWord_y_mul u) _

private lemma shuffleRegLeftProj_mem_hoffmanOne (f : HoffmanAlgebra) :
    shuffleRegLeftProj f ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  rw [shuffleRegLeftProj_single]
  refine Submodule.smul_mem _ _ ?_
  dsimp only [regLeftElem]
  cases hp : (splitLeadingX w.toList).2 with
  | nil =>
    split_ifs
    · exact single_mem_hoffmanOne isHoffmanOneWord_one 1
    · exact Submodule.zero_mem _
  | cons a v =>
    cases a with
    | x => exact Submodule.zero_mem _
    | y => exact Submodule.smul_mem _ _ (hoffmanY_mul_mem_hoffmanOne _)

private lemma hoffmanShuffle_x_pow (a b : ℕ) :
    hoffmanShuffle (hoffmanX ^ a) (hoffmanX ^ b) =
      (((a + b).choose a : ℕ) : ℚ) • hoffmanX ^ (a + b) := by
  induction a generalizing b with
  | zero =>
    rw [pow_zero, hoffmanShuffle_one_left, zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul]
  | succ a iha =>
    induction b with
    | zero =>
      rw [pow_zero, hoffmanShuffle_one_right, add_zero, Nat.choose_self, Nat.cast_one, one_smul]
    | succ b ihb =>
      have hxa : hoffmanX ^ (a + 1) =
          MonoidAlgebra.single (FreeMonoid.of .x * FreeMonoid.of .x ^ a) 1 := by
        rw [hoffmanX_pow_single, pow_succ']
      have hxb : hoffmanX ^ (b + 1) =
          MonoidAlgebra.single (FreeMonoid.of .x * FreeMonoid.of .x ^ b) 1 := by
        rw [hoffmanX_pow_single, pow_succ']
      rw [hxa, hxb, hoffmanShuffle_of_mul_single, ← hoffmanX_def, ← hoffmanX_pow_single,
        ← hoffmanX_pow_single, ← hxa, ← hxb, iha (b + 1), ihb,
        Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← pow_succ', ← pow_succ']
      have heq1 : a + (b + 1) + 1 = a + 1 + (b + 1) := by omega
      have heq2 : a + 1 + b + 1 = a + 1 + (b + 1) := by omega
      have hchoose : a + 1 + b = a + (b + 1) := by omega
      rw [heq1, heq2, ← add_smul]
      congr 1
      rw [hchoose, ← Nat.cast_add, show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega,
        Nat.choose_succ_succ (a + (b + 1)) a]

private lemma x_pow_mul_y_eq_sum_shuffle (m : ℕ) (v : HoffmanWord) :
    hoffmanX ^ m * (hoffmanY * MonoidAlgebra.single v 1) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m - j)) •
          hoffmanShuffle (hoffmanX ^ j)
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - j)) (MonoidAlgebra.single v 1)) := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, pow_zero, one_mul,
      one_smul, hoffmanShuffle_one_left, hoffmanShuffle_one_left]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h0 :
        ((-1 : ℚ) ^ (m + 1 - 0)) •
            hoffmanShuffle (hoffmanX ^ 0)
              (hoffmanY * hoffmanShuffle (hoffmanX ^ (m + 1 - 0)) (MonoidAlgebra.single v 1)) =
          ((-1 : ℚ) ^ (m + 1)) •
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (m + 1)) (MonoidAlgebra.single v 1)) := by
      rw [Nat.sub_zero, pow_zero, hoffmanShuffle_one_left]
    rw [h0]
    have hstep : ∀ k ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m + 1 - (k + 1))) •
            hoffmanShuffle (hoffmanX ^ (k + 1))
              (hoffmanY *
                hoffmanShuffle (hoffmanX ^ (m + 1 - (k + 1))) (MonoidAlgebra.single v 1)) =
          hoffmanX *
              (((-1 : ℚ) ^ (m - k)) •
                hoffmanShuffle (hoffmanX ^ k)
                  (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - k)) (MonoidAlgebra.single v 1))) +
            (((-1 : ℚ) ^ (m - k)) * (((m + 1).choose (k + 1) : ℕ) : ℚ)) •
              (hoffmanY * hoffmanShuffle (hoffmanX ^ (m + 1)) (MonoidAlgebra.single v 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
      have hxk : hoffmanX ^ (k + 1) =
          MonoidAlgebra.single (FreeMonoid.of .x * FreeMonoid.of .x ^ k) 1 := by
        rw [hoffmanX_pow_single, pow_succ']
      rw [hxk, hoffmanY_def, hoffmanShuffle_of_mul_left, ← hoffmanX_def, ← hoffmanY_def,
        ← hoffmanX_pow_single, ← hxk, ← hoffmanShuffle_assoc, hoffmanShuffle_x_pow,
        LinearMap.map_smul₂, Algebra.mul_smul_comm]
      have hadd_k : k + 1 + (m - k) = m + 1 := by omega
      rw [hadd_k, smul_add, Algebra.mul_smul_comm, smul_smul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih,
      pow_succ' hoffmanX m, mul_assoc]
    have hbinom_zero :
        (∑ k ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ (m - k)) * (((m + 1).choose (k + 1) : ℕ) : ℚ)) + (-1 : ℚ) ^ (m + 1) = 0 := by
      have hb := add_pow (1 : ℚ) (-1 : ℚ) (m + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero m), Finset.sum_range_succ'] at hb
      have hb' :
          (∑ k ∈ Finset.range (m + 1),
              (1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (m + 1 - (k + 1)) *
                (((m + 1).choose (k + 1) : ℕ) : ℚ)) +
            (1 : ℚ) ^ 0 * (-1 : ℚ) ^ (m + 1 - 0) * (((m + 1).choose 0 : ℕ) : ℚ) = 0 := hb.symm
      simp only [one_pow, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one] at hb'
      rw [← hb']
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show m + 1 - (k + 1) = m - k by omega]
    rw [← Finset.sum_smul, add_assoc, ← add_smul, hbinom_zero, zero_smul, add_zero]

private lemma shuffleRegLeftProj_shuffle_x_pow_right_hoffmanOne :
    ∀ (j : ℕ), 1 ≤ j → ∀ {f : HoffmanAlgebra}, f ∈ HoffmanOne →
      shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) f) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj f hf
    rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv1 := mem_hoffmanOne_iff.mp hf v (Finsupp.mem_support_iff.mp hv)
    have hsmul : MonoidAlgebra.single v (f.coeff v) = f.coeff v • MonoidAlgebra.single v 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]
    suffices hword :
        shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) (MonoidAlgebra.single v 1)) = 0 by
      rw [hword, smul_zero]
    rcases hv1 with rfl | hy
    · change shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) 1) = 0
      rw [hoffmanShuffle_one_right, shuffleRegLeftProj_x_pow, ite_eq_right (by omega)]
    · cases hvlist : v.toList with
      | nil => simp [hvlist] at hy
      | cons a u =>
        simp only [hvlist, List.head?_cons, Option.some.injEq] at hy; subst hy
        have hv_single : MonoidAlgebra.single v (1 : ℚ) =
            hoffmanY * MonoidAlgebra.single (FreeMonoid.ofList u) 1 := by
          rw [show v = FreeMonoid.of .y * FreeMonoid.ofList u from
            FreeMonoid.ext (by simp [hvlist, FreeMonoid.toList_mul]),
            hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
        rw [hv_single]
        have hid := congrArg shuffleRegLeftProj (x_pow_mul_y_eq_sum_shuffle j (FreeMonoid.ofList u))
        rw [shuffleRegLeftProj_x_pow_mul_y, map_sum] at hid
        cases j with
        | zero => omega
        | succ j' =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hid
          have hmid : ∑ k ∈ Finset.range j',
              shuffleRegLeftProj ((-1 : ℚ) ^ (j' + 1 - (k + 1)) •
                hoffmanShuffle (hoffmanX ^ (k + 1))
                  (hoffmanY * hoffmanShuffle (hoffmanX ^ (j' + 1 - (k + 1)))
                    (MonoidAlgebra.single (FreeMonoid.ofList u) 1))) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [map_smul, ih (k + 1) (by omega) (by omega) (hoffmanY_mul_mem_hoffmanOne _),
                smul_zero]
          rw [hmid, zero_add, Nat.sub_zero, pow_zero, hoffmanShuffle_one_left, map_smul,
            shuffleRegLeftProj_of_mem_hoffmanOne (hoffmanY_mul_mem_hoffmanOne _),
            Nat.sub_self, pow_zero, one_smul, pow_zero, hoffmanShuffle_one_left] at hid
          simpa only [add_sub_cancel_left, sub_self] using congrArg (· - ((-1 : ℚ) ^ (j' + 1)) •
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (j' + 1))
              (MonoidAlgebra.single (FreeMonoid.ofList u) 1))) hid.symm

private lemma single_word_decomp_x_pow (v : HoffmanWord) :
    (∃ m : ℕ, MonoidAlgebra.single v (1 : ℚ) = hoffmanX ^ m) ∨
      ∃ (m : ℕ) (u : HoffmanWord),
        MonoidAlgebra.single v (1 : ℚ) =
          hoffmanX ^ m * (hoffmanY * MonoidAlgebra.single u 1) := by
  obtain ⟨hl, hcases⟩ := splitLeadingX_spec v.toList
  set m := (splitLeadingX v.toList).1
  rcases hcases with hnil | ⟨u, hu⟩
  · exact Or.inl ⟨m, by
      rw [show v = FreeMonoid.of .x ^ m from
        FreeMonoid.ext (by rw [hl, hnil, List.append_nil, toList_x_pow]), hoffmanX_pow_single]⟩
  · refine Or.inr ⟨m, FreeMonoid.ofList u, ?_⟩
    rw [show v = FreeMonoid.of .x ^ m * (FreeMonoid.of .y * FreeMonoid.ofList u) from
      FreeMonoid.ext (by rw [FreeMonoid.toList_mul, toList_x_pow, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, FreeMonoid.toList_ofList, List.singleton_append, ← hu]; exact hl),
      hoffmanX_pow_single, hoffmanY_def, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul, one_mul]

private lemma shuffleRegLeftProj_shuffle_x_pow_right (f : HoffmanAlgebra) {j : ℕ} (hj : 1 ≤ j) :
    shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) f) = 0 := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hsmul : MonoidAlgebra.single v (f.coeff v) = f.coeff v • MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul]
  suffices hword :
      shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) (MonoidAlgebra.single v 1)) = 0 by
    rw [hword, smul_zero]
  rcases single_word_decomp_x_pow v with ⟨m, hm⟩ | ⟨m, u, hmu⟩
  · rw [hm, hoffmanShuffle_x_pow, map_smul, shuffleRegLeftProj_x_pow,
      ite_eq_right (by omega : j + m ≠ 0), smul_zero]
  · rw [hmu, x_pow_mul_y_eq_sum_shuffle, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.map_smul, map_smul, ← hoffmanShuffle_assoc, hoffmanShuffle_x_pow,
      LinearMap.map_smul₂, map_smul,
      shuffleRegLeftProj_shuffle_x_pow_right_hoffmanOne (j + k) (by omega)
        (hoffmanY_mul_mem_hoffmanOne _), smul_zero, smul_zero]

private lemma shuffleRegLeftProj_shuffle_right_one (a : HoffmanAlgebra) {h : HoffmanAlgebra}
    (hh : h ∈ HoffmanOne) :
    shuffleRegLeftProj (hoffmanShuffle a h) = hoffmanShuffle (shuffleRegLeftProj a) h := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsmul : MonoidAlgebra.single u (a.coeff u) = a.coeff u • MonoidAlgebra.single u 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, LinearMap.map_smul₂, map_smul, map_smul, LinearMap.map_smul₂]
  congr 1
  rcases single_word_decomp_x_pow u with ⟨m, hm⟩ | ⟨m, v, hmu⟩
  · rw [hm, shuffleRegLeftProj_x_pow]
    cases m with
    | zero => rw [pow_zero, hoffmanShuffle_one_left, ite_eq_left rfl, hoffmanShuffle_one_left,
        shuffleRegLeftProj_of_mem_hoffmanOne hh]
    | succ k => rw [ite_eq_right (Nat.succ_ne_zero k), LinearMap.map_zero, LinearMap.zero_apply]
                exact shuffleRegLeftProj_shuffle_x_pow_right h (Nat.succ_pos k)
  · rw [hmu, shuffleRegLeftProj_x_pow_mul_y, x_pow_mul_y_eq_sum_shuffle, map_sum,
      LinearMap.sum_apply, map_sum, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m,
        shuffleRegLeftProj (hoffmanShuffle (((-1 : ℚ) ^ (m - (k + 1))) •
          hoffmanShuffle (hoffmanX ^ (k + 1))
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - (k + 1)))
              (MonoidAlgebra.single v 1))) h) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [LinearMap.map_smul₂, map_smul, hoffmanShuffle_assoc,
        shuffleRegLeftProj_shuffle_x_pow_right _ (Nat.succ_pos k), smul_zero]
    rw [hmid, zero_add, Nat.sub_zero, pow_zero, hoffmanShuffle_one_left, LinearMap.map_smul₂,
      map_smul, shuffleRegLeftProj_of_mem_hoffmanOne
        (hoffmanShuffle_mem_hoffmanOne (hoffmanY_mul_mem_hoffmanOne _) hh)]

private lemma shuffleRegLeftProj_shuffle (f g : HoffmanAlgebra) :
    shuffleRegLeftProj (hoffmanShuffle f g) =
      hoffmanShuffle (shuffleRegLeftProj f) (shuffleRegLeftProj g) := by
  rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsmul : MonoidAlgebra.single v (g.coeff v) = g.coeff v • MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rcases single_word_decomp_x_pow v with ⟨m, hm⟩ | ⟨m, w, hmw⟩
  · rw [hm, shuffleRegLeftProj_x_pow]
    cases m with
    | zero => rw [pow_zero, hoffmanShuffle_one_right, ite_eq_left rfl, hoffmanShuffle_one_right]
    | succ k => rw [ite_eq_right (Nat.succ_ne_zero k), map_zero, hoffmanShuffle_comm,
        shuffleRegLeftProj_shuffle_x_pow_right f (Nat.succ_pos k)]
  · rw [hmw, shuffleRegLeftProj_x_pow_mul_y, x_pow_mul_y_eq_sum_shuffle, map_sum, map_sum,
      Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m,
        shuffleRegLeftProj (hoffmanShuffle f (((-1 : ℚ) ^ (m - (k + 1))) •
          hoffmanShuffle (hoffmanX ^ (k + 1))
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - (k + 1)))
              (MonoidAlgebra.single w 1)))) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, map_smul, hoffmanShuffle_comm f, hoffmanShuffle_assoc,
        shuffleRegLeftProj_shuffle_x_pow_right _ (Nat.succ_pos k), smul_zero]
    rw [hmid, zero_add, Nat.sub_zero, pow_zero, hoffmanShuffle_one_left, map_smul, map_smul,
      shuffleRegLeftProj_shuffle_right_one f (hoffmanY_mul_mem_hoffmanOne _), map_smul]

private noncomputable def shuffleRegRightProj : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanDual.comp (shuffleRegLeftProj.comp hoffmanDual)

private lemma listShuffle_getLast_eq_x :
    ∀ n : ℕ, ∀ u v w : List HoffmanLetter, u.length + v.length = n →
      w ∈ listShuffle u v →
      (u = [] ∨ u.getLast? = some .x) → v.getLast? = some .x →
      w.getLast? = some .x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v w hlen hw hu hv
    cases u with
    | nil =>
      rw [listShuffle_nil_left, List.mem_singleton] at hw
      exact hw ▸ hv
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        rw [listShuffle_cons_cons, List.mem_append] at hw
        have hu_tail : u = [] ∨ u.getLast? = some .x := by
          cases u with
          | nil => exact Or.inl rfl
          | cons c us =>
            right
            rcases hu with hnil | hlast
            · exact absurd hnil (List.cons_ne_nil _ _)
            · rwa [List.getLast?_cons_cons] at hlast
        rcases hw with hw1 | hw2
        · rcases List.mem_map.mp hw1 with ⟨z, hz, rfl⟩
          have hz_last : z.getLast? = some .x :=
            ih (u.length + (b :: v).length) (by simp at hlen ⊢; omega) u (b :: v) z rfl hz
              hu_tail hv
          cases z with
          | nil => simp at hz_last
          | cons c cs => rwa [List.getLast?_cons_cons]
        · rcases List.mem_map.mp hw2 with ⟨z, hz, rfl⟩
          cases v with
          | nil =>
            simp only [listShuffle_nil_right, List.mem_singleton] at hz
            subst hz
            rcases hu with hnil | hlast
            · exact absurd hnil (List.cons_ne_nil _ _)
            · rwa [List.getLast?_cons_cons]
          | cons d vs =>
            have hv' : (d :: vs).getLast? = some .x := by rwa [List.getLast?_cons_cons] at hv
            have hz_last : z.getLast? = some .x :=
              ih ((a :: u).length + (d :: vs).length) (by simp at hlen ⊢; omega)
                (a :: u) (d :: vs) z rfl hz hu hv'
            cases z with
            | nil => simp at hz_last
            | cons c cs => rwa [List.getLast?_cons_cons]

private lemma shuffleRegLeftProj_mem_hoffmanZero_of_endsWithX {f : HoffmanAlgebra}
    (hf : hoffmanDual f ∈ HoffmanOne) :
    shuffleRegLeftProj f ∈ HoffmanZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hw_dual : IsHoffmanOneWord (dualWord w) := by
    have hcoeff : (hoffmanDual f).coeff (dualWord w) = f.coeff w := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
      have happly (s : Finset HoffmanWord) (F : HoffmanWord → HoffmanAlgebra)
          (a : HoffmanWord) :
          (∑ i ∈ s, F i).coeff a = ∑ i ∈ s, (F i).coeff a := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ihs =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, MonoidAlgebra.coeff_add,
            add_apply, ihs]
      rw [happly, Finset.sum_eq_single w]
      · rw [hoffmanDual_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro u _ hu
        rw [hoffmanDual_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right fun h ↦ hu <| by
            simpa [dualWord_involutive] using congrArg dualWord h.symm]
      · intro hnot; exact absurd hw hnot
    exact mem_hoffmanOne_iff.mp hf (dualWord w) (hcoeff ▸ Finsupp.mem_support_iff.mp hw)
  have hw_end : w = 1 ∨ w.toList.getLast? = some .x := by
    rcases hw_dual with h1 | hy
    · exact Or.inl (by simpa [dualWord_involutive, dualWord_one] using congrArg dualWord h1)
    · right
      simp only [dualWord, FreeMonoid.toList_ofList, List.head?_reverse, List.getLast?_map] at hy
      cases hl : w.toList.getLast? with
      | none => simp [hl] at hy
      | some a => rw [hl] at hy; cases a <;> simp [swapLetter] at hy ⊢
  have hsmul : MonoidAlgebra.single w (f.coeff w) = f.coeff w • MonoidAlgebra.single w 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rcases single_word_decomp_x_pow w with ⟨m, hm⟩ | ⟨m, u, hmu⟩
  · rw [hm, shuffleRegLeftProj_x_pow]
    split_ifs <;> [exact one_mem_hoffmanZero; exact HoffmanZero.zero_mem]
  · rw [hmu, shuffleRegLeftProj_x_pow_mul_y]
    refine Submodule.smul_mem _ _ ?_
    have hu_last : u.toList.getLast? = some .x := by
      have hw_eq : w = FreeMonoid.of .x ^ m * (FreeMonoid.of .y * u) := by
        have hcon := congrArg (MonoidAlgebra.coeff · w) hmu
        rw [hoffmanX_pow_single, hoffmanY_def, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, one_mul, one_mul, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hcon
        by_contra hne; rw [ite_eq_right hne] at hcon; norm_num at hcon
      rcases hw_end with rfl | hx
      · have hlen := congrArg (fun z : HoffmanWord ↦ z.toList.length) hw_eq
        simp [FreeMonoid.toList_mul] at hlen
      · rw [hw_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.singleton_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
        cases hul : u.toList with
        | nil => rw [hul, List.getLast?_singleton] at hx; cases Option.some.inj hx
        | cons b bs => rwa [hul, List.getLast?_cons_cons] at hx
    rw [hoffmanX_pow_single, hoffmanShuffle_single, mul_one, one_smul]
    have hmul_list : ∀ L : List HoffmanWord, (∀ z ∈ L, z.toList.getLast? = some .x) →
        hoffmanY * (L.map fun z ↦ MonoidAlgebra.single z (1 : ℚ)).sum ∈ HoffmanZero := by
      intro L hL
      induction L with
      | nil => simp [HoffmanZero.zero_mem]
      | cons z zs ih =>
        rw [List.map_cons, List.sum_cons, mul_add]
        refine HoffmanZero.add_mem ?_ (ih fun q hq ↦ hL q (List.mem_cons_of_mem z hq))
        rw [hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
        refine single_mem_hoffmanZero (Or.inr ⟨by simp [FreeMonoid.toList_mul], ?_⟩) 1
        have hz := hL z List.mem_cons_self
        rwa [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ (fun h0 ↦ by simp [h0] at hz)]
    refine hmul_list _ fun z hz ↦ ?_
    rw [wordShuffle_def] at hz
    rcases List.mem_map.mp hz with ⟨l, hl, rfl⟩
    rw [FreeMonoid.toList_ofList]
    have hx_last : (FreeMonoid.of HoffmanLetter.x ^ m).toList = [] ∨
        (FreeMonoid.of HoffmanLetter.x ^ m).toList.getLast? = some .x := by
      rw [toList_x_pow]
      cases m with
      | zero => exact Or.inl rfl
      | succ k => right; rw [List.getLast?_eq_some_getLast (by simp), List.getLast_replicate]
    exact listShuffle_getLast_eq_x _ _ _ l rfl hl hx_last hu_last

private lemma shuffleRegRightProj_mem_hoffmanZero {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    shuffleRegRightProj f ∈ HoffmanZero := by
  dsimp only [shuffleRegRightProj, LinearMap.comp_apply]
  exact hoffmanDual_mem_hoffmanZero
    (shuffleRegLeftProj_mem_hoffmanZero_of_endsWithX ((hoffmanDual_involutive f).symm ▸ hf))

/-- Canonical two-sided shuffle-regularization projection $\mathfrak{H} \to \mathfrak{H}^0$,
killing leading $x$'s and trailing $y$'s via shuffle relations. -/
@[irreducible]
noncomputable def shuffleRegProj : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  shuffleRegRightProj.comp shuffleRegLeftProj

private lemma shuffleRegProj_eq (f : HoffmanAlgebra) :
    shuffleRegProj f = shuffleRegRightProj (shuffleRegLeftProj f) := by
  rw [shuffleRegProj, LinearMap.comp_apply]

/-- The shuffle-regularization projection lands in $\mathfrak{H}^0$. -/
lemma shuffleRegProj_mem_hoffmanZero (f : HoffmanAlgebra) :
    shuffleRegProj f ∈ HoffmanZero := by
  rw [shuffleRegProj_eq]
  exact shuffleRegRightProj_mem_hoffmanZero (shuffleRegLeftProj_mem_hoffmanOne f)

/-- On $\mathfrak{H}^0$, `shuffleRegProj` is the identity. -/
@[simp, grind =]
lemma shuffleRegProj_of_mem_hoffmanZero {f : HoffmanAlgebra} (hf : f ∈ HoffmanZero) :
    shuffleRegProj f = f := by
  rw [shuffleRegProj_eq, shuffleRegLeftProj_of_mem_hoffmanOne (hoffmanZero_le_hoffmanOne hf)]
  dsimp only [shuffleRegRightProj, LinearMap.comp_apply]
  rw [shuffleRegLeftProj_of_mem_hoffmanOne
    (hoffmanZero_le_hoffmanOne (hoffmanDual_mem_hoffmanZero hf)), hoffmanDual_involutive]

/-- `shuffleRegProj` is a shuffle-algebra endomorphism of $\mathfrak{H}$. -/
lemma shuffleRegProj_shuffle (f g : HoffmanAlgebra) :
    shuffleRegProj (hoffmanShuffle f g) =
      hoffmanShuffle (shuffleRegProj f) (shuffleRegProj g) := by
  rw [shuffleRegProj_eq, shuffleRegProj_eq, shuffleRegProj_eq]
  dsimp only [shuffleRegRightProj, LinearMap.comp_apply]
  rw [shuffleRegLeftProj_shuffle, hoffmanDual_shuffle, shuffleRegLeftProj_shuffle,
    hoffmanDual_shuffle]

/-- `shuffleRegProj` sends $x$ to $0$. -/
@[simp, grind =]
lemma shuffleRegProj_hoffmanX : shuffleRegProj hoffmanX = 0 := by
  rw [shuffleRegProj_eq, ← pow_one hoffmanX, shuffleRegLeftProj_x_pow, ite_eq_right one_ne_zero,
    map_zero]

/-- `shuffleRegProj` sends $y$ to $0$. -/
@[simp, grind =]
lemma shuffleRegProj_hoffmanY : shuffleRegProj hoffmanY = 0 := by
  rw [shuffleRegProj_eq]
  dsimp only [shuffleRegRightProj, LinearMap.comp_apply]
  rw [shuffleRegLeftProj_of_mem_hoffmanOne hoffmanY_mem_hoffmanOne, hoffmanDual_hoffmanY,
    ← pow_one hoffmanX, shuffleRegLeftProj_x_pow, ite_eq_right one_ne_zero, map_zero]

private lemma hoffmanDual_hoffmanX_pow (n : ℕ) : hoffmanDual (hoffmanX ^ n) = hoffmanY ^ n := by
  induction n with
  | zero => simp [hoffmanDual_one]
  | succ k ihk => rw [pow_succ, hoffmanDual_mul, hoffmanDual_hoffmanX, ihk, pow_succ']

/-- **Shuffle binomial identity for powers of $y$**:
$y^a \mathbin{\mathrm{sh}} y^b = \binom{a + b}{a}\, y^{a + b}$. -/
lemma hoffmanShuffle_y_pow (a b : ℕ) :
    hoffmanShuffle (hoffmanY ^ a) (hoffmanY ^ b) =
      (((a + b).choose a : ℕ) : ℚ) • hoffmanY ^ (a + b) := by
  have h := congrArg hoffmanDual (hoffmanShuffle_x_pow a b)
  rwa [hoffmanDual_shuffle, map_smul, hoffmanDual_hoffmanX_pow, hoffmanDual_hoffmanX_pow,
    hoffmanDual_hoffmanX_pow] at h

/-- **Trailing-$y$ shuffle decomposition**: for every $u \in \mathfrak{H}^0$ and $m \in \mathbb{N}$,
$$u \cdot y^m
  = \sum_{a = 0}^{m} \mathrm{shuffleRegProj}(u \cdot y^a) \mathbin{\mathrm{sh}} y^{m - a}.$$ -/
lemma mul_hoffmanY_pow_eq_sum_shuffleRegProj {u : HoffmanAlgebra} (hu : u ∈ HoffmanZero)
    (m : ℕ) :
    u * hoffmanY ^ m =
      ∑ a ∈ Finset.range (m + 1),
        hoffmanShuffle (shuffleRegProj (u * hoffmanY ^ a)) (hoffmanY ^ (m - a)) := by
  have hdual_ypow : ∀ n : ℕ, hoffmanDual (hoffmanY ^ n) = hoffmanX ^ n := fun n ↦ by
    rw [← hoffmanDual_hoffmanX_pow n, hoffmanDual_involutive]
  have hypow_mem : ∀ n : ℕ, hoffmanY ^ n ∈ HoffmanOne := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact one_mem_hoffmanOne
    | succ k _ => rw [pow_succ']; exact hoffmanY_mul_mem_hoffmanOne _
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u, Finsupp.sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single u, Finsupp.sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw0 := mem_hoffmanZero_iff.mp hu w (Finsupp.mem_support_iff.mp hw)
  have hsmul : MonoidAlgebra.single w (u.coeff w) = u.coeff w • MonoidAlgebra.single w 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, smul_mul_assoc]
  simp_rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, ← Finset.smul_sum]
  congr 1
  rcases hw0 with rfl | ⟨hy, hx⟩
  · change (1 : HoffmanAlgebra) * hoffmanY ^ m =
      ∑ a ∈ Finset.range (m + 1),
        hoffmanShuffle (shuffleRegProj ((1 : HoffmanAlgebra) * hoffmanY ^ a)) (hoffmanY ^ (m - a))
    rw [one_mul, Finset.sum_range_succ']
    have hrest : ∑ a ∈ Finset.range m,
        hoffmanShuffle (shuffleRegProj ((1 : HoffmanAlgebra) * hoffmanY ^ (a + 1)))
          (hoffmanY ^ (m - (a + 1))) = 0 := Finset.sum_eq_zero fun a _ ↦ by
      rw [one_mul, shuffleRegProj_eq, shuffleRegLeftProj_of_mem_hoffmanOne (hypow_mem (a + 1))]
      dsimp only [shuffleRegRightProj, LinearMap.comp_apply]
      rw [hdual_ypow, shuffleRegLeftProj_x_pow, ite_eq_right (Nat.succ_ne_zero a), map_zero,
        LinearMap.map_zero₂]
    rw [hrest, zero_add, pow_zero, mul_one, shuffleRegProj_of_mem_hoffmanZero one_mem_hoffmanZero,
      Nat.sub_zero, hoffmanShuffle_one_left]
  · have hdw0 : IsHoffmanZeroWord (dualWord w) := isHoffmanZeroWord_dualWord (Or.inr ⟨hy, hx⟩)
    have hdw_ne : dualWord w ≠ 1 := fun h ↦ by
      have h1 := congrArg dualWord h
      rw [dualWord_involutive, dualWord_one] at h1; simp [h1] at hy
    have hdw_head : (dualWord w).toList.head? = some .y := (hdw0.resolve_left hdw_ne).1
    cases hlist : (dualWord w).toList with
    | nil => simp [hlist] at hdw_head
    | cons a l =>
      simp only [hlist, List.head?_cons, Option.some.injEq] at hdw_head; subst hdw_head
      let v : HoffmanWord := FreeMonoid.ofList l
      have hdw_alg : hoffmanDual (MonoidAlgebra.single w 1) =
          hoffmanY * MonoidAlgebra.single v 1 := by
        rw [hoffmanDual_single, show dualWord w = FreeMonoid.of .y * v from
          FreeMonoid.ext (by simp [hlist, v, FreeMonoid.toList_mul]),
          hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
      have hdual_decomp := congrArg hoffmanDual (x_pow_mul_y_eq_sum_shuffle m v)
      rw [hoffmanDual_mul, ← hdw_alg, hoffmanDual_involutive, hoffmanDual_hoffmanX_pow,
        map_sum] at hdual_decomp
      rw [hdual_decomp, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show m + 1 - 1 - a = m - a by omega, show m - (m - a) = a by omega,
        map_smul, hoffmanDual_shuffle, hoffmanDual_hoffmanX_pow, hoffmanShuffle_comm,
        ← LinearMap.map_smul₂]
      refine congrArg (fun x ↦ hoffmanShuffle x (hoffmanY ^ (m - a))) ?_
      have hmem1 : MonoidAlgebra.single w 1 * hoffmanY ^ a ∈ HoffmanOne := by
        cases hwl : w.toList with
        | nil => simp [hwl] at hy
        | cons b bs =>
          simp only [hwl, List.head?_cons, Option.some.injEq] at hy; subst hy
          have hw_eq : MonoidAlgebra.single w (1 : ℚ) =
              hoffmanY * MonoidAlgebra.single (FreeMonoid.ofList bs) 1 := by
            rw [hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
            congr 1; apply FreeMonoid.ext; simp [hwl, FreeMonoid.toList_mul]
          rw [hw_eq, mul_assoc]; exact hoffmanY_mul_mem_hoffmanOne _
      rw [shuffleRegProj_eq, shuffleRegLeftProj_of_mem_hoffmanOne hmem1]
      dsimp only [shuffleRegRightProj, LinearMap.comp_apply]
      conv_rhs =>
        rw [hoffmanDual_mul, hdual_ypow, hdw_alg, shuffleRegLeftProj_x_pow_mul_y, map_smul,
          hoffmanDual_mul]
      rw [hoffmanDual_mul]

/-- The Ihara--Kaneko--Zagier shuffle regularization homomorphism
$\zeta^{\mathrm{sh}} : \mathfrak{H} \to \mathcal{Z}$, extending `mzvEvalSubalg` on
$\mathfrak{H}^0$, vanishing at $x$ and $y$, and multiplicative for the shuffle product
$\mathrm{sh}$ on all of $\mathfrak{H}$. -/
@[irreducible]
noncomputable def shuffleReg : HoffmanAlgebra →ₗ[ℚ] mzvSubalgebra :=
  mzvEvalSubalg.comp shuffleRegProj

/-- Definitional expansion of `shuffleReg` via `shuffleRegProj` and `mzvEvalSubalg`. -/
lemma shuffleReg_def (f : HoffmanAlgebra) :
    shuffleReg f = mzvEvalSubalg (shuffleRegProj f) := by
  rw [shuffleReg, LinearMap.comp_apply]

/-- On $f \in \mathfrak{H}^0$, $\zeta^{\mathrm{sh}}(f) = \zeta(f)$. -/
@[simp, grind =]
theorem shuffleReg_of_mem_hoffmanZero {f : HoffmanAlgebra} (hf : f ∈ HoffmanZero) :
    shuffleReg f = mzvEvalSubalg f := by
  rw [shuffleReg_def, shuffleRegProj_of_mem_hoffmanZero hf]

/-- At $1 \in \mathfrak{H}$, $\zeta^{\mathrm{sh}}(1) = 1$. -/
@[simp, grind =]
theorem shuffleReg_one : shuffleReg 1 = 1 := by
  rw [shuffleReg_of_mem_hoffmanZero one_mem_hoffmanZero, mzvEvalSubalg_one]

/-- At $x \in \mathfrak{H}$, $\zeta^{\mathrm{sh}}(x) = 0$. -/
@[simp, grind =]
theorem shuffleReg_hoffmanX : shuffleReg hoffmanX = 0 := by
  rw [shuffleReg_def, shuffleRegProj_hoffmanX, map_zero]

/-- At $y \in \mathfrak{H}$, $\zeta^{\mathrm{sh}}(y) = 0$. -/
@[simp, grind =]
theorem shuffleReg_hoffmanY : shuffleReg hoffmanY = 0 := by
  rw [shuffleReg_def, shuffleRegProj_hoffmanY, map_zero]

/-- **Shuffle multiplicativity of $\zeta^{\mathrm{sh}}$**: for all $f, g \in \mathfrak{H}$,
$\zeta^{\mathrm{sh}}(f \mathbin{\mathrm{sh}} g)
= \zeta^{\mathrm{sh}}(f)\,\zeta^{\mathrm{sh}}(g)$. -/
theorem shuffleReg_shuffle (f g : HoffmanAlgebra) :
    shuffleReg (hoffmanShuffle f g) = shuffleReg f * shuffleReg g := by
  rw [shuffleReg_def, shuffleReg_def, shuffleReg_def, shuffleRegProj_shuffle,
    mzvEvalSubalg_shuffle (shuffleRegProj_mem_hoffmanZero f) (shuffleRegProj_mem_hoffmanZero g)]

/-- **Uniqueness of shuffle regularization**: any $\mathbb{Q}$-linear map
$F : \mathfrak{H} \to \mathcal{Z}$ extending `mzvEvalSubalg` on $\mathfrak{H}^0$, vanishing at
$x$ and $y$, and satisfying $F(f \mathbin{\mathrm{sh}} g) = F(f)\,F(g)$ on $\mathfrak{H}$
agrees with `shuffleReg` on all of $\mathfrak{H}$. -/
theorem shuffleReg_unique (F : HoffmanAlgebra →ₗ[ℚ] mzvSubalgebra)
    (hzero : ∀ w ∈ HoffmanZero, F w = mzvEvalSubalg w)
    (hX : F hoffmanX = 0) (hY : F hoffmanY = 0)
    (hsh : ∀ f g, F (hoffmanShuffle f g) = F f * F g) (f : HoffmanAlgebra) :
    F f = shuffleReg f := by
  have hleft_inv (H : HoffmanAlgebra →ₗ[ℚ] mzvSubalgebra) (hHX : H hoffmanX = 0)
      (hHsh : ∀ a b, H (hoffmanShuffle a b) = H a * H b) (a : HoffmanAlgebra) :
      H (shuffleRegLeftProj a) = H a := by
    have hHx_pow : ∀ k : ℕ, H (hoffmanX ^ (k + 1)) = 0 := fun k ↦ by
      have h := congrArg H (hoffmanShuffle_x_pow 1 k).symm
      rw [pow_one, Nat.add_comm 1 k, Nat.choose_one_right, map_smul, hHsh, hHX, zero_mul] at h
      have hval := congrArg Subtype.val h
      rw [SetLike.val_smul, ZeroMemClass.coe_zero, Rat.smul_def] at hval
      exact Subtype.ext ((mul_eq_zero.mp hval).resolve_left (by positivity))
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsmul : MonoidAlgebra.single u (a.coeff u) = a.coeff u • MonoidAlgebra.single u 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul]; congr 1
    rcases single_word_decomp_x_pow u with ⟨m, hm⟩ | ⟨m, v, hmu⟩
    · rw [hm, shuffleRegLeftProj_x_pow]
      cases m with
      | zero => rw [pow_zero, ite_eq_left rfl]
      | succ k => rw [ite_eq_right (Nat.succ_ne_zero k), map_zero, hHx_pow k]
    · rw [hmu, shuffleRegLeftProj_x_pow_mul_y, x_pow_mul_y_eq_sum_shuffle, map_sum,
        Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range m,
          H (((-1 : ℚ) ^ (m - (k + 1))) • hoffmanShuffle (hoffmanX ^ (k + 1))
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - (k + 1))) (MonoidAlgebra.single v 1))) =
          0 := Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hHsh, hHx_pow k, zero_mul, smul_zero]
      rw [hmid, zero_add, Nat.sub_zero, pow_zero, hoffmanShuffle_one_left]
  have hF_right (a : HoffmanAlgebra) : F (shuffleRegRightProj a) = F a := by
    have hG := hleft_inv (F.comp hoffmanDual) (by simp [hoffmanDual_hoffmanX, hY])
      (fun x y ↦ by simp [hoffmanDual_shuffle, hsh]) (hoffmanDual a)
    dsimp only [shuffleRegRightProj, LinearMap.comp_apply] at hG ⊢
    rwa [hoffmanDual_involutive] at hG
  rw [shuffleReg_def, ← hzero _ (shuffleRegProj_mem_hoffmanZero f), shuffleRegProj_eq,
    hF_right, hleft_inv F hX hsh]

end ShuffleRegularization

end MultipleZeta
