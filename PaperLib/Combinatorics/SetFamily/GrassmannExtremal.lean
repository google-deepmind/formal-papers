module

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace

import PaperLib.LinearAlgebra.Projectivization.FlagKneser
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Extremal Subspace Bounds: Frankl–Wilson EKR, Cross-Intersecting, and Erdős–Matching

This module applies the Grassmann harmonic decomposition and exact $q$-Kneser / bipartite
disjointness eigenvalues from `PaperLib.Combinatorics.SetFamily.GrassmannSpace` to prove
extremal bounds for families of subspaces over finite division rings and fields:

1. **Sharp bipartite Hoffman cross-intersecting bound**: for all $1 \le a$, $1 \le b$, and
   $a + b \le \dim_F V$, any cross-intersecting families $\mathcal{A}, \mathcal{B}$ of $a$- and
   $b$-subspaces satisfy the sharp Hoffman inequality
   `Submodule.mul_natCard_mul_natCard_le_of_cross_not_disjoint`.
2. **Equal-rank cross-intersecting and Frankl–Wilson EKR**: when $a = b$, the product bound
   `Submodule.natCard_mul_natCard_le_of_cross_not_disjoint` yields
   $|\mathcal{A}| |\mathcal{B}| \le \binom{\dim_F V - 1}{a - 1}_q^2$ and hence the Frankl–Wilson
   Erdős–Ko–Rado bound `Submodule.natCard_le_qBinom_of_pairwise_not_disjoint` over any finite
   division ring.
3. **Asymptotic vector-space Erdős–Matching bound**: combining Turán's theorem with the Hoffman
   spectral lower bound yields $|\mathcal{C}| \le (s + 1) \binom{2n}{n - 1}_{|F|}$ for large $|F|$
   (`Submodule.exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint`) together with
   its projective dual
   (`Submodule.exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint_upper`).
4. **Sharpness and counterexample witnesses on `Fin 4 → ZMod 2`**: EKR attainment ($7$), disjoint
   $2$-planes, and the unequal-rank cross-intersecting counterexample ($9 > 7$).

## Main declarations

- `Submodule.mul_natCard_mul_natCard_le_of_cross_not_disjoint`
- `Submodule.natCard_mul_natCard_le_of_cross_not_disjoint`
- `Submodule.natCard_mul_natCard_le_sq_qBinom_of_cross_not_disjoint`
- `Submodule.natCard_le_qBinom_of_pairwise_not_disjoint`
- `Submodule.exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint`
- `Submodule.sup_eq_top_iff_finrank_inf_eq_one`
- `Submodule.exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint_upper`
- `Submodule.exists_ekr_attained_fin_four_zmod_two`
- `Submodule.exists_disjoint_planes_fin_four_zmod_two`
- `Submodule.exists_cross_not_disjoint_gt_qBinom_fin_four_zmod_two`

## References

* Philipp Heering, *Cocliques in the Kneser graph on $(n-1,n)$-flags of PG$(2n,q)$*,
  arXiv:2603.09769 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Submodule

open scoped RealInnerProductSpace

private def qEigenMag (q v a b i : ℕ) : ℕ :=
  q ^ (a * (b - i) + i.choose 2) * qBinom q (v - a - i) (b - i)

private lemma qEigenMag_le_first {q v a b i : ℕ} (hq : 1 ≤ q) (hi : 1 ≤ i) (hia : i ≤ a)
    (hib : i ≤ b) (hab : a + b ≤ v) : qEigenMag q v a b i ≤ qEigenMag q v a b 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : qEigenMag q v a b (1 + d + 1) ≤ qEigenMag q v a b (1 + d) := by
      have hch : (1 + d + 1).choose 2 = (1 + d).choose 2 + (1 + d) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hmul : a * (b - (1 + d)) = a * (b - (1 + d + 1)) + a := by
        rw [show b - (1 + d) = (b - (1 + d + 1)) + 1 by omega, mul_add_one]
      have hqb : qBinom q (v - a - (1 + d + 1)) (b - (1 + d + 1)) ≤
          qBinom q (v - a - (1 + d)) (b - (1 + d)) := by
        rw [show v - a - (1 + d) = (v - a - (1 + d + 1)) + 1 by omega,
          show b - (1 + d) = (b - (1 + d + 1)) + 1 by omega]
        exact qBinom_le_succ_succ q _ _
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (by omega)) hqb
    exact hstep.trans (ih (by omega) (by omega) (by omega))

section ExtremalDivisionRing

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private noncomputable def indVec (k : ℕ) (𝒞 : Set (Submodule F V)) : Grassmann.Space F V k :=
  WithLp.toLp 2 fun A ↦ @ite ℝ (A.val ∈ 𝒞) (Classical.propDecidable _) 1 0

private lemma indVec_sum {k : ℕ} {𝒞 : Set (Submodule F V)} (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) :
    ∑ A : Grassmann.Slice F V k, indVec k 𝒞 A = (Nat.card 𝒞 : ℝ) := by
  classical
  change ∑ A : Grassmann.Slice F V k, (if A.val ∈ 𝒞 then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val, h𝒞 y.val y.property⟩, y.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl })

private lemma indVec_norm_sq {k : ℕ} {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) : ‖indVec k 𝒞‖ ^ 2 = (Nat.card 𝒞 : ℝ) := by
  classical
  rw [← real_inner_self_eq_norm_sq, Grassmann.inner_space_eq, ← indVec_sum h𝒞]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  change (if A.val ∈ 𝒞 then (1 : ℝ) else 0) * (if A.val ∈ 𝒞 then 1 else 0) =
      if A.val ∈ 𝒞 then 1 else 0
  by_cases h : A.val ∈ 𝒞 <;> simp [h]

private lemma inner_indVec_disjOp_eq_zero {a b : ℕ} {𝒜 ℬ : Set (Submodule F V)}
    (hCross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) :
    ⟪indVec a 𝒜, Grassmann.disjOp F V a b (indVec b ℬ)⟫ = 0 := by
  classical
  rw [Grassmann.inner_space_eq]; refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [Grassmann.disjOp_apply]
  change (if A.val ∈ 𝒜 then (1 : ℝ) else 0) *
    (∑ B : Grassmann.Slice F V b, if Disjoint A.val B.val then if B.val ∈ ℬ then 1 else 0 else 0)
        = 0
  by_cases hA : A.val ∈ 𝒜
  · simp only [hA, ↓reduceIte, one_mul]; refine Finset.sum_eq_zero fun B _ ↦ ?_
    by_cases hB : B.val ∈ ℬ <;> [simp [hCross A.val hA B.val hB]; simp [hB]]
  · simp [hA]

private lemma natCard_family_le_qBinom {k : ℕ} {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) :
    Nat.card 𝒞 ≤ qBinom (Nat.card F) (Module.finrank F V) k := by
  have : Finite V := Module.finite_of_finite F
  have : Fintype ↥𝒞 := Fintype.ofFinite ↥𝒞
  rw [Nat.card_eq_fintype_card, ← Grassmann.card_slice F V k]
  exact Fintype.card_le_of_injective
    (fun x : ↥𝒞 ↦ (⟨x.val, h𝒞 x.val x.property⟩ : Grassmann.Slice F V k))
    (fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : Grassmann.Slice F V k → Submodule F V) h))

private lemma hoffman_kneserOp_lower {k : ℕ} (hk : 1 ≤ k) (hkV : 2 * k ≤ Module.finrank F V)
    {𝒞 : Set (Submodule F V)} (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) :
    (((Nat.card F ^ (k * k) * qBinom (Nat.card F) (Module.finrank F V - k) k +
        Nat.card F ^ (k * (k - 1)) *
          qBinom (Nat.card F) (Module.finrank F V - k - 1) (k - 1) : ℕ) : ℝ)) *
      (Nat.card 𝒞 : ℝ) *
      ((Nat.card 𝒞 : ℝ) - (qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) : ℝ)) ≤
      (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) *
        ⟪indVec k 𝒞, Grassmann.kneserOp F V k (indVec k 𝒞)⟫ := by
  set q := Nat.card F; set v := Module.finrank F V
  set M := Nat.card 𝒞; set N := qBinom q v k; set B := qBinom q (v - 1) (k - 1)
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  set g := indVec k 𝒞
  obtain ⟨h, hh, hg_eq, hg_norm⟩ := Grassmann.exists_decomp_space k g
  have h0_norm : ‖h 0‖ ^ 2 = (M : ℝ) ^ 2 / (N : ℝ) := by
    rw [Grassmann.norm_sq_harmonic_zero (by omega) hh hg_eq, indVec_sum h𝒞, qBinom_natCast]
  have hquad : ⟪g, Grassmann.kneserOp F V k g⟫ =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * (qEigenMag q v k k i.val : ℝ)) * ‖h i‖ ^ 2 := by
    conv_lhs => rw [hg_eq]
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [Grassmann.kneserOp_apply_of_mem_harmonicSubspace (hh i), inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [qEigenMag, Nat.cast_mul, Nat.cast_pow, qBinom_natCast]; ring
    · intro j _ hji
      rw [Grassmann.kneserOp_apply_of_mem_harmonicSubspace (hh j), inner_smul_right,
        Grassmann.harmonicSubspace_orthogonal (Nat.lt_succ_iff.mp i.isLt)
            (Nat.lt_succ_iff.mp j.isLt)
          (Fin.val_ne_of_ne hji.symm) (hh i) (hh j), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  set lam0N : ℕ := q ^ (k * k) * qBinom q (v - k) k
  set mu1N : ℕ := q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1)
  have hmag0 : (qEigenMag q v k k 0 : ℝ) = (lam0N : ℝ) := by
    have hc0 : Nat.choose 0 2 = 0 := rfl; simp [qEigenMag, lam0N, hc0, qBinom_natCast]
  have hmag1 : qEigenMag q v k k 1 = mu1N := by simp [qEigenMag, mu1N]
  have htail : -(mu1N : ℝ) * (∑ j : Fin k, ‖h j.succ‖ ^ 2) ≤
      ∑ j : Fin k,
        ((-1 : ℝ) ^ (j.succ).val * (qEigenMag q v k k (j.succ).val : ℝ)) * ‖h j.succ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle_r : (qEigenMag q v k k (j.succ).val : ℝ) ≤ (mu1N : ℝ) := by
      exact_mod_cast hmag1 ▸ qEigenMag_le_first (q := q) (v := v) (a := k) (b := k)
        (by omega) (by simp) (Nat.lt_succ_iff.mp j.succ.isLt) (Nat.lt_succ_iff.mp j.succ.isLt)
            (by omega)
    have hnn : (0 : ℝ) ≤ (qEigenMag q v k k (j.succ).val : ℝ) := Nat.cast_nonneg _
    rcases neg_one_pow_eq_or ℝ (j.succ).val with hp | hn
    · rw [hp, one_mul]; linarith [(Nat.cast_nonneg mu1N : (0 : ℝ) ≤ mu1N)]
    · rw [hn, neg_one_mul]; linarith
  have htail_norm : ∑ j : Fin k, ‖h j.succ‖ ^ 2 = (M : ℝ) - ‖h 0‖ ^ 2 := by
    rw [Fin.sum_univ_succ, indVec_norm_sq h𝒞] at hg_norm; linarith
  rw [htail_norm, neg_mul] at htail
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega)
  have hstep1 : (lam0N : ℝ) * ‖h 0‖ ^ 2 - (mu1N : ℝ) * ((M : ℝ) - ‖h 0‖ ^ 2) ≤
      ⟪g, Grassmann.kneserOp F V k g⟫ := by
    rw [hquad, Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_mul, hmag0]
    linarith [htail]
  have hhoff_r : (mu1N : ℝ) * (N : ℝ) = ((lam0N + mu1N : ℕ) : ℝ) * (B : ℝ) := by
    have h1 := qBinom_hoffman_bipartite_eq (q := q) (v := v) (a := k) (b := k) hq2 hk hk (by omega)
    have hle : B ≤ N := by
      have := qBinom_le_succ_succ q (v - 1) (k - 1)
      rwa [show v - 1 + 1 = v by omega, show k - 1 + 1 = k by omega] at this
    have h1' : (mu1N : ℤ) * ((N : ℤ) - B) = lam0N * B := by
      rw [← Nat.cast_sub hle]
      exact_mod_cast h1
    have h2 : (mu1N : ℤ) * N = (lam0N + mu1N : ℕ) * B := by
      push_cast
      linarith
    exact_mod_cast h2
  have hmul := mul_le_mul_of_nonneg_left hstep1 hNpos.le
  rw [h0_norm, show (N : ℝ) * ((lam0N : ℝ) * ((M : ℝ) ^ 2 / (N : ℝ)) -
      (mu1N : ℝ) * ((M : ℝ) - (M : ℝ) ^ 2 / (N : ℝ))) =
      ((lam0N + mu1N : ℕ) : ℝ) * (M : ℝ) ^ 2 - ((mu1N : ℝ) * (N : ℝ)) * (M : ℝ) by
    have hne := hNpos.ne'; push_cast; field_simp [hne]; ring, hhoff_r] at hmul
  rw [← qBinom_natCast, ← qBinom_natCast]
  linarith [show ((lam0N + mu1N : ℕ) : ℝ) * (M : ℝ) * ((M : ℝ) - (B : ℝ)) =
    ((lam0N + mu1N : ℕ) : ℝ) * (M : ℝ) ^ 2 - ((lam0N + mu1N : ℕ) : ℝ) * (B : ℝ) * (M : ℝ) by ring]

private lemma norm_sq_disjOp_perp_le {a b : ℕ} (hab : a + b ≤ Module.finrank F V)
    {hg : Fin (b + 1) → Grassmann.Space F V b}
    (hhg : ∀ i : Fin (b + 1), hg i ∈ Grassmann.harmonicSubspace F V b i.val) :
    ‖Grassmann.disjOp F V a b (∑ j : Fin b, hg j.succ)‖ ^ 2 ≤
      (((Nat.card F ^ (a * (b - 1)) * qBinom (Nat.card F) (Module.finrank F V - a - 1) (b - 1)) *
        (Nat.card F ^ (b * (a - 1)) *
          qBinom (Nat.card F) (Module.finrank F V - b - 1) (a - 1)) : ℕ) : ℝ) *
        ∑ j : Fin b, ‖hg j.succ‖ ^ 2 := by
  set q := Nat.card F; set v := Module.finrank F V
  have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 2) (Nat.lt_iff_add_one_le.mp Finite.one_lt_card)
  set Lam1N : ℕ := (q ^ (a * (b - 1)) * qBinom q (v - a - 1) (b - 1)) *
    (q ^ (b * (a - 1)) * qBinom q (v - b - 1) (a - 1))
  rw [← real_inner_self_eq_norm_sq, Grassmann.inner_disjOp_eq, map_sum, map_sum, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases le_or_gt (j.succ).val a with hja | hgt
  · rw [inner_sum, Finset.sum_eq_single j]
    · rw [Grassmann.disjOp_comp_disjOp_apply_of_mem_harmonicSubspace hja (hhg j.succ),
        inner_smul_right, real_inner_self_eq_norm_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle1 := qEigenMag_le_first (q := q) (v := v) (a := a) (b := b) (i := (j.succ).val)
        hq1 (by simp) hja (Nat.lt_succ_iff.mp j.succ.isLt) hab
      have hle2 := qEigenMag_le_first (q := q) (v := v) (a := b) (b := a) (i := (j.succ).val)
        hq1 (by simp) (Nat.lt_succ_iff.mp j.succ.isLt) hja (by omega)
      have hm1 : qEigenMag q v a b 1 * qEigenMag q v b a 1 = Lam1N := by simp [qEigenMag, Lam1N]
      have hprod_r :
          ((qEigenMag q v a b (j.succ).val * qEigenMag q v b a (j.succ).val : ℕ) : ℝ) ≤
              (Lam1N : ℝ) :=
        by exact_mod_cast hm1 ▸ Nat.mul_le_mul hle1 hle2
      refine le_trans (le_of_eq ?_) hprod_r
      simp only [qEigenMag, Nat.cast_mul, Nat.cast_pow, qBinom_natCast]
      rw [show (q : ℝ) ^ (a * (b - (j.succ).val) + b * (a - (j.succ).val) +
          2 * (j.succ).val.choose 2) =
        (q : ℝ) ^ (a * (b - (j.succ).val) + (j.succ).val.choose 2) *
          (q : ℝ) ^ (b * (a - (j.succ).val) + (j.succ).val.choose 2) by
        rw [← pow_add]; congr 1; omega]; ring
    · intro l _ hlj
      rcases le_or_gt (l.succ).val a with hla | hgtl
      · rw [Grassmann.disjOp_comp_disjOp_apply_of_mem_harmonicSubspace hla (hhg l.succ),
          inner_smul_right, Grassmann.harmonicSubspace_orthogonal
            (Nat.lt_succ_iff.mp j.succ.isLt) (Nat.lt_succ_iff.mp l.succ.isLt)
            (Fin.val_ne_of_ne (Fin.succ_injective _ |>.ne hlj.symm)) (hhg j.succ) (hhg l.succ),
          mul_zero]
      · rw [Grassmann.disjOp_eq_zero_of_mem_harmonicSubspace_of_lt hgtl (hhg l.succ),
          map_zero, inner_zero_right]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [inner_sum, Finset.sum_eq_zero (fun l _ ↦ by
      rw [← Grassmann.inner_disjOp_eq,
        Grassmann.disjOp_eq_zero_of_mem_harmonicSubspace_of_lt hgt (hhg j.succ), inner_zero_left])]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- **Sharp Bipartite Hoffman Cross-Intersecting Bound for Subspaces**: for ALL $1 \le a$,
$1 \le b$, and $a + b \le v = \dim_F V$, any cross-intersecting families $\mathcal{A}, \mathcal{B}$
of $a$- and $b$-subspaces satisfy $(\binom{v}{a}_q - \binom{v-1}{a-1}_q)
(\binom{v}{b}_q - \binom{v-1}{b-1}_q)|\mathcal{A}||\mathcal{B}| \le
\binom{v-1}{a-1}_q \binom{v-1}{b-1}_q (\binom{v}{a}_q - |\mathcal{A}|)
(\binom{v}{b}_q - |\mathcal{B}|)$. -/
theorem mul_natCard_mul_natCard_le_of_cross_not_disjoint {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ Module.finrank F V) {𝒜 ℬ : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a) (hℬ : ∀ B ∈ ℬ, Module.finrank F B = b)
    (hCross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) :
    (qBinom (Nat.card F) (Module.finrank F V) a -
        qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1)) *
      (qBinom (Nat.card F) (Module.finrank F V) b -
        qBinom (Nat.card F) (Module.finrank F V - 1) (b - 1)) *
      (Nat.card 𝒜 * Nat.card ℬ) ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) *
        qBinom (Nat.card F) (Module.finrank F V - 1) (b - 1) *
        (qBinom (Nat.card F) (Module.finrank F V) a - Nat.card 𝒜) *
        (qBinom (Nat.card F) (Module.finrank F V) b - Nat.card ℬ) := by
  rcases eq_or_ne (Nat.card 𝒜 * Nat.card ℬ) 0 with hxy0 | hxy_ne
  · rw [hxy0, mul_zero]; exact Nat.zero_le _
  · set q := Nat.card F; set v := Module.finrank F V
    set x := Nat.card 𝒜; set y := Nat.card ℬ
    set Na := qBinom q v a; set Nb := qBinom q v b
    set Sa := qBinom q (v - 1) (a - 1); set Sb := qBinom q (v - 1) (b - 1)
    have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    set f := indVec a 𝒜; set g := indVec b ℬ
    have hinner_zero : ⟪f, Grassmann.disjOp F V a b g⟫ = 0 := inner_indVec_disjOp_eq_zero hCross
    obtain ⟨hf, hhf, hf_eq, hf_norm⟩ := Grassmann.exists_decomp_space a f
    obtain ⟨hg, hhg, hg_eq, hg_norm⟩ := Grassmann.exists_decomp_space b g
    let f_perp : Grassmann.Space F V a := ∑ i : Fin a, hf i.succ
    let g_perp : Grassmann.Space F V b := ∑ j : Fin b, hg j.succ
    have hf_split : f = hf 0 + f_perp := by rw [hf_eq, Fin.sum_univ_succ]
    have hg_split : g = hg 0 + g_perp := by rw [hg_eq, Fin.sum_univ_succ]
    have hf_perp_orth : f_perp ∈ (Grassmann.inclSubspace F V a 0)ᗮ :=
      Submodule.sum_mem _ fun i _ w hw ↦ Grassmann.harmonicSubspace_orthogonal (Nat.zero_le a)
        (Nat.lt_succ_iff.mp i.succ.isLt) (Nat.succ_ne_zero _).symm hw (hhf i.succ)
    have hg_perp_orth : g_perp ∈ (Grassmann.inclSubspace F V b 0)ᗮ :=
      Submodule.sum_mem _ fun j _ w hw ↦ Grassmann.harmonicSubspace_orthogonal (Nat.zero_le b)
        (Nat.lt_succ_iff.mp j.succ.isLt) (Nat.succ_ne_zero _).symm hw (hhg j.succ)
    have hKg0_mem : Grassmann.disjOp F V a b (hg 0) ∈ Grassmann.inclSubspace F V a 0 :=
      Grassmann.disjOp_mem_inclSubspace (Nat.zero_le a) (Nat.zero_le b) (hhg 0)
    have h01 : ⟪hf 0, Grassmann.disjOp F V a b g_perp⟫ = 0 :=
      Grassmann.disjOp_mem_orthogonal_inclSubspace_zero a b hg_perp_orth (hf 0) (hhf 0)
    have h10 : ⟪f_perp, Grassmann.disjOp F V a b (hg 0)⟫ = 0 := by
      rw [real_inner_comm]; exact hf_perp_orth _ hKg0_mem
    have heq_inner :
        ⟪hf 0, Grassmann.disjOp F V a b (hg 0)⟫ = -⟪f_perp, Grassmann.disjOp F V a b g_perp⟫ := by
      rw [hf_split, hg_split, map_add, inner_add_left, inner_add_right, inner_add_right,
        h01, h10] at hinner_zero; linarith
    have hcollinear : ⟪hf 0, Grassmann.disjOp F V a b (hg 0)⟫ ^ 2 =
        ‖hf 0‖ ^ 2 * ‖Grassmann.disjOp F V a b (hg 0)‖ ^ 2 := by
      let e₀ : Grassmann.Space F V a := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      obtain ⟨c₁, hc₁⟩ := Grassmann.mem_inclSubspace_zero_iff.mp (hhf 0)
      obtain ⟨c₂, hc₂⟩ := Grassmann.mem_inclSubspace_zero_iff.mp hKg0_mem
      rw [← real_inner_self_eq_norm_sq (hf 0),
        ← real_inner_self_eq_norm_sq (Grassmann.disjOp F V a b (hg 0)),
        show hf 0 = c₁ • e₀ by ext A; simp [e₀, hc₁ A],
        show Grassmann.disjOp F V a b (hg 0) = c₂ • e₀ by ext A; simp [e₀, hc₂ A],
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    set Lam0N : ℕ := (q ^ (b * a) * qBinom q (v - b) a) * (q ^ (a * b) * qBinom q (v - a) b)
    set Lam1N : ℕ := (q ^ (a * (b - 1)) * qBinom q (v - a - 1) (b - 1)) *
      (q ^ (b * (a - 1)) * qBinom q (v - b - 1) (a - 1))
    have hKg0_norm : ‖Grassmann.disjOp F V a b (hg 0)‖ ^ 2 = (Lam0N : ℝ) * ‖hg 0‖ ^ 2 := by
      have hc0 : Nat.choose 0 2 = 0 := rfl
      rw [← real_inner_self_eq_norm_sq, Grassmann.inner_disjOp_eq,
        Grassmann.disjOp_comp_disjOp_apply_of_mem_harmonicSubspace (Nat.zero_le a) (hhg 0),
        inner_smul_right, real_inner_self_eq_norm_sq]
      congr 1; simp only [Lam0N, Nat.sub_zero, hc0, mul_zero, add_zero, Nat.cast_mul, Nat.cast_pow,
        qBinom_natCast, pow_add]; ring
    have hcs : ⟪f_perp, Grassmann.disjOp F V a b g_perp⟫ ^ 2 ≤
        ‖f_perp‖ ^ 2 * ‖Grassmann.disjOp F V a b g_perp‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have hf_perp_norm : ‖f_perp‖ ^ 2 = (x : ℝ) - ‖hf 0‖ ^ 2 := by
      have horth0 : ⟪hf 0, f_perp⟫ = 0 := hf_perp_orth (hf 0) (hhf 0)
      have horth0' : ⟪f_perp, hf 0⟫ = 0 := by rw [real_inner_comm, horth0]
      have hpyth : ‖f‖ ^ 2 = ‖hf 0‖ ^ 2 + ‖f_perp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq f, hf_split, inner_add_left, inner_add_right,
          inner_add_right, horth0, horth0', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      linarith [indVec_norm_sq h𝒜]
    have hg_tail_norm : ∑ j : Fin b, ‖hg j.succ‖ ^ 2 = (y : ℝ) - ‖hg 0‖ ^ 2 := by
      rw [Fin.sum_univ_succ, indVec_norm_sq hℬ] at hg_norm; linarith
    have hf0_norm : ‖hf 0‖ ^ 2 = (x : ℝ) ^ 2 / (Na : ℝ) := by
      rw [Grassmann.norm_sq_harmonic_zero (by omega) hhf hf_eq, indVec_sum h𝒜, qBinom_natCast]
    have hg0_norm : ‖hg 0‖ ^ 2 = (y : ℝ) ^ 2 / (Nb : ℝ) := by
      rw [Grassmann.norm_sq_harmonic_zero (by omega) hhg hg_eq, indVec_sum hℬ, qBinom_natCast]
    have hmain_sq : (Lam0N : ℝ) * ‖hf 0‖ ^ 2 * ‖hg 0‖ ^ 2 ≤
        (Lam1N : ℝ) * ((x : ℝ) - ‖hf 0‖ ^ 2) * ((y : ℝ) - ‖hg 0‖ ^ 2) := by
      have h1 : ⟪hf 0, Grassmann.disjOp F V a b (hg 0)⟫ ^ 2 ≤
          ‖f_perp‖ ^ 2 * ((Lam1N : ℝ) * (∑ j : Fin b, ‖hg j.succ‖ ^ 2)) := by
        rw [heq_inner, neg_sq]
        exact hcs.trans (mul_le_mul_of_nonneg_left (norm_sq_disjOp_perp_le hab hhg) (sq_nonneg _))
      rw [hcollinear, hKg0_norm, hf_perp_norm, hg_tail_norm] at h1; linarith
    have hNa_pos : (0 : ℝ) < (Na : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega)
    have hNb_pos : (0 : ℝ) < (Nb : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega)
    rw [hf0_norm, hg0_norm] at hmain_sq
    have hcleared := mul_le_mul_of_nonneg_left hmain_sq (mul_pos hNa_pos hNb_pos).le
    have ha_ne := hNa_pos.ne'; have hb_ne := hNb_pos.ne'
    rw [show ((Na : ℝ) * (Nb : ℝ)) * ((Lam0N : ℝ) * ((x : ℝ) ^ 2 / (Na : ℝ)) *
        ((y : ℝ) ^ 2 / (Nb : ℝ))) = ((x : ℝ) * (y : ℝ)) * ((Lam0N : ℝ) * ((x : ℝ) * (y : ℝ))) by
          field_simp [ha_ne, hb_ne],
      show ((Na : ℝ) * (Nb : ℝ)) * ((Lam1N : ℝ) * ((x : ℝ) - (x : ℝ) ^ 2 / (Na : ℝ)) *
        ((y : ℝ) - (y : ℝ) ^ 2 / (Nb : ℝ))) = ((x : ℝ) * (y : ℝ)) *
          ((Lam1N : ℝ) * ((Na : ℝ) - (x : ℝ)) * ((Nb : ℝ) - (y : ℝ))) by
          field_simp [ha_ne, hb_ne]] at hcleared
    have hstep_lam :=
      le_of_mul_le_mul_left hcleared (by exact_mod_cast Nat.pos_of_ne_zero hxy_ne)
    have hx_le : x ≤ Na := natCard_family_le_qBinom h𝒜
    have hy_le : y ≤ Nb := natCard_family_le_qBinom hℬ
    rw [← Nat.cast_sub hx_le, ← Nat.cast_sub hy_le] at hstep_lam
    have hstep_nat : Lam0N * (x * y) ≤ Lam1N * (Na - x) * (Nb - y) := by exact_mod_cast hstep_lam
    have hratio1 := qBinom_hoffman_bipartite_eq (q := q) (v := v) (a := a) (b := b) hq2 ha hb hab
    have hratio2 := qBinom_hoffman_bipartite_eq (q := q) (v := v) (a := b) (b := a)
      hq2 hb ha (by omega)
    have hprod_ratio : Lam1N * ((Na - Sa) * (Nb - Sb)) = Lam0N * (Sa * Sb) := by
      dsimp only [Lam1N, Lam0N, Na, Nb, Sa, Sb]
      calc
        _ = ((q ^ (a * (b - 1)) * qBinom q (v - a - 1) (b - 1)) *
              (qBinom q v a - qBinom q (v - 1) (a - 1))) *
            ((q ^ (b * (a - 1)) * qBinom q (v - b - 1) (a - 1)) *
              (qBinom q v b - qBinom q (v - 1) (b - 1))) := by ring
        _ = ((q ^ (b * a) * qBinom q (v - b) a) * qBinom q (v - 1) (b - 1)) *
            ((q ^ (a * b) * qBinom q (v - a) b) * qBinom q (v - 1) (a - 1)) := by
              rw [hratio1, hratio2]
        _ = _ := by ring
    have hLam0_pos : 0 < Lam0N :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.qBinom_pos _ (by omega)))
        (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.qBinom_pos _ (by omega)))
    apply Nat.le_of_mul_le_mul_left _ hLam0_pos
    calc
      Lam0N * ((Na - Sa) * (Nb - Sb) * (x * y))
        = ((Na - Sa) * (Nb - Sb)) * (Lam0N * (x * y)) := by ring
      _ ≤ ((Na - Sa) * (Nb - Sb)) * (Lam1N * (Na - x) * (Nb - y)) :=
          Nat.mul_le_mul_left _ hstep_nat
      _ = (Lam1N * ((Na - Sa) * (Nb - Sb))) * ((Na - x) * (Nb - y)) := by ring
      _ = Lam0N * (Sa * Sb * (Na - x) * (Nb - y)) := by rw [hprod_ratio]; ring

/-- **Cross-Intersecting Erdős–Ko–Rado Theorem for Equal-Rank Subspaces**: for $1 \le a$,
$1 \le b$ with $a = b$ and $a + b \le \dim_F V$, any cross-intersecting families
$\mathcal{A}, \mathcal{B}$ of $a$- and $b$-subspaces satisfy
$|\mathcal{A}| |\mathcal{B}| \le \binom{\dim_F V - 1}{a - 1}_q \binom{\dim_F V - 1}{b - 1}_q$. -/
theorem natCard_mul_natCard_le_of_cross_not_disjoint {a b : ℕ} (hab_eq : a = b) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : a + b ≤ Module.finrank F V) {𝒜 ℬ : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a) (hℬ : ∀ B ∈ ℬ, Module.finrank F B = b)
    (hCross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) :
    Nat.card 𝒜 * Nat.card ℬ ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) *
        qBinom (Nat.card F) (Module.finrank F V - 1) (b - 1) := by
  subst hab_eq
  have hhoff := mul_natCard_mul_natCard_le_of_cross_not_disjoint ha hb hab h𝒜 hℬ hCross
  set q := Nat.card F; set v := Module.finrank F V
  set N := qBinom q v a; set B := qBinom q (v - 1) (a - 1)
  set x := Nat.card 𝒜; set y := Nat.card ℬ
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have h2B_le : 2 * B ≤ N := by
    have hstep := qBinom_mul_pow_sub_one q (v - 1) (a - 1)
    rw [show a - 1 + 1 = a by omega, show v - 1 - (a - 1) = v - a by omega] at hstep
    have hpow_pos : 0 < q ^ a - 1 :=
      Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q))
    have hB_le : B ≤ qBinom q (v - 1) a :=
      Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left B
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)).trans_eq
        hstep.symm) hpow_pos
    have h2B : 2 * B ≤ N - B := (Nat.mul_le_mul (le_trans hq2 (Nat.le_self_pow (by omega) q))
      hB_le).trans_eq (qBinom_sub_pred q ha (by omega : 1 ≤ v)).symm
    omega
  have hN_posZ : (0 : ℤ) < N := by exact_mod_cast Nat.qBinom_pos q (by omega)
  have hB_posZ : (0 : ℤ) < B := by exact_mod_cast Nat.qBinom_pos q (by omega)
  have hx_le : x ≤ N := natCard_family_le_qBinom h𝒜
  have hy_le : y ≤ N := natCard_family_le_qBinom hℬ
  have hB_le_N : B ≤ N := by omega
  by_contra hgt; push Not at hgt
  zify [hB_le_N, hx_le, hy_le] at hhoff
  have hgtZ : (B : ℤ) * B < (x : ℤ) * y := by exact_mod_cast hgt
  have hsum_gt : 2 * (B : ℤ) < (x : ℤ) + y := by nlinarith [sq_nonneg ((x : ℤ) - y)]
  have h2BZ : 2 * (B : ℤ) ≤ N := by exact_mod_cast h2B_le
  have ht1 : ((N : ℤ) - 2 * B) * ((B : ℤ) * B - (x : ℤ) * y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have ht2 : (B : ℤ) * B * (2 * B - ((x : ℤ) + y)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hB_posZ hB_posZ) (by linarith)
  have hrhs : (N : ℤ) * (((N : ℤ) - 2 * B) * ((B : ℤ) * B - (x : ℤ) * y) +
      (B : ℤ) * B * (2 * B - ((x : ℤ) + y))) < 0 :=
    mul_neg_of_pos_of_neg hN_posZ (by linarith)
  have hid : (B : ℤ) * B * (N - x) * (N - y) - (N - B) * (N - B) * (x * y) =
      (N : ℤ) * (((N : ℤ) - 2 * B) * ((B : ℤ) * B - (x : ℤ) * y) +
        (B : ℤ) * B * (2 * B - ((x : ℤ) + y))) := by ring
  linarith

/-- Single-rank specialization of `natCard_mul_natCard_le_of_cross_not_disjoint`. -/
theorem natCard_mul_natCard_le_sq_qBinom_of_cross_not_disjoint {k : ℕ} (hk : 1 ≤ k)
    (hkV : 2 * k ≤ Module.finrank F V) {𝒜 ℬ : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = k) (hℬ : ∀ B ∈ ℬ, Module.finrank F B = k)
    (hCross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) :
    Nat.card 𝒜 * Nat.card ℬ ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ^ 2 := by
  rw [sq]; exact natCard_mul_natCard_le_of_cross_not_disjoint rfl hk hk (by omega) h𝒜 hℬ hCross

/-- **Frankl–Wilson Erdős–Ko–Rado Theorem for Vector Spaces**: if $1 \le k$,
$2k \le \dim_F V$, and $\mathcal{C}$ is a family of pairwise non-disjoint $k$-dimensional
subspaces of $V$, then $|\mathcal{C}| \le \binom{\dim_F V - 1}{k - 1}_q$. -/
theorem natCard_le_qBinom_of_pairwise_not_disjoint {k : ℕ} (hk : 1 ≤ k)
    (hkV : 2 * k ≤ Module.finrank F V) {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) (hInt : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    Nat.card 𝒞 ≤ qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) := by
  nlinarith [natCard_mul_natCard_le_of_cross_not_disjoint rfl hk hk (by omega) h𝒞 h𝒞 hInt]

private lemma kneserOp_quadForm_eq_sum_degree {n : ℕ} {𝒞 : Set (Submodule F V)} [Fintype ↥𝒞]
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = n) (G : SimpleGraph ↥𝒞)
    (hAdj : ∀ x y : ↥𝒞, G.Adj x y ↔ Disjoint x.val y.val) [DecidableRel G.Adj] :
    ⟪indVec n 𝒞, Grassmann.kneserOp F V n (indVec n 𝒞)⟫ = ∑ x : ↥𝒞, (G.degree x : ℝ) := by
  classical
  rw [Grassmann.inner_space_eq]
  have hbij : ∀ f : Grassmann.Slice F V n → ℝ,
      (∑ A : Grassmann.Slice F V n, if A.val ∈ 𝒞 then f A else 0) =
        ∑ x : ↥𝒞, f ⟨x.val, h𝒞 x.val x.property⟩ := fun f ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun A hA ↦ ⟨A.val, (Finset.mem_filter.mp hA).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : ↥𝒞 → Submodule F V) h))
      (fun x _ ↦ ⟨⟨x.val, h𝒞 x.val x.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          x.property⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hlhs :
      (∑ A : Grassmann.Slice F V n, indVec n 𝒞 A * Grassmann.kneserOp F V n (indVec n 𝒞) A) =
      ∑ A : Grassmann.Slice F V n,
        if A.val ∈ 𝒞 then Grassmann.kneserOp F V n (indVec n 𝒞) A else 0 :=
    Finset.sum_congr rfl fun A _ ↦ by
      change (if A.val ∈ 𝒞 then (1 : ℝ) else 0) * _ = _
      by_cases hA : A.val ∈ 𝒞 <;> simp [hA]
  rw [hlhs, hbij]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Grassmann.kneserOp_apply]
  have hinner : (∑ B : Grassmann.Slice F V n, if Disjoint x.val B.val then indVec n 𝒞 B else 0) =
      ∑ B : Grassmann.Slice F V n,
        if B.val ∈ 𝒞 then (if Disjoint x.val B.val then (1 : ℝ) else 0) else 0 :=
    Finset.sum_congr rfl fun B _ ↦ by
      change (if Disjoint x.val B.val then if B.val ∈ 𝒞 then (1 : ℝ) else 0 else 0) = _
      by_cases hB : B.val ∈ 𝒞 <;> by_cases hd : Disjoint x.val B.val <;> simp [hB, hd]
  rw [hinner, hbij, ← G.card_neighborFinset_eq_degree x, SimpleGraph.neighborFinset_eq_filter]
  simp only [← hAdj, Finset.sum_boole]

end ExtremalDivisionRing

/-- **Vector-Space Erdős–Matching Asymptotic Bound (via Turán + Hoffman)**: for any $n, s \in
\mathbb{N}$, there exists $q_0 \in \mathbb{N}$ such that over any finite field $F$ with
$|F| \ge q_0$ and $(2n + 1)$-dimensional $F$-vector space $V$, any family $\mathcal{C}$ of
$n$-dimensional subspaces of $V$ containing no $s + 1$ pairwise disjoint subspaces has cardinality
at most $(s + 1) \binom{2n}{n - 1}_{|F|}$. -/
theorem exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint.{u, v} (n s : ℕ) :
    ∃ q₀ : ℕ, ∀ {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V]
      [Module F V] [FiniteDimensional F V],
      q₀ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      ∀ (𝒞 : Set (Submodule F V)), (∀ A ∈ 𝒞, Module.finrank F A = n) →
        (¬ ∃ f : Fin (s + 1) → Submodule F V,
          (∀ i, f i ∈ 𝒞) ∧ Pairwise (fun i j ↦ Disjoint (f i) (f j))) →
        Nat.card 𝒞 ≤ (s + 1) * qBinom (Nat.card F) (2 * n) (n - 1) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · refine ⟨0, fun {F V} _ _ _ _ _ _ _ 𝒞 _ hno ↦ ?_⟩
    simp [Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦
      hno ⟨fun _ ↦ A, fun _ ↦ hA, fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩]
  · rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨0, fun {F V} _ _ _ _ _ _ _ 𝒞 h𝒞 _ ↦ ?_⟩
      have : Finite V := Module.finite_of_finite F
      have : Fintype ↥𝒞 := Fintype.ofFinite ↥𝒞
      have hcard_le : Nat.card 𝒞 ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff.mpr fun x y ↦ Subtype.ext
          ((Submodule.finrank_eq_zero.mp (h𝒞 x.val x.property)).trans
            (Submodule.finrank_eq_zero.mp (h𝒞 y.val y.property)).symm)
      simp only [mul_zero, Nat.zero_sub, qBinom_zero_right, mul_one]; omega
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      rcases eq_or_ne s 1 with rfl | hs1
      · refine ⟨0, fun {F V} _ _ _ _ _ _ hV 𝒞 h𝒞 hno ↦ ?_⟩
        have hInt : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂ := fun A₁ hA₁ A₂ hA₂ hdisj ↦
          hno ⟨fun i : Fin 2 ↦ if i = 0 then A₁ else A₂,
            fun i ↦ by dsimp only; split_ifs <;> assumption, fun i j hij ↦ by
              dsimp only; fin_cases i <;> fin_cases j <;>
                [exact absurd rfl hij; exact hdisj; exact hdisj.symm; exact absurd rfl hij]⟩
        have hekr := natCard_le_qBinom_of_pairwise_not_disjoint hn (by omega) h𝒞 hInt
        rw [hV, show 2 * n + 1 - 1 = 2 * n by omega] at hekr; omega
      · have hs2 : 2 ≤ s := by omega
        have hden_pos : (0 : ℝ) < (s : ℝ) ^ 2 - 1 := by
          have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
          nlinarith
        obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp (tendsto_qBinomConst_atTop.eventually
          (gt_mem_nhds (lt_add_of_pos_right 1 (div_pos one_pos hden_pos))))
        refine ⟨max 2 ⌈Q₀⌉₊, fun {F V} _ _ _ _ _ hq hV 𝒞 h𝒞 hno ↦ ?_⟩
        rcases eq_or_ne (Nat.card 𝒞) 0 with hM0 | hM_ne
        · rw [hM0]; exact Nat.zero_le _
        · set q := Nat.card F; set M := Nat.card 𝒞
          have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
          have hCq_lt : qBinomConst (q : ℝ) ≤ (s : ℝ) ^ 2 / ((s : ℝ) ^ 2 - 1) := by
            have hlt := (hQ₀ (q : ℝ)
              ((Nat.le_ceil Q₀).trans (by exact_mod_cast (le_max_right 2 ⌈Q₀⌉₊).trans hq))).le
            rwa [show 1 + 1 / ((s : ℝ) ^ 2 - 1) = (s : ℝ) ^ 2 / ((s : ℝ) ^ 2 - 1) by
              field_simp [hden_pos.ne']; ring] at hlt
          have : Finite V := Module.finite_of_finite F
          have : Fintype ↥𝒞 := Fintype.ofFinite ↥𝒞
          classical
          let G : SimpleGraph ↥𝒞 :=
            { Adj := fun x y ↦ Disjoint x.val y.val, symm := ⟨fun _ _ h ↦ Disjoint.symm h⟩
              loopless := ⟨fun x h ↦ by
                have hd := h𝒞 x.val x.property; rw [disjoint_self.mp h, finrank_bot] at hd; omega⟩ }
          have hcf : G.CliqueFree (s + 1) := fun S hS ↦ by
            let e : Fin (s + 1) ≃ S :=
              (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS.card_eq])).symm
            exact hno ⟨fun i ↦ (e i).val.val, fun i ↦ (e i).val.property, fun i j hij ↦
              hS.isClique (e i).property (e j).property (Subtype.val_injective.ne
                  (e.injective.ne hij))⟩
          have hturan_nat : s * ∑ x : ↥𝒞, G.degree x ≤ (s - 1) * M ^ 2 := by
            have h1 := hcf.card_edgeFinset_le; rw [Fintype.card_eq_nat_card] at h1
            calc
              s * ∑ x : ↥𝒞, G.degree x = 2 * s * G.edgeFinset.card := by
                rw [G.sum_degrees_eq_twice_card_edges]; ring
              _ ≤ 2 * s * SimpleGraph.turanNumber M s := Nat.mul_le_mul_left _ h1
              _ ≤ (s - 1) * M ^ 2 := SimpleGraph.mul_turanNumber_le
          have hturan_real :
              (s : ℝ) * ⟪indVec n 𝒞, Grassmann.kneserOp F V n (indVec n 𝒞)⟫ ≤
                ((s : ℝ) - 1) * (M : ℝ) ^ 2 := by
            rw [kneserOp_quadForm_eq_sum_degree h𝒞 G (fun _ _ ↦ Iff.rfl),
              ← show ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
            exact_mod_cast hturan_nat
          set B₀ := qBinom q (2 * n) (n - 1); set N₀ := qBinom q (2 * n + 1) n
          rcases le_or_gt M B₀ with hleB | hgtB
          · exact hleB.trans (Nat.le_mul_of_pos_left B₀ (Nat.succ_pos s))
          · have hhoff := hoffman_kneserOp_lower hn (by omega : 2 * n ≤ Module.finrank F V) h𝒞
            rw [hV, show 2 * n + 1 - n = n + 1 by omega, show 2 * n + 1 - 1 = 2 * n by omega,
              Nat.add_sub_cancel, ← qBinom_natCast, ← qBinom_natCast] at hhoff
            set delN : ℕ := q ^ (n * n) * qBinom q (n + 1) n +
              q ^ (n * (n - 1)) * qBinom q n (n - 1)
            have hdel_ge : (q : ℝ) ^ (n * (n + 1)) ≤ (delN : ℝ) := by
              have hs := qBinom_symm q (by omega : n ≤ n + 1)
              rw [Nat.add_sub_cancel_left] at hs
              have h2 : q ^ (n * (n + 1)) ≤ delN :=
                (show q ^ (n * (n + 1)) = q ^ (n * n) * q ^ n by
                  rw [← pow_add, show n * n + n = n * (n + 1) by ring]).le.trans
                  ((Nat.mul_le_mul_left _ (hs ▸ pow_le_qBinom_one_right q n)).trans
                    (Nat.le_add_right _ _))
              exact_mod_cast h2
            have hN_le : (N₀ : ℝ) ≤ ((s : ℝ) ^ 2 / ((s : ℝ) ^ 2 - 1)) * (delN : ℝ) := by
              have hb1 := natCast_qBinom_le_qBinomConst_mul_pow (q := q) (n := 2 * n + 1)
                (r := n) hq2 (by omega)
              rw [show 2 * n + 1 - n = n + 1 by omega] at hb1
              exact hb1.trans (mul_le_mul hCq_lt hdel_ge (pow_nonneg (Nat.cast_nonneg _) _)
                (div_nonneg (sq_nonneg _) hden_pos.le))
            have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
            have hs_m1_nn : (0 : ℝ) ≤ ((s : ℝ) - 1) * (M : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
              exact mul_nonneg (by linarith) (sq_nonneg _)
            have hcomb2 : (s : ℝ) * ((delN : ℝ) * (M : ℝ) * ((M : ℝ) - (B₀ : ℝ))) ≤
                (((s : ℝ) ^ 2 / ((s : ℝ) ^ 2 - 1)) * (delN : ℝ)) *
                  (((s : ℝ) - 1) * (M : ℝ) ^ 2) :=
              (mul_le_mul_of_nonneg_left hhoff hs_pos.le).trans
                ((by ring : (s : ℝ) * ((N₀ : ℝ) * ⟪indVec n 𝒞, Grassmann.kneserOp F V n _⟫) =
                    (N₀ : ℝ) * ((s : ℝ) * ⟪indVec n 𝒞, Grassmann.kneserOp F V n _⟫)).le.trans
                  ((mul_le_mul_of_nonneg_left hturan_real (Nat.cast_nonneg _)).trans
                    (mul_le_mul_of_nonneg_right hN_le hs_m1_nn)))
            have hdel_pos : (0 : ℝ) < delN :=
              lt_of_lt_of_le (pow_pos (by exact_mod_cast (by omega : 0 < q)) _) hdel_ge
            have hM_pos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM_ne
            have hs_p1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
            rw [show (((s : ℝ) ^ 2 / ((s : ℝ) ^ 2 - 1)) * (delN : ℝ)) *
                (((s : ℝ) - 1) * (M : ℝ) ^ 2) =
                ((delN : ℝ) * (M : ℝ)) * ((s : ℝ) ^ 2 * (M : ℝ) / ((s : ℝ) + 1)) by
              have hs_m1_ne : (s : ℝ) - 1 ≠ 0 := by
                have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
                linarith
              rw [show (s : ℝ) ^ 2 - 1 = ((s : ℝ) - 1) * ((s : ℝ) + 1) by ring]
              field_simp [hs_p1_pos.ne', hs_m1_ne]] at hcomb2
            have hdiv : (s : ℝ) * ((M : ℝ) - (B₀ : ℝ)) ≤
                (s : ℝ) ^ 2 * (M : ℝ) / ((s : ℝ) + 1) := by
              apply le_of_mul_le_mul_left _ (mul_pos hdel_pos hM_pos); linarith
            have hmul_p1 := (le_div_iff₀ hs_p1_pos).mp hdiv
            have hfinal_real : (M : ℝ) ≤ ((s : ℝ) + 1) * (B₀ : ℝ) := by nlinarith [hs_pos]
            exact_mod_cast hfinal_real

/-- In a $(2n + 1)$-dimensional space $V$ over a division ring $F$, two $(n + 1)$-subspaces
$B_1, B_2 \le V$ satisfy $B_1 \sqcup B_2 = \top$ iff $\dim_F (B_1 \sqcap B_2) = 1$. -/
theorem sup_eq_top_iff_finrank_inf_eq_one {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ} (hV : Module.finrank F V = 2 * n + 1)
    {B₁ B₂ : Submodule F V} (hB₁ : Module.finrank F B₁ = n + 1)
    (hB₂ : Module.finrank F B₂ = n + 1) :
    B₁ ⊔ B₂ = ⊤ ↔ Module.finrank F ↥(B₁ ⊓ B₂) = 1 := by
  rw [eq_top_iff_finrank_eq, hV]; have := finrank_sup_add_finrank_inf_eq B₁ B₂; omega

/-- **Projective Dual Vector-Space Erdős–Matching Asymptotic Bound**: for any $n, s \in \mathbb{N}$,
there exists $q_0 \in \mathbb{N}$ such that over any finite field $F$ with $|F| \ge q_0$ and
$(2n + 1)$-dimensional $F$-vector space $V$, any family $\mathcal{C}$ of $(n + 1)$-subspaces of $V$
containing no $s + 1$ subspaces with pairwise span $\top$ has cardinality at most
$(s + 1) \binom{2n}{n - 1}_{|F|}$. -/
theorem exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint_upper.{u, v} (n s : ℕ) :
    ∃ q₀ : ℕ, ∀ {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V]
      [Module F V] [FiniteDimensional F V],
      q₀ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      ∀ (𝒞 : Set (Submodule F V)), (∀ B ∈ 𝒞, Module.finrank F B = n + 1) →
        (¬ ∃ f : Fin (s + 1) → Submodule F V,
          (∀ i, f i ∈ 𝒞) ∧ Pairwise (fun i j ↦ f i ⊔ f j = ⊤)) →
        Nat.card 𝒞 ≤ (s + 1) * qBinom (Nat.card F) (2 * n) (n - 1) := by
  obtain ⟨q₀, hq₀⟩ :=
    exists_natCard_le_succ_mul_qBinom_of_not_exists_pairwise_disjoint.{u, max u v} n s
  refine ⟨q₀, fun {F V} _ _ _ _ _ hq hV 𝒞 h𝒞 hno ↦ ?_⟩
  have hV' : Module.finrank F (Module.Dual F V) = 2 * n + 1 := by
    have hbot := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq (⊥ : Submodule F V)
    rw [finrank_bot, zero_add, dualAnnihilator_bot, finrank_top] at hbot; exact hbot.trans hV
  let 𝒞' : Set (Submodule F (Module.Dual F V)) := Submodule.dualAnnihilator '' 𝒞
  have hinj : Function.Injective (Submodule.dualAnnihilator (R := F) (M := V)) :=
    Function.LeftInverse.injective fun B ↦ _root_.Subspace.dualAnnihilator_dualCoannihilator_eq
  rw [Nat.card_congr (Equiv.Set.image Submodule.dualAnnihilator 𝒞 hinj)]
  refine hq₀ hq hV' 𝒞' (fun A' ⟨B, hB, hBA⟩ ↦ ?_) (fun ⟨f', hf'C, hpw⟩ ↦ ?_)
  · subst hBA; have := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq B
    have := h𝒞 B hB; omega
  · refine hno ⟨fun i ↦ (f' i).dualCoannihilator, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only; obtain ⟨B, hB, hBeq⟩ := hf'C i
      rwa [← hBeq, _root_.Subspace.dualAnnihilator_dualCoannihilator_eq]
    · dsimp only; rw [← disjoint_dualAnnihilator_iff_sup_eq_top,
        _root_.Subspace.dualCoannihilator_dualAnnihilator_eq,
        _root_.Subspace.dualCoannihilator_dualAnnihilator_eq]; exact hpw hij

end Submodule

/-! ### Non-Vacuity & Sharpness Witnesses on `Fin 4 → ZMod 2` -/

section FinFourZModTwoWitnesses

private abbrev V₂₄ := Fin 4 → ZMod 2

private def stdVec₂₄ (i : Fin 4) : V₂₄ := Pi.single i 1

private lemma stdVec₂₄_ne_zero (i : Fin 4) : stdVec₂₄ i ≠ 0 := by
  intro h; simpa [stdVec₂₄] using congr_fun h i

private lemma notMem_span_stdVec₂₄ {i j : Fin 4} (hij : i ≠ j) :
    stdVec₂₄ i ∉ (ZMod 2 ∙ stdVec₂₄ j) := by
  intro h; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  simpa [stdVec₂₄, Pi.single_eq_of_ne hij] using congr_fun hc i

private def coordLine₂₄ (i : Fin 4) : Submodule (ZMod 2) V₂₄ := ZMod 2 ∙ stdVec₂₄ i

private lemma finrank_coordLine₂₄ (i : Fin 4) : Module.finrank (ZMod 2) (coordLine₂₄ i) = 1 :=
  finrank_span_singleton (stdVec₂₄_ne_zero i)

private def coordPlane₂₄ (i j : Fin 4) : Submodule (ZMod 2) V₂₄ := coordLine₂₄ i ⊔ coordLine₂₄ j

private lemma finrank_coordPlane₂₄ {i j : Fin 4} (hij : i ≠ j) :
    Module.finrank (ZMod 2) (coordPlane₂₄ i j) = 2 :=
  (Submodule.finrank_sup_span_singleton (notMem_span_stdVec₂₄ hij.symm)).trans
    (by rw [finrank_span_singleton (stdVec₂₄_ne_zero i)])

/-- Sharpness witness for Frankl–Wilson EKR on `Fin 4 → ZMod 2`: the star of $2$-planes through a
fixed line has cardinality $\binom{3}{1}_2 = 7$. -/
theorem Submodule.exists_ekr_attained_fin_four_zmod_two :
    ∃ 𝒞 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      (∀ A ∈ 𝒞, Module.finrank (ZMod 2) A = 2) ∧ (∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) ∧
      Nat.card 𝒞 =
        qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 4 → ZMod 2) - 1) (2 - 1) ∧
      Nat.card 𝒞 = 7 := by
  let L := coordLine₂₄ 0
  let 𝒞 : Set (Submodule (ZMod 2) V₂₄) :=
    {A | L ≤ A ∧ A ≤ ⊤ ∧ Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) L + 1}
  have hcard : Nat.card 𝒞 = 7 :=
    (Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) 1).trans (by
      rw [finrank_top, Module.finrank_fin_fun, finrank_coordLine₂₄ 0, Nat.card_zmod]
      exact qBinom_two_three_one)
  refine ⟨𝒞, fun A hA ↦ hA.2.2.trans (by rw [finrank_coordLine₂₄ 0]),
    fun A₁ hA₁ A₂ hA₂ hdisj ↦ stdVec₂₄_ne_zero 0 (hdisj.le_bot
      ⟨hA₁.1 (Submodule.mem_span_singleton_self _), hA₂.1 (Submodule.mem_span_singleton_self _)⟩),
    by rw [hcard, Nat.card_zmod, Module.finrank_fin_fun]; exact qBinom_two_three_one.symm, hcard⟩

/-- Negative witness on `Fin 4 → ZMod 2`: there exist two disjoint $2$-dimensional subspaces. -/
theorem Submodule.exists_disjoint_planes_fin_four_zmod_two :
    ∃ A₁ A₂ : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      Module.finrank (ZMod 2) A₁ = 2 ∧ Module.finrank (ZMod 2) A₂ = 2 ∧ Disjoint A₁ A₂ := by
  refine ⟨coordPlane₂₄ 0 1, coordPlane₂₄ 2 3, finrank_coordPlane₂₄ (by decide),
    finrank_coordPlane₂₄ (by decide), ?_⟩
  rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨hx01, hx23⟩
  obtain ⟨u₁, hu₁, w₁, hw₁, h1⟩ := Submodule.mem_sup.mp hx01
  obtain ⟨a₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨u₂, hu₂, w₂, hw₂, h2⟩ := Submodule.mem_sup.mp hx23
  obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨a₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  ext idx; fin_cases idx <;>
    [simpa [stdVec₂₄] using congr_fun h2.symm 0; simpa [stdVec₂₄] using congr_fun h2.symm 1;
     simpa [stdVec₂₄] using congr_fun h1.symm 2; simpa [stdVec₂₄] using congr_fun h1.symm 3]

/-- **Errata Counterexample for Unequal-Rank Cross-Intersecting Subspaces**: on `Fin 4 → ZMod 2`
($v = 4$) with $a = 1$, $b = 3$ ($a + b = 4 \le v$), fixing a $2$-plane $P$, the $3$ lines inside
$P$ and $3$ hyperplanes containing $P$ are cross-intersecting, yet
$|\mathcal{A}| |\mathcal{B}| = 9 > 7 = \binom{3}{0}_2 \binom{3}{2}_2$. -/
theorem Submodule.exists_cross_not_disjoint_gt_qBinom_fin_four_zmod_two :
    ∃ 𝒜 ℬ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      (∀ A ∈ 𝒜, Module.finrank (ZMod 2) A = 1) ∧ (∀ B ∈ ℬ, Module.finrank (ZMod 2) B = 3) ∧
      (∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) ∧
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 4 → ZMod 2) - 1) (1 - 1) *
          qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 4 → ZMod 2) - 1) (3 - 1) <
        Nat.card 𝒜 * Nat.card ℬ := by
  let P := coordPlane₂₄ 0 1
  have hPdim : Module.finrank (ZMod 2) P = 2 := finrank_coordPlane₂₄ (by decide)
  let 𝒜 : Set (Submodule (ZMod 2) V₂₄) := {A | A ≤ P ∧ Module.finrank (ZMod 2) A = 1}
  let ℬ : Set (Submodule (ZMod 2) V₂₄) :=
    {B | P ≤ B ∧ B ≤ ⊤ ∧ Module.finrank (ZMod 2) B = Module.finrank (ZMod 2) P + 1}
  have hqb221 : qBinom 2 2 1 = 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qBinom_one_right_succ, qBinom_self]; norm_num
  have hcardA : Nat.card 𝒜 = 3 :=
    (Submodule.natCard_le_and_finrank_eq P 1).trans (by rw [Nat.card_zmod, hPdim]; exact hqb221)
  have hcardB : Nat.card ℬ = 3 :=
    (Submodule.natCard_le_and_le_and_finrank_eq (le_top : P ≤ ⊤) 1).trans (by
      rw [Nat.card_zmod, finrank_top, Module.finrank_fin_fun, hPdim]; exact hqb221)
  refine ⟨𝒜, ℬ, fun A hA ↦ hA.2, fun B hB ↦ hB.2.2.trans (by rw [hPdim]),
    fun A hA B hB hdisj ↦ ?_, ?_⟩
  · have hbot : A = ⊥ := disjoint_iff.mp hdisj ▸ inf_eq_left.mpr (hA.1.trans hB.1) |>.symm
    have hdim := hA.2; rw [hbot, finrank_bot] at hdim; omega
  · rw [hcardA, hcardB, Nat.card_zmod, Module.finrank_fin_fun,
      show 4 - 1 = 3 from rfl, show 1 - 1 = 0 from rfl, show 3 - 1 = 2 from rfl,
      qBinom_zero_right, one_mul, ← qBinom_symm (2 : ℕ) (by decide : 2 ≤ 3),
      show 3 - 2 = 1 from rfl, qBinom_two_three_one]
    omega

end FinFourZModTwoWitnesses

end
