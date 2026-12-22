module

public import PaperLib.NumberTheory.MultipleZeta.KanekoZagierRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.FieldTheory.Finite.Basic

/-!
# Truncated Multiple Harmonic Sums and Finite Multiple Zeta Values

This module formalizes truncated multiple harmonic sums
$H_M^{(K)}(k_0, \dots, k_{r-1}) = \sum_{1 \le m_0 < \dots < m_{r-1} \le M}
\prod_{j=0}^{r-1} ((m_j : K)^{k_j})^{-1}$ over arbitrary semifields $K$, their order-enumeration
combinatorics and upper-endpoint step recurrences, and the classical and level-two finite multiple
zeta values $\zeta_{\mathcal{A}}(k_0, \dots, k_{r-1})$ and
$\zeta_{\mathcal{A}}^{(2)}(k_0, \dots, k_{r-1})$ in the Kontsevich--Kaneko--Zagier ring
$\mathcal{A}$. We establish the equivalence of half-prime upper bounds across $\mathbb{N}$,
$\mathbb{Q}$, and $\mathbb{R}$, prove the Kaneko--Zagier depth-one vanishing theorem
$\zeta_{\mathcal{A}}(k_0) = 0$ for $k_0 \ge 1$ alongside $\zeta_{\mathcal{A}}(0) = -1$, evaluate
$2 \cdot \zeta_{\mathcal{A}}^{(2)}(0) = -1$ (hence $\zeta_{\mathcal{A}}^{(2)}(0) \ne 0$), and
establish the odd-prime vanishing criterion for $\mathbb{Z}$-linear combinations of level-two
finite multiple zeta values.

## Main declarations

- `MultipleZeta.truncatedMultipleHarmonicIndexEquiv`: canonical bijection between $r$-element
  subsets of $\{1, \dots, M\}$ and strictly increasing tuples $1 \le m_0 < \dots < m_{r-1} \le M$.
- `MultipleZeta.truncatedMultipleHarmonicSum`: truncated multiple harmonic sum
  $H_M^{(K)}(k_0, \dots, k_{r-1})$ in any semifield $K$.
- `MultipleZeta.truncatedMultipleHarmonicSum_succ_depth_succ`: upper-endpoint step recurrence for
  truncated multiple harmonic sums at positive depth.
- `MultipleZeta.finiteMultipleZeta`: classical finite multiple zeta value
  $\zeta_{\mathcal{A}}(k_0, \dots, k_{r-1}) \in \mathcal{A}$ truncated at $p - 1$.
- `MultipleZeta.finiteMultipleZetaLevelTwo`: level-two finite multiple zeta value
  $\zeta_{\mathcal{A}}^{(2)}(k_0, \dots, k_{r-1}) \in \mathcal{A}$ truncated at $(p - 1) / 2$.
- `MultipleZeta.half_prime_bound_tfae`: equivalence (`List.TFAE`) of the four half-prime upper
  bounds $m \le (p - 1) / 2$, $2m < p$, $(m : \mathbb{Q}) < p / 2$, and $(m : \mathbb{R}) < p / 2$.
- `MultipleZeta.finiteMultipleZeta_depth_one_of_pos`: Kaneko--Zagier vanishing of classical
  depth-one finite multiple zeta values $\zeta_{\mathcal{A}}(k_0) = 0$ for $k_0 \ge 1$.
- `MultipleZeta.two_mul_finiteMultipleZetaLevelTwo_depth_one_zero`: level-two depth-one evaluation
  $2 \cdot \zeta_{\mathcal{A}}^{(2)}(0) = -1$ in $\mathcal{A}$.
- `MultipleZeta.sum_zsmul_finiteMultipleZetaLevelTwo_eq_zero_of_forall_odd_prime`: odd-prime
  reduction criterion for $\mathbb{Z}$-linear combinations of level-two finite multiple zeta
  values.

## References

* Zhonghua Li, Zhenlu Wang, Lihui Zhang, *A proof of a weighted sum conjecture for finite
  multiple zeta values of level two*, arXiv:2608.10675 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

section TruncatedMultipleHarmonicSum

/-- Canonical equivalence between $r$-element subsets of $\{1, \dots, M\}$ and strictly increasing
tuples $m : \mathrm{Fin}\, r \to \mathbb{N}$ satisfying $1 \le m(j) \le M$ for all $j$. -/
def truncatedMultipleHarmonicIndexEquiv (r M : ℕ) :
    {s : Finset ℕ // s ∈ Finset.powersetCard r (Finset.Icc 1 M)} ≃
      {m : Fin r → ℕ // StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ m j ≤ M} where
  toFun s :=
    ⟨s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2,
      (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).strictMono,
      fun j ↦ Finset.mem_Icc.mp
        ((Finset.mem_powersetCard.mp s.property).1
          (Finset.orderEmbOfFin_mem s.val (Finset.mem_powersetCard.mp s.property).2 j))⟩
  invFun m :=
    ⟨Finset.univ.image m.val, Finset.mem_powersetCard.mpr ⟨by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_Icc.mpr (m.property.2 j),
      by rw [Finset.card_image_of_injective _ m.property.1.injective, Finset.card_fin]⟩⟩
  left_inv s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem s.val (Finset.mem_powersetCard.mp s.property).2 j
    · intro hx
      have himg := Finset.image_orderEmbOfFin_univ s.val (Finset.mem_powersetCard.mp s.property).2
      rw [← himg] at hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  right_inv m := by
    ext j
    have hcard : (Finset.univ.image m.val).card = r := by
      rw [Finset.card_image_of_injective _ m.property.1.injective, Finset.card_fin]
    have huniq := Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem m.val (Finset.mem_univ i)) m.property.1
    exact congr_fun huniq.symm j

/-- Explicit underlying function of `truncatedMultipleHarmonicIndexEquiv r M s`. -/
lemma truncatedMultipleHarmonicIndexEquiv_def (r M : ℕ)
    (s : {s : Finset ℕ // s ∈ Finset.powersetCard r (Finset.Icc 1 M)}) :
    (truncatedMultipleHarmonicIndexEquiv r M s).val =
      ⇑(s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2) :=
  rfl

/-- Applying `truncatedMultipleHarmonicIndexEquiv r M` to an $r$-element subset
$s \subseteq \{1, \dots, M\}$ evaluates its order-isomorphic enumeration `s.1.orderEmbOfFin`. -/
@[simp, grind =]
lemma truncatedMultipleHarmonicIndexEquiv_apply (r M : ℕ)
    (s : {s : Finset ℕ // s ∈ Finset.powersetCard r (Finset.Icc 1 M)}) (j : Fin r) :
    (truncatedMultipleHarmonicIndexEquiv r M s).val j =
      s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 j :=
  rfl

/-- Applying `(truncatedMultipleHarmonicIndexEquiv r M).symm` to a strictly increasing bounded
tuple $m$ returns its image `Finset.univ.image m.1`. -/
@[simp, grind =]
lemma truncatedMultipleHarmonicIndexEquiv_symm_apply (r M : ℕ)
    (m : {m : Fin r → ℕ // StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ m j ≤ M}) :
    ((truncatedMultipleHarmonicIndexEquiv r M).symm m).val = Finset.univ.image m.val :=
  rfl

/-- Given a semifield $K$, an upper bound $M \in \mathbb{N}$, and a multi-index
$k : \mathrm{Fin}\, r \to \mathbb{N}$ of depth $r$, `truncatedMultipleHarmonicSum K M k` is the
truncated multiple harmonic sum
$H_M^{(K)}(k_0, \dots, k_{r-1}) = \sum_{1 \le m_0 < \dots < m_{r-1} \le M}
  \frac{1}{(m_0 : K)^{k_0} \cdots (m_{r-1} : K)^{k_{r-1}}}.$ -/
def truncatedMultipleHarmonicSum (K : Type*) [Semifield K] (M : ℕ) {r : ℕ}
    (k : Fin r → ℕ) : K :=
  ∑ s ∈ (Finset.powersetCard r (Finset.Icc 1 M)).attach,
    ∏ j : Fin r, (((s.val.orderEmbOfFin
        (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^ k j)⁻¹

/-- Explicit subset-sum definition of `truncatedMultipleHarmonicSum K M k`. -/
lemma truncatedMultipleHarmonicSum_def (K : Type*) [Semifield K] (M : ℕ) {r : ℕ}
    (k : Fin r → ℕ) :
    truncatedMultipleHarmonicSum K M k =
      ∑ s ∈ (Finset.powersetCard r (Finset.Icc 1 M)).attach,
        ∏ j : Fin r,
          (((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^ k j)⁻¹ :=
  rfl

/-- Canonical `Fintype` witness on strictly increasing tuples $1 \le m_0 < \dots < m_{r-1} \le M$
induced by `truncatedMultipleHarmonicIndexEquiv`. -/
@[instance_reducible]
def fintypeStrictMonoBoundedTuple (r M : ℕ) :
    Fintype {m : Fin r → ℕ // StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ m j ≤ M} :=
  Fintype.ofEquiv _ (truncatedMultipleHarmonicIndexEquiv r M)

/-- Explicit reindexing of `truncatedMultipleHarmonicSum K M k` as a sum over the subtype of
strictly increasing tuples $1 \le m_0 < \dots < m_{r-1} \le M$. -/
theorem truncatedMultipleHarmonicSum_eq_sum_strictMono (K : Type*) [Semifield K] (M : ℕ) {r : ℕ}
    (k : Fin r → ℕ)
    [Fintype {m : Fin r → ℕ // StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ m j ≤ M}] :
    truncatedMultipleHarmonicSum K M k =
      ∑ m : {m : Fin r → ℕ // StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ m j ≤ M},
        ∏ j : Fin r, ((m.val j : K) ^ k j)⁻¹ := by
  rw [truncatedMultipleHarmonicSum_def, ← Finset.univ_eq_attach]
  exact Equiv.sum_comp (truncatedMultipleHarmonicIndexEquiv r M)
    (fun m ↦ ∏ j : Fin r, ((m.val j : K) ^ k j)⁻¹)

/-- At depth $r = 0$, the truncated multiple harmonic sum equals $1$ for every
$M \in \mathbb{N}$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicSum_depth_zero (K : Type*) [Semifield K] (M : ℕ)
    (k : Fin 0 → ℕ) :
    truncatedMultipleHarmonicSum K M k = 1 := by
  simp only [truncatedMultipleHarmonicSum_def, Finset.univ_eq_empty, Finset.prod_inv_distrib,
    Finset.prod_empty, inv_one, Finset.sum_const, Finset.card_attach, Finset.powersetCard_zero,
    Finset.card_singleton, one_smul]

/-- When the upper bound $M$ is strictly smaller than the depth $r$, the truncated multiple
harmonic sum vanishes because $\{1, \dots, M\}$ has no $r$-element subsets. -/
theorem truncatedMultipleHarmonicSum_of_lt (K : Type*) [Semifield K] {M r : ℕ} (h : M < r)
    (k : Fin r → ℕ) :
    truncatedMultipleHarmonicSum K M k = 0 := by
  rw [truncatedMultipleHarmonicSum_def]
  have hemp : Finset.powersetCard r (Finset.Icc 1 M) = ∅ := by
    apply Finset.powersetCard_eq_empty.mpr
    simpa only [Nat.card_Icc, add_tsub_cancel_right] using h
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  exact False.elim (by simpa only [hemp, Finset.notMem_empty] using s.property)

/-- At upper bound $M = 0$, the truncated multiple harmonic sum vanishes for every positive depth
$r \ge 1$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicSum_zero_of_pos (K : Type*) [Semifield K] {r : ℕ} (hr : 0 < r)
    (k : Fin r → ℕ) :
    truncatedMultipleHarmonicSum K 0 k = 0 :=
  truncatedMultipleHarmonicSum_of_lt K hr k

end TruncatedMultipleHarmonicSum

section TruncatedMultipleHarmonicRecurrence

private lemma orderEmbOfFin_insert_gt {t : Finset ℕ} {r M : ℕ} (ht : t ⊆ Finset.Icc 1 M)
    (hcard : t.card = r) (hnotMem : M + 1 ∉ t) :
    (↑((insert (M + 1) t).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem hnotMem, hcard])) :
      Fin (r + 1) → ℕ) =
      Fin.snoc (t.orderEmbOfFin hcard) (M + 1) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [Fin.snoc_last, Finset.mem_insert_self]
    · simp only [Fin.snoc_castSucc, Finset.mem_insert, Finset.orderEmbOfFin_mem, or_true]
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hmem : t.orderEmbOfFin hcard i₀ ∈ Finset.Icc 1 M :=
          ht (Finset.orderEmbOfFin_mem t hcard i₀)
        exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hmem).2
      | cast j₀ =>
        simp only [Fin.snoc_castSucc]
        rw [Fin.castSucc_lt_castSucc_iff] at hij
        exact (t.orderEmbOfFin hcard).strictMono hij

/-- Upper-bound step recurrence for `truncatedMultipleHarmonicSum` at positive depth $r + 1$:
$H_{M+1}^{(K)}(k_0, \dots, k_r) = H_M^{(K)}(k_0, \dots, k_r) +
  \frac{H_M^{(K)}(k_0, \dots, k_{r-1})}{(M + 1 : K)^{k_r}}.$ -/
theorem truncatedMultipleHarmonicSum_succ_depth_succ (K : Type*) [Semifield K] (M r : ℕ)
    (k : Fin (r + 1) → ℕ) :
    truncatedMultipleHarmonicSum K (M + 1) k =
      truncatedMultipleHarmonicSum K M k +
        truncatedMultipleHarmonicSum K M (Fin.init k) / ((M + 1 : K) ^ k (Fin.last r)) := by
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem_Icc : M + 1 ∉ Finset.Icc 1 M := by
    simp only [Finset.mem_Icc, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero,
      and_false, not_false_eq_true]
  have hpow : Finset.powersetCard (r + 1) (Finset.Icc 1 (M + 1)) =
      Finset.powersetCard (r + 1) (Finset.Icc 1 M) ∪
        (Finset.powersetCard r (Finset.Icc 1 M)).image (insert (M + 1)) := by
    rw [hIcc, Finset.powersetCard_succ_insert hnotMem_Icc r]
  have hdisj : Disjoint (Finset.powersetCard (r + 1) (Finset.Icc 1 M))
      ((Finset.powersetCard r (Finset.Icc 1 M)).image (insert (M + 1))) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact hnotMem_Icc ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self _ _))
  rw [truncatedMultipleHarmonicSum_def, truncatedMultipleHarmonicSum_def,
    truncatedMultipleHarmonicSum_def]
  let F : (s : Finset ℕ) → s ∈ Finset.powersetCard (r + 1) (Finset.Icc 1 (M + 1)) → K :=
    fun s hs ↦ ∏ j : Fin (r + 1),
      (((s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2 j : ℕ) : K) ^ k j)⁻¹
  have h_lhs :
      (∑ s ∈ (Finset.powersetCard (r + 1) (Finset.Icc 1 (M + 1))).attach, F s.val s.property) =
      (∑ s ∈ (Finset.powersetCard (r + 1) (Finset.Icc 1 M)).attach,
        ∏ j : Fin (r + 1),
          (((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^ k j)⁻¹) +
      (∑ t ∈ (Finset.powersetCard r (Finset.Icc 1 M)).attach,
        (∏ j : Fin r,
          (((t.val.orderEmbOfFin
              (Finset.mem_powersetCard.mp t.property).2 j : ℕ) : K) ^ Fin.init k j)⁻¹) *
          (((M + 1 : K) ^ k (Fin.last r))⁻¹)) := by
    let g : Finset ℕ → K := fun s ↦
      if hs : s.card = r + 1 then
        ∏ j : Fin (r + 1), (((s.orderEmbOfFin hs j : ℕ) : K) ^ k j)⁻¹
      else 0
    have h1 : (∑ s ∈ (Finset.powersetCard (r + 1) (Finset.Icc 1 (M +
        1))).attach, F s.val s.property) =
        ∑ s ∈ Finset.powersetCard (r + 1) (Finset.Icc 1 (M + 1)), g s := by
      rw [← Finset.sum_attach (Finset.powersetCard (r + 1) (Finset.Icc 1 (M + 1))) g]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [F, g, (Finset.mem_powersetCard.mp s.property).2, dite_true]
    have h2 : (∑ s ∈ (Finset.powersetCard (r + 1) (Finset.Icc 1 M)).attach,
        ∏ j : Fin (r + 1),
          (((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^ k j)⁻¹) =
        ∑ s ∈ Finset.powersetCard (r + 1) (Finset.Icc 1 M), g s := by
      rw [← Finset.sum_attach (Finset.powersetCard (r + 1) (Finset.Icc 1 M)) g]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [g, (Finset.mem_powersetCard.mp s.property).2, dite_true]
    rw [h1, h2, hpow, Finset.sum_union hdisj]
    congr 1
    have hinj :
        Set.InjOn (insert (M + 1))
          (Finset.powersetCard r (Finset.Icc 1 M) : Set (Finset ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hn₁ : M + 1 ∉ t₁ := fun h ↦ hnotMem_Icc ((Finset.mem_powersetCard.mp ht₁).1 h)
      have hn₂ : M + 1 ∉ t₂ := fun h ↦ hnotMem_Icc ((Finset.mem_powersetCard.mp ht₂).1 h)
      have h_er := congr_arg (Finset.erase · (M + 1)) heq
      simpa only [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using h_er
    rw [Finset.sum_image hinj,
      ← Finset.sum_attach (Finset.powersetCard r (Finset.Icc 1 M))
        (fun t ↦ g (insert (M + 1) t))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_sub : t.val ⊆ Finset.Icc 1 M := (Finset.mem_powersetCard.mp t.property).1
    have ht_card : t.val.card = r := (Finset.mem_powersetCard.mp t.property).2
    have ht_notMem : M + 1 ∉ t.val := fun h ↦ hnotMem_Icc (ht_sub h)
    have hins_card : (insert (M + 1) t.val).card = r + 1 := by
      rw [Finset.card_insert_of_notMem ht_notMem, ht_card]
    simp only [g, hins_card, dite_true]
    rw [Fin.prod_univ_castSucc]
    have hemb := orderEmbOfFin_insert_gt ht_sub ht_card ht_notMem
    have h_init : ∀ i : Fin r,
        (insert (M + 1) t.val).orderEmbOfFin hins_card i.castSucc =
          t.val.orderEmbOfFin ht_card i := by
      intro i
      have := congr_fun hemb i.castSucc
      simpa only [Fin.snoc_castSucc] using this
    have h_last :
        (insert (M + 1) t.val).orderEmbOfFin hins_card (Fin.last r) = M + 1 := by
      have := congr_fun hemb (Fin.last r)
      simpa only [Fin.snoc_last] using this
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [h_init i, Fin.init]
    · rw [h_last, Nat.cast_add, Nat.cast_one]
  rw [h_lhs, div_eq_mul_inv, Finset.sum_mul]

/-- At depth $r = 1$, the truncated multiple harmonic sum reduces to the single harmonic sum
$\sum_{m=1}^M ((m : K)^{k_0})^{-1}$. -/
theorem truncatedMultipleHarmonicSum_depth_one (K : Type*) [Semifield K] (M : ℕ)
    (k : Fin 1 → ℕ) :
    truncatedMultipleHarmonicSum K M k = ∑ m ∈ Finset.Icc 1 M, ((m : K) ^ k 0)⁻¹ := by
  induction M with
  | zero =>
    simp only [Order.lt_one_iff, truncatedMultipleHarmonicSum_zero_of_pos,
      Finset.Icc_eq_empty_of_lt, Fin.isValue, Finset.sum_empty]
  | succ M ih =>
    rw [truncatedMultipleHarmonicSum_succ_depth_succ, ih,
      truncatedMultipleHarmonicSum_depth_zero, Fin.last_zero, one_div,
      Finset.sum_Icc_succ_top (Nat.succ_pos M), Nat.cast_add, Nat.cast_one]

/-- Compatibility of `truncatedMultipleHarmonicSum` with any ring homomorphism between
semifields. -/
theorem map_truncatedMultipleHarmonicSum {K L : Type*} [Semifield K] [Semifield L]
    (φ : K →+* L) (M : ℕ) {r : ℕ} (k : Fin r → ℕ) :
    φ (truncatedMultipleHarmonicSum K M k) = truncatedMultipleHarmonicSum L M k := by
  simp only [truncatedMultipleHarmonicSum_def, map_sum, map_prod, map_inv₀, map_pow, map_natCast]

end TruncatedMultipleHarmonicRecurrence

section FiniteMultipleZeta

/-- The classical finite multiple zeta value
$\zeta_{\mathcal{A}}(k_0, \dots, k_{r-1}) \in \mathcal{A}$, defined at each prime $p$ by the
truncated multiple harmonic sum $H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(k_0, \dots, k_{r-1})$ over
$1 \le m_0 < \dots < m_{r-1} < p$. -/
def finiteMultipleZeta {r : ℕ} (k : Fin r → ℕ) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.val.Prime := ⟨p.property⟩
    truncatedMultipleHarmonicSum (ZMod p.val) (p.val - 1) k

/-- Definitional expansion of `finiteMultipleZeta k` via `mkKanekoZagier`. -/
lemma finiteMultipleZeta_def {r : ℕ} (k : Fin r → ℕ) :
    finiteMultipleZeta k =
      mkKanekoZagier fun p ↦
        let : Fact p.val.Prime := ⟨p.property⟩
        truncatedMultipleHarmonicSum (ZMod p.val) (p.val - 1) k :=
  rfl

/-- The level-two finite multiple zeta value
$\zeta_{\mathcal{A}}^{(2)}(k_0, \dots, k_{r-1}) \in \mathcal{A}$, defined at each prime $p$ by the
truncated multiple harmonic sum $H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(k_0, \dots, k_{r-1})$ over
$1 \le m_0 < \dots < m_{r-1} < p / 2$. -/
def finiteMultipleZetaLevelTwo {r : ℕ} (k : Fin r → ℕ) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.val.Prime := ⟨p.property⟩
    truncatedMultipleHarmonicSum (ZMod p.val) ((p.val - 1) / 2) k

/-- Definitional expansion of `finiteMultipleZetaLevelTwo k` via `mkKanekoZagier`. -/
lemma finiteMultipleZetaLevelTwo_def {r : ℕ} (k : Fin r → ℕ) :
    finiteMultipleZetaLevelTwo k =
      mkKanekoZagier fun p ↦
        let : Fact p.val.Prime := ⟨p.property⟩
        truncatedMultipleHarmonicSum (ZMod p.val) ((p.val - 1) / 2) k :=
  rfl

/-- Primewise bridge for classical finite multiple zeta values: if $f(p)$ agrees with
$H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(k)$ at every prime $p$, then $\pi_{\mathcal{A}}(f) =
\zeta_{\mathcal{A}}(k)$. -/
lemma mkKanekoZagier_eq_finiteMultipleZeta {r : ℕ} (k : Fin r → ℕ)
    {f : Π p : Nat.Primes, ZMod p.val}
    (hf : ∀ (p : ℕ) [Fact p.Prime] (hp : p.Prime),
      f ⟨p, hp⟩ = truncatedMultipleHarmonicSum (ZMod p) (p - 1) k) :
    mkKanekoZagier f = finiteMultipleZeta k := by
  rw [finiteMultipleZeta_def]
  congr 1
  ext p
  exact @hf p.val ⟨p.property⟩ p.property

/-- Primewise bridge for level-two finite multiple zeta values: if $f(p)$ agrees with
$H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(k)$ at every odd prime $p \ne 2$, then
$\pi_{\mathcal{A}}(f) = \zeta_{\mathcal{A}}^{(2)}(k)$. -/
lemma mkKanekoZagier_eq_finiteMultipleZetaLevelTwo_of_forall_odd_prime {r : ℕ} (k : Fin r → ℕ)
    {f : Π p : Nat.Primes, ZMod p.val}
    (hf : ∀ (p : ℕ) [Fact p.Prime] (hp : p.Prime), p ≠ 2 →
      f ⟨p, hp⟩ = truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) k) :
    mkKanekoZagier f = finiteMultipleZetaLevelTwo k := by
  rw [finiteMultipleZetaLevelTwo_def]
  exact mkKanekoZagier_eq_of_forall_odd_prime fun p hp ↦ @hf p.val ⟨p.property⟩ p.property hp

/-- For every prime $p$ and integer $m \in \mathbb{N}$, $m \le (p - 1) / 2$ holds if and only if
$2m < p$. -/
theorem le_pred_div_two_iff_two_mul_lt {p m : ℕ} (hp : p.Prime) :
    m ≤ (p - 1) / 2 ↔ 2 * m < p := by
  have hp_pos : 0 < p := hp.pos
  omega

/-- Over $\mathbb{Q}$, for every prime $p$ and integer $m \in \mathbb{N}$, $(m : \mathbb{Q}) <
(p : \mathbb{Q}) / 2$ holds if and only if $m \le (p - 1) / 2$. -/
theorem natCast_lt_prime_div_two_rat_iff {p m : ℕ} (hp : p.Prime) :
    (m : ℚ) < (p : ℚ) / 2 ↔ m ≤ (p - 1) / 2 := by
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2), le_pred_div_two_iff_two_mul_lt hp,
    mul_comm (m : ℚ) 2]
  norm_cast

/-- Over $\mathbb{R}$, for every prime $p$ and integer $m \in \mathbb{N}$, $(m : \mathbb{R}) <
(p : \mathbb{R}) / 2$ holds if and only if $m \le (p - 1) / 2$. -/
theorem natCast_lt_prime_div_two_real_iff {p m : ℕ} (hp : p.Prime) :
    (m : ℝ) < (p : ℝ) / 2 ↔ m ≤ (p - 1) / 2 := by
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2), le_pred_div_two_iff_two_mul_lt hp,
    mul_comm (m : ℝ) 2]
  norm_cast

/-- Equivalence (`List.TFAE`) of the four half-prime upper-bound conditions for a prime $p$ and
$m \in \mathbb{N}$: $m \le (p - 1) / 2$, $2m < p$, $(m : \mathbb{Q}) < (p : \mathbb{Q}) / 2$, and
$(m : \mathbb{R}) < (p : \mathbb{R}) / 2$. -/
theorem half_prime_bound_tfae {p m : ℕ} (hp : p.Prime) :
    List.TFAE [m ≤ (p - 1) / 2, 2 * m < p, (m : ℚ) < (p : ℚ) / 2, (m : ℝ) < (p : ℝ) / 2] := by
  refine List.tfae_of_forall (b := m ≤ (p - 1) / 2) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (le_pred_div_two_iff_two_mul_lt hp).symm
  · exact natCast_lt_prime_div_two_rat_iff hp
  · exact natCast_lt_prime_div_two_real_iff hp

/-- For every prime $p$, a depth-$r$ tuple $m : \mathrm{Fin}\, r \to \mathbb{N}$ is strictly
increasing with $1 \le m(j)$ and $(m(j) : \mathbb{Q}) < (p : \mathbb{Q}) / 2$ for all $j$ if and
only if it is strictly increasing with $1 \le m(j) \le (p - 1) / 2$ for all $j$. -/
theorem strictMono_mem_half_prime_iff {p r : ℕ} (hp : p.Prime) (m : Fin r → ℕ) :
    (StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ (m j : ℚ) < (p : ℚ) / 2) ↔
      (StrictMono m ∧ ∀ j : Fin r, 1 ≤ m j ∧ m j ≤ (p - 1) / 2) := by
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_congr_right fun _ ↦ ?_
  exact natCast_lt_prime_div_two_rat_iff hp

/-- At depth $0$, the classical finite multiple zeta value $\zeta_{\mathcal{A}}(\varnothing)$
equals $1$. -/
@[simp, grind =]
theorem finiteMultipleZeta_depth_zero (k : Fin 0 → ℕ) :
    finiteMultipleZeta k = 1 := by
  rw [finiteMultipleZeta_def, ← map_one mkKanekoZagier]
  congr 1
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_depth_zero (ZMod p.val) (p.val - 1) k

/-- At depth $0$, the level-two finite multiple zeta value $\zeta_{\mathcal{A}}^{(2)}(\varnothing)$
equals $1$. -/
@[simp, grind =]
theorem finiteMultipleZetaLevelTwo_depth_zero (k : Fin 0 → ℕ) :
    finiteMultipleZetaLevelTwo k = 1 := by
  rw [finiteMultipleZetaLevelTwo_def, ← map_one mkKanekoZagier]
  congr 1
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_depth_zero (ZMod p.val) ((p.val - 1) / 2) k

end FiniteMultipleZeta

section FiniteMultipleZetaEvaluation

private lemma sum_Icc_pred_prime_zmod_pow_inv_eq_zero {p k₀ : ℕ} [hp_fact : Fact p.Prime]
    (hk₀ : 1 ≤ k₀) (hpk : k₀ + 1 < p) :
    ∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p) ^ k₀)⁻¹ = 0 := by
  have hp : p.Prime := hp_fact.out
  have hsum_units :
      (∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p) ^ k₀)⁻¹) =
        ∑ u : (ZMod p)ˣ, (((u : ZMod p) ^ k₀)⁻¹) := by
    refine Finset.sum_bij (fun m hm ↦ Units.mk0 (m : ZMod p) ?_) ?_ ?_ ?_ ?_
    · intro hzero
      rw [ZMod.natCast_eq_zero_iff] at hzero
      have hm_le : m ≤ p - 1 := (Finset.mem_Icc.mp hm).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      exact absurd (Nat.le_of_dvd hm_pos hzero) (by omega)
    · intro _ _
      exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ heq
      have hval : (m₁ : ZMod p).val = (m₂ : ZMod p).val :=
        congr_arg ZMod.val (congr_arg Units.val heq)
      have hm₁_lt : m₁ < p := by have := (Finset.mem_Icc.mp hm₁).2; omega
      have hm₂_lt : m₂ < p := by have := (Finset.mem_Icc.mp hm₂).2; omega
      rwa [ZMod.val_natCast_of_lt hm₁_lt, ZMod.val_natCast_of_lt hm₂_lt] at hval
    · intro u _
      have hu_ne : (u : ZMod p).val ≠ 0 := by
        intro h0
        exact Units.ne_zero u ((ZMod.val_eq_zero (u : ZMod p)).mp h0)
      have hu_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
      refine ⟨(u : ZMod p).val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ext
      simp only [Units.val_mk0, ZMod.natCast_zmod_val]
    · intro _ _
      rfl
  rw [hsum_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne_one : g ^ k₀ ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ k₀ := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hord] at hdvd
    have hle : p - 1 ≤ k₀ := Nat.le_of_dvd hk₀ hdvd
    omega
  have hginv_ne_one : (((g : ZMod p) ^ k₀)⁻¹) ≠ 1 := by
    intro h1
    have hg_coe_pow : ((g : ZMod p) ^ k₀) = 1 := inv_eq_one.mp h1
    apply hgk_ne_one
    ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hg_coe_pow
  let S : ZMod p := ∑ u : (ZMod p)ˣ, (((u : ZMod p) ^ k₀)⁻¹)
  have hS_inv : S = (((g : ZMod p) ^ k₀)⁻¹) * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u ↦ ?_).symm
    simp only [Equiv.coe_mulLeft, Units.val_mul, mul_pow, mul_inv_rev]
    exact mul_comm _ _
  have hzero_mul : ((((g : ZMod p) ^ k₀)⁻¹) - 1) * S = 0 := by
    rw [sub_mul, one_mul, ← hS_inv, sub_self]
  exact (mul_eq_zero.mp hzero_mul).resolve_left (sub_ne_zero.mpr hginv_ne_one)

/-- For every prime $p$ and depth-$1$ multi-index $k : \mathrm{Fin}\, 1 \to \mathbb{N}$
satisfying $1 \le k(0)$ and $k(0) + 1 < p$, the truncated multiple harmonic sum
$H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(k)$ vanishes in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero {p : ℕ} [Fact p.Prime]
    (k : Fin 1 → ℕ) (hk : 1 ≤ k 0) (hpk : k 0 + 1 < p) :
    truncatedMultipleHarmonicSum (ZMod p) (p - 1) k = 0 := by
  rw [truncatedMultipleHarmonicSum_depth_one]
  exact sum_Icc_pred_prime_zmod_pow_inv_eq_zero hk hpk

/-- Kaneko--Zagier classical depth-one vanishing theorem: for every depth-$1$ index
$k : \mathrm{Fin}\, 1 \to \mathbb{N}$ with $k(0) \ge 1$, the finite multiple zeta value
$\zeta_{\mathcal{A}}(k_0)$ vanishes in $\mathcal{A}$. -/
theorem finiteMultipleZeta_depth_one_of_pos (k : Fin 1 → ℕ) (hk : 1 ≤ k 0) :
    finiteMultipleZeta k = 0 := by
  rw [finiteMultipleZeta_def]
  refine mkKanekoZagier_eq_zero_of_forall_gt (k 0 + 1) fun p hp ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero k hk hp

/-- At depth $1$ and weight $k(0) = 0$, the classical finite multiple zeta value evaluates to
$\zeta_{\mathcal{A}}(0) = -1$ in $\mathcal{A}$ (showing sharpness of $k(0) \ge 1$). -/
theorem finiteMultipleZeta_depth_one_zero (k : Fin 1 → ℕ) (hk : k 0 = 0) :
    finiteMultipleZeta k = -1 := by
  rw [finiteMultipleZeta_def, ← map_one mkKanekoZagier, ← map_neg mkKanekoZagier]
  congr 1
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  rw [truncatedMultipleHarmonicSum_depth_one, hk]
  have hp_pos : 1 ≤ p.val := p.property.pos
  simp only [pow_zero, inv_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one, Nat.cast_sub hp_pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
    Pi.neg_apply, Pi.one_apply]

/-- At depth $1$ and weight $k(0) = 0$, the level-two finite multiple zeta value satisfies
$2 \cdot \zeta_{\mathcal{A}}^{(2)}(0) = -1$ in $\mathcal{A}$. -/
theorem two_mul_finiteMultipleZetaLevelTwo_depth_one_zero (k : Fin 1 → ℕ) (hk : k 0 = 0) :
    2 * finiteMultipleZetaLevelTwo k = -1 := by
  rw [ofNat_kanekoZagierRing 2, finiteMultipleZetaLevelTwo_def, ← map_mul,
    ← map_one mkKanekoZagier, ← map_neg mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_odd_prime fun p hp_ne_two ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply]
  rw [truncatedMultipleHarmonicSum_depth_one, hk]
  simp only [pow_zero, inv_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    mul_one]
  have hodd : p.val % 2 = 1 := p.property.eq_two_or_odd.resolve_left hp_ne_two
  have heven : 2 * ((p.val - 1) / 2) = p.val - 1 := by omega
  have hp_pos : 1 ≤ p.val := p.property.pos
  calc
    (2 : ZMod p.val) * (((p.val - 1) / 2 : ℕ) : ZMod p.val) =
        ((2 * ((p.val - 1) / 2) : ℕ) : ZMod p.val) := by push_cast; ring
    _ = ((p.val - 1 : ℕ) : ZMod p.val) := by rw [heven]
    _ = -1 := by simp only [Nat.cast_sub hp_pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub]

/-- Nonvanishing witness for level-two finite multiple zeta values at weight $0$:
$\zeta_{\mathcal{A}}^{(2)}(0) \ne 0$ in $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwo_depth_one_zero_ne_zero (k : Fin 1 → ℕ) (hk : k 0 = 0) :
    finiteMultipleZetaLevelTwo k ≠ 0 := by
  intro hzero
  have h := two_mul_finiteMultipleZetaLevelTwo_depth_one_zero k hk
  rw [hzero, mul_zero] at h
  exact one_ne_zero (neg_eq_zero.mp h.symm)

/-- Odd-prime reduction principle for $\mathbb{Z}$-linear combinations of level-two finite multiple
zeta values: if a finite $\mathbb{Z}$-linear combination of truncated multiple harmonic sums at
$(p - 1) / 2$ vanishes in $\mathbb{Z}/p\mathbb{Z}$ for every odd prime $p$, then the corresponding
$\mathbb{Z}$-linear combination of $\zeta_{\mathcal{A}}^{(2)}$ vanishes in $\mathcal{A}$. -/
theorem sum_zsmul_finiteMultipleZetaLevelTwo_eq_zero_of_forall_odd_prime {α : Type*}
    (S : Finset α) (c : α → ℤ) {r : α → ℕ} (k : ∀ a, Fin (r a) → ℕ)
    (hodd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∑ a ∈ S, c a • truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) (k a) = 0) :
    ∑ a ∈ S, c a • finiteMultipleZetaLevelTwo (k a) = 0 := by
  have hsum :
      (∑ a ∈ S, c a • finiteMultipleZetaLevelTwo (k a)) =
        mkKanekoZagier fun p ↦
          let : Fact p.val.Prime := ⟨p.property⟩
          ∑ a ∈ S, c a • truncatedMultipleHarmonicSum (ZMod p.val) ((p.val - 1) / 2) (k a) := by
    have hfn :
        (fun p : Nat.Primes ↦
          let : Fact p.val.Prime := ⟨p.property⟩
          ∑ a ∈ S, c a • truncatedMultipleHarmonicSum (ZMod p.val) ((p.val - 1) / 2) (k a)) =
        ∑ a ∈ S, c a • fun p : Nat.Primes ↦
          let : Fact p.val.Prime := ⟨p.property⟩
          truncatedMultipleHarmonicSum (ZMod p.val) ((p.val - 1) / 2) (k a) := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply]
    rw [hfn, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_zsmul, finiteMultipleZetaLevelTwo_def]
  rw [hsum]
  exact mkKanekoZagier_eq_zero_of_forall_odd_prime fun p hp ↦ @hodd p.val ⟨p.property⟩ hp

end FiniteMultipleZetaEvaluation

end MultipleZeta
