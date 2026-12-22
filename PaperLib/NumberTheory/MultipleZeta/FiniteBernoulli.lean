module

public import PaperLib.NumberTheory.MultipleZeta.FiniteMultipleZeta
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Finite Bernoulli Zeta Values and Multiple Harmonic Sum Congruences

This module develops two-sided interval truncated multiple harmonic sums
$\zeta_{M,N}^{(K)}(k_1, \dots, k_r) = \sum_{M < n_1 < \dots < n_r < N}
\prod_{j=1}^r ((n_j : K)^{k_j})^{-1}$ over arbitrary semifields $K$, their list-indexed
bridges to `MultipleZeta.truncatedMultipleHarmonicSum` and `MultipleZeta.finiteMultipleZeta`,
their middle-factor concatenation identity and elementary symmetric polynomial generating
product, Kummer's prime-power sum congruence for Bernoulli numbers modulo $p$, the finite
Riemann zeta analogue $Z_{\mathcal{A}}(n) \in \mathcal{A}$ (`MultipleZeta.bernoulliKanekoZagier`),
Kaneko's depth-two finite multiple zeta identity $\zeta_{\mathcal{A}}(1, n - 1) =
n Z_{\mathcal{A}}(n)$, and the Hessami Pilehrood--Tauraso congruence
$\zeta_{0,p}^{(\mathbb{Z}/p\mathbb{Z})}(\{1\}^{n-2}, 2) = (B_{p-n} : \mathbb{Z}/p\mathbb{Z})$.

## Main declarations

- `MultipleZeta.intervalMultipleHarmonicSum`: two-sided interval truncated multiple harmonic sum
  $\zeta_{M,N}^{(K)}(k_1, \dots, k_r)$ over $M < n_1 < \dots < n_r < N$ in a semifield $K$.
- `MultipleZeta.truncatedMultipleHarmonicList`: list-indexed truncated multiple harmonic sum
  $H_M^{(K)}(k_1, \dots, k_r)$ over $1 \le n_1 < \dots < n_r \le M$.
- `MultipleZeta.finiteMultipleZetaList`: list-indexed classical finite multiple zeta value
  $\zeta_{\mathcal{A}}(k_1, \dots, k_r) \in \mathcal{A}$.
- `MultipleZeta.intervalMultipleHarmonicSum_append_cons`: middle-factor split identity for
  $\zeta_{M,N}^{(K)}(u \mathbin{+\!\!+} a :: v)$.
- `MultipleZeta.prod_one_add_inv_mul_X_Ioo`: elementary symmetric polynomial expansion of
  $\prod_{M < j < N} (1 + j^{-1} X)$ in terms of $\zeta_{M,N}^{(K)}(\{1\}^r)$.
- `MultipleZeta.not_dvd_den_bernoulli_of_lt`: denominator guard $\neg (p \mid \mathrm{den}(B_m))$
  for a prime $p$ and $m < p - 1$.
- `MultipleZeta.dvd_sum_Icc_pow_of_lt`, `MultipleZeta.sum_Icc_pow_div_prime_cast_zmod`: Kummer's
  power-sum divisibility and congruence $(\sum_{k=1}^{p-1} k^m) / p \equiv B_m \pmod p$.
- `MultipleZeta.bernoulliKanekoZagier`: the finite Riemann zeta analogue
  $Z_{\mathcal{A}}(n) = (B_{p-n} / n \bmod p)_p \in \mathcal{A}$, with even-index vanishing
  `MultipleZeta.bernoulliKanekoZagier_two_mul`.
- `MultipleZeta.truncatedMultipleHarmonicSum_zmod_one_sub_one`,
  `MultipleZeta.finiteMultipleZeta_one_sub_one`: Kaneko's depth-two congruence
  $H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(1, n - 1) = B_{p-n}$ and identity
  $\zeta_{\mathcal{A}}(1, n - 1) = n Z_{\mathcal{A}}(n)$.
- `MultipleZeta.intervalMultipleHarmonicSum_zmod_replicate_one_append_two`: Hessami
  Pilehrood--Tauraso congruence $\zeta_{0,p}^{(\mathbb{Z}/p\mathbb{Z})}(\{1\}^{n-2}, 2) =
  (B_{p-n} : \mathbb{Z}/p\mathbb{Z})$ for $2 \le n$ and $n + 1 < p$.

## References

* Roudy El Haddad, *Multiple Sums and Partition Identities*, arXiv:2102.00821 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

section IntervalMultipleHarmonicSum

private lemma Ioo_zero_eq_Icc_one_sub_one (N : ℕ) :
    Finset.Ioo 0 N = Finset.Icc 1 (N - 1) := by
  ext x; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega

private lemma Ioo_succ_of_lt {M N : ℕ} (hMN : M < N) :
    Finset.Ioo M (N + 1) = insert N (Finset.Ioo M N) := by
  ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega

private lemma Ioo_eq_empty_of_le_succ {M N : ℕ} (hMN : N ≤ M + 1) :
    Finset.Ioo M N = ∅ := by
  ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega

/-- Given a semifield $K$, endpoints $M, N \in \mathbb{N}$, and a list of exponents
$k = [k_1, \dots, k_r]$, `intervalMultipleHarmonicSum K M N k` is the two-sided interval
truncated multiple harmonic sum
$\zeta_{M,N}^{(K)}(k_1, \dots, k_r) = \sum_{M < n_1 < \dots < n_r < N}
  \prod_{j=1}^r ((n_j : K)^{k_j})^{-1},$
with $\zeta_{M,N}^{(K)}([]) = 1$. -/
def intervalMultipleHarmonicSum (K : Type*) [Semifield K] (M N : ℕ) (k : List ℕ) : K :=
  ∑ s ∈ (Finset.powersetCard k.length (Finset.Ioo M N)).attach,
    ∏ j : Fin k.length,
      (((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^ k[j.val])⁻¹

/-- Explicit subset-sum definition of `intervalMultipleHarmonicSum K M N k`. -/
lemma intervalMultipleHarmonicSum_def (K : Type*) [Semifield K] (M N : ℕ) (k : List ℕ) :
    intervalMultipleHarmonicSum K M N k =
      ∑ s ∈ (Finset.powersetCard k.length (Finset.Ioo M N)).attach,
        ∏ j : Fin k.length,
          (((s.val.orderEmbOfFin
              (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^ k[j.val])⁻¹ :=
  rfl

/-- At the empty index list `[]`, `intervalMultipleHarmonicSum K M N []` equals $1$. -/
@[simp, grind =]
theorem intervalMultipleHarmonicSum_nil (K : Type*) [Semifield K] (M N : ℕ) :
    intervalMultipleHarmonicSum K M N [] = 1 := by
  simp only [intervalMultipleHarmonicSum_def, List.length_nil, Finset.univ_eq_empty,
    Finset.prod_empty, Finset.sum_const, Finset.card_attach, Finset.powersetCard_zero,
    Finset.card_singleton, one_smul]

/-- When the open interval $(M, N)$ contains fewer than `k.length` integers,
`intervalMultipleHarmonicSum K M N k` vanishes. -/
theorem intervalMultipleHarmonicSum_of_card_lt (K : Type*) [Semifield K] {M N : ℕ} {k : List ℕ}
    (h : (Finset.Ioo M N).card < k.length) :
    intervalMultipleHarmonicSum K M N k = 0 := by
  rw [intervalMultipleHarmonicSum_def]
  have hemp : Finset.powersetCard k.length (Finset.Ioo M N) = ∅ :=
    Finset.powersetCard_eq_empty.mpr h
  exact Finset.sum_eq_zero fun s _ ↦
    False.elim (by simpa only [hemp, Finset.notMem_empty] using s.property)

/-- When $N \le M + 1$ and $k$ is nonempty, the open interval $(M, N)$ is empty, so
`intervalMultipleHarmonicSum K M N k` vanishes. -/
theorem intervalMultipleHarmonicSum_eq_zero_of_le_succ (K : Type*) [Semifield K] {M N : ℕ}
    {k : List ℕ} (hMN : N ≤ M + 1) (hk : k ≠ []) :
    intervalMultipleHarmonicSum K M N k = 0 := by
  apply intervalMultipleHarmonicSum_of_card_lt
  rw [Ioo_eq_empty_of_le_succ hMN, Finset.card_empty]
  exact List.length_pos_iff.mpr hk

private lemma orderEmbOfFin_insert_gt_Ioo {t : Finset ℕ} {r M N : ℕ} (ht : t ⊆ Finset.Ioo M N)
    (hcard : t.card = r) (hnotMem : N ∉ t) :
    (↑((insert N t).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem hnotMem, hcard])) :
      Fin (r + 1) → ℕ) =
      Fin.snoc (t.orderEmbOfFin hcard) N := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun x ↦ ?_) (fun i j hij ↦ ?_)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) x <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert, Finset.orderEmbOfFin_mem,
        true_or, or_true]
  · induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
          (Finset.mem_Ioo.mp (ht (Finset.orderEmbOfFin_mem t hcard i₀))).2
      | cast j₀ =>
        simpa only [Fin.snoc_castSucc] using
          (t.orderEmbOfFin hcard).strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Upper-endpoint step recurrence for `intervalMultipleHarmonicSum` on $k \mathbin{+\!\!+} [a]$
when $M < N$:
$\zeta_{M, N+1}^{(K)}(k \mathbin{+\!\!+} [a]) = \zeta_{M, N}^{(K)}(k \mathbin{+\!\!+} [a]) +
  \zeta_{M, N}^{(K)}(k) \cdot ((N : K)^a)^{-1}$. -/
@[simp, grind =]
theorem intervalMultipleHarmonicSum_succ_append_singleton (K : Type*) [Semifield K] {M N : ℕ}
    (hMN : M < N) (k : List ℕ) (a : ℕ) :
    intervalMultipleHarmonicSum K M (N + 1) (k ++ [a]) =
      intervalMultipleHarmonicSum K M N (k ++ [a]) +
        intervalMultipleHarmonicSum K M N k * ((N : K) ^ a)⁻¹ := by
  have hnotMem : N ∉ Finset.Ioo M N := by simp
  let r := k.length
  have hlen : (k ++ [a]).length = r + 1 := by simp [r]
  have hpow : Finset.powersetCard (k ++ [a]).length (Finset.Ioo M (N + 1)) =
      Finset.powersetCard (k ++ [a]).length (Finset.Ioo M N) ∪
        (Finset.powersetCard r (Finset.Ioo M N)).image (insert N) := by
    rw [hlen, Ioo_succ_of_lt hMN, Finset.powersetCard_succ_insert hnotMem r]
  have hdisj : Disjoint (Finset.powersetCard (k ++ [a]).length (Finset.Ioo M N))
      ((Finset.powersetCard r (Finset.Ioo M N)).image (insert N)) := by
    rw [Finset.disjoint_left]
    rintro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact hnotMem ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self _ _))
  rw [intervalMultipleHarmonicSum_def, intervalMultipleHarmonicSum_def,
    intervalMultipleHarmonicSum_def]
  let g : Finset ℕ → K := fun s ↦
    if hs : s.card = (k ++ [a]).length then
      ∏ j : Fin (k ++ [a]).length, (((s.orderEmbOfFin hs j : ℕ) : K) ^ (k ++ [a])[j.val])⁻¹
    else 0
  have hattach_eq : ∀ I : Finset ℕ,
      (∑ s ∈ (Finset.powersetCard (k ++ [a]).length I).attach,
        ∏ j : Fin (k ++ [a]).length,
          (((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 j : ℕ) : K) ^
            (k ++ [a])[j.val])⁻¹) =
        ∑ s ∈ Finset.powersetCard (k ++ [a]).length I, g s := fun I ↦ by
    rw [← Finset.sum_attach (Finset.powersetCard (k ++ [a]).length I) g]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [g, (Finset.mem_powersetCard.mp s.property).2, dite_true]
  rw [hattach_eq, hattach_eq, hpow, Finset.sum_union hdisj, Finset.sum_mul]
  congr 1
  have hinj : Set.InjOn (insert N) (Finset.powersetCard r (Finset.Ioo M N) : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hn₁ : N ∉ t₁ := fun h ↦ hnotMem ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hn₂ : N ∉ t₂ := fun h ↦ hnotMem ((Finset.mem_powersetCard.mp ht₂).1 h)
    simpa only [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using
      congr_arg (Finset.erase · N) heq
  rw [Finset.sum_image hinj,
    ← Finset.sum_attach (Finset.powersetCard r (Finset.Ioo M N)) (fun t ↦ g (insert N t))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht_sub : t.val ⊆ Finset.Ioo M N := (Finset.mem_powersetCard.mp t.property).1
  have ht_card : t.val.card = r := (Finset.mem_powersetCard.mp t.property).2
  have ht_notMem : N ∉ t.val := fun h ↦ hnotMem (ht_sub h)
  have hins_card : (insert N t.val).card = (k ++ [a]).length := by
    rw [Finset.card_insert_of_notMem ht_notMem, ht_card, hlen]
  simp only [g, hins_card, dite_true]
  let e : Fin (r + 1) ≃ Fin (k ++ [a]).length := finCongr hlen.symm
  rw [← e.prod_comp, Fin.prod_univ_castSucc]
  have hins_r : (insert N t.val).card = r + 1 := hlen ▸ hins_card
  have hemb := orderEmbOfFin_insert_gt_Ioo ht_sub ht_card ht_notMem
  have horder_eq : ∀ j : Fin (r + 1),
      (insert N t.val).orderEmbOfFin hins_card (e j) = (insert N t.val).orderEmbOfFin hins_r j := by
    intro j
    have he_mono : StrictMono e := fun _ _ h ↦ h
    exact congr_fun (Finset.orderEmbOfFin_unique hins_r
      (fun x ↦ Finset.orderEmbOfFin_mem (insert N t.val) hins_card (e x))
      (((insert N t.val).orderEmbOfFin hins_card).strictMono.comp he_mono)) j
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hemb_i : (insert N t.val).orderEmbOfFin hins_card (e i.castSucc) =
        t.val.orderEmbOfFin ht_card i := by
      rw [horder_eq i.castSucc]
      simpa only [Fin.snoc_castSucc] using congr_fun hemb i.castSucc
    have hget : (k ++ [a])[(e i.castSucc).val] = k[i.val] := List.getElem_append_left i.isLt
    rw [hemb_i, hget]
  · have hemb_last : (insert N t.val).orderEmbOfFin hins_card (e (Fin.last r)) = N := by
      rw [horder_eq (Fin.last r)]
      simpa only [Fin.snoc_last] using congr_fun hemb (Fin.last r)
    have hget_last : (k ++ [a])[(e (Fin.last r)).val] = a := by
      change (k ++ [a])[k.length] = a
      simp only [List.getElem_append_right (le_refl k.length), Nat.sub_self, List.getElem_cons_zero]
    rw [hemb_last, hget_last]

/-- At singleton index `[a]`, `intervalMultipleHarmonicSum K M N [a]` equals the single sum
$\sum_{n \in (M, N)} ((n : K)^a)^{-1}$. -/
@[simp, grind =]
theorem intervalMultipleHarmonicSum_singleton (K : Type*) [Semifield K] (M N a : ℕ) :
    intervalMultipleHarmonicSum K M N [a] = ∑ n ∈ Finset.Ioo M N, ((n : K) ^ a)⁻¹ := by
  induction N with
  | zero =>
    rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.zero_le _) (List.cons_ne_nil a [])]
    simp
  | succ N ih =>
    rcases le_or_gt N M with hle | hlt
    · rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.succ_le_succ hle)
        (List.cons_ne_nil a []), Ioo_eq_empty_of_le_succ (Nat.succ_le_succ hle), Finset.sum_empty]
    · have hsing : ([a] : List ℕ) = [] ++ [a] := rfl
      rw [hsing, intervalMultipleHarmonicSum_succ_append_singleton K hlt [] a, ← hsing, ih,
        intervalMultipleHarmonicSum_nil, one_mul, Ioo_succ_of_lt hlt,
        Finset.sum_insert (by simp), add_comm]

/-- Compatibility of `intervalMultipleHarmonicSum` with any ring homomorphism between
semifields. -/
theorem map_intervalMultipleHarmonicSum {K L : Type*} [Semifield K] [Semifield L]
    (φ : K →+* L) (M N : ℕ) (k : List ℕ) :
    φ (intervalMultipleHarmonicSum K M N k) = intervalMultipleHarmonicSum L M N k := by
  simp only [intervalMultipleHarmonicSum_def, map_sum, map_prod, map_inv₀, map_pow, map_natCast]

/-- Bridge between `intervalMultipleHarmonicSum` on $(0, M + 1)$ and
`truncatedMultipleHarmonicSum` up to $M$. -/
theorem intervalMultipleHarmonicSum_zero_succ (K : Type*) [Semifield K] (M : ℕ) (k : List ℕ) :
    intervalMultipleHarmonicSum K 0 (M + 1) k = truncatedMultipleHarmonicSum K M k.get := by
  rw [intervalMultipleHarmonicSum_def, truncatedMultipleHarmonicSum_def,
    Ioo_zero_eq_Icc_one_sub_one, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun j _ ↦ by simp

/-- List-indexed truncated multiple harmonic sum $H_M^{(K)}(k_1, \dots, k_r)$ over
$1 \le n_1 < \dots < n_r \le M$ in a semifield $K$, defined as
`truncatedMultipleHarmonicSum K M k.get`. -/
def truncatedMultipleHarmonicList (K : Type*) [Semifield K] (M : ℕ) (k : List ℕ) : K :=
  truncatedMultipleHarmonicSum K M k.get

/-- Definitional expansion of `truncatedMultipleHarmonicList` via
`truncatedMultipleHarmonicSum`. -/
lemma truncatedMultipleHarmonicList_def (K : Type*) [Semifield K] (M : ℕ) (k : List ℕ) :
    truncatedMultipleHarmonicList K M k = truncatedMultipleHarmonicSum K M k.get :=
  rfl

/-- `truncatedMultipleHarmonicList K M k` coincides with
`intervalMultipleHarmonicSum K 0 (M + 1) k`. -/
theorem truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum (K : Type*) [Semifield K]
    (M : ℕ) (k : List ℕ) :
    truncatedMultipleHarmonicList K M k = intervalMultipleHarmonicSum K 0 (M + 1) k :=
  (intervalMultipleHarmonicSum_zero_succ K M k).symm

/-- At the empty index list `[]`, `truncatedMultipleHarmonicList K M []` equals $1$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicList_nil (K : Type*) [Semifield K] (M : ℕ) :
    truncatedMultipleHarmonicList K M [] = 1 :=
  truncatedMultipleHarmonicSum_depth_zero K M [].get

/-- At singleton index `[a]`, `truncatedMultipleHarmonicList K M [a]` equals
$\sum_{m=1}^M ((m : K)^a)^{-1}$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicList_singleton (K : Type*) [Semifield K] (M a : ℕ) :
    truncatedMultipleHarmonicList K M [a] = ∑ m ∈ Finset.Icc 1 M, ((m : K) ^ a)⁻¹ :=
  truncatedMultipleHarmonicSum_depth_one K M [a].get

/-- Upper-endpoint step recurrence for `truncatedMultipleHarmonicList` on
$k \mathbin{+\!\!+} [a]$. -/
@[simp, grind =]
theorem truncatedMultipleHarmonicList_succ_append_singleton (K : Type*) [Semifield K] (M : ℕ)
    (k : List ℕ) (a : ℕ) :
    truncatedMultipleHarmonicList K (M + 1) (k ++ [a]) =
      truncatedMultipleHarmonicList K M (k ++ [a]) +
        truncatedMultipleHarmonicList K M k * ((M + 1 : K) ^ a)⁻¹ := by
  rw [truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum,
    truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum,
    truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum,
    intervalMultipleHarmonicSum_succ_append_singleton K (Nat.succ_pos M) k a, Nat.cast_succ]

/-- List-indexed classical finite multiple zeta value
$\zeta_{\mathcal{A}}(k_1, \dots, k_r) \in \mathcal{A}$, defined as `finiteMultipleZeta k.get`. -/
def finiteMultipleZetaList (k : List ℕ) : KanekoZagierRing :=
  finiteMultipleZeta k.get

/-- Definitional expansion of `finiteMultipleZetaList k` as `finiteMultipleZeta k.get`. -/
lemma finiteMultipleZetaList_def (k : List ℕ) :
    finiteMultipleZetaList k = finiteMultipleZeta k.get :=
  rfl

/-- Primewise representation of `finiteMultipleZetaList k` via `intervalMultipleHarmonicSum` on
$(0, p)$. -/
theorem finiteMultipleZetaList_eq_mkKanekoZagier (k : List ℕ) :
    finiteMultipleZetaList k =
      mkKanekoZagier fun p ↦
        let : Fact p.val.Prime := ⟨p.property⟩
        intervalMultipleHarmonicSum (ZMod p.val) 0 p.val k := by
  rw [finiteMultipleZetaList_def, finiteMultipleZeta_def]
  apply congr_arg mkKanekoZagier
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  rw [← intervalMultipleHarmonicSum_zero_succ (ZMod p.val) (p.val -
      1) k, Nat.sub_add_cancel p.property.pos]

/-- At the empty list `[]`, `finiteMultipleZetaList []` equals $1$. -/
@[simp, grind =]
theorem finiteMultipleZetaList_nil : finiteMultipleZetaList [] = 1 :=
  finiteMultipleZeta_depth_zero [].get

/-- At a singleton list `[a]`, `finiteMultipleZetaList [a]` coincides with
`finiteMultipleZeta ![a]`. -/
@[simp, grind =]
theorem finiteMultipleZetaList_singleton (a : ℕ) :
    finiteMultipleZetaList [a] = finiteMultipleZeta ![a] := by
  rw [finiteMultipleZetaList_def]; congr 1; ext i; fin_cases i; rfl

/-- At a two-element list `[a, b]`, `finiteMultipleZetaList [a, b]` coincides with
`finiteMultipleZeta ![a, b]`. -/
@[simp, grind =]
theorem finiteMultipleZetaList_pair (a b : ℕ) :
    finiteMultipleZetaList [a, b] = finiteMultipleZeta ![a, b] := by
  rw [finiteMultipleZetaList_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Middle-factor concatenation split identity for `intervalMultipleHarmonicSum`: for $M \le N$,
$u, v : \mathrm{List}\,\mathbb{N}$, and $a \in \mathbb{N}$,
$\zeta_{M,N}^{(K)}(u \mathbin{+\!\!+} a :: v) = \sum_{n \in (M, N)}
  \zeta_{M,n}^{(K)}(u) \cdot ((n : K)^a)^{-1} \cdot \zeta_{n,N}^{(K)}(v)$. -/
theorem intervalMultipleHarmonicSum_append_cons (K : Type*) [Semifield K] {M N : ℕ} (hMN : M ≤ N)
    (u : List ℕ) (a : ℕ) (v : List ℕ) :
    intervalMultipleHarmonicSum K M N (u ++ a :: v) =
      ∑ n ∈ Finset.Ioo M N,
        intervalMultipleHarmonicSum K M n u * ((n : K) ^ a)⁻¹ *
          intervalMultipleHarmonicSum K n N v := by
  induction v using List.reverseRecOn generalizing N with
  | nil =>
    induction N with
    | zero =>
      rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.zero_le _) (by simp)]; simp
    | succ N ihN =>
      rcases le_or_gt N M with hle | hlt
      · rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.succ_le_succ hle) (by simp),
          Ioo_eq_empty_of_le_succ (Nat.succ_le_succ hle), Finset.sum_empty]
      · rw [show u ++ [a] = u ++ [a] from rfl,
          intervalMultipleHarmonicSum_succ_append_singleton K hlt u a, ihN hlt.le,
          Ioo_succ_of_lt hlt, Finset.sum_insert (by simp), add_comm]
        simp only [intervalMultipleHarmonicSum_nil, mul_one]
  | append_singleton v b ihv =>
    induction N with
    | zero =>
      rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.zero_le _) (by simp)]; simp
    | succ N ihN =>
      rcases le_or_gt N M with hle | hlt
      · rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.succ_le_succ hle) (by simp),
          Ioo_eq_empty_of_le_succ (Nat.succ_le_succ hle), Finset.sum_empty]
      · have hlist : u ++ a :: (v ++ [b]) = (u ++ a :: v) ++ [b] := by simp
        rw [hlist, intervalMultipleHarmonicSum_succ_append_singleton K hlt (u ++ a :: v) b,
          ← hlist, ihN hlt.le, ihv hlt.le, Finset.sum_mul, Ioo_succ_of_lt hlt,
          Finset.sum_insert (by simp),
          intervalMultipleHarmonicSum_eq_zero_of_le_succ K (le_refl (N + 1)) (by simp),
          mul_zero, zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [intervalMultipleHarmonicSum_succ_append_singleton K (Finset.mem_Ioo.mp hn).2 v b,
          mul_add]
        simp only [mul_assoc]

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Elementary symmetric polynomial generating product for `intervalMultipleHarmonicSum` on
repeated unit indices $\{1\}^r$ over any field $K$ in terms of `(Finset.Ioo M N).card + 1`:
$\prod_{j \in (M, N)} (1 + j^{-1} X) = \sum_{r=0}^{\#(M, N)}
  \zeta_{M,N}^{(K)}(\{1\}^r) X^r$. -/
theorem prod_one_add_inv_mul_X_Ioo_card (K : Type*) [Field K] (M N : ℕ) :
    ∏ j ∈ Finset.Ioo M N, (1 + Polynomial.C ((j : K)⁻¹) * Polynomial.X) =
      ∑ r ∈ Finset.range ((Finset.Ioo M N).card + 1),
        Polynomial.C (intervalMultipleHarmonicSum K M N (List.replicate r 1)) *
          Polynomial.X ^ r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases le_or_gt N M with hle | hlt
    · simp [Ioo_eq_empty_of_le_succ (Nat.succ_le_succ hle)]
    · have hnotMem : N ∉ Finset.Ioo M N := by simp
      let c := (Finset.Ioo M N).card
      rw [Ioo_succ_of_lt hlt, Finset.prod_insert hnotMem, ih,
        show (Finset.Ioo M N).card = c from rfl,
        show (insert N (Finset.Ioo M N)).card = c + 1 from Finset.card_insert_of_notMem hnotMem,
        add_mul, one_mul, Finset.mul_sum]
      have hcoeff : ∀ (d : ℕ) (f : ℕ → K) (m : ℕ),
          (∑ r ∈ Finset.range d, Polynomial.C (f r) * Polynomial.X ^ r).coeff m =
            if m < d then f m else 0 := fun d f m ↦ by
        rw [coeff_finset_sum]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range]
      have hshift :
          (∑ x ∈ Finset.range (c + 1), Polynomial.C ((N : K)⁻¹) * Polynomial.X *
            (Polynomial.C (intervalMultipleHarmonicSum K M N (List.replicate x 1)) *
              Polynomial.X ^ x)) =
          Polynomial.X * ∑ x ∈ Finset.range (c + 1),
            Polynomial.C (intervalMultipleHarmonicSum K M N (List.replicate x 1) * ((N : K)⁻¹)) *
              Polynomial.X ^ x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Polynomial.C_mul]; ring
      rw [hshift]
      ext m
      rw [Polynomial.coeff_add, hcoeff, hcoeff]
      rcases m with _ | m
      · simp
      · rw [Polynomial.coeff_X_mul, hcoeff]
        by_cases hm : m < c + 1
        · rw [ite_eq_left hm, ite_eq_left (Nat.succ_lt_succ hm), List.replicate_succ',
            intervalMultipleHarmonicSum_succ_append_singleton K hlt (List.replicate m 1) 1, pow_one]
          by_cases hm' : m + 1 < c + 1
          · rw [ite_eq_left hm']
          · rw [ite_eq_right hm']
            have hcard_lt : (Finset.Ioo M N).card < (List.replicate m 1 ++ [1]).length := by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega
            rw [intervalMultipleHarmonicSum_of_card_lt K hcard_lt, zero_add]
        · rw [ite_eq_right (by omega : ¬ m + 1 < c + 1), ite_eq_right hm,
            ite_eq_right (by omega : ¬ m + 1 < c + 1 + 1), add_zero]

/-- Elementary symmetric polynomial generating product for `intervalMultipleHarmonicSum` on
repeated unit indices $\{1\}^r$ over any field $K$ when $M < N$:
$\prod_{j \in (M, N)} (1 + j^{-1} X) = \sum_{r=0}^{N - M - 1}
  \zeta_{M,N}^{(K)}(\{1\}^r) X^r$. -/
theorem prod_one_add_inv_mul_X_Ioo (K : Type*) [Field K] {M N : ℕ} (hMN : M < N) :
    ∏ j ∈ Finset.Ioo M N, (1 + Polynomial.C ((j : K)⁻¹) * Polynomial.X) =
      ∑ r ∈ Finset.range (N - M),
        Polynomial.C (intervalMultipleHarmonicSum K M N (List.replicate r 1)) *
          Polynomial.X ^ r := by
  rw [prod_one_add_inv_mul_X_Ioo_card K M N, show (Finset.Ioo M N).card + 1 = N - M by
    rw [Nat.card_Ioo]; omega]

end IntervalMultipleHarmonicSum

section BernoulliPowerSumCongruence

private lemma natCast_zmod_ne_zero_of_pos_of_lt {p m : ℕ} [Fact p.Prime] (hm0 : 0 < m)
    (hmp : m < p) : (m : ZMod p) ≠ 0 :=
  fun h ↦ absurd (Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff _ _).mp h)) (not_le_of_gt hmp)

private noncomputable def pIntegralSubring (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb hdvd :=
    ((Fact.out : p.Prime).dvd_mul.mp (dvd_trans hdvd (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa only [Set.mem_ofPred_eq, Rat.den_one] using (Fact.out : p.Prime).not_dvd_one
  add_mem' {a b} ha hb hdvd :=
    ((Fact.out : p.Prime).dvd_mul.mp (dvd_trans hdvd (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, Rat.den_zero] using (Fact.out : p.Prime).not_dvd_one
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, Rat.neg_den] using ha

private noncomputable def pIntegralToZModHom (p : ℕ) [Fact p.Prime] :
    pIntegralSubring p →+* ZMod p where
  toFun x := (x.val : ZMod p)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    have hx : (x.val.den : ZMod p) ≠ 0 := fun h ↦ x.property ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hy : (y.val.den : ZMod p) ≠ 0 := fun h ↦ y.property ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hxy : ((x.val + y.val).den : ZMod p) ≠ 0 :=
      fun h ↦ (pIntegralSubring p).add_mem x.property y.property
          ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hQ : (((x.val + y.val).num : ℚ) * x.val.den * y.val.den) =
        ((x.val.num * (y.val.den : ℤ) + y.val.num * (x.val.den : ℤ)) : ℚ) * (x.val +
            y.val).den := by
      have hsum : ((x.val + y.val).num : ℚ) / (x.val + y.val).den =
          (x.val.num : ℚ) / x.val.den + (y.val.num : ℚ) / y.val.den := by
        rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
      have hxQ : (x.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.den_nz
      have hyQ : (y.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.val.den_nz
      have hxyQ : ((x.val + y.val).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x.val + y.val).den_nz
      push_cast; field_simp [hxQ, hyQ, hxyQ] at hsum ⊢; linarith
    have hZ : (x.val + y.val).num * (x.val.den : ℤ) * y.val.den =
        (x.val.num * y.val.den + y.val.num * x.val.den) * (x.val + y.val).den := by
            exact_mod_cast hQ
    have hmod := congr_arg (Int.cast : ℤ → ZMod p) hZ
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hmod
    rw [Rat.cast_def, Rat.cast_def, Rat.cast_def]
    field_simp [hx, hy, hxy]; linear_combination hmod
  map_mul' x y := by
    have hx : (x.val.den : ZMod p) ≠ 0 := fun h ↦ x.property ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hy : (y.val.den : ZMod p) ≠ 0 := fun h ↦ y.property ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hxy : ((x.val * y.val).den : ZMod p) ≠ 0 :=
      fun h ↦ (pIntegralSubring p).mul_mem x.property y.property
          ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hQ : (((x.val * y.val).num : ℚ) * x.val.den * y.val.den) =
        ((x.val.num * y.val.num) : ℚ) * (x.val * y.val).den := by
      have hprod : ((x.val * y.val).num : ℚ) / (x.val * y.val).den =
          ((x.val.num : ℚ) / x.val.den) * ((y.val.num : ℚ) / y.val.den) := by
        rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
      have hxQ : (x.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.den_nz
      have hyQ : (y.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.val.den_nz
      have hxyQ : ((x.val * y.val).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x.val * y.val).den_nz
      field_simp [hxQ, hyQ, hxyQ] at hprod ⊢; linarith
    have hZ : (x.val * y.val).num * (x.val.den : ℤ) * y.val.den =
        (x.val.num * y.val.num) * (x.val * y.val).den := by exact_mod_cast hQ
    have hmod := congr_arg (Int.cast : ℤ → ZMod p) hZ
    simp only [Int.cast_mul, Int.cast_natCast] at hmod
    rw [Rat.cast_def, Rat.cast_def, Rat.cast_def]
    field_simp [hx, hy, hxy]; linear_combination hmod

private lemma pIntegralToZModHom_apply {p : ℕ} [Fact p.Prime] (x : pIntegralSubring p) :
    pIntegralToZModHom p x = (x.val : ZMod p) :=
  rfl

private lemma pIntegralToZModHom_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ∈ pIntegralSubring p) :
    ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  have hmem : (∑ i ∈ s, f i) ∈ pIntegralSubring p := (pIntegralSubring p).sum_mem hf
  have hsub : (⟨∑ i ∈ s, f i, hmem⟩ : pIntegralSubring p) =
      ∑ i ∈ s.attach, ⟨f i.val, hf i.val i.property⟩ := by
    apply Subtype.ext
    change ∑ i ∈ s, f i =
        (pIntegralSubring p).subtype (∑ i ∈ s.attach, ⟨f i.val, hf i.val i.property⟩)
    rw [map_sum]; exact (Finset.sum_attach s f).symm
  have h := congr_arg (pIntegralToZModHom p) hsub
  rw [map_sum] at h
  simpa only [pIntegralToZModHom_apply, Finset.sum_attach s (fun i ↦ (f i : ZMod p))] using h

private lemma mem_pIntegralSubring_of_den_lt {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ}
    (hb0 : 0 < b) (hbp : b < p) : ((a : ℚ) / (b : ℚ)) ∈ pIntegralSubring p := by
  intro hdvd
  have hdiv_eq : ((a : ℚ) / (b : ℚ)) = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
  have hden_dvd : ((a : ℚ) / (b : ℚ)).den ∣ b := by
    rw [hdiv_eq]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a (b : ℤ))
  exact absurd (Nat.le_of_dvd hb0 (dvd_trans hdvd hden_dvd)) (not_le_of_gt hbp)

private lemma ratCast_zmod_div_natCast {p : ℕ} [Fact p.Prime] (a : ℤ) {b : ℕ}
    (hb0 : 0 < b) (hbp : b < p) :
    (((a : ℚ) / (b : ℚ) : ℚ) : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hmem : q ∈ pIntegralSubring p := mem_pIntegralSubring_of_den_lt hb0 hbp
  have hqden : (q.den : ZMod p) ≠ 0 := fun h ↦ hmem ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hb_ne : (b : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hb0 hbp
  have hQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h2 : (q.num : ℚ) / q.den = (a : ℚ) / b := Rat.num_div_den q
    have hqQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
    field_simp [hqQ, hbQ] at h2; linarith
  have hZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hQ
  have hmod := congr_arg (Int.cast : ℤ → ZMod p) hZ
  simp only [Int.cast_mul, Int.cast_natCast] at hmod
  change (q : ZMod p) = (a : ZMod p) / (b : ZMod p)
  rw [Rat.cast_def]; field_simp [hqden, hb_ne]; linear_combination hmod

private lemma sum_Icc_zmod_pow_eq_zero {p m : ℕ} [hp_fact : Fact p.Prime] (hm : 1 ≤ m)
    (hmp : m + 1 < p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p) ^ m = 0 := by
  have hp : p.Prime := hp_fact.out
  have hbij : (∑ x : ZMod p, x ^ m) = ∑ k ∈ Finset.range p, (k : ZMod p) ^ m :=
    Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective p h)
      (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt
        (Finset.mem_range.mp hk)⟩)
      (fun x _ ↦ by rw [ZMod.natCast_zmod_val])
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have := hp.pos; omega
  have hsum : (∑ x : ZMod p, x ^ m) = ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p) ^ m := by
    rw [hbij, hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [← hsum]
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) m (by rw [ZMod.card]; omega)

private lemma faulhaber_sum_Icc_pred_prime {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ m) =
      (p : ℚ) * ((∑ i ∈ Finset.range m,
        bernoulli i * (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) * (p : ℚ) ^ (m - i)) +
        bernoulli m) := by
  have hIcc : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ m) = ∑ k ∈ Finset.range p, (k : ℚ) ^ m := by
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have := hp.pos; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
  have hfaul : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ m) =
      (∑ i ∈ Finset.range m,
        bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ)) +
        (p : ℚ) * bernoulli m := by
    rw [hIcc, sum_range_pow p m, Finset.sum_range_succ, Nat.choose_succ_self_right,
      Nat.add_sub_self_left, pow_one]
    push_cast; field_simp [hm1_ne]
  rw [hfaul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < m := Finset.mem_range.mp hi
  rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring

/-- For every prime $p$ and $1 \le m$ with $m + 1 < p$, $p$ divides the power sum
$\sum_{k=1}^{p-1} k^m$. -/
theorem dvd_sum_Icc_pow_of_lt {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hmp : m + 1 < p) :
    p ∣ ∑ k ∈ Finset.Icc 1 (p - 1), k ^ m := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa only [Nat.cast_sum, Nat.cast_pow] using sum_Icc_zmod_pow_eq_zero (p := p) hm hmp

/-- For every prime $p$ and integer $m < p - 1$, $p$ does not divide the denominator of the
$m$-th Bernoulli number $B_m$ (`bernoulli m`). -/
theorem not_dvd_den_bernoulli_of_lt {p m : ℕ} [hp_fact : Fact p.Prime] (hm : m < p - 1) :
    ¬ p ∣ (bernoulli m).den := by
  have hp : p.Prime := hp_fact.out
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa only [bernoulli_zero, Rat.den_one] using hp.not_dvd_one
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmp : m + 1 < p := by omega
      obtain ⟨T, hT⟩ := dvd_sum_Icc_pow_of_lt (p := p) hm1 hmp
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hB_eq : bernoulli m = (T : ℚ) - ∑ i ∈ Finset.range m,
          bernoulli i * (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) * (p : ℚ) ^ (m - i) := by
        have hTQ : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ m) = (p : ℚ) * (T : ℚ) := by
          exact_mod_cast hT
        have hcancel := mul_left_cancel₀ hpQ (hTQ.symm.trans (faulhaber_sum_Icc_pred_prime hp hm1))
        linarith
      change bernoulli m ∈ pIntegralSubring p
      rw [hB_eq]
      refine (pIntegralSubring p).sub_mem (natCast_mem (pIntegralSubring p) T)
        ((pIntegralSubring p).sum_mem fun i hi ↦ ?_)
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hcho : (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) ∈ pIntegralSubring p := by
        simpa only [Int.cast_natCast, Nat.cast_succ] using
          mem_pIntegralSubring_of_den_lt (p := p) (a := ((m + 1).choose i : ℤ))
            (Nat.succ_pos m) hmp
      exact (pIntegralSubring p).mul_mem
        ((pIntegralSubring p).mul_mem (ih i hi_lt (by omega)) hcho)
        ((pIntegralSubring p).pow_mem (natCast_mem (pIntegralSubring p) p) (m - i))

/-- Denominator nonvanishing guard for `Rat.cast` of `bernoulli m` in `ZMod p` when $m < p - 1$. -/
theorem bernoulli_den_cast_zmod_ne_zero {p m : ℕ} [Fact p.Prime] (hm : m < p - 1) :
    ((bernoulli m).den : ZMod p) ≠ 0 :=
  fun h ↦ not_dvd_den_bernoulli_of_lt hm ((ZMod.natCast_eq_zero_iff _ _).mp h)

/-- **Kummer's power-sum congruence**: for every prime $p$ and integer $m \ge 1$ with
$m + 1 < p$, the exact natural quotient $(\sum_{k=1}^{p-1} k^m) / p$ reduces modulo $p$ to the
Bernoulli number $B_m$ (`bernoulli m`). -/
theorem sum_Icc_pow_div_prime_cast_zmod {p m : ℕ} [hp_fact : Fact p.Prime] (hm : 1 ≤ m)
    (hmp : m + 1 < p) :
    (((∑ k ∈ Finset.Icc 1 (p - 1), k ^ m) / p : ℕ) : ZMod p) = (bernoulli m : ZMod p) := by
  have hp : p.Prime := hp_fact.out
  set T : ℕ := (∑ k ∈ Finset.Icc 1 (p - 1), k ^ m) / p
  have hT : p * T = ∑ k ∈ Finset.Icc 1 (p - 1), k ^ m :=
    Nat.mul_div_cancel' (dvd_sum_Icc_pow_of_lt hm hmp)
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let f : ℕ → ℚ := fun i ↦
    bernoulli i * (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) * (p : ℚ) ^ (m - i)
  have hT_eq : (T : ℚ) = (∑ i ∈ Finset.range m, f i) + bernoulli m := by
    have hTQ : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ m) = (p : ℚ) * (T : ℚ) := by
      exact_mod_cast hT.symm
    exact mul_left_cancel₀ hpQ (hTQ.symm.trans (faulhaber_sum_Icc_pred_prime hp hm))
  have hf_mem : ∀ i ∈ Finset.range m, f i ∈ pIntegralSubring p := fun i hi ↦ by
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hcho : (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) ∈ pIntegralSubring p := by
      simpa only [Int.cast_natCast, Nat.cast_succ] using
        mem_pIntegralSubring_of_den_lt (p := p) (a := ((m + 1).choose i : ℤ))
          (Nat.succ_pos m) hmp
    exact (pIntegralSubring p).mul_mem
      ((pIntegralSubring p).mul_mem (not_dvd_den_bernoulli_of_lt (by omega)) hcho)
      ((pIntegralSubring p).pow_mem (natCast_mem (pIntegralSubring p) p) (m - i))
  have hBm_mem : bernoulli m ∈ pIntegralSubring p := not_dvd_den_bernoulli_of_lt (by omega)
  have hsum_mem : (∑ i ∈ Finset.range m, f i) ∈ pIntegralSubring p :=
    (pIntegralSubring p).sum_mem hf_mem
  have hhom := congr_arg (pIntegralToZModHom p)
    (Subtype.ext hT_eq : (⟨(T : ℚ), natCast_mem (pIntegralSubring p) T⟩ : pIntegralSubring p) =
      ⟨∑ i ∈ Finset.range m, f i, hsum_mem⟩ + ⟨bernoulli m, hBm_mem⟩)
  rw [map_add, pIntegralToZModHom_apply, pIntegralToZModHom_apply, pIntegralToZModHom_apply,
    pIntegralToZModHom_sum _ f hf_mem, Rat.cast_natCast] at hhom
  rw [hhom]
  suffices hzero : ∑ i ∈ Finset.range m, (f i : ZMod p) = 0 by rw [hzero, zero_add]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_lt : i < m := Finset.mem_range.mp hi
  have hBi : bernoulli i ∈ pIntegralSubring p := not_dvd_den_bernoulli_of_lt (by omega)
  have hcho : (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) ∈ pIntegralSubring p := by
    simpa only [Int.cast_natCast, Nat.cast_succ] using
      mem_pIntegralSubring_of_den_lt (p := p) (a := ((m + 1).choose i : ℤ)) (Nat.succ_pos m) hmp
  let xSub : pIntegralSubring p := ⟨bernoulli i, hBi⟩ * ⟨_, hcho⟩
  let pSub : pIntegralSubring p := ⟨(p : ℚ), natCast_mem (pIntegralSubring p) p⟩
  have hfi : (f i : ZMod p) = pIntegralToZModHom p (xSub * pSub ^ (m - i)) := rfl
  have hp0 : pIntegralToZModHom p pSub = 0 := by
    rw [pIntegralToZModHom_apply, show pSub.val = (p : ℚ) from rfl, Rat.cast_natCast,
      CharP.cast_eq_zero]
  rw [hfi, map_mul, map_pow, hp0, zero_pow (by omega : m - i ≠ 0), mul_zero]

/-- The finite analogue $Z_{\mathcal{A}}(n) \in \mathcal{A}$ of the Riemann zeta value $\zeta(n)$
in the Kontsevich--Kaneko--Zagier ring, represented at each prime $p$ by
$(B_{p - n} : \mathbb{Z}/p\mathbb{Z}) / (n : \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def bernoulliKanekoZagier (n : ℕ) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.val.Prime := ⟨p.property⟩
    (bernoulli (p.val - n) : ZMod p.val) / (n : ZMod p.val)

/-- Definitional expansion of `bernoulliKanekoZagier n` via `mkKanekoZagier`. -/
lemma bernoulliKanekoZagier_def (n : ℕ) :
    bernoulliKanekoZagier n =
      mkKanekoZagier fun p ↦
        let : Fact p.val.Prime := ⟨p.property⟩
        (bernoulli (p.val - n) : ZMod p.val) / (n : ZMod p.val) :=
  rfl

/-- At every positive even weight $2k$ ($k \ge 1$), the finite Riemann zeta analogue vanishes:
$Z_{\mathcal{A}}(2k) = 0$ in $\mathcal{A}$. -/
@[simp, grind =]
theorem bernoulliKanekoZagier_two_mul {k : ℕ} (hk : 1 ≤ k) :
    bernoulliKanekoZagier (2 * k) = 0 := by
  rw [bernoulliKanekoZagier_def]
  refine mkKanekoZagier_eq_zero_of_forall_gt (2 * k + 1) fun p hp ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  dsimp only
  obtain ⟨m, hm⟩ := p.property.odd_of_ne_two (by omega)
  have hsub_odd : Odd (p.val - 2 * k) := ⟨m - k, by omega⟩
  rw [bernoulli_eq_zero_of_odd hsub_odd (by omega), Rat.cast_zero, zero_div]

end BernoulliPowerSumCongruence

section DepthTwoCongruence

private lemma neg_one_pow_mul_choose_pred_eq_prod {N m : ℕ} (hN : 1 ≤ N) (hm_le : m ≤ N - 1) :
    (-1 : ℚ) ^ m * ((N - 1).choose m : ℚ) =
      ∏ j ∈ Finset.Icc 1 m, (1 - (N : ℚ) / (j : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hchoQ : (((N - 1).choose (m + 1) : ℕ) : ℚ) * (m + 1 : ℚ) =
        (((N - 1).choose m : ℕ) : ℚ) * ((N : ℚ) - (m + 1 : ℚ)) := by
      have hnat := Nat.choose_succ_right_eq (N - 1) m
      have hcast : (((N - 1).choose (m + 1) : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) =
          (((N - 1).choose m : ℕ) : ℚ) * ((N - 1 - m : ℕ) : ℚ) := by exact_mod_cast hnat
      have hsub : ((N - 1 - m : ℕ) : ℚ) = (N : ℚ) - (m + 1 : ℚ) := by
        rw [show N - 1 - m = N - (m + 1) by omega, Nat.cast_sub (by omega : m + 1 ≤ N),
          Nat.cast_add, Nat.cast_one]
      simpa only [Nat.cast_add, Nat.cast_one, hsub] using hcast
    have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
    rw [hIcc, Finset.prod_insert (by simp), ← ih (by omega), pow_succ, Nat.cast_add, Nat.cast_one]
    have hfactor : 1 - (N : ℚ) / ((m : ℚ) + 1) = -(((N : ℚ) - ((m : ℚ) + 1)) / ((m : ℚ) + 1)) := by
      field_simp [hm1_ne]; ring
    have hdiv : ((N - 1).choose m : ℚ) * ((N : ℚ) - ((m : ℚ) + 1)) / ((m : ℚ) + 1) =
        ((N - 1).choose (m + 1) : ℚ) := by
      rw [div_eq_iff hm1_ne]; linarith
    calc
      (-1 : ℚ) ^ m * -1 * ((N - 1).choose (m + 1) : ℚ)
          = -((-1 : ℚ) ^ m * (((N - 1).choose m : ℚ) * ((N : ℚ) - ((m : ℚ) + 1)) /
              ((m : ℚ) + 1))) := by rw [hdiv]; ring
      _ = (1 - (N : ℚ) / ((m : ℚ) + 1)) * ((-1 : ℚ) ^ m * ((N - 1).choose m : ℚ)) := by
          rw [hfactor]; ring

private lemma prod_one_sub_prime_mul_eq_one_sub_sum {p : ℕ} [Fact p.Prime] {r : ℕ}
    (f : ℕ → pIntegralSubring p) :
    ∃ g : pIntegralSubring p,
      (∏ j ∈ Finset.Icc 1 r, (1 - (p : pIntegralSubring p) * f j)) =
        1 - (p : pIntegralSubring p) * (∑ j ∈ Finset.Icc 1 r, f j) +
          (p : pIntegralSubring p) ^ 2 * g := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨g, hg⟩ := ih
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Finset.sum_insert (by simp), hg]
    exact ⟨(∑ j ∈ Finset.Icc 1 r, f j) * f (r + 1) +
      g * (1 - (p : pIntegralSubring p) * f (r + 1)), by ring⟩

private lemma choose_pred_prime_quotient_congr {p m : ℕ} [hp_fact : Fact p.Prime] (hm1 : 1 ≤ m)
    (hm_le : m ≤ p - 1) :
    ∃ (q : ℚ) (hq : q ∈ pIntegralSubring p),
      q = (1 - (-1 : ℚ) ^ (m - 1) * ((p - 1).choose (m - 1) : ℚ)) / (p : ℚ) ∧
        pIntegralToZModHom p ⟨q, hq⟩ = ∑ j ∈ Finset.Icc 1 (m - 1), ((j : ZMod p)⁻¹) := by
  have hp : p.Prime := hp_fact.out
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let f : ℕ → pIntegralSubring p := fun j ↦
    if hj : j ∈ Finset.Icc 1 (m - 1) then
      ⟨1 / (j : ℚ), by
        simpa only [Int.cast_one] using mem_pIntegralSubring_of_den_lt (p := p) (a := 1)
          (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)⟩
    else 0
  obtain ⟨g, hg⟩ := prod_one_sub_prime_mul_eq_one_sub_sum (p := p) (r := m - 1) f
  let qSub : pIntegralSubring p := (∑ j ∈ Finset.Icc 1 (m - 1), f j) - (p : pIntegralSubring p) * g
  refine ⟨qSub.val, qSub.property, ?_, ?_⟩
  · have hprodQ : (pIntegralSubring p).subtype
        (∏ j ∈ Finset.Icc 1 (m - 1), (1 - (p : pIntegralSubring p) * f j)) =
        (-1 : ℚ) ^ (m - 1) * ((p - 1).choose (m - 1) : ℚ) := by
      rw [neg_one_pow_mul_choose_pred_eq_prod hp.pos (by omega : m - 1 ≤ p - 1), map_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      change 1 - (p : ℚ) * (f j).val = 1 - (p : ℚ) / (j : ℚ)
      simp only [f, hj, dite_true, div_eq_mul_inv, one_mul]
    have hgQ := congr_arg (pIntegralSubring p).subtype hg
    rw [hprodQ, map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_natCast] at hgQ
    have hq_val : qSub.val = (pIntegralSubring p).subtype (∑ j ∈ Finset.Icc 1 (m - 1), f j) -
        (p : ℚ) * (pIntegralSubring p).subtype g := rfl
    rw [hq_val, eq_div_iff hpQ]; linarith
  · change pIntegralToZModHom p qSub = _
    dsimp only [qSub]
    rw [map_sub, map_mul, map_sum, map_natCast, CharP.cast_eq_zero, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjp : j < p := by have := (Finset.mem_Icc.mp hj).2; omega
    simp only [f, hj, dite_true, pIntegralToZModHom_apply]
    simpa only [Int.cast_one, one_div] using ratCast_zmod_div_natCast (p := p) 1 hj1 hjp

private lemma alternating_sum_choose_mul_succ_pow_eq_zero {N d : ℕ} (hd : d < N) :
    ∑ r ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ r * (N.choose r : ℤ) * ((r + 1 : ℕ) : ℤ) ^ d = 0 := by
  have hval := congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) hd) 1
  rw [Pi.zero_apply, fwdDiff_iter_eq_sum_shift] at hval
  have hsign : (-1 : ℤ) ^ N * (∑ r ∈ Finset.range (N + 1),
      ((-1 : ℤ) ^ (N - r) * (N.choose r : ℤ)) • ((1 + r • (1 : ℤ)) ^ d)) = 0 := by
    rw [hval, mul_zero]
  rw [Finset.mul_sum] at hsign
  rw [← hsign]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - r) = (-1 : ℤ) ^ r := by
    conv_lhs => arg 1; rw [show N = (N - r) + r from (Nat.sub_add_cancel hr_le).symm]
    rw [pow_add, mul_comm ((-1 : ℤ) ^ (N - r)), mul_assoc, ← pow_add, ← two_mul,
      even_two_mul (N - r) |>.neg_one_pow, mul_one]
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  calc
    (-1 : ℤ) ^ r * (N.choose r : ℤ) * ((r : ℤ) + 1) ^ d
        = ((-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - r)) * (N.choose r : ℤ) * (1 + (r : ℤ)) ^ d := by
          rw [hpow, add_comm (1 : ℤ)]
    _ = (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - r) * (N.choose r : ℤ) * (1 + (r : ℤ)) ^ d) := by ring

private lemma truncatedMultipleHarmonicSum_zmod_pair_one {p a : ℕ} [hp_fact : Fact p.Prime] :
    truncatedMultipleHarmonicSum (ZMod p) (p - 1) ![1, a] =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        (∑ j ∈ Finset.Icc 1 (m - 1), (j : ZMod p)⁻¹) * (((m : ZMod p) ^ a)⁻¹) := by
  have hp : p.Prime := hp_fact.out
  have hpair : (![1, a] : Fin 2 → ℕ) = [1, a].get := by ext i; fin_cases i <;> rfl
  rw [hpair, ← intervalMultipleHarmonicSum_zero_succ, Nat.sub_add_cancel hp.pos,
    show ([1, a] : List ℕ) = [1] ++ a :: [] from rfl,
    intervalMultipleHarmonicSum_append_cons (ZMod p) (Nat.zero_le p) [1] a [],
    Ioo_zero_eq_Icc_one_sub_one]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalMultipleHarmonicSum_singleton, intervalMultipleHarmonicSum_nil, mul_one,
    Ioo_zero_eq_Icc_one_sub_one]
  simp only [pow_one]

/-- Depth-two truncated multiple harmonic sum congruence modulo a prime $p$: for $2 \le n$ with
$n + 1 < p$,
$H_{p-1}^{(\mathbb{Z}/p\mathbb{Z})}(1, n - 1) = (B_{p - n} : \mathbb{Z}/p\mathbb{Z})$. -/
theorem truncatedMultipleHarmonicSum_zmod_one_sub_one {p n : ℕ} [hp_fact : Fact p.Prime]
    (hn : 2 ≤ n) (hnp : n + 1 < p) :
    truncatedMultipleHarmonicSum (ZMod p) (p - 1) ![1, n - 1] =
      (bernoulli (p - n) : ZMod p) := by
  have hp : p.Prime := hp_fact.out
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let d : ℕ := p - n
  have hd_ge : 2 ≤ d := by omega
  have hd_lt : d < p - 1 := by omega
  have hlhs : truncatedMultipleHarmonicSum (ZMod p) (p - 1) ![1, n - 1] =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        (∑ j ∈ Finset.Icc 1 (m - 1), (j : ZMod p)⁻¹) * (m : ZMod p) ^ d := by
    rw [truncatedMultipleHarmonicSum_zmod_pair_one]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : (m : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt
      (Finset.mem_Icc.mp hm).1 (by have := (Finset.mem_Icc.mp hm).2; omega)
    have hpow : (((m : ZMod p) ^ (n - 1))⁻¹) = (m : ZMod p) ^ d := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show n - 1 + d = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hm_ne]
    rw [hpow]
  rw [hlhs]
  let termQ : ℕ → ℚ := fun m ↦
    ((1 - (-1 : ℚ) ^ (m - 1) * ((p - 1).choose (m - 1) : ℚ)) / (p : ℚ)) * (m : ℚ) ^ d
  have hterm : ∀ m ∈ Finset.Icc 1 (p - 1),
      termQ m ∈ pIntegralSubring p ∧
        (termQ m : ZMod p) = (∑ j ∈ Finset.Icc 1 (m - 1), (j : ZMod p)⁻¹) * (m : ZMod p) ^ d := by
    intro m hm
    obtain ⟨q, hq, hq_eq, hq_mod⟩ := choose_pred_prime_quotient_congr (p := p)
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    have htm_eq : termQ m = q * (m : ℚ) ^ d := by simp only [termQ, hq_eq]
    have hmem : termQ m ∈ pIntegralSubring p := htm_eq ▸ (pIntegralSubring p).mul_mem hq
      ((pIntegralSubring p).pow_mem (natCast_mem (pIntegralSubring p) m) d)
    refine ⟨hmem, ?_⟩
    let qSub : pIntegralSubring p := ⟨q, hq⟩
    let mSub : pIntegralSubring p := ⟨(m : ℚ), natCast_mem (pIntegralSubring p) m⟩
    have hhom : (termQ m : ZMod p) = pIntegralToZModHom p (qSub * mSub ^ d) := by
      change (termQ m : ZMod p) = (((qSub * mSub ^ d : pIntegralSubring p) : ℚ) : ZMod p)
      congr 1
    rw [hhom, map_mul, map_pow, hq_mod, pIntegralToZModHom_apply, show mSub.val = (m : ℚ) from rfl,
      Rat.cast_natCast]
  have hsum_zmod : ((∑ m ∈ Finset.Icc 1 (p - 1), termQ m : ℚ) : ZMod p) =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        (∑ j ∈ Finset.Icc 1 (m - 1), (j : ZMod p)⁻¹) * (m : ZMod p) ^ d := by
    rw [pIntegralToZModHom_sum _ termQ (fun m hm ↦ (hterm m hm).1)]
    exact Finset.sum_congr rfl fun m hm ↦ (hterm m hm).2
  rw [← hsum_zmod]
  set T : ℕ := (∑ m ∈ Finset.Icc 1 (p - 1), m ^ d) / p
  have hT_mul : p * T = ∑ m ∈ Finset.Icc 1 (p - 1), m ^ d :=
    Nat.mul_div_cancel' (dvd_sum_Icc_pow_of_lt (by omega) (by omega))
  have halt_split : (∑ m ∈ Finset.Icc 1 (p - 1),
      (-1 : ℚ) ^ (m - 1) * ((p - 1).choose (m - 1) : ℚ) * (m : ℚ) ^ d) =
      -((-1 : ℚ) ^ (p - 1) * (p : ℚ) ^ d) := by
    have haltQ : (∑ r ∈ Finset.range ((p - 1) + 1),
        (-1 : ℚ) ^ r * ((p - 1).choose r : ℚ) * ((r + 1 : ℕ) : ℚ) ^ d) = 0 := by
      exact_mod_cast alternating_sum_choose_mul_succ_pow_eq_zero (N := p - 1) (d := d) hd_lt
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.sub_add_cancel hp.pos] at haltQ
    have hreindex : (∑ r ∈ Finset.range (p - 1),
        (-1 : ℚ) ^ r * ((p - 1).choose r : ℚ) * ((r + 1 : ℕ) : ℚ) ^ d) =
        ∑ m ∈ Finset.Icc 1 (p - 1),
          (-1 : ℚ) ^ (m - 1) * ((p - 1).choose (m - 1) : ℚ) * (m : ℚ) ^ d :=
      Finset.sum_bij (fun r _ ↦ r + 1)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos r, Finset.mem_range.mp hr⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
        (fun _ _ ↦ by simp only [Nat.add_sub_cancel])
    rw [hreindex] at haltQ; linarith
  have hsumQ_eq : (∑ m ∈ Finset.Icc 1 (p - 1), termQ m) =
      (T : ℚ) + (-1 : ℚ) ^ (p - 1) * (p : ℚ) ^ (d - 1) := by
    have hsplit : (∑ m ∈ Finset.Icc 1 (p - 1), termQ m) =
        ((∑ m ∈ Finset.Icc 1 (p - 1), (m : ℚ) ^ d) -
          ∑ m ∈ Finset.Icc 1 (p - 1),
            (-1 : ℚ) ^ (m - 1) * ((p - 1).choose (m - 1) : ℚ) * (m : ℚ) ^ d) / (p : ℚ) := by
      rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [termQ]; ring
    have hTQ : (∑ m ∈ Finset.Icc 1 (p - 1), (m : ℚ) ^ d) = (p : ℚ) * (T : ℚ) := by
      exact_mod_cast hT_mul.symm
    have hpd : (p : ℚ) ^ d = (p : ℚ) * (p : ℚ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    rw [hsplit, hTQ, halt_split, hpd]; field_simp [hpQ]; ring
  let tSub : pIntegralSubring p := ⟨(T : ℚ), natCast_mem (pIntegralSubring p) T⟩
  let negSub : pIntegralSubring p :=
    ⟨(-1 : ℚ), (pIntegralSubring p).neg_mem (pIntegralSubring p).one_mem⟩
  let pSub : pIntegralSubring p := ⟨(p : ℚ), natCast_mem (pIntegralSubring p) p⟩
  have hcast_eq : ((∑ m ∈ Finset.Icc 1 (p - 1), termQ m : ℚ) : ZMod p) =
      pIntegralToZModHom p (tSub + negSub ^ (p - 1) * pSub ^ (d - 1)) := by
    rw [hsumQ_eq]; rfl
  have hp0 : pIntegralToZModHom p pSub = 0 := by
    rw [pIntegralToZModHom_apply, show pSub.val = (p : ℚ) from rfl, Rat.cast_natCast,
      CharP.cast_eq_zero]
  rw [hcast_eq, map_add, map_mul, map_pow, map_pow, hp0, zero_pow (by omega : d - 1 ≠ 0),
    mul_zero, add_zero, pIntegralToZModHom_apply, show tSub.val = (T : ℚ) from rfl,
    Rat.cast_natCast]
  exact sum_Icc_pow_div_prime_cast_zmod (by omega : 1 ≤ d) (by omega : d + 1 < p)

/-- Kaneko's depth-two finite multiple zeta identity: for every integer $n \ge 2$,
$\zeta_{\mathcal{A}}(1, n - 1) = n Z_{\mathcal{A}}(n)$ in $\mathcal{A}$. -/
theorem finiteMultipleZeta_one_sub_one {n : ℕ} (hn : 2 ≤ n) :
    finiteMultipleZeta ![1, n - 1] = (n : KanekoZagierRing) * bernoulliKanekoZagier n := by
  rw [finiteMultipleZeta_def, natCast_kanekoZagierRing, bernoulliKanekoZagier_def, ← map_mul]
  refine mkKanekoZagier_eq_of_forall_gt (n + 1) fun p hp ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  dsimp only [Pi.mul_apply]
  have hn_ne : (n : ZMod p.val) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  rw [truncatedMultipleHarmonicSum_zmod_one_sub_one hn hp, mul_div_cancel₀ _ hn_ne]

/-- Three-fold weight specialization of Kaneko's depth-two identity: for every $n \ge 1$,
$\zeta_{\mathcal{A}}(1, 3n - 1) = 3n Z_{\mathcal{A}}(3n)$ in $\mathcal{A}$. -/
theorem finiteMultipleZeta_one_three_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    finiteMultipleZeta ![1, 3 * n - 1] =
      (3 * n : KanekoZagierRing) * bernoulliKanekoZagier (3 * n) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    finiteMultipleZeta_one_sub_one (n := 3 * n) (by omega)

end DepthTwoCongruence

section HessamiPilehroodTaurasoCongruence

private lemma alternating_sum_choose_div_eq_harmonic (k : ℕ) :
    (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (m - 1) * (k.choose m : ℚ) / (m : ℚ)) =
      ∑ j ∈ Finset.Icc 1 k, ((j : ℚ)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrhs : (∑ j ∈ Finset.Icc 1 (k + 1), ((j : ℚ)⁻¹)) =
        (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (m - 1) * (k.choose m : ℚ) / (m : ℚ)) +
          (((k + 1 : ℕ) : ℚ)⁻¹) := by
      rw [hIcc, Finset.sum_insert (by simp), ← ih, add_comm]
    rw [hrhs]
    have hsub_term : ∀ m : ℕ, 1 ≤ m →
        (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / (m : ℚ) -
          (-1 : ℚ) ^ (m - 1) * (k.choose m : ℚ) / (m : ℚ) =
          (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      intro m hm1
      rcases m with _ | m
      · omega
      · have habsorbQ : ((k + 1 : ℕ) : ℚ) * (k.choose m : ℚ) =
            ((k + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq k m
        have hpascalQ : ((k + 1).choose (m + 1) : ℚ) =
            (k.choose m : ℚ) + (k.choose (m + 1) : ℚ) := by
          exact_mod_cast Nat.choose_succ_succ k m
        have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        rw [div_sub_div_same, div_eq_div_iff hm_ne hk_ne]
        calc
          ((-1 : ℚ) ^ m * ((k + 1).choose (m + 1) : ℚ) -
              (-1 : ℚ) ^ m * (k.choose (m + 1) : ℚ)) * ((k + 1 : ℕ) : ℚ)
              = (-1 : ℚ) ^ m * (((k + 1 : ℕ) : ℚ) * (k.choose m : ℚ)) := by
                rw [hpascalQ]; ring
          _ = (-1 : ℚ) ^ m * ((k + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
                rw [habsorbQ]; ring
    have hdiff :
        (∑ m ∈ Finset.Icc 1 (k + 1), (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / (m : ℚ)) -
          (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (m - 1) * (k.choose m : ℚ) / (m : ℚ)) =
          ∑ m ∈ Finset.Icc 1 (k + 1),
            (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hsum_eq :
          (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / (m : ℚ)) -
            (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (m - 1) * (k.choose m : ℚ) / (m : ℚ)) =
            ∑ m ∈ Finset.Icc 1 k,
              (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / ((k + 1 : ℕ) : ℚ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m hm ↦ hsub_term m (Finset.mem_Icc.mp hm).1
      have hlast := hsub_term (k + 1) (Nat.succ_pos k)
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, mul_zero, zero_div,
        sub_zero] at hlast
      linarith
    have hbinom :
        (∑ m ∈ Finset.Icc 1 (k + 1),
          (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ) / ((k + 1 : ℕ) : ℚ)) =
          (((k + 1 : ℕ) : ℚ)⁻¹) := by
      rw [← Finset.sum_div]
      have haltQ : (∑ m ∈ Finset.range (k + 2), (-1 : ℚ) ^ m * ((k + 1).choose m : ℚ)) = 0 := by
        exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero k)
      have hrange : Finset.range (k + 2) = insert 0 (Finset.Icc 1 (k + 1)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one] at haltQ
      have h1 : (∑ m ∈ Finset.Icc 1 (k + 1), (-1 : ℚ) ^ m * ((k + 1).choose m : ℚ)) =
          -(∑ m ∈ Finset.Icc 1 (k + 1), (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        conv_lhs => arg 1; rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hneg_sum :
          (∑ m ∈ Finset.Icc 1 (k + 1), (-1 : ℚ) ^ (m - 1) * ((k + 1).choose m : ℚ)) = 1 := by
        linarith
      rw [hneg_sum, one_div]
    linarith

private lemma alternating_sum_choose_div_zmod {p k : ℕ} [Fact p.Prime] (hkp : k < p) :
    (∑ m ∈ Finset.Icc 1 k, (-1 : ZMod p) ^ (m - 1) * (k.choose m : ZMod p) / (m : ZMod p)) =
      ∑ j ∈ Finset.Icc 1 k, ((j : ZMod p)⁻¹) := by
  let lhsTerm : ℕ → ℚ := fun m ↦ (((-1 : ℤ) ^ (m - 1) * (k.choose m : ℤ) : ℤ) : ℚ) / (m : ℚ)
  let rhsTerm : ℕ → ℚ := fun j ↦ ((1 : ℤ) : ℚ) / (j : ℚ)
  have hlhs_mem : ∀ m ∈ Finset.Icc 1 k, lhsTerm m ∈ pIntegralSubring p := fun m hm ↦
    mem_pIntegralSubring_of_den_lt (Finset.mem_Icc.mp hm).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hkp)
  have hrhs_mem : ∀ j ∈ Finset.Icc 1 k, rhsTerm j ∈ pIntegralSubring p := fun j hj ↦
    mem_pIntegralSubring_of_den_lt (Finset.mem_Icc.mp hj).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hkp)
  have hsum_eqQ : (∑ m ∈ Finset.Icc 1 k, lhsTerm m) = ∑ j ∈ Finset.Icc 1 k, rhsTerm j := by
    simpa only [lhsTerm, rhsTerm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, one_div] using alternating_sum_choose_div_eq_harmonic k
  have hhom := congr_arg (Rat.cast : ℚ → ZMod p) hsum_eqQ
  rw [pIntegralToZModHom_sum _ lhsTerm hlhs_mem, pIntegralToZModHom_sum _ rhsTerm hrhs_mem] at hhom
  refine Eq.trans ?_ (Eq.trans hhom ?_)
  · symm
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdiv := ratCast_zmod_div_natCast (p := p) ((-1 : ℤ) ^ (m - 1) * (k.choose m : ℤ))
      (Finset.mem_Icc.mp hm).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hkp)
    simpa only [lhsTerm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] using hdiv
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdiv := ratCast_zmod_div_natCast (p := p) 1
      (Finset.mem_Icc.mp hj).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hkp)
    simpa only [rhsTerm, Int.cast_one, one_div] using hdiv

private lemma coeff_extract_by_units_sum {p r : ℕ} [hp_fact : Fact p.Prime]
    (P : Polynomial (ZMod p)) (hdeg : ∀ i : ℕ, p - 1 ≤ i → P.coeff i = 0) (hr1 : 1 ≤ r)
    (hr_lt : r < p - 1) :
    P.coeff r =
      -(∑ k ∈ Finset.Icc 1 (p - 1), P.eval (-(k : ZMod p)) * (-(k : ZMod p)) ^ (p - 1 - r)) := by
  have hP_sum : P = ∑ i ∈ Finset.range (p - 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
    ext i
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    by_cases hi : i < p - 1
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]; exact hdeg i (Nat.le_of_not_lt hi)
  have heval : ∀ x : ZMod p, P.eval x = ∑ i ∈ Finset.range (p - 1), P.coeff i * x ^ i := by
    intro x
    conv_lhs => rw [hP_sum]
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hswap :
      (∑ k ∈ Finset.Icc 1 (p - 1), P.eval (-(k : ZMod p)) * (-(k : ZMod p)) ^ (p - 1 - r)) =
        ∑ i ∈ Finset.range (p - 1),
          P.coeff i * ∑ k ∈ Finset.Icc 1 (p - 1), (-(k : ZMod p)) ^ (i + (p - 1 - r)) := by
    calc
      (∑ k ∈ Finset.Icc 1 (p - 1), P.eval (-(k : ZMod p)) * (-(k : ZMod p)) ^ (p - 1 - r))
          = ∑ k ∈ Finset.Icc 1 (p - 1), ∑ i ∈ Finset.range (p - 1),
              P.coeff i * (-(k : ZMod p)) ^ (i + (p - 1 - r)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [heval, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_add]
      _ = ∑ i ∈ Finset.range (p - 1),
            P.coeff i * ∑ k ∈ Finset.Icc 1 (p - 1), (-(k : ZMod p)) ^ (i + (p - 1 - r)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hinner : ∀ i ∈ Finset.range (p - 1),
      (∑ k ∈ Finset.Icc 1 (p - 1), (-(k : ZMod p)) ^ (i + (p - 1 - r))) =
        if i = r then -1 else 0 := by
    intro i hi
    have hi_lt : i < p - 1 := Finset.mem_range.mp hi
    let e := i + (p - 1 - r)
    have hbij : (∑ k ∈ Finset.Icc 1 (p - 1), (-(k : ZMod p)) ^ e) =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by
      refine Finset.sum_bij (fun k hk ↦ Units.mk0 (-(k : ZMod p)) ?_)
        (fun _ _ ↦ Finset.mem_univ _) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun u _ ↦ ?_) (fun _ _ ↦ rfl)
      · exact neg_ne_zero.mpr (natCast_zmod_ne_zero_of_pos_of_lt (Finset.mem_Icc.mp hk).1
          (by have := (Finset.mem_Icc.mp hk).2; omega))
      · have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) :=
          neg_inj.mp (by simpa only [Units.val_mk0] using congr_arg Units.val heq)
        have hval := congr_arg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp hk₁).2; omega),
          ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp hk₂).2; omega)] at hval
      · let v := ((-u : (ZMod p)ˣ) : ZMod p).val
        have hv_ne : v ≠ 0 := fun h0 ↦ Units.ne_zero (-u) ((ZMod.val_eq_zero _).mp h0)
        have hv_lt : v < p := ZMod.val_lt _
        refine ⟨v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext; simp only [Units.val_mk0, v, ZMod.natCast_zmod_val, Units.val_neg, neg_neg]
    rw [hbij, FiniteField.sum_pow_units, ZMod.card]
    by_cases hir : i = r
    · subst hir
      rw [ite_eq_left rfl, show e = p - 1 by dsimp [e]; omega, ite_eq_left (dvd_refl _)]
    · rw [ite_eq_right hir]
      have hndvd : ¬ (p - 1 ∣ e) := by
        rintro ⟨c, hc⟩
        have he_pos : 0 < e := by dsimp [e]; omega
        have he_lt : e < 2 * (p - 1) := by dsimp [e]; omega
        have hc1 : c = 1 := by
          rcases eq_or_ne c 0 with rfl | hc0
          · omega
          · rcases lt_or_ge c 2 with hc2 | hc2
            · omega
            · have : 2 * (p - 1) ≤ (p - 1) * c := by nlinarith
              omega
        have he_eq : e = p - 1 := by rw [hc, hc1, mul_one]
        exact hir (by dsimp [e] at he_eq; omega)
      rw [ite_eq_right hndvd]
  have hcongr : ∀ i ∈ Finset.range (p - 1),
      P.coeff i * (∑ k ∈ Finset.Icc 1 (p - 1), (-(k : ZMod p)) ^ (i + (p - 1 - r))) =
        if i = r then -P.coeff r else 0 := fun i hi ↦ by
    rw [hinner i hi]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hcongr]
  simp only [Finset.sum_ite_eq', Finset.mem_range, hr_lt, ↓reduceIte, neg_neg]

private lemma prod_one_sub_inv_mul_zmod {p k m : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k) (hmp : m < p) :
    ∏ j ∈ Finset.Icc 1 (m - 1), (1 - (j : ZMod p)⁻¹ * (k : ZMod p)) =
      if k < m then 0 else (-1 : ZMod p) ^ (m - 1) * ((k - 1).choose (m - 1) : ZMod p) := by
  by_cases hkm : k < m
  · rw [ite_eq_left hkm]
    have hk_ne : (k : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hk1 (by omega)
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      (by rw [inv_mul_cancel₀ hk_ne, sub_self])
  · rw [ite_eq_right hkm]
    let f : ℕ → pIntegralSubring p := fun j ↦
      if hj : j ∈ Finset.Icc 1 (m - 1) then
        ⟨(((j : ℤ) - (k : ℤ) : ℤ) : ℚ) / (j : ℚ), mem_pIntegralSubring_of_den_lt
          (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)⟩
      else 1
    have hprodQ : (pIntegralSubring p).subtype (∏ j ∈ Finset.Icc 1 (m - 1), f j) =
        (-1 : ℚ) ^ (m - 1) * ((k - 1).choose (m - 1) : ℚ) := by
      rw [neg_one_pow_mul_choose_pred_eq_prod hk1 (by omega : m - 1 ≤ k - 1), map_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      change (f j).val = 1 - (k : ℚ) / (j : ℚ)
      have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      simp only [f, hj, dite_true, Int.cast_sub, Int.cast_natCast]; field_simp [hj_ne]
    let negSub : pIntegralSubring p :=
      ⟨(-1 : ℚ), (pIntegralSubring p).neg_mem (pIntegralSubring p).one_mem⟩
    let choSub : pIntegralSubring p :=
      ⟨((k - 1).choose (m - 1) : ℚ), natCast_mem (pIntegralSubring p) _⟩
    have hsub_eq : ∏ j ∈ Finset.Icc 1 (m - 1), f j = negSub ^ (m - 1) * choSub :=
      Subtype.ext hprodQ
    have hhom := congr_arg (pIntegralToZModHom p) hsub_eq
    rw [map_prod, map_mul, map_pow, pIntegralToZModHom_apply, pIntegralToZModHom_apply] at hhom
    have hlhs : (∏ j ∈ Finset.Icc 1 (m - 1), pIntegralToZModHom p (f j)) =
        ∏ j ∈ Finset.Icc 1 (m - 1), (1 - (j : ZMod p)⁻¹ * (k : ZMod p)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjp : j < p := by have := (Finset.mem_Icc.mp hj).2; omega
      have hj_ne : (j : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hj1 hjp
      simp only [f, hj, dite_true, pIntegralToZModHom_apply]
      have hdiv := ratCast_zmod_div_natCast (p := p) ((j : ℤ) - (k : ℤ)) hj1 hjp
      rw [hdiv, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      field_simp [hj_ne]
    rw [hlhs] at hhom
    simpa only [show negSub.val = (-1 : ℚ) from rfl,
      show choSub.val = ((k - 1).choose (m - 1) : ℚ) from rfl,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using hhom

/-- **Hessami Pilehrood--Tauraso congruence**: for every prime $p$ and integer $n \ge 2$ with
$n + 1 < p$,
$\zeta_{0,p}^{(\mathbb{Z}/p\mathbb{Z})}(\{1\}^{n - 2}, 2) =
(B_{p - n} : \mathbb{Z}/p\mathbb{Z})$. -/
theorem intervalMultipleHarmonicSum_zmod_replicate_one_append_two {p n : ℕ}
    [hp_fact : Fact p.Prime] (hn : 2 ≤ n) (hnp : n + 1 < p) :
    intervalMultipleHarmonicSum (ZMod p) 0 p (List.replicate (n - 2) 1 ++ [2]) =
      (bernoulli (p - n) : ZMod p) := by
  have hp : p.Prime := hp_fact.out
  rcases lt_or_eq_of_le hn with hn3 | rfl
  · let r : ℕ := n - 2
    have hr1 : 1 ≤ r := by omega
    have hr_lt : r < p - 1 := by omega
    let P : Polynomial (ZMod p) :=
      ∑ m ∈ Finset.Icc 1 (p - 1),
        Polynomial.C (((m : ZMod p) ^ 2)⁻¹) *
          ∏ j ∈ Finset.Ioo 0 m, (1 + Polynomial.C ((j : ZMod p)⁻¹) * Polynomial.X)
    have hP_coeff : ∀ i : ℕ, P.coeff i = ∑ m ∈ Finset.Icc 1 (p - 1),
        if i < m then
          intervalMultipleHarmonicSum (ZMod p) 0 m (List.replicate i 1) * (((m : ZMod p) ^ 2)⁻¹)
        else 0 := fun i ↦ by
      dsimp only [P]
      rw [coeff_finset_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [prod_one_add_inv_mul_X_Ioo (ZMod p) (Finset.mem_Icc.mp hm).1, Nat.sub_zero,
        Polynomial.coeff_C_mul, coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> ring
    have hP_deg : ∀ i : ℕ, p - 1 ≤ i → P.coeff i = 0 := fun i hi ↦ by
      rw [hP_coeff i]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [ite_eq_right (by have := (Finset.mem_Icc.mp hm).2; omega)]
    have hP_r : P.coeff r =
        intervalMultipleHarmonicSum (ZMod p) 0 p (List.replicate r 1 ++ [2]) := by
      rw [show List.replicate r 1 ++ [2] = List.replicate r 1 ++ 2 :: [] from rfl,
        intervalMultipleHarmonicSum_append_cons (ZMod p) (Nat.zero_le p) (List.replicate r 1) 2 [],
        Ioo_zero_eq_Icc_one_sub_one, hP_coeff r]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalMultipleHarmonicSum_nil, mul_one]
      by_cases hrm : r < m
      · rw [ite_eq_left hrm]
      · rw [ite_eq_right hrm]
        have hcard_lt : (Finset.Ioo 0 m).card < (List.replicate r 1).length := by
          rw [Nat.card_Ioo, Nat.sub_zero, List.length_replicate]; omega
        rw [intervalMultipleHarmonicSum_of_card_lt (ZMod p) hcard_lt, zero_mul]
    have hP_eval : ∀ k ∈ Finset.Icc 1 (p - 1),
        P.eval (-(k : ZMod p)) = (k : ZMod p)⁻¹ * ∑ j ∈ Finset.Icc 1 k, (j : ZMod p)⁻¹ := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkp : k < p := by have := (Finset.mem_Icc.mp hk).2; omega
      have hk_ne : (k : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hk1 hkp
      dsimp only [P]
      rw [Polynomial.eval_finsetSum]
      have hterm_eval : ∀ m ∈ Finset.Icc 1 (p - 1),
          (Polynomial.C (((m : ZMod p) ^ 2)⁻¹) *
            ∏ j ∈ Finset.Ioo 0 m, (1 + Polynomial.C ((j : ZMod p)⁻¹) * Polynomial.X)).eval
              (-(k : ZMod p)) =
            if m ≤ k then
              (((m : ZMod p) ^ 2)⁻¹) * (-1 : ZMod p) ^ (m - 1) *
                ((k - 1).choose (m - 1) : ZMod p)
            else 0 := fun m hm ↦ by
        have hmp : m < p := by have := (Finset.mem_Icc.mp hm).2; omega
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Ioo_zero_eq_Icc_one_sub_one]
        have hprod : (∏ j ∈ Finset.Icc 1 (m - 1),
            (1 + Polynomial.C ((j : ZMod p)⁻¹) * Polynomial.X).eval (-(k : ZMod p))) =
            ∏ j ∈ Finset.Icc 1 (m - 1), (1 - (j : ZMod p)⁻¹ * (k : ZMod p)) :=
          Finset.prod_congr rfl fun j _ ↦ by simp [sub_eq_add_neg]
        rw [hprod, prod_one_sub_inv_mul_zmod hk1 hmp]
        by_cases hkm : k < m
        · rw [ite_eq_left hkm, ite_eq_right (by omega : ¬ m ≤ k), mul_zero]
        · rw [ite_eq_right hkm, ite_eq_left (by omega : m ≤ k), mul_assoc]
      rw [Finset.sum_congr rfl hterm_eval]
      have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (p - 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (p - 1)) := by
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).1; omega
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_eq_zero (s := Finset.Icc (k + 1) (p - 1)) (fun m hm ↦
          ite_eq_right (by have := (Finset.mem_Icc.mp hm).1; omega)),
        add_zero, ← alternating_sum_choose_div_zmod hkp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      have hm_ne : (m : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hm1 (by omega)
      rw [ite_eq_left hmk]
      have habsorb : k * (k - 1).choose (m - 1) = k.choose m * m := by
        rcases k with _ | k'
        · omega
        · rcases m with _ | m'
          · omega
          · simpa only [Nat.add_sub_cancel] using Nat.add_one_mul_choose_eq k' m'
      have habsorbZ : (k : ZMod p) * ((k - 1).choose (m - 1) : ZMod p) =
          (k.choose m : ZMod p) * (m : ZMod p) := by
        simpa only [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ZMod p) habsorb
      have hm2_ne : (m : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
      apply mul_left_cancel₀ (mul_ne_zero hk_ne hm2_ne)
      have hm2_inv : (m : ZMod p) ^ 2 * (((m : ZMod p) ^ 2)⁻¹) = 1 := mul_inv_cancel₀ hm2_ne
      have hk_inv : (k : ZMod p) * (k : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hk_ne
      have hm_inv : (m : ZMod p) * (m : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hm_ne
      calc
        (k : ZMod p) * (m : ZMod p) ^ 2 *
            ((((m : ZMod p) ^ 2)⁻¹) * (-1 : ZMod p) ^ (m - 1) *
              ((k - 1).choose (m - 1) : ZMod p))
            = ((m : ZMod p) ^ 2 * (((m : ZMod p) ^ 2)⁻¹)) *
                ((-1 : ZMod p) ^ (m - 1) * ((k : ZMod p) * ((k - 1).choose (m - 1) : ZMod p))) := by
              ring
        _ = (-1 : ZMod p) ^ (m - 1) * (k.choose m : ZMod p) * (m : ZMod p) := by
              rw [hm2_inv, one_mul, habsorbZ]; ring
        _ = ((k : ZMod p) * (k : ZMod p)⁻¹) * ((m : ZMod p) * (m : ZMod p)⁻¹) *
              ((-1 : ZMod p) ^ (m - 1) * (k.choose m : ZMod p) * (m : ZMod p)) := by
              rw [hk_inv, hm_inv, one_mul, one_mul]
        _ = (k : ZMod p) * (m : ZMod p) ^ 2 *
              ((k : ZMod p)⁻¹ * ((-1 : ZMod p) ^ (m - 1) * (k.choose m : ZMod p) /
                (m : ZMod p))) := by
              rw [div_eq_mul_inv]; ring
    rw [← hP_r, coeff_extract_by_units_sum P hP_deg hr1 hr_lt]
    have hsum_reduce :
        (∑ k ∈ Finset.Icc 1 (p - 1), P.eval (-(k : ZMod p)) * (-(k : ZMod p)) ^ (p - 1 - r)) =
          (-1 : ZMod p) ^ (p - 1 - r) *
            (truncatedMultipleHarmonicSum (ZMod p) (p - 1) ![1, n - 1] +
              truncatedMultipleHarmonicSum (ZMod p) (p - 1) ![n]) := by
      rw [truncatedMultipleHarmonicSum_zmod_pair_one,
        truncatedMultipleHarmonicSum_depth_one (ZMod p) (p - 1) ![n],
        mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hP_eval k hk]
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hk1
        (by have := (Finset.mem_Icc.mp hk).2; omega)
      have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem_k : k ∉ Finset.Icc 1 (k - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc_k, Finset.sum_insert hnotMem_k,
        show (-(k : ZMod p)) ^ (p - 1 - r) =
          (-1 : ZMod p) ^ (p - 1 - r) * (k : ZMod p) ^ (p - 1 - r) by
          rw [neg_eq_neg_one_mul, mul_pow]]
      have hpow_inv : (k : ZMod p)⁻¹ * (k : ZMod p) ^ (p - 1 - r) =
          (((k : ZMod p) ^ (n - 1))⁻¹) := by
        apply eq_inv_of_mul_eq_one_left
        calc
          ((k : ZMod p)⁻¹ * (k : ZMod p) ^ (p - 1 - r)) * (k : ZMod p) ^ (n - 1)
              = ((k : ZMod p) * (k : ZMod p)⁻¹) *
                  ((k : ZMod p) ^ (n - 2) * (k : ZMod p) ^ (p - 1 - r)) := by
                conv_lhs => arg 2; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
                ring
          _ = 1 := by
                rw [mul_inv_cancel₀ hk_ne, one_mul, ← pow_add,
                  show n - 2 + (p - 1 - r) = p - 1 by dsimp [r]; omega,
                  ZMod.pow_card_sub_one_eq_one hk_ne]
      have hpow_n : (((k : ZMod p) ^ (n - 1))⁻¹) * (k : ZMod p)⁻¹ = (((k : ZMod p) ^ n)⁻¹) := by
        rw [← mul_inv, ← pow_succ, show n - 1 + 1 = n by omega]
      simp only [Matrix.cons_val_zero]
      calc
        (k : ZMod p)⁻¹ * ((k : ZMod p)⁻¹ + ∑ j ∈ Finset.Icc 1 (k - 1), (j : ZMod p)⁻¹) *
            ((-1 : ZMod p) ^ (p - 1 - r) * (k : ZMod p) ^ (p - 1 - r))
            = (-1 : ZMod p) ^ (p - 1 - r) *
                (((k : ZMod p)⁻¹ * (k : ZMod p) ^ (p - 1 - r)) *
                  (∑ j ∈ Finset.Icc 1 (k - 1), (j : ZMod p)⁻¹) +
                ((k : ZMod p)⁻¹ * (k : ZMod p) ^ (p - 1 - r)) * (k : ZMod p)⁻¹) := by ring
        _ = (-1 : ZMod p) ^ (p - 1 - r) *
                ((∑ j ∈ Finset.Icc 1 (k - 1), (j : ZMod p)⁻¹) * (((k : ZMod p) ^ (n - 1))⁻¹)) +
              (-1 : ZMod p) ^ (p - 1 - r) * (((k : ZMod p) ^ n)⁻¹) := by
              rw [hpow_inv, hpow_n]; ring
    have hn_pos : (0 : ℕ) < (![n] : Fin 1 → ℕ) 0 := by
      simp only [Matrix.cons_val_zero]; omega
    rw [hsum_reduce, truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero ![n] hn_pos hnp,
      add_zero, truncatedMultipleHarmonicSum_zmod_one_sub_one hn hnp,
      show p - 1 - r = (p - n) + 1 by dsimp [r]; omega, pow_succ, mul_neg_one, neg_mul, neg_neg]
    rcases Nat.even_or_odd (p - n) with heven | hodd
    · rw [heven.neg_one_pow, one_mul]
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.cast_zero, mul_zero]
  · simp only [Nat.sub_self, List.replicate_zero, List.nil_append,
      intervalMultipleHarmonicSum_singleton, Ioo_zero_eq_Icc_one_sub_one]
    have hdepth1 := truncatedMultipleHarmonicSum_depth_one (ZMod p) (p - 1) ![2]
    simp only [Matrix.cons_val_zero] at hdepth1
    rw [← hdepth1, truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero ![2] (by decide) hnp]
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hsub_odd : Odd (p - 2) := ⟨k - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hsub_odd (by omega), Rat.cast_zero]

private lemma bernoulli_two_zmod_five :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    (bernoulli 2 : ZMod 5) = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hsum := sum_Icc_pow_div_prime_cast_zmod (p := 5) (m := 2) (by decide) (by decide)
  have hval : (((∑ k ∈ Finset.Icc 1 (5 - 1), k ^ 2) / 5 : ℕ) : ZMod 5) = 1 := by decide
  exact hsum.symm.trans hval

/-- Concrete non-vacuity witness at $p = 5$ and $n = 3$:
$H_4^{(\mathbb{Z}/5\mathbb{Z})}(1, 2) = 1 \ne 0$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_zmod_five_one_two :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    truncatedMultipleHarmonicSum (ZMod 5) 4 ![1, 2] = 1 ∧
      truncatedMultipleHarmonicSum (ZMod 5) 4 ![1, 2] ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have heq : truncatedMultipleHarmonicSum (ZMod 5) 4 ![1, 2] = 1 :=
    (truncatedMultipleHarmonicSum_zmod_one_sub_one (p := 5) (n := 3) (by decide) (by decide)).trans
      bernoulli_two_zmod_five
  exact ⟨heq, by rw [heq]; exact one_ne_zero⟩

/-- Concrete non-vacuity witness at $p = 5$ and $n = 3$:
$\zeta_{0,5}^{(\mathbb{Z}/5\mathbb{Z})}(1, 2) = 1 \ne 0$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem intervalMultipleHarmonicSum_zmod_five_one_two :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    intervalMultipleHarmonicSum (ZMod 5) 0 5 (List.replicate 1 1 ++ [2]) = 1 ∧
      intervalMultipleHarmonicSum (ZMod 5) 0 5 (List.replicate 1 1 ++ [2]) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have heq : intervalMultipleHarmonicSum (ZMod 5) 0 5 (List.replicate 1 1 ++ [2]) = 1 :=
    (intervalMultipleHarmonicSum_zmod_replicate_one_append_two (p := 5) (n := 3)
      (by decide) (by decide)).trans bernoulli_two_zmod_five
  exact ⟨heq, by rw [heq]; exact one_ne_zero⟩

end HessamiPilehroodTaurasoCongruence

end MultipleZeta
