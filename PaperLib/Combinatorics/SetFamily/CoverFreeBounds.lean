module

public import PaperLib.Combinatorics.SetFamily.GeneralizedCoverFree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Quantitative Bounds on Minimal Cover-Free Ground-Set Lengths

Foundational lower and upper bounds on the minimal cover-free ground-set length
$t(n, w, r)$ (`Finset.coverFreeLength n w r`):

1. **Füredi (1996) for $(1, r)$-cover-free families**: base case
   `PaperLib.Finset.coverFreeLength_one_one_ge` ($t(n, 1, 1) \ge \log n / \log 2$) and full bounds
   `PaperLib.Finset.coverFreeLength_one_ge_of_lt` ($r \ge 2$) and
   `PaperLib.Finset.coverFreeLength_one_ge` ($r \ge 1$) giving
   $t(n, 1, r) \ge \frac{1}{27} \min\{n, r^2 \log n / \log \max\{r, 2\}\}$.
2. **Upper bounds**: complete-graph edge-incidence bound
   `PaperLib.Finset.coverFreeLength_two_le_choose_two` ($t(n, 2, r) \le \binom{n}{2}$ for $n \ne 2$,
   with exception `PaperLib.Finset.coverFreeLength_two_two` at $n = 2$), probabilistic bound
   `PaperLib.Finset.coverFreeLength_le_prob`, and combined $w = 2$ bound
   `PaperLib.Finset.coverFreeLength_two_le` ($t(n, 2, r) \le 84 r^3 \log n$ for $n \ge 2, r \ge 1$).
3. **Small evaluations and sharpness**:
   `PaperLib.Finset.not_coverFreeLength_two_two_le_choose_two`,
   `PaperLib.Finset.coverFreeLength_three_two_one`, and
   `PaperLib.Finset.coverFreeLength_three_one_two`.

## Main declarations

- `PaperLib.Finset.coverFreeLength_one_one_ge`, `PaperLib.Finset.coverFreeLength_one_ge_of_lt`,
  `PaperLib.Finset.coverFreeLength_one_ge`.
- `PaperLib.Finset.coverFreeLength_two_two`, `PaperLib.Finset.coverFreeLength_two_le_choose_two`,
  `PaperLib.Finset.coverFreeLength_le_prob`, `PaperLib.Finset.coverFreeLength_two_le`.
- `PaperLib.Finset.not_coverFreeLength_two_two_le_choose_two`,
  `PaperLib.Finset.coverFreeLength_three_two_one`,
  `PaperLib.Finset.coverFreeLength_three_one_two`.

## References

* Lukas Michel, Alex Scott, *Lower bounds for graph reconstruction with maximal independent set
  queries*, arXiv:2404.03472 (2024) (source licensed under CC BY 4.0).
-/

open Finset

namespace PaperLib.Finset

/-! ### 1. Füredi's 1996 Lower Bound for $(1, r)$-Cover-Free Families -/

section Furedi

private lemma sum_Iic_choose_le {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (∑ i ∈ Iic d, (N.choose i : ℝ)) ≤ (Real.exp 1 * N / d) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (d : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hd_pos hN_pos
  have hx_le : x ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hdN)
  have h1 : x ^ d * ∑ i ∈ Iic d, (N.choose i : ℝ) ≤ Real.exp 1 ^ d := calc
    x ^ d * ∑ i ∈ Iic d, (N.choose i : ℝ)
        = ∑ i ∈ Iic d, (N.choose i : ℝ) * x ^ d := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ i ∈ Iic d, (N.choose i : ℝ) * x ^ i := sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le (mem_Iic.mp hi))
            (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (N + 1), (N.choose i : ℝ) * x ^ i := sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ by rw [mem_range]; have := mem_Iic.mp hi; omega) fun _ _ _ ↦ by positivity
    _ = (x + 1) ^ N := by
          rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
    _ ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
    _ = Real.exp 1 ^ d := by
          rw [← Real.exp_natCast_mul, show (N : ℝ) * x = d by simp only [x]; field_simp,
            ← Real.exp_natCast_mul, mul_one]
  exact ((le_div_iff₀' (pow_pos hx_pos d)).mpr h1).trans_eq
    (by rw [← div_pow]; congr 1; simp only [x]; field_simp)

private lemma exists_chunk_cover {α : Type*} [DecidableEq α] :
    ∀ (r' : ℕ) {k : ℕ} {F : Finset α}, 1 ≤ k → F.card ≤ r' * k →
      ∃ P : Finset (Finset α),
        P.card ≤ r' ∧ P.biUnion id = F ∧ ∀ C ∈ P, 1 ≤ C.card ∧ C.card ≤ k := by
  intro r'; induction r' with
  | zero =>
    intro k F _ hle
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hle))
    subst hF; exact ⟨∅, le_rfl, rfl, fun _ hC ↦ absurd hC (Finset.notMem_empty _)⟩
  | succ r' ih =>
    intro k F hk hle; by_cases hEmpty : F = ∅
    · subst hEmpty; exact ⟨∅, Nat.zero_le _, rfl, fun _ hC ↦ absurd hC (Finset.notMem_empty _)⟩
    · by_cases hFk : F.card ≤ k
      · exact ⟨{F}, by simp, by simp, fun C hC ↦ (Finset.mem_singleton.mp hC) ▸
          ⟨Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hEmpty), hFk⟩⟩
      · obtain ⟨C, hCF, hCcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ F.card)
        have hmul : (r' + 1) * k = r' * k + k := by ring
        obtain ⟨P', hP'c, hP'u, hP'm⟩ :=
          ih hk (by rw [Finset.card_sdiff_of_subset hCF, hCcard]; omega)
        refine ⟨insert C P', (Finset.card_insert_le C P').trans (by omega), ?_, fun D hD ↦ ?_⟩
        · rw [Finset.biUnion_insert, id_eq, hP'u, Finset.union_sdiff_of_subset hCF]
        · exact (Finset.mem_insert.mp hD).elim (fun h ↦ h ▸ ⟨by omega, by omega⟩) (hP'm D)

private lemma card_le_sum_Icc_choose_of_forall_card_le {t r₀ k : ℕ}
    {𝒢 : Finset (Finset (Fin t))} (h𝒢 : 𝒢.IsGenCoverFree 1 r₀) (hk : 1 ≤ k)
    (hcard : ∀ G ∈ 𝒢, G.card ≤ r₀ * k) :
    𝒢.card ≤ ∑ j ∈ Icc 1 k, t.choose j := by
  have hpriv : ∀ G : Finset (Fin t), ∃ C : Finset (Fin t),
      G ∈ 𝒢 → 1 ≤ C.card ∧ C.card ≤ k ∧ C ⊆ G ∧ ∀ H ∈ 𝒢.erase G, ¬ C ⊆ H := by
    intro G; by_cases hG : G ∈ 𝒢
    · obtain ⟨P, hPc, hPu, hPm⟩ := exists_chunk_cover r₀ hk (hcard G hG)
      have hcov : ∃ C ∈ P, ∀ H ∈ 𝒢.erase G, ¬ C ⊆ H := by
        by_contra! hall; choose H hHmem hCH using hall
        let ℬ : Finset (Finset (Fin t)) := P.attach.image fun C ↦ H C.val C.property
        obtain ⟨x, hxG, hxB⟩ := (isGenCoverFree_def 1 r₀ 𝒢).mp h𝒢 {G}
          (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hG) (Finset.card_singleton G) ℬ
          (fun B hB ↦ by
            obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hB
            have hm := Finset.mem_erase.mp (hHmem C hC)
            exact ⟨hm.2, fun hmem ↦ hm.1 (Finset.mem_singleton.mp hmem)⟩)
          (Finset.card_image_le.trans (by simpa [Finset.card_attach] using hPc))
        have hxG' : x ∈ P.biUnion id := hPu ▸ hxG G (Finset.mem_singleton_self G)
        rw [Finset.mem_biUnion] at hxG'; obtain ⟨C, hC, hxC⟩ := hxG'
        exact hxB (H C hC) (Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩)
          (hCH C hC hxC)
      obtain ⟨C, hCP, hCnot⟩ := hcov
      exact ⟨C, fun _ ↦ ⟨(hPm C hCP).1, (hPm C hCP).2,
        hPu ▸ Finset.subset_biUnion_of_mem id hCP, hCnot⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hG⟩
  choose C hC using hpriv
  let target : Finset (Finset (Fin t)) :=
    (Icc 1 k).biUnion fun j ↦ (Finset.univ : Finset (Fin t)).powersetCard j
  have htarget : target.card = ∑ j ∈ Icc 1 k, t.choose j := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
      exact fun S hS₁ hS₂ ↦ hne (hS₁.2.symm.trans hS₂.2)
  rw [← htarget]
  refine Finset.card_le_card_of_injOn C
    (fun G hG ↦ Finset.mem_biUnion.mpr ⟨(C G).card, Finset.mem_Icc.mpr ⟨(hC G hG).1, (hC G hG).2.1⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩)
    fun G₁ hG₁ G₂ hG₂ hEq ↦ by_contra fun hne ↦
      (hC G₁ hG₁).2.2.2 G₂ (Finset.mem_erase.mpr ⟨Ne.symm hne, hG₂⟩) (hEq ▸ (hC G₂ hG₂).2.2.1)

private lemma furedi_peel_step {α : Type*} [DecidableEq α] {r' : ℕ} (hr2 : 2 ≤ r')
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsGenCoverFree 1 r') {B : Finset α} (hB : B ∈ ℱ) :
    Set.InjOn (fun F : Finset α ↦ F \ B) (ℱ.erase B : Set (Finset α)) ∧
      ((ℱ.erase B).image (fun F ↦ F \ B)).IsGenCoverFree 1 (r' - 1) := by
  have hinj : Set.InjOn (fun F : Finset α ↦ F \ B) (ℱ.erase B : Set (Finset α)) := by
    intro F₁ hF₁ F₂ hF₂ hEq; dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_erase] at hF₁ hF₂; by_contra hne
    obtain ⟨x, hxF₁, hxℬ⟩ := (isGenCoverFree_def 1 r' ℱ).mp hℱ {F₁}
      (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hF₁.2) (Finset.card_singleton F₁) {B, F₂}
      (fun G hG ↦ by
        rcases Finset.mem_insert.mp hG with rfl | hG'
        · exact ⟨hB, fun hm ↦ hF₁.1 (Finset.mem_singleton.mp hm).symm⟩
        · rw [Finset.mem_singleton.mp hG']
          exact ⟨hF₂.2, fun hm ↦ hne (Finset.mem_singleton.mp hm).symm⟩)
      (Finset.card_le_two.trans hr2)
    have hm : x ∈ F₁ \ B := Finset.mem_sdiff.mpr
      ⟨hxF₁ F₁ (Finset.mem_singleton_self F₁), hxℬ B (Finset.mem_insert_self _ _)⟩
    rw [hEq, Finset.mem_sdiff] at hm
    exact hxℬ F₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hm.1
  refine ⟨hinj, ?_⟩; rw [isGenCoverFree_def]; intro 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard
  obtain ⟨G₀, rfl⟩ := Finset.card_eq_one.mp h𝒜card
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (h𝒜 G₀ (Finset.mem_singleton_self _))
  have hFer := Finset.mem_erase.mp hF
  let ℬ₀ : Finset (Finset α) := (ℱ.erase B).filter (fun G ↦ G \ B ∈ ℬ)
  have hℬ₀_img : ℬ₀.image (fun G ↦ G \ B) = ℬ := by
    ext T; simp only [ℬ₀, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨G, ⟨_, hGB⟩, hEq⟩ ↦ hEq ▸ hGB, fun hT ↦ by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp (hℬ T hT).1; exact ⟨G, ⟨hG, hT⟩, rfl⟩⟩
  have hℬ₀_card : ℬ₀.card = ℬ.card := by
    rw [← hℬ₀_img, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  obtain ⟨x, hxF, hxℬ₁⟩ := (isGenCoverFree_def 1 r' ℱ).mp hℱ {F}
    (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hFer.2) (Finset.card_singleton F) (insert B ℬ₀)
    (fun G hG ↦ (Finset.mem_insert.mp hG).elim
      (fun h ↦ h ▸ ⟨hB, fun hm ↦ hFer.1 (Finset.mem_singleton.mp hm).symm⟩)
      fun hG₀ ↦ by
        rw [Finset.mem_filter, Finset.mem_erase] at hG₀
        exact ⟨hG₀.1.2, fun hm ↦ (hℬ (F \ B) ((Finset.mem_singleton.mp hm) ▸ hG₀.2)).2
          (Finset.mem_singleton_self _)⟩)
    ((Finset.card_insert_le B ℬ₀).trans (by omega))
  refine ⟨x, fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ Finset.mem_sdiff.mpr
    ⟨hxF F (Finset.mem_singleton_self F), hxℬ₁ B (Finset.mem_insert_self _ _)⟩, fun T hT hxT ↦ ?_⟩
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp (hℬ T hT).1
  exact hxℬ₁ G (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hG, hT⟩))
    (Finset.mem_sdiff.mp hxT).1

private lemma furedi_peel {α : Type*} :
    ∀ (m : ℕ) {r' L : ℕ} {ℱ : Finset (Finset α)} {S : Finset α},
      m + 1 ≤ r' → ℱ.IsGenCoverFree 1 r' → (∀ F ∈ ℱ, Disjoint F S) →
      ∃ (i : ℕ) (𝒢 : Finset (Finset α)) (S' : Finset α),
        i ≤ m ∧ S ⊆ S' ∧ 𝒢.IsGenCoverFree 1 (r' - i) ∧ 𝒢.card + i = ℱ.card ∧
        (∀ G ∈ 𝒢, Disjoint G S') ∧
        ((i = m ∧ S.card + m * L ≤ S'.card) ∨ (i < m ∧ ∀ G ∈ 𝒢, G.card < L)) := by
  classical
  intro m; induction m with
  | zero =>
    intro r' L ℱ S _ hℱ hDisj
    exact ⟨0, ℱ, S, le_rfl, Subset.rfl, hℱ, rfl, hDisj, Or.inl ⟨rfl, by simp⟩⟩
  | succ m ih =>
    intro r' L ℱ S hr' hℱ hDisj
    by_cases hex : ∃ B ∈ ℱ, L ≤ B.card
    · obtain ⟨B, hB, hBL⟩ := hex
      obtain ⟨hinj, hℱ₁_cf⟩ := furedi_peel_step (by omega : 2 ≤ r') hℱ hB
      let ℱ₁ := (ℱ.erase B).image (fun F ↦ F \ B); let S₁ := S ∪ B
      have hℱ₁_card : ℱ₁.card + 1 = ℱ.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hB]
        have := Finset.card_pos.mpr ⟨B, hB⟩; omega
      have hDisj₁ : ∀ G ∈ ℱ₁, Disjoint G S₁ := fun G hG ↦ by
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG; rw [Finset.disjoint_union_right]
        exact ⟨(hDisj F (Finset.mem_erase.mp hF).2).mono_left Finset.sdiff_subset,
          Finset.disjoint_left.mpr fun _ hx hB' ↦ (Finset.mem_sdiff.mp hx).2 hB'⟩
      have hS₁_card : S.card + L ≤ S₁.card := by
        rw [Finset.card_union_of_disjoint (hDisj B hB).symm]; omega
      obtain ⟨i, 𝒢, S', him, hSS', h𝒢cf, h𝒢card, h𝒢disj, hbranch⟩ :=
        ih (r' := r' - 1) (L := L) (by omega) hℱ₁_cf hDisj₁
      have hcard_eq : 𝒢.card + (i + 1) = ℱ.card := by
        have : 𝒢.card + i = ℱ₁.card := h𝒢card; omega
      refine ⟨i + 1, 𝒢, S', Nat.succ_le_succ him, Finset.subset_union_left.trans hSS',
        by simpa only [Nat.sub_sub, add_comm i 1] using h𝒢cf, hcard_eq, h𝒢disj, ?_⟩
      exact hbranch.elim (fun ⟨hi_eq, hS'⟩ ↦ Or.inl ⟨congrArg Nat.succ hi_eq, by
        calc S.card + (m + 1) * L = S.card + L + m * L := by ring
          _ ≤ S₁.card + m * L := Nat.add_le_add_right hS₁_card _
          _ ≤ S'.card := hS'⟩) fun ⟨hlt, hs⟩ ↦ Or.inr ⟨Nat.succ_lt_succ hlt, hs⟩
    · push Not at hex
      exact ⟨0, ℱ, S, Nat.zero_le _, Subset.rfl, hℱ, rfl, hDisj, Or.inr ⟨Nat.succ_pos m, hex⟩⟩

private lemma two_ninths_sq_le_mul_half {r : ℕ} (hr : 2 ≤ r) :
    (2 / 9 : ℝ) * (r : ℝ) ^ 2 ≤ ((r / 2 : ℕ) : ℝ) * (((r + 1) / 2 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd r with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show (a + a) / 2 = a by omega, show (a + a + 1) / 2 = a by omega]; push_cast; nlinarith
  · rw [show (2 * a + 1) / 2 = a by omega, show (2 * a + 1 + 1) / 2 = a + 1 by omega]; push_cast
    have : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    nlinarith

private lemma log_le_three_log_of_lt_two_mul_sq {n r : ℕ} (hr : 2 ≤ r) (hn_pos : 1 ≤ n)
    (hlt : n < 2 * r ^ 2) : Real.log n ≤ 3 * Real.log r := by
  have h1 : 2 * r ^ 2 ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hr
  have h2 : r * r ^ 2 = r ^ 3 := by ring
  exact (Real.log_le_log (Nat.cast_pos.mpr hn_pos)
    (by exact_mod_cast (by omega : n ≤ r ^ 3) : (n : ℝ) ≤ (r : ℝ) ^ 3)).trans_eq
    (by rw [Real.log_pow]; norm_num)

/-- Base case of Füredi's lower bound at `w = 1, r = 1`: `Real.log n / Real.log 2 ≤ t(n, 1, 1)`
for all `2 ≤ n`. -/
public theorem coverFreeLength_one_one_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.log n / Real.log 2 ≤ coverFreeLength n 1 1 := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ coverFreeLength n 1 1 := by
    exact_mod_cast le_two_pow_coverFreeLength n 1 1
  exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr
    ((Real.log_le_log (Nat.cast_pos.mpr (by omega)) hpow).trans_eq (Real.log_pow 2 _))

private lemma furedi_large_regime {n r t : ℕ} (hr : 2 ≤ r) (hn_ge : 2 * r ^ 2 ≤ n)
    {ℱ : Finset (Finset (Fin t))} (hℱcard : ℱ.card = n) (hℱcf : ℱ.IsGenCoverFree 1 r)
    (ht_pow : n ≤ 2 ^ t) :
    (1 / 27 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ≤ t := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlogr : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  have hr_sq4 : 4 ≤ r ^ 2 := by nlinarith
  have hn8 : 8 ≤ n := by omega
  have hrn : r < n := by nlinarith
  set x : ℝ := Real.log ((n : ℝ) / 2) / (2 * Real.log r); set k : ℕ := Nat.floor x
  have hx_ge_one : 1 ≤ x := (one_le_div (by positivity)).mpr <|
    (show 2 * Real.log r = Real.log ((r : ℝ) ^ 2) by rw [Real.log_pow]; norm_num).symm ▸
      Real.log_le_log (by positivity) (by
        have : (2 : ℝ) * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hn_ge
        linarith)
  have hk_pos : 1 ≤ k := Nat.floor_pos.mpr hx_ge_one
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog_half_ge : (2 / 3 : ℝ) * Real.log n ≤ Real.log ((n : ℝ) / 2) := by
    have hpow : (n : ℝ) ^ 2 ≤ ((n : ℝ) / 2) ^ 3 := by
      have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
      have : 8 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have h1 : 2 * Real.log n ≤ 3 * Real.log ((n : ℝ) / 2) :=
      (by rw [Real.log_pow]; norm_num : 2 * Real.log n = Real.log ((n : ℝ) ^ 2)).symm ▸
        (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; norm_num)
    linarith
  have hk_gt_log : Real.log n / (6 * Real.log r) < (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one x; have hk_one : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hdiv : Real.log n / (3 * Real.log r) ≤ x :=
      (by ring : Real.log n / (3 * Real.log r) = ((2 / 3 : ℝ) * Real.log n) / (2 * Real.log r)) ▸
        div_le_div_of_nonneg_right hlog_half_ge (by positivity)
    have hhalf : Real.log n / (6 * Real.log r) =
        (1 / 2) * (Real.log n / (3 * Real.log r)) := by ring
    linarith
  have ht_ge_peel : (2 / 9 : ℝ) * (r : ℝ) ^ 2 * (k : ℝ) ≤ (t : ℝ) := by
    by_contra! ht_lt
    have hk_le_t : k ≤ t := by
      have hlog_t := (Real.log_le_log (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast ht_pow : (n : ℝ) ≤ (2 : ℝ) ^ t)).trans_eq (Real.log_pow 2 t)
      have hlog2_le : Real.log 2 ≤ Real.log r :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hr)
      have hlog_hlt : Real.log ((n : ℝ) / 2) < Real.log n := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        exact Real.log_lt_log (by positivity) (by linarith)
      have hkt : (k : ℝ) < (t : ℝ) := calc (k : ℝ) ≤ x := hk_le_x
        _ < Real.log n / (2 * Real.log r) := div_lt_div_of_pos_right hlog_hlt (by positivity)
        _ ≤ Real.log n / (2 * Real.log 2) := div_le_div_of_nonneg_left
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity) (by linarith)
        _ ≤ ((t : ℝ) * Real.log 2) / (2 * Real.log 2) :=
              div_le_div_of_nonneg_right hlog_t (by positivity)
        _ = (t : ℝ) / 2 := by have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
        _ ≤ (t : ℝ) := half_le_self (Nat.cast_nonneg t)
      exact_mod_cast hkt.le
    obtain ⟨i, 𝒢, S', him, _, h𝒢cf, h𝒢card, _, hbranch⟩ :=
      furedi_peel (r / 2) (L := ((r + 1) / 2) * k) (by omega) hℱcf
        (fun _ _ ↦ Finset.disjoint_empty_right _)
    rcases hbranch with ⟨_, hS'⟩ | ⟨_, hsmall⟩
    · have hS_le_t : S'.card ≤ t := by simpa [Fintype.card_fin] using S'.card_le_univ
      simp only [Finset.card_empty, zero_add] at hS'
      have h' : (((r / 2) * (((r + 1) / 2) * k) : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast hS'.trans hS_le_t
      push_cast at h'
      linarith [mul_le_mul_of_nonneg_right (two_ninths_sq_le_mul_half hr)
        (Nat.cast_nonneg (α := ℝ) k)]
    · have hsum_nat := card_le_sum_Icc_choose_of_forall_card_le h𝒢cf hk_pos fun G hG ↦ by
        have h1 := hsmall G hG; have h2 : (r + 1) / 2 ≤ r - i := by omega
        exact le_trans h1.le (Nat.mul_le_mul_right k h2)
      have hsum_real : (𝒢.card : ℝ) ≤ (Real.exp 1 * t / k) ^ k :=
        (by exact_mod_cast hsum_nat : (𝒢.card : ℝ) ≤ ∑ j ∈ Icc 1 k, (t.choose j : ℝ)).trans <|
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2)
            fun _ _ _ ↦ Nat.cast_nonneg _).trans (sum_Iic_choose_le hk_pos hk_le_t)
      have hbase_lt : Real.exp 1 * (t : ℝ) / (k : ℝ) < (r : ℝ) ^ 2 := by
        have h1 : Real.exp 1 * (t : ℝ) < 3 * ((2 / 9 : ℝ) * (r : ℝ) ^ 2 * (k : ℝ)) := by
          have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; nlinarith [Real.exp_one_lt_three]
        have h2 : 3 * ((2 / 9 : ℝ) * (r : ℝ) ^ 2 * (k : ℝ)) < (r : ℝ) ^ 2 * (k : ℝ) := by
          nlinarith [sq_pos_of_pos hr_pos]
        exact (div_lt_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (h1.trans h2)
      have hpow_lt := pow_lt_pow_left₀ hbase_lt (by positivity) (by omega : k ≠ 0)
      have hrpow_le : ((r : ℝ) ^ 2) ^ k ≤ (n : ℝ) / 2 := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log r)).mp hk_le_x]
      have hhalf : (n : ℝ) / 2 < (𝒢.card : ℝ) := by
        have : (n : ℝ) < 2 * (𝒢.card : ℝ) := by exact_mod_cast (by omega : n < 2 * 𝒢.card)
        linarith
      linarith
  calc (1 / 27 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r)
      = (2 / 9 : ℝ) * (r : ℝ) ^ 2 * (Real.log n / (6 * Real.log r)) := by ring
    _ ≤ (2 / 9 : ℝ) * (r : ℝ) ^ 2 * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_gt_log.le (by positivity)
    _ ≤ (t : ℝ) := ht_ge_peel

/-- **Füredi's 1996 Theorem** for `2 ≤ r` and `r < n`:
`(1 / 27 : ℝ) * min n (r ^ 2 * Real.log n / Real.log r) ≤ t(n, 1, r)`. -/
public theorem coverFreeLength_one_ge_of_lt {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) :
    (1 / 27 : ℝ) * min (n : ℝ) ((r : ℝ) ^ 2 * Real.log n / Real.log r) ≤
      coverFreeLength n 1 r := by
  set t := coverFreeLength n 1 r
  obtain ⟨ℱ, hℱcard, hℱcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n 1 r
  change ℱ.card = n at hℱcard
  have hlogr : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  by_cases hregime : n < 2 * r ^ 2
  · have hlog_le := log_le_three_log_of_lt_two_mul_sq hr (by omega) hregime
    obtain ⟨i, 𝒢, S', _, _, h𝒢cf, h𝒢card, _, hbranch⟩ :=
      furedi_peel (r / 2) (L := (r + 1) / 2) (by omega) hℱcf
        (fun _ _ ↦ Finset.disjoint_empty_right _)
    rcases hbranch with ⟨_, hS'⟩ | ⟨_, hsmall⟩
    · have ht_ge : ((r / 2 : ℕ) : ℝ) * (((r + 1) / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by
        have hS_le_t : S'.card ≤ t := by simpa [Fintype.card_fin] using S'.card_le_univ
        simp only [Finset.card_empty, zero_add] at hS'; exact_mod_cast hS'.trans hS_le_t
      have hquad : (r : ℝ) ^ 2 * Real.log n / Real.log r ≤ 3 * (r : ℝ) ^ 2 :=
        (div_le_iff₀ hlogr).mpr ((mul_le_mul_of_nonneg_left hlog_le (sq_nonneg (r : ℝ))).trans_eq
          (by ring))
      calc (1 / 27 : ℝ) * min (n : ℝ) ((r : ℝ) ^ 2 * Real.log n / Real.log r)
          ≤ (1 / 27 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ (1 / 27 : ℝ) * (3 * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hquad (by norm_num)
        _ ≤ (2 / 9 : ℝ) * (r : ℝ) ^ 2 := by nlinarith [sq_nonneg (r : ℝ)]
        _ ≤ (t : ℝ) := (two_ninths_sq_le_mul_half hr).trans ht_ge
    · have h𝒢_le_t : 𝒢.card ≤ t := by
        simpa using card_le_sum_Icc_choose_of_forall_card_le h𝒢cf le_rfl
          (fun G hG ↦ by have := hsmall G hG; omega)
      have hhalf : (n : ℝ) / 2 < (𝒢.card : ℝ) := by
        have : (n : ℝ) < 2 * (𝒢.card : ℝ) := by exact_mod_cast (by omega : n < 2 * 𝒢.card)
        linarith
      calc (1 / 27 : ℝ) * min (n : ℝ) ((r : ℝ) ^ 2 * Real.log n / Real.log r)
          ≤ (1 / 27 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ ≤ (n : ℝ) / 2 := by linarith
        _ ≤ (t : ℝ) := hhalf.le.trans (by exact_mod_cast h𝒢_le_t)
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      (furedi_large_regime hr (Nat.le_of_not_lt hregime) hℱcard hℱcf
        (le_two_pow_coverFreeLength n 1 r))

/-- Unified Füredi lower bound for all `1 ≤ r < n`, using `Real.log (max (r : ℝ) 2)` in the
denominator so the `r = 1` logarithmic bound is included cleanly without division by zero. -/
public theorem coverFreeLength_one_ge {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (1 / 27 : ℝ) * min (n : ℝ) ((r : ℝ) ^ 2 * Real.log n / Real.log (max (r : ℝ) 2)) ≤
      coverFreeLength n 1 r := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · rw [show max ((1 : ℕ) : ℝ) 2 = 2 by norm_num]
    have hlog_nn : 0 ≤ Real.log n / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        (Real.log_pos one_lt_two).le
    calc (1 / 27 : ℝ) * min (n : ℝ) (((1 : ℕ) : ℝ) ^ 2 * Real.log n / Real.log 2)
        ≤ (1 / 27 : ℝ) * (Real.log n / Real.log 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num); simp
      _ ≤ Real.log n / Real.log 2 := by linarith
      _ ≤ coverFreeLength n 1 1 := coverFreeLength_one_one_ge (by omega)
  · rw [max_eq_left (by exact_mod_cast hr2)]; exact coverFreeLength_one_ge_of_lt hr2 hrn

end Furedi

/-! ### 2. Upper Bounds for Cover-Free Families -/

section UpperBounds

/-- Exact value at `n = 2, w = 2`: `t(2, 2, r) = 2` for every `r` (showing why `n ≠ 2` is required
for `t(n, 2, r) ≤ n.choose 2`). -/
public theorem coverFreeLength_two_two (r : ℕ) : coverFreeLength 2 2 r = 2 := by
  apply le_antisymm
  · let ℱ : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
    have hcard : ℱ.card = 2 := Finset.card_pair (by decide)
    refine coverFreeLength_le_of_exists ⟨ℱ, hcard, fun 𝒜 h𝒜 h𝒜card ℬ hℬ _ ↦ ?_⟩
    have h𝒜eq : 𝒜 = ℱ :=
      Finset.eq_of_subset_of_card_le (fun A hA ↦ h𝒜 A hA) (by rw [h𝒜card, hcard])
    refine ⟨0, fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · rw [h𝒜eq] at hA; rcases Finset.mem_insert.mp hA with rfl | hA'
      · simp
      · rw [Finset.mem_singleton.mp hA']; simp
    · exfalso; have hBm := hℬ B hB; rw [h𝒜eq] at hBm; exact hBm.2 hBm.1
  · calc (2 : ℕ) = coverFreeLength 2 2 0 := coverFreeLength_two_two_zero.symm
      _ ≤ coverFreeLength 2 2 r := coverFreeLength_mono_right (Nat.zero_le r)

/-- Edge-incidence upper bound for `w = 2`: `t(n, 2, r) ≤ n.choose 2` whenever `n ≠ 2` (constructed
from the vertex-edge incidence family of the complete graph $K_n$). -/
public theorem coverFreeLength_two_le_choose_two (n r : ℕ) (hn : n ≠ 2) :
    coverFreeLength n 2 r ≤ n.choose 2 := by
  rcases lt_trichotomy n 2 with hlt | rfl | hgt
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | rfl
    · have hz : n = 0 := by omega
      subst hz; simp
    · exact coverFreeLength_le_of_exists ⟨({∅} : Finset (Finset (Fin 0))), Finset.card_singleton ∅,
        fun 𝒜 h𝒜 h𝒜card _ _ _ ↦ by
          have hle : 𝒜.card ≤ ({∅} : Finset (Finset (Fin (Nat.choose 1 2)))).card :=
            Finset.card_le_card (fun A hA ↦ h𝒜 A hA)
          simp only [Finset.card_singleton] at hle; omega⟩
  · exact absurd rfl hn
  · classical
    let E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
    have hE_card : E.card = n.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let inc : Fin n → Finset E := fun i ↦ Finset.univ.filter fun e : E ↦ i ∈ e.val
    have hinc_inj : Function.Injective inc := by
      intro i j hij; by_contra hne
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [Finset.card_univ, Fintype.card_fin]; exact (Finset.card_le_two).trans_lt hgt :
          ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have he_in : (⟨{i, k}, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (Ne.symm hk.1)⟩⟩ : E) ∈ inc i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      rw [hij, Finset.mem_filter] at he_in
      exact (Finset.mem_insert.mp he_in.2).elim (fun h ↦ hne h.symm)
        fun h ↦ hk.2 (Finset.mem_singleton.mp h).symm
    let ℱ : Finset (Finset E) := Finset.univ.image inc
    have hℱ_card : ℱ.card = n := by
      rw [Finset.card_image_of_injective _ hinc_inj, Finset.card_univ, Fintype.card_fin]
    have hℱ_cf : ℱ.IsGenCoverFree 2 r := by
      intro 𝒜 h𝒜 h𝒜card ℬ hℬ _
      obtain ⟨A₁, A₂, hA12, rfl⟩ := Finset.card_eq_two.mp h𝒜card
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (h𝒜 A₁ (Finset.mem_insert_self _ _))
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp
        (h𝒜 A₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      refine ⟨⟨{i, j}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (fun h ↦ hA12 (by rw [h]))⟩⟩, fun A hA ↦ ?_,
        fun B hB heB ↦ ?_⟩
      · rcases Finset.mem_insert.mp hA with rfl | hA'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hA']
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hℬ B hB).1
        rw [Finset.mem_filter] at heB
        rcases Finset.mem_insert.mp heB.2 with h | h
        · exact (hℬ (inc k) hB).2 (h ▸ Finset.mem_insert_self _ _)
        · exact (hℬ (inc k) hB).2
            ((Finset.mem_singleton.mp h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hle := coverFreeLength_le_fintype_card hℱ_cf
    rwa [hℱ_card, Fintype.card_coe, hE_card] at hle

private lemma sum_colWt_hits {n w r : ℕ} {p q : ℝ} (hpq : p + q = 1)
    {I J : Finset (Fin n)} (hIJ : Disjoint I J) (hI : I.card = w) (hJ : J.card = r) :
    ∑ c : Fin n → Bool,
        (if (∀ i ∈ I, c i = true) ∧ (∀ j ∈ J, c j = false)
          then ∏ i : Fin n, if c i then p else q else 0) =
      p ^ w * q ^ r := by
  classical
  let f : Fin n → Bool → ℝ := fun i b ↦
    if i ∈ I then (if b then p else 0) else if i ∈ J then (if b then 0 else q)
    else (if b then p else q)
  have hprod : ∀ c : Fin n → Bool,
      (∏ i : Fin n, f i (c i)) =
        if (∀ i ∈ I, c i = true) ∧ (∀ j ∈ J, c j = false)
          then ∏ i : Fin n, if c i then p else q else 0 := by
    intro c; split_ifs with hc
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hiI : i ∈ I
      · simp [f, hiI, hc.1 i hiI]
      · by_cases hiJ : i ∈ J <;> simp [f, hiI, hiJ, hc.2]
    · simp only [not_and, not_forall] at hc
      by_cases hcI : ∀ i ∈ I, c i = true
      · obtain ⟨j, hjJ, hcj⟩ := hc hcI
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp [f, Finset.disjoint_right.mp hIJ hjJ, hjJ, Bool.eq_true_of_not_eq_false hcj])
      · push Not at hcI; obtain ⟨i, hiI, hci⟩ := hcI
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [f, hiI, Bool.eq_false_of_not_eq_true hci])
  simp_rw [← hprod]; rw [← Fintype.prod_sum f]
  have hterm : ∀ i : Fin n, ∑ b : Bool, f i b = if i ∈ I then p else if i ∈ J then q else 1 := by
    intro i; rw [Fintype.sum_bool]
    by_cases hiI : i ∈ I <;> [simp [f, hiI]; by_cases hiJ : i ∈ J <;> simp [f, hiI, hiJ, hpq]]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, hI]
  have hcompl : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by ext i; simp
  have hinter : (Finset.univ \ I) ∩ J = J := Finset.inter_eq_right.mpr fun j hj ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hIJ hj⟩
  rw [hcompl, Finset.prod_ite, Finset.filter_mem_eq_inter, hinter, Finset.prod_const, hJ,
    Finset.prod_const_one, mul_one]

private lemma isGenCoverFree_of_matrix_hits {t n w r : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r)
    (hwr : w + r ≤ n) (M : Fin t → Fin n → Bool)
    (hM : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
      ∀ J ∈ ((Finset.univ : Finset (Fin n)) \ I).powersetCard r,
        ∃ x : Fin t, (∀ i ∈ I, M x i = true) ∧ (∀ j ∈ J, M x j = false)) :
    ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree w r := by
  classical
  let F : Fin n → Finset (Fin t) := fun i ↦ Finset.univ.filter fun x : Fin t ↦ M x i = true
  have hF_inj : Function.Injective F := by
    intro i₁ i₂ hEq; by_contra hne
    obtain ⟨I₁, hI₁s, hI₁c⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega : w - 1 ≤ ((Finset.univ.erase i₁).erase i₂).card)
    let I := insert i₁ I₁
    have hIcard : I.card = w := by
      rw [Finset.card_insert_of_notMem (fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hI₁s h)).2).1 rfl), hI₁c]; omega
    have hi₂notI : i₂ ∉ I := by
      simp only [I, Finset.mem_insert, not_or]
      exact ⟨Ne.symm hne, fun h ↦ (Finset.mem_erase.mp (hI₁s h)).1 rfl⟩
    obtain ⟨J₁, hJ₁s, hJ₁c⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₂notI⟩),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hIcard]; omega : r - 1 ≤ (((Finset.univ : Finset (Fin n)) \ I).erase i₂).card)
    let J := insert i₂ J₁
    have hJcard : J.card = r := by
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hJ₁s h)).1 rfl), hJ₁c]; omega
    have hJsub : J ⊆ Finset.univ \ I := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₂notI⟩, hJ₁s.trans (Finset.erase_subset _ _)⟩
    obtain ⟨x, hxI, hxJ⟩ := hM I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩)
      J (Finset.mem_powersetCard.mpr ⟨hJsub, hJcard⟩)
    have hx1 : x ∈ F i₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hxI i₁ (Finset.mem_insert_self _ _)⟩
    rw [hEq, Finset.mem_filter] at hx1
    have hfalse := hxJ i₂ (Finset.mem_insert_self _ _); rw [hx1.2] at hfalse; cases hfalse
  let ℱ : Finset (Finset (Fin t)) := Finset.univ.image F
  have hℱ_card : ℱ.card = n := by
    rw [Finset.card_image_of_injective _ hF_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨ℱ, hℱ_card, ?_⟩
  rw [isGenCoverFree_iff_card_eq (by rw [hℱ_card]; exact hwr)]
  intro 𝒜 h𝒜 ℬ hℬ; rw [Finset.mem_powersetCard] at h𝒜 hℬ
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ F i ∈ 𝒜
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ F j ∈ ℬ
  have hI_img : I.image F = 𝒜 := by
    ext A; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hA ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (h𝒜.1 hA); exact ⟨i, hA, rfl⟩⟩
  have hJ_img : J.image F = ℬ := by
    ext B; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hEq⟩ ↦ hEq ▸ hj, fun hB ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (hℬ.1 hB)).1
      exact ⟨j, hB, rfl⟩⟩
  have hJsub : J ⊆ Finset.univ \ I := fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    fun hjI ↦ (Finset.mem_sdiff.mp (hℬ.1 (Finset.mem_filter.mp hj).2)).2
      (Finset.mem_filter.mp hjI).2⟩
  obtain ⟨x, hxI, hxJ⟩ := hM I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    by simpa [← hI_img, Finset.card_image_of_injective _ hF_inj] using h𝒜.2⟩)
    J (Finset.mem_powersetCard.mpr ⟨hJsub,
    by simpa [← hJ_img, Finset.card_image_of_injective _ hF_inj] using hℬ.2⟩)
  refine ⟨x, fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · rw [← hI_img, Finset.mem_image] at hA; obtain ⟨i, hiI, rfl⟩ := hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI i hiI⟩
  · rw [← hJ_img, Finset.mem_image] at hB; obtain ⟨j, hjJ, rfl⟩ := hB
    rw [Finset.mem_filter]; rintro ⟨_, htrue⟩
    have hfalse := hxJ j hjJ; rw [htrue] at hfalse; cases hfalse

private lemma card_sigma_powersetCard {β : Type*} [DecidableEq β] {n w r : ℕ}
    {ℱ : Finset β} (hℱcard : ℱ.card = n) :
    ((ℱ.powersetCard w).sigma (fun 𝒜 ↦ (ℱ \ 𝒜).powersetCard r)).card =
      n.choose w * (n - w).choose r := by
  rw [Finset.card_sigma]
  have hsum : ∑ 𝒜 ∈ ℱ.powersetCard w, ((ℱ \ 𝒜).powersetCard r).card =
      ∑ _𝒜 ∈ ℱ.powersetCard w, (n - w).choose r := Finset.sum_congr rfl fun 𝒜 h𝒜 ↦ by
    rw [Finset.mem_powersetCard] at h𝒜
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset h𝒜.1, hℱcard, h𝒜.2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, hℱcard, smul_eq_mul]

/-- Probabilistic upper bound on `coverFreeLength n w r`: for `1 ≤ w`, `1 ≤ r`, and `w + r ≤ n`,
`t(n, w, r) ≤ ⌈((w + r)^(w + r + 1) / (w^w * r^r)) * log n⌉ + ⌈(w + r)^(w + r) / (w^w * r^r)⌉ + 1`.
-/
public theorem coverFreeLength_le_prob {n w r : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r) (hwr : w + r ≤ n) :
    coverFreeLength n w r ≤
      Nat.ceil (((w + r : ℝ) ^ (w + r + 1) / ((w : ℝ) ^ w * (r : ℝ) ^ r)) * Real.log n) +
        Nat.ceil ((w + r : ℝ) ^ (w + r) / ((w : ℝ) ^ w * (r : ℝ) ^ r)) + 1 := by
  classical
  set c₁ : ℝ := ((w + r : ℝ) ^ (w + r + 1) / ((w : ℝ) ^ w * (r : ℝ) ^ r)) * Real.log n
  set c₀ : ℝ := (w + r : ℝ) ^ (w + r) / ((w : ℝ) ^ w * (r : ℝ) ^ r)
  set t : ℕ := Nat.ceil c₁ + Nat.ceil c₀ + 1
  let p : ℝ := (w : ℝ) / ((w : ℝ) + (r : ℝ)); let q : ℝ := (r : ℝ) / ((w : ℝ) + (r : ℝ))
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hwr_pos : (0 : ℝ) < (w : ℝ) + (r : ℝ) := by positivity
  have hpq : p + q = 1 := by simp only [p, q, ← add_div]; exact div_self hwr_pos.ne'
  let colWt : (Fin n → Bool) → ℝ := fun c ↦ ∏ i : Fin n, if c i then p else q
  have hcolWt_sum : ∑ c : Fin n → Bool, colWt c = 1 := by
    have hps := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b then p else q)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hpq, Finset.prod_const_one] at hps
    exact hps.symm
  let hits (c : Fin n → Bool) (I J : Finset (Fin n)) : Prop :=
    (∀ i ∈ I, c i = true) ∧ (∀ j ∈ J, c j = false)
  let matWt : (Fin t → Fin n → Bool) → ℝ := fun M ↦ ∏ x : Fin t, colWt (M x)
  have hmatWt_nonneg : ∀ M, 0 ≤ matWt M := fun M ↦
    Finset.prod_nonneg fun x _ ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hmatWt_sum : ∑ M : Fin t → Fin n → Bool, matWt M = 1 := by
    rw [← Fintype.sum_pow colWt t, hcolWt_sum, one_pow]
  have hmat_miss : ∀ I J : Finset (Fin n), Disjoint I J → I.card = w → J.card = r →
      ∑ M : Fin t → Fin n → Bool, (if ∀ x : Fin t, ¬ hits (M x) I J then matWt M else 0) =
        (1 - p ^ w * q ^ r) ^ t := by
    intro I J hIJ hI hJ
    have hprod : ∀ M : Fin t → Fin n → Bool,
        (∏ x : Fin t, (if ¬ hits (M x) I J then colWt (M x) else 0)) =
          if ∀ x : Fin t, ¬ hits (M x) I J then matWt M else 0 := fun M ↦ by
      split_ifs with hM
      · exact Finset.prod_congr rfl fun x _ ↦ by simp [hM x]
      · push Not at hM; obtain ⟨x, hx⟩ := hM
        exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])
    simp_rw [← hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (c : Fin n → Bool) ↦
      if ¬ hits c I J then colWt c else 0)]
    have hcol_miss :
        ∑ c : Fin n → Bool, (if ¬ hits c I J then colWt c else 0) = 1 - p ^ w * q ^ r := by
      have hsplit : ∑ c : Fin n → Bool,
          ((if hits c I J then colWt c else 0) + (if ¬ hits c I J then colWt c else 0)) =
            ∑ c : Fin n → Bool, colWt c :=
        Finset.sum_congr rfl fun c _ ↦ by by_cases h : hits c I J <;> simp [h]
      rw [Finset.sum_add_distrib, hcolWt_sum, sum_colWt_hits hpq hIJ hI hJ] at hsplit; linarith
    simp_rw [hcol_miss, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let pairs := ((Finset.univ : Finset (Fin n)).powersetCard w).sigma
    fun I ↦ ((Finset.univ : Finset (Fin n)) \ I).powersetCard r
  have hpairs_card : pairs.card = n.choose w * (n - w).choose r :=
    card_sigma_powersetCard (by rw [Finset.card_univ, Fintype.card_fin])
  have hpairs_lt : (pairs.card : ℝ) * (1 - p ^ w * q ^ r) ^ t < 1 := by
    have hprob_eq : p ^ w * q ^ r = ((w : ℝ) ^ w * (r : ℝ) ^ r) / (w + r : ℝ) ^ (w + r) := by
      simp only [p, q, div_pow]; rw [div_mul_div_comm, ← pow_add]
    have h1_sub : 0 ≤ 1 - p ^ w * q ^ r := by
      have hp1 : p ≤ 1 := (div_le_one hwr_pos).mpr (by linarith)
      have hq1 : q ≤ 1 := (div_le_one hwr_pos).mpr (by linarith)
      have hpow1 : p ^ w * q ^ r ≤ 1 * 1 := mul_le_mul
        (pow_le_one₀ (div_nonneg hw_pos.le hwr_pos.le) hp1)
        (pow_le_one₀ (div_nonneg hr_pos.le hwr_pos.le) hq1) (by positivity) zero_le_one
      linarith
    have hexp_bound : (1 - p ^ w * q ^ r) ^ t ≤ Real.exp (-((t : ℝ) * (p ^ w * q ^ r))) := by
      have hexp1 : 1 - p ^ w * q ^ r ≤ Real.exp (-(p ^ w * q ^ r)) := by
        linarith [Real.add_one_le_exp (-(p ^ w * q ^ r))]
      calc (1 - p ^ w * q ^ r) ^ t ≤ (Real.exp (-(p ^ w * q ^ r))) ^ t :=
            pow_le_pow_left₀ h1_sub hexp1 t
        _ = Real.exp (-((t : ℝ) * (p ^ w * q ^ r))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hn_choose_le : pairs.card ≤ n ^ (w + r) := by
      rw [hpairs_card, pow_add]; exact Nat.mul_le_mul (Nat.choose_le_pow n w)
        ((Nat.choose_le_pow (n - w) r).trans (Nat.pow_le_pow_left (Nat.sub_le n w) r))
    have ht_ge_bound : (w + r : ℝ) * Real.log n + 1 ≤ (t : ℝ) * (p ^ w * q ^ r) := by
      have ht_cast : (t : ℝ) = (Nat.ceil c₁ : ℝ) + (Nat.ceil c₀ : ℝ) + 1 := by simp [t]
      have ht_ge : c₁ + c₀ ≤ (t : ℝ) := by linarith [Nat.le_ceil c₁, Nat.le_ceil c₀]
      have hmul := mul_le_mul_of_nonneg_right ht_ge (by positivity : 0 ≤ p ^ w * q ^ r)
      have hsimp : (c₁ + c₀) * (p ^ w * q ^ r) = (w + r : ℝ) * Real.log n + 1 := by
        simp only [c₁, c₀, hprob_eq]; rw [pow_succ]
        have hwr_ne : (w : ℝ) + (r : ℝ) ≠ 0 := hwr_pos.ne'
        have hpow_ne : (w : ℝ) ^ w * (r : ℝ) ^ r ≠ 0 := by positivity
        field_simp
      linarith
    have hnpow_eq : ((n : ℝ) ^ (w + r)) = Real.exp ((w + r : ℝ) * Real.log n) := by
      calc ((n : ℝ) ^ (w + r)) = (Real.exp (Real.log n)) ^ (w + r) := by
            rw [Real.exp_log (Nat.cast_pos.mpr (by omega))]
        _ = Real.exp (((w + r : ℕ) : ℝ) * Real.log n) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp ((w + r : ℝ) * Real.log n) := by push_cast; ring
    calc (pairs.card : ℝ) * (1 - p ^ w * q ^ r) ^ t
        ≤ ((n : ℝ) ^ (w + r)) * Real.exp (-((t : ℝ) * (p ^ w * q ^ r))) :=
          mul_le_mul (by exact_mod_cast hn_choose_le) hexp_bound
            (pow_nonneg h1_sub t) (by positivity)
      _ = Real.exp ((w + r : ℝ) * Real.log n - (t : ℝ) * (p ^ w * q ^ r)) := by
            rw [hnpow_eq, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hex_good : ∃ M : Fin t → Fin n → Bool, ∀ ij ∈ pairs, ∃ x : Fin t, hits (M x) ij.1 ij.2 := by
    by_contra! hall
    have hge : ∑ M : Fin t → Fin n → Bool, matWt M ≤ ∑ M : Fin t → Fin n → Bool,
        matWt M * ∑ ij ∈ pairs, if ∀ x : Fin t, ¬ hits (M x) ij.1 ij.2 then 1 else 0 :=
      Finset.sum_le_sum fun M _ ↦ by
        obtain ⟨ij, hij, hm⟩ := hall M
        exact le_mul_of_one_le_right (hmatWt_nonneg M) <|
          (by simp [hm] : (1 : ℝ) = if ∀ x : Fin t, ¬ hits (M x) ij.1 ij.2 then 1 else 0).trans_le
            (Finset.single_le_sum (f := fun ij' ↦
              if ∀ x : Fin t, ¬ hits (M x) ij'.1 ij'.2 then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) hij)
    have heq : (∑ M : Fin t → Fin n → Bool,
        matWt M * ∑ ij ∈ pairs, if ∀ x : Fin t, ¬ hits (M x) ij.1 ij.2 then 1 else 0) =
        ∑ ij ∈ pairs, ∑ M : Fin t → Fin n → Bool,
          if ∀ x : Fin t, ¬ hits (M x) ij.1 ij.2 then matWt M else 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> ring
    have hpair_eq : ∀ ij ∈ pairs, ∑ M : Fin t → Fin n → Bool,
        (if ∀ x : Fin t, ¬ hits (M x) ij.1 ij.2 then matWt M else 0) = (1 - p ^ w * q ^ r) ^ t := by
      rintro ⟨I, J⟩ hIJ
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hIJ
      exact hmat_miss I J (Finset.disjoint_left.mpr fun i hiI hiJ ↦
        (Finset.mem_sdiff.mp (hIJ.2.1 hiJ)).2 hiI) hIJ.1.2 hIJ.2.2
    rw [hmatWt_sum, heq, Finset.sum_congr rfl hpair_eq, Finset.sum_const, nsmul_eq_mul] at hge
    linarith
  obtain ⟨M, hM⟩ := hex_good
  obtain ⟨ℱ, hℱc, hℱcf⟩ := isGenCoverFree_of_matrix_hits hw hr hwr M fun I hI J hJ ↦
    hM ⟨I, J⟩ (Finset.mem_sigma.mpr ⟨hI, hJ⟩)
  exact coverFreeLength_le_of_exists ⟨ℱ, hℱc, hℱcf⟩

/-- Explicit asymptotic upper bound at `w = 2`: for all `2 ≤ n` and `1 ≤ r`,
`t(n, 2, r) ≤ 84 * r ^ 3 * Real.log n`. -/
public theorem coverFreeLength_two_le {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (coverFreeLength n 2 r : ℝ) ≤ 84 * (r : ℝ) ^ 3 * Real.log n := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  by_cases hn_eq : n = 2
  · subst hn_eq; rw [coverFreeLength_two_two]; push_cast
    have : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr_ge1; nlinarith
  · by_cases hreg : n < 2 + r
    · have h3 : 3 ≤ n := by omega
      have hchoose_le : n.choose 2 ≤ r ^ 2 := by
        have h1 : n * (n - 1) ≤ (2 * r) * r := Nat.mul_le_mul (by omega) (by omega)
        have h2 : (2 * r) * r / 2 = r ^ 2 := by
          rw [show (2 * r) * r = 2 * r ^ 2 by ring, Nat.mul_div_cancel_left _ (by omega)]
        rw [Nat.choose_two_right]; exact (Nat.div_le_div_right h1).trans_eq h2
      have hle_real : (coverFreeLength n 2 r : ℝ) ≤ (r : ℝ) ^ 3 := by
        have h1 : (coverFreeLength n 2 r : ℝ) ≤ (r : ℝ) ^ 2 := by
          exact_mod_cast (coverFreeLength_two_le_choose_two n r hn_eq).trans hchoose_le
        nlinarith [sq_nonneg (r : ℝ)]
      have hlogn : 1 ≤ Real.log n :=
        (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast h3))
      nlinarith [pow_pos hr_pos 3]
    · have hprob := coverFreeLength_le_prob (n := n) (w := 2) (r := r)
        (by omega) hr (by omega)
      have hlogn : 1 ≤ Real.log n :=
        (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
      have hexp2 : ((2 + (r : ℝ)) / (r : ℝ)) ^ r ≤ 9 := by
        rw [show (2 + (r : ℝ)) / (r : ℝ) = 2 / (r : ℝ) + 1 by field_simp]
        have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (2 / (r : ℝ))) r
        have h2 : (Real.exp (2 / (r : ℝ))) ^ r = Real.exp 2 := by
          rw [← Real.exp_natCast_mul]; congr 1; field_simp
        have h3 : Real.exp 2 ≤ 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
        exact h1.trans (h2.trans_le h3)
      have hbase_le : (2 + r : ℝ) ^ (2 + r) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r) ≤
          (81 / 4 : ℝ) * (r : ℝ) ^ 2 := by
        rw [show (2 + r : ℝ) ^ (2 + r) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r) =
          ((2 + (r : ℝ)) ^ 2 / 4) * ((2 + (r : ℝ)) / (r : ℝ)) ^ r by
            rw [pow_add, pow_two, div_pow]; ring]
        have hsq : (2 + (r : ℝ)) ^ 2 / 4 ≤ (9 / 4 : ℝ) * (r : ℝ) ^ 2 := by nlinarith
        exact (mul_le_mul hsq hexp2 (by positivity) (by positivity)).trans_eq (by ring)
      have hratio2_le :
          (2 + r : ℝ) ^ (2 + r + 1) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r) ≤
            (243 / 4 : ℝ) * (r : ℝ) ^ 3 := by
        rw [pow_succ']
        calc (2 + (r : ℝ)) * (2 + r : ℝ) ^ (2 + r) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r)
            = (2 + (r : ℝ)) * ((2 + r : ℝ) ^ (2 + r) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r)) := by ring
          _ ≤ (3 * (r : ℝ)) * ((81 / 4 : ℝ) * (r : ℝ) ^ 2) :=
                mul_le_mul (by linarith) hbase_le (by positivity) (by positivity)
          _ = (243 / 4 : ℝ) * (r : ℝ) ^ 3 := by ring
      have hceil1 : (Nat.ceil (((2 + r : ℝ) ^ (2 + r + 1) /
            ((2 : ℝ) ^ 2 * (r : ℝ) ^ r)) * Real.log n) : ℝ) ≤
          (243 / 4 : ℝ) * (r : ℝ) ^ 3 * Real.log n + 1 := by
        have hlt := Nat.ceil_lt_add_one (by positivity :
          0 ≤ ((2 + r : ℝ) ^ (2 + r + 1) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r)) * Real.log n)
        have := mul_le_mul_of_nonneg_right hratio2_le (by linarith : 0 ≤ Real.log n); linarith
      have hceil2 : (Nat.ceil ((2 + r : ℝ) ^ (2 + r) /
            ((2 : ℝ) ^ 2 * (r : ℝ) ^ r)) : ℝ) ≤ (81 / 4 : ℝ) * (r : ℝ) ^ 3 + 1 := by
        have hlt := Nat.ceil_lt_add_one (by positivity :
          0 ≤ (2 + r : ℝ) ^ (2 + r) / ((2 : ℝ) ^ 2 * (r : ℝ) ^ r))
        have : (81 / 4 : ℝ) * (r : ℝ) ^ 2 ≤ (81 / 4 : ℝ) * (r : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (r : ℝ)]
        linarith
      have hprob_real := (Nat.cast_le (α := ℝ)).mpr hprob; push_cast at hprob_real
      have hr3 : 1 ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr_ge1
      have h3_le : (3 : ℝ) ≤ 3 * (r : ℝ) ^ 3 * Real.log n := by nlinarith
      have h81_le : (81 / 4 : ℝ) * (r : ℝ) ^ 3 ≤ (81 / 4 : ℝ) * (r : ℝ) ^ 3 * Real.log n := by
        nlinarith [pow_pos hr_pos 3]
      linarith

end UpperBounds

/-! ### 3. Concrete Small Evaluations and Sharpness -/

section Witnesses

private lemma fin_two_eq_erase_empty {ℱ : Finset (Finset (Fin 2))}
    (hcard : ℱ.card = 3) (hnot : (∅ : Finset (Fin 2)) ∉ ℱ) :
    ℱ = Finset.univ.erase ∅ := by
  refine Finset.eq_of_subset_of_card_le
    (fun A hA ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hA), Finset.mem_univ _⟩) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, hcard]; decide

private lemma coverFreeLength_three_eq_two_of_lt {w r : ℕ} (hlt : coverFreeLength 3 w r < 3) :
    coverFreeLength 3 w r = 2 := by
  have hpow := le_two_pow_coverFreeLength 3 w r
  by_contra hne
  have : 2 ^ coverFreeLength 3 w r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Negative sharpness witness for `coverFreeLength_two_le_choose_two`: at `n = 2`,
`t(2, 2, 0) = 2 > 1 = 2.choose 2`, so the `n ≠ 2` hypothesis cannot be dropped. -/
public theorem not_coverFreeLength_two_two_le_choose_two :
    ¬ (coverFreeLength 2 2 0 ≤ Nat.choose 2 2) := by
  rw [coverFreeLength_two_two]; decide

/-- Exact small evaluation `t(3, 2, 1) = 3`, showing sharpness of
`coverFreeLength_two_le_choose_two` at `n = 3`. -/
public theorem coverFreeLength_three_two_one : coverFreeLength 3 2 1 = 3 := by
  apply le_antisymm ((coverFreeLength_two_le_choose_two 3 1 (by decide)).trans (by decide))
  by_contra! hlt
  obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength 3 2 1
  by_cases hempty : (∅ : Finset (Fin (coverFreeLength 3 2 1))) ∈ ℱ
  · obtain ⟨A, hA⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hempty, hcard]; decide)
    rw [Finset.mem_erase] at hA
    obtain ⟨x, hx, _⟩ := (isGenCoverFree_def 2 1 ℱ).mp hcf {∅, A}
      (fun B hB ↦ by rcases Finset.mem_insert.mp hB with rfl | hB'
                     · exact hempty
                     · rw [Finset.mem_singleton.mp hB']; exact hA.2)
      (Finset.card_pair hA.1.symm) ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) (Nat.zero_le 1)
    exact Finset.notMem_empty x (hx ∅ (Finset.mem_insert_self _ _))
  · have hge2 := coverFreeLength_three_eq_two_of_lt hlt
    revert ℱ; rw [hge2]; intro ℱ hcard hcf hempty
    have hℱ_eq := fin_two_eq_erase_empty hcard hempty
    obtain ⟨x, hx, _⟩ := (isGenCoverFree_def 2 1 ℱ).mp hcf {({0} : Finset (Fin 2)), {1}}
      (fun B hB ↦ by
        rw [hℱ_eq, Finset.mem_erase]; rcases Finset.mem_insert.mp hB with rfl | hB'
        · exact ⟨by decide, Finset.mem_univ _⟩
        · rw [Finset.mem_singleton.mp hB']; exact ⟨by decide, Finset.mem_univ _⟩)
      (Finset.card_pair (by decide)) ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) (Nat.zero_le 1)
    have hx0 : x = 0 := Finset.mem_singleton.mp (hx {0} (Finset.mem_insert_self _ _))
    have hx1 : x = 1 :=
      Finset.mem_singleton.mp (hx {1} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact absurd (hx0.symm.trans hx1) (by decide)

/-- Exact small evaluation `t(3, 1, 2) = 3`. -/
public theorem coverFreeLength_three_one_two : coverFreeLength 3 1 2 = 3 := by
  apply le_antisymm
  · exact coverFreeLength_le_of_exists ⟨(Finset.univ : Finset (Fin 3)).image singleton,
      by rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_fin], isGenCoverFree_one_iff.mpr (isCoverFree_singletons 2 _)⟩
  · by_contra! hlt; have hge2 := coverFreeLength_three_eq_two_of_lt hlt
    obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength 3 1 2
    revert ℱ; rw [hge2]; intro ℱ hcard hcf
    have hℱ_eq := fin_two_eq_erase_empty hcard fun h ↦ by
      obtain ⟨x, hx, _⟩ := (isGenCoverFree_def 1 2 ℱ).mp hcf {∅}
        (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ h) (Finset.card_singleton ∅) ∅
        (fun _ hb ↦ absurd hb (Finset.notMem_empty _)) (Nat.zero_le 2)
      exact Finset.notMem_empty x (hx ∅ (Finset.mem_singleton_self ∅))
    have hm : ∀ S : Finset (Fin 2), S.Nonempty → S ∈ ℱ := fun S hS ↦
      hℱ_eq ▸ Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr hS, Finset.mem_univ _⟩
    obtain ⟨x, hx2, hx01⟩ := (isGenCoverFree_def 1 2 ℱ).mp hcf {{0, 1}}
      (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hm {0, 1} (by decide))
      (Finset.card_singleton _) {{0}, {1}}
      (fun B hB ↦ by rcases Finset.mem_insert.mp hB with rfl | hB'
                     · exact ⟨hm {0} (by decide), by decide⟩
                     · rw [Finset.mem_singleton.mp hB']; exact ⟨hm {1} (by decide), by decide⟩)
      Finset.card_le_two
    rcases Finset.mem_insert.mp (hx2 {0, 1} (Finset.mem_singleton_self _)) with rfl | hx'
    · exact hx01 {0} (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp hx'] at hx01
      exact hx01 {1} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_singleton_self _)

end Witnesses

end PaperLib.Finset
