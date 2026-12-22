module

public import PaperLib.Combinatorics.SetFamily.HausslerPacking

/-!
# Primal-Shatter and Shallow Packing Lemma

This module proves unconditionally under standard Lean axioms the **Mustafa–Chazelle–Welzl
Primal-Shatter (Shallow) Packing Lemma** (Chazelle–Welzl 1989; Matoušek 1999; Mustafa 2016) for
finite set families of bounded Vapnik–Chervonenkis dimension whose traces satisfy a polynomial
shatter bound of degree `p`.

When a family `𝒜 ⊆ X.powerset` has `𝒜.vcDim ≤ d` and simultaneously satisfies the primal-shatter
bound `(#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁` for every subset `U ⊆ X`, Haussler's
exponent `d` in `(|X| / s) ^ d` improves to the trace exponent `p`:

1. **Explicit shallow-packing constant**: defines
   `Finset.shallowPackingConst d p C₀ C₁ = 2 * (C₀ + C₁) * (8 * d + 4) ^ p` together with its
   definitional unfolding and positivity / unit-lower-bound API.
2. **Trace-bounded double-counting inequality**: proves `Finset.shallow_double_count_ineq`,
   combining the weighted `1`-inclusion graph edge bound on `k`-element traces with fiberwise
   Hamming-separation double counting under an arbitrary uniform upper bound `B` on
   `(k - 1)`-traces.
3. **Primal-shatter / shallow packing theorems**: proves
   `Finset.card_le_max_one_of_vcDim_le_of_card_trace_le_pow` for all `0 < s` and
   `Finset.card_le_of_vcDim_le_of_card_trace_le_pow` under `0 < s ≤ #X`, together with
   `Finset.IsHammingSeparated` dot-notation corollaries.
4. **Greedy `s`-net and `2s`-diameter partition corollaries**: extracts a maximal `s`-separated
   subfamily `ℳ ⊆ 𝒜` of cardinality at most `shallowPackingConst d p C₀ C₁ * (#X / s) ^ p` whose
   closed `s`-Hamming balls cover `𝒜`, and partitions any indexed family with `(univ.image N)`
   satisfying the trace bound into parts of Hamming diameter at most `2 * s`.
5. **Non-vacuity and hypothesis-sharpness witnesses**: constructs a joint non-vacuity witness on
   `Fin 4`, a quadratic-vs-linear separation witness on `Fin 110` demonstrating that the
   polynomial trace bound cannot be omitted when `p < d`, and a large-`s` threshold witness on
   `Fin 4` showing that `s ≤ #X` (or `max 1`) is necessary.

## Main declarations

- `Finset.shallowPackingConst`, `Finset.shallowPackingConst_def`,
  `Finset.shallowPackingConst_nonneg`, `Finset.shallowPackingConst_pos`,
  `Finset.one_le_shallowPackingConst`: explicit constant API.
- `Finset.shallow_double_count_ineq`: general trace-bounded Haussler–Mustafa double-counting
  inequality.
- `Finset.card_le_max_one_of_vcDim_le_of_card_trace_le_pow`,
  `Finset.card_le_of_vcDim_le_of_card_trace_le_pow`,
  `Finset.IsHammingSeparated.card_le_max_one_of_vcDim_le_of_card_trace_le_pow`,
  `Finset.IsHammingSeparated.card_le_of_vcDim_le_of_card_trace_le_pow`: primal-shatter / shallow
  packing bounds.
- `Finset.exists_subset_isHammingSeparated_card_le_max_one_of_card_trace_le_pow`,
  `Finset.exists_subset_isHammingSeparated_card_le_of_card_trace_le_pow`,
  `Finset.exists_partition_card_symmDiff_le_of_card_trace_le_pow`: greedy `s`-packing cover and
  `2s`-diameter partition corollaries.
- `Finset.exists_shallowPacking_witness_fin_four`,
  `Finset.exists_shallowPacking_trace_sharpness`,
  `Finset.exists_shallowPacking_threshold_sharpness`: non-vacuity and sharpness witnesses.

## References

* Gleb Smirnov, *Optimal discrepancy for triangles*, arXiv:2610.00375 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Explicit shallow-packing constant -/

section Constant

/-- Explicit constant `2 * (C₀ + C₁) * (8 * d + 4) ^ p` in the primal-shatter (shallow) packing
bound for set families of VC-dimension at most `d` and polynomial trace growth
`C₀ * (#U) ^ p + C₁`. -/
def shallowPackingConst (d p : ℕ) (C₀ C₁ : ℝ) : ℝ :=
  2 * (C₀ + C₁) * (8 * (d : ℝ) + 4) ^ p

/-- Definitional unfolding of `Finset.shallowPackingConst`. -/
theorem shallowPackingConst_def (d p : ℕ) (C₀ C₁ : ℝ) :
    shallowPackingConst d p C₀ C₁ = 2 * (C₀ + C₁) * (8 * (d : ℝ) + 4) ^ p := by
  rfl

/-- Nonnegativity of `Finset.shallowPackingConst` when `0 ≤ C₀` and `0 ≤ C₁`. -/
theorem shallowPackingConst_nonneg {d p : ℕ} {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    0 ≤ shallowPackingConst d p C₀ C₁ := by
  rw [shallowPackingConst_def]
  positivity

/-- Strict positivity of `Finset.shallowPackingConst` when `0 ≤ C₀` and `0 < C₁`. -/
theorem shallowPackingConst_pos {d p : ℕ} {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) :
    0 < shallowPackingConst d p C₀ C₁ := by
  rw [shallowPackingConst_def]
  positivity

/-- Unit lower bound `1 ≤ shallowPackingConst d p C₀ C₁` when `0 ≤ C₀` and `1 ≤ C₁`. -/
theorem one_le_shallowPackingConst {d p : ℕ} {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) :
    1 ≤ shallowPackingConst d p C₀ C₁ := by
  rw [shallowPackingConst_def]
  have hpow : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) ^ p :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  nlinarith

end Constant

/-! ### 2. General trace-bounded double-counting inequality -/

section DoubleCounting

variable {α : Type*} [DecidableEq α]

/-- Exact double-counting bijection between pairs `(W, x)` with `W ∈ X.powersetCard k, x ∈ W` and
pairs `(U, x)` with `U ∈ X.powersetCard (k - 1), x ∈ X \ U`. -/
private lemma sum_powersetCard_erase (X : Finset α) {k : ℕ} (hk : 1 ≤ k)
    (f : Finset α → α → ℕ) :
    ∑ W ∈ X.powersetCard k, ∑ x ∈ W, f (W.erase x) x =
      ∑ U ∈ X.powersetCard (k - 1), ∑ x ∈ X \ U, f U x := by
  rw [(sum_sigma (X.powersetCard k) (fun W ↦ W) (fun p ↦ f (p.1.erase p.2) p.2)).symm,
    (sum_sigma (X.powersetCard (k - 1)) (fun U ↦ X \ U) (fun p ↦ f p.1 p.2)).symm]
  refine sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨W, x⟩ hp
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp ⊢
    exact ⟨⟨(erase_subset x W).trans hp.1.1, by rw [card_erase_of_mem hp.2, hp.1.2]⟩,
      hp.1.1 hp.2, notMem_erase x W⟩
  · rintro ⟨W₁, x₁⟩ hp₁ ⟨W₂, x₂⟩ hp₂ h
    simp only [mem_sigma] at hp₁ hp₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨hW, rfl⟩
    exact Sigma.ext (by rw [← insert_erase hp₁.2, ← insert_erase hp₂.2, hW]) HEq.rfl
  · rintro ⟨U, x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h
    refine ⟨⟨insert x U, x⟩, ?_, by simp [erase_insert h.2.2]⟩
    simp only [mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
    exact ⟨insert_subset_iff.mpr ⟨h.2.1, h.1.1⟩, by
      rw [card_insert_of_notMem h.2.2, h.1.2]; omega⟩

/-- Fiber decomposition of the weighted directed unit-distance sum on `𝒜.trace W` by the
coordinate `x ∈ W` at which the two trace sets differ. -/
private lemma sum_min_unitDistDirectedPairs_trace (𝒜 : Finset (Finset α)) (W : Finset α) :
    ∑ p ∈ unitDistDirectedPairs (𝒜.trace W),
        min #{A ∈ 𝒜 | W ∩ A = p.1} #{A ∈ 𝒜 | W ∩ A = p.2} =
      ∑ x ∈ W, ∑ T ∈ 𝒜.trace (W.erase x),
        min #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} := by
  let wW : Finset α → ℕ := fun T ↦ #{A ∈ 𝒜 | W ∩ A = T}
  have hpart : ∀ x ∈ W,
      ∑ p ∈ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}}, min (wW p.1) (wW p.2) =
        ∑ T ∈ 𝒜.trace (W.erase x),
          min #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} := by
    intro x hxW
    have hfilt_eq : ∀ T ∈ 𝒜.trace (W.erase x),
        wW T = #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} ∧
        wW (insert x T) = #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} := by
      intro T hT
      have hTW : T ⊆ W.erase x := mem_powerset.mp (trace_subset_powerset 𝒜 (W.erase x) hT)
      have hxT : x ∉ T := fun hx ↦ notMem_erase x W (hTW hx)
      constructor <;> dsimp only [wW] <;> congr 1 <;> ext A <;> simp only [mem_filter]
      · refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hU, hxA⟩ ↦ ?_⟩
        · have hxA : x ∉ A := fun hxA ↦ hxT (h ▸ mem_inter.mpr ⟨hxW, hxA⟩)
          refine ⟨by rw [← h]; ext y; simp only [mem_inter, mem_erase]; exact
            ⟨fun ⟨⟨_, hyW⟩, hyA⟩ ↦ ⟨hyW, hyA⟩,
              fun ⟨hyW, hyA⟩ ↦ ⟨⟨fun hyx ↦ hxA (hyx ▸ hyA), hyW⟩, hyA⟩⟩, hxA⟩
        · rw [← insert_erase hxW, insert_inter_of_notMem hxA, hU]
      · refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hU, hxA⟩ ↦ ?_⟩
        · have hxA : x ∈ A := (mem_inter.mp (h.symm ▸ mem_insert_self x T)).2
          refine ⟨?_, hxA⟩
          ext y
          have hy_iff := Finset.ext_iff.mp h y
          simp only [mem_inter, mem_erase, mem_insert] at hy_iff ⊢
          exact ⟨fun ⟨⟨hyx, hyW⟩, hyA⟩ ↦ (hy_iff.mp ⟨hyW, hyA⟩).resolve_left hyx, fun hyT ↦
            ⟨⟨fun h' ↦ hxT (h' ▸ hyT), (hy_iff.mpr (Or.inr hyT)).1⟩,
              (hy_iff.mpr (Or.inr hyT)).2⟩⟩
        · rw [← insert_erase hxW, insert_inter_of_mem hxA, hU]
    have hsum_zero :
        ∑ T ∈ {T ∈ 𝒜.trace (W.erase x) | T ∈ 𝒜.trace W ∧ insert x T ∈ 𝒜.trace W},
            min (wW T) (wW (insert x T)) =
          ∑ T ∈ 𝒜.trace (W.erase x), min (wW T) (wW (insert x T)) := by
      refine sum_subset (filter_subset _ _) fun T hT hnot ↦ ?_
      simp only [mem_filter, hT, true_and, not_and_or] at hnot
      rcases hnot with h1 | h2
      · have hw0 : wW T = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun A hA heq ↦
          h1 (mem_trace.mpr ⟨A, hA, heq⟩))
        simp [hw0]
      · have hw0 : wW (insert x T) = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun A hA heq ↦
          h2 (mem_trace.mpr ⟨A, hA, heq⟩))
        simp [hw0]
    have hbij :
        ∑ p ∈ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}}, min (wW p.1) (wW p.2) =
          ∑ T ∈ {T ∈ 𝒜.trace (W.erase x) | T ∈ 𝒜.trace W ∧ insert x T ∈ 𝒜.trace W},
            min (wW T) (wW (insert x T)) := by
      have hsdiff_eq : ∀ {U V : Finset α}, U ⊆ V → V \ U = {x} → V = insert x U := by
        intro U V hUV hsdiff; ext y; simp only [mem_insert]
        exact ⟨fun hy ↦ by_cases Or.inr fun hyU ↦
          Or.inl (mem_singleton.mp (hsdiff ▸ mem_sdiff.mpr ⟨hy, hyU⟩)),
          fun h ↦ h.elim (fun hyx ↦ hyx ▸ (mem_sdiff.mp (hsdiff ▸ mem_singleton_self x)).1)
            (fun hy ↦ hUV hy)⟩
      refine sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · rintro ⟨T₁, T₂⟩ hp
        simp only [mem_filter, mem_unitDistDirectedPairs] at hp ⊢
        rcases hp with ⟨⟨hT₁, hT₂, hsub, _⟩, hsdiff⟩
        have hxT₁ : x ∉ T₁ := (mem_sdiff.mp (hsdiff ▸ mem_singleton_self x)).2
        have hT₁_tr : T₁ ∈ 𝒜.trace (W.erase x) := by
          obtain ⟨A, hA, rfl⟩ := mem_trace.mp hT₁
          refine mem_trace.mpr ⟨A, hA, ?_⟩
          ext y; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, hyW⟩, hyA⟩ ↦ ⟨hyW, hyA⟩,
            fun ⟨hyW, hyA⟩ ↦ ⟨⟨fun hyx ↦ hxT₁ (mem_inter.mpr ⟨hyx ▸ hyW, hyx ▸ hyA⟩), hyW⟩, hyA⟩⟩
        exact ⟨hT₁_tr, hT₁, (hsdiff_eq hsub hsdiff) ▸ hT₂⟩
      · rintro ⟨T₁, T₂⟩ hp₁ ⟨T₁', T₂'⟩ hp₂ h
        dsimp only at h
        simp only [mem_filter, mem_unitDistDirectedPairs] at hp₁ hp₂
        exact Prod.ext h (by rw [hsdiff_eq hp₁.1.2.2.1 hp₁.2, hsdiff_eq hp₂.1.2.2.1 hp₂.2, h])
      · intro T hT
        simp only [mem_filter] at hT
        have hxT : x ∉ T := fun hx ↦ notMem_erase x W
          (mem_powerset.mp (trace_subset_powerset 𝒜 (W.erase x) hT.1) hx)
        have hsdiff : insert x T \ T = {x} := by
          ext y; simp only [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hyT⟩ ↦ h.resolve_right hyT, fun h ↦ ⟨Or.inl h, h ▸ hxT⟩⟩
        exact ⟨(T, insert x T), mem_filter.mpr ⟨mem_unitDistDirectedPairs.mpr
          ⟨hT.2.1, hT.2.2, subset_insert x T, by rw [hsdiff, card_singleton]⟩, hsdiff⟩, rfl⟩
      · rintro ⟨T₁, T₂⟩ hp
        simp only [mem_filter, mem_unitDistDirectedPairs] at hp
        rw [hsdiff_eq hp.1.2.2.1 hp.2]
    rw [hbij, hsum_zero]
    exact sum_congr rfl fun T hT ↦ by rw [(hfilt_eq T hT).1, (hfilt_eq T hT).2]
  have hbiU : unitDistDirectedPairs (𝒜.trace W) =
      W.biUnion fun x ↦ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}} := by
    ext p; simp only [mem_biUnion, mem_filter]
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (mem_unitDistDirectedPairs.mp hp).2.2.2
    exact ⟨x, mem_powerset.mp (trace_subset_powerset 𝒜 W (mem_unitDistDirectedPairs.mp hp).2.1)
      ((mem_sdiff.mp (hx ▸ mem_singleton_self x)).1), hp, hx⟩
  have hdisj : (W : Set α).PairwiseDisjoint fun x ↦
      {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}} :=
    fun _ _ _ _ hxy ↦ disjoint_left.mpr fun _ hpx hpy ↦
      hxy (singleton_injective ((mem_filter.mp hpx).2.symm.trans (mem_filter.mp hpy).2))
  calc
    ∑ p ∈ unitDistDirectedPairs (𝒜.trace W), min (wW p.1) (wW p.2)
        = ∑ x ∈ W, ∑ p ∈ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}},
            min (wW p.1) (wW p.2) := by conv_lhs => rw [hbiU]; exact sum_biUnion hdisj
    _ = ∑ x ∈ W, ∑ T ∈ 𝒜.trace (W.erase x),
          min #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} :=
        sum_congr rfl hpart

/-- Fiber Hamming-separation lower bound: if every pair of distinct sets in a nonempty family `ℱ`
has symmetric difference contained in `Y` of cardinality at least `s`, then
`s * (#ℱ - 1) ≤ 2 * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A}`. -/
private lemma mul_card_sub_one_le_two_mul_sum_min {ℱ : Finset (Finset α)} {Y : Finset α} {s : ℝ}
    (hℱ : ℱ.Nonempty) (hsub : ∀ A ∈ ℱ, ∀ B ∈ ℱ, symmDiff A B ⊆ Y)
    (hsep : (ℱ : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    s * ((#ℱ : ℝ) - 1) ≤
      2 * (∑ x ∈ Y, (min (#{A ∈ ℱ | x ∉ A} : ℝ) (#{A ∈ ℱ | x ∈ A} : ℝ))) := by
  have hnat_id : ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B) =
      2 * ∑ x ∈ Y, #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} := by
    calc
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B)
          = ∑ A ∈ ℱ, ∑ B ∈ ℱ, ∑ x ∈ Y, if x ∈ symmDiff A B then 1 else 0 :=
            sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ by
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub A hA B hB)]
      _ = ∑ x ∈ Y, ∑ A ∈ ℱ, ∑ B ∈ ℱ, if x ∈ symmDiff A B then 1 else 0 :=
            (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
      _ = ∑ x ∈ Y, (2 * (#{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A})) := sum_congr rfl fun x _ ↦ by
            have hinner : ∀ A ∈ ℱ, (∑ B ∈ ℱ, if x ∈ symmDiff A B then 1 else 0) =
                if x ∈ A then #{B ∈ ℱ | x ∉ B} else #{B ∈ ℱ | x ∈ B} := fun A _ ↦ by
              rw [← card_filter]
              split_ifs with hxA <;> (congr 1; ext B; simp [mem_symmDiff, hxA])
            rw [sum_congr rfl hinner, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
            ring
      _ = 2 * ∑ x ∈ Y, #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} := by rw [mul_sum]
  have hnat_le : ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B) ≤
      2 * #ℱ * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} := by
    calc
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B)
          = 2 * ∑ x ∈ Y, #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} := hnat_id
      _ ≤ 2 * ∑ x ∈ Y, #ℱ * min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} :=
            Nat.mul_le_mul_left 2 (sum_le_sum fun x _ ↦ by
              have hsum : #{A ∈ ℱ | x ∉ A} + #{A ∈ ℱ | x ∈ A} = #ℱ := by
                rw [add_comm]; exact card_filter_add_card_filter_not (fun A ↦ x ∈ A)
              have hprod : #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} =
                  max #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} *
                    min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} := by
                rcases le_total #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} with h | h
                · rw [max_eq_right h, min_eq_left h, mul_comm]
                · rw [max_eq_left h, min_eq_right h]
              rw [hprod]
              exact Nat.mul_le_mul_right _ (max_le (by omega) (by omega)))
      _ = 2 * #ℱ * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} := by rw [← mul_sum, mul_assoc]
  have hreal_lower : (#ℱ : ℝ) * ((#ℱ : ℝ) - 1) * s ≤
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, (#(symmDiff A B) : ℝ) := by
    calc
      (#ℱ : ℝ) * ((#ℱ : ℝ) - 1) * s = ∑ _ ∈ ℱ, ((#ℱ : ℝ) - 1) * s := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ A ∈ ℱ, ∑ B ∈ ℱ, (#(symmDiff A B) : ℝ) := sum_le_sum fun A hA ↦ by
        rw [← add_sum_erase _ _ hA]
        simp only [symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero, zero_add]
        calc
          ((#ℱ : ℝ) - 1) * s = ∑ _ ∈ ℱ.erase A, s := by
            rw [sum_const, nsmul_eq_mul, card_erase_of_mem hA,
              Nat.cast_sub (card_pos.mpr ⟨A, hA⟩), Nat.cast_one]
          _ ≤ ∑ B ∈ ℱ.erase A, (#(symmDiff A B) : ℝ) :=
            sum_le_sum fun B hB ↦ hsep hA (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm
  have hcast : ((∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B) : ℕ) : ℝ) ≤
      ((2 * #ℱ * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat_le
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min] at hcast
  have hℱ_pos : (0 : ℝ) < #ℱ := Nat.cast_pos.mpr (card_pos.mpr hℱ)
  exact le_of_mul_le_mul_left (by linarith : (#ℱ : ℝ) * (s * ((#ℱ : ℝ) - 1)) ≤
    (#ℱ : ℝ) * (2 * ∑ x ∈ Y, min (#{A ∈ ℱ | x ∉ A} : ℝ) (#{A ∈ ℱ | x ∈ A} : ℝ))) hℱ_pos

/-- **General trace-bounded Haussler–Mustafa double-counting inequality**: if `𝒜 ⊆ X.powerset` has
VC-dimension at most `d`, pairwise symmetric difference at least `s ≥ 0`, `1 ≤ k ≤ #X`, and every
`(k - 1)`-element subset `U` of `X` satisfies `(#(𝒜.trace U) : ℝ) ≤ B`, then
`(s / 2 - ((#X - k + 1 : ℕ) : ℝ) / k * d) * #𝒜 ≤ (s / 2) * B`. -/
theorem shallow_double_count_ineq {X : Finset α} {𝒜 : Finset (Finset α)} {d k : ℕ} {s B : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hs : 0 ≤ s)
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ))
    (hk1 : 1 ≤ k) (hkX : k ≤ #X)
    (htrace : ∀ U ∈ X.powersetCard (k - 1), (#(𝒜.trace U) : ℝ) ≤ B) :
    (s / 2 - (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ)) * (#𝒜 : ℝ) ≤ (s / 2) * B := by
  let S : ℕ := ∑ W ∈ X.powersetCard k,
    ∑ p ∈ unitDistDirectedPairs (𝒜.trace W),
      min #{A ∈ 𝒜 | W ∩ A = p.1} #{A ∈ 𝒜 | W ∩ A = p.2}
  have hS_upper : S ≤ (#X).choose k * (d * #𝒜) := by
    calc
      S ≤ ∑ W ∈ X.powersetCard k, (𝒜.trace W).vcDim * ∑ T ∈ 𝒜.trace W, #{A ∈ 𝒜 | W ∩ A = T} :=
            sum_le_sum fun W _ ↦ sum_min_unitDistDirectedPairs_le_vcDim_mul (𝒜.trace W)
              (fun T ↦ #{A ∈ 𝒜 | W ∩ A = T})
      _ ≤ ∑ _ ∈ X.powersetCard k, d * #𝒜 := sum_le_sum fun W _ ↦ by
            have hsum_card : ∑ T ∈ 𝒜.trace W, #{A ∈ 𝒜 | W ∩ A = T} = #𝒜 := by
              simpa only [trace_def] using (card_eq_sum_card_image (fun A ↦ W ∩ A) 𝒜).symm
            exact hsum_card ▸ Nat.mul_le_mul_right _ ((vcDim_trace_le 𝒜 W).trans hvc)
      _ = (#X).choose k * (d * #𝒜) := by rw [sum_const, smul_eq_mul, card_powersetCard]
  have hS_eq : S = ∑ U ∈ X.powersetCard (k - 1), ∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
      min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} :=
    (sum_congr rfl fun W _ ↦ sum_min_unitDistDirectedPairs_trace 𝒜 W).trans
      (sum_powersetCard_erase X hk1 (fun U x ↦ ∑ T ∈ 𝒜.trace U,
        min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A}))
  have hS_lower : (((#X).choose (k - 1) : ℕ) : ℝ) * (s * ((#𝒜 : ℝ) - B)) ≤ 2 * (S : ℝ) := by
    have hU : ∀ U ∈ X.powersetCard (k - 1),
        s * ((#𝒜 : ℝ) - B) ≤
          2 * ((∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
            min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℕ) : ℝ) := by
      intro U hU
      have hT_bound : ∀ T ∈ 𝒜.trace U,
          s * ((#{A ∈ 𝒜 | U ∩ A = T} : ℝ) - 1) ≤
            2 * (∑ x ∈ X \ U,
              min (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} : ℝ) (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℝ)) := by
        intro T hT
        let ℱ := {A ∈ 𝒜 | U ∩ A = T}
        have hℱne : ℱ.Nonempty :=
          let ⟨A, hA, hUA⟩ := mem_trace.mp hT; ⟨A, mem_filter.mpr ⟨hA, hUA⟩⟩
        have hℱsub : ∀ A ∈ ℱ, ∀ B ∈ ℱ, symmDiff A B ⊆ X \ U := fun A hA B hB y hy ↦ by
          rw [mem_filter] at hA hB; rw [mem_symmDiff] at hy; rw [mem_sdiff]
          refine ⟨hy.elim (fun h ↦ mem_powerset.mp (hsub hA.1) h.1)
            (fun h ↦ mem_powerset.mp (hsub hB.1) h.1), fun hyU ↦ ?_⟩
          have hEq : y ∈ U ∩ A ↔ y ∈ U ∩ B := by rw [hA.2, hB.2]
          simp only [mem_inter, hyU, true_and] at hEq
          rcases hy with ⟨hyA, hyB⟩ | ⟨hyB, hyA⟩
          · exact hyB (hEq.mp hyA)
          · exact hyA (hEq.mpr hyB)
        have hℱsep : (ℱ : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ) :=
          fun A hA B hB hne ↦ hsep (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
        refine (mul_card_sub_one_le_two_mul_sum_min hℱne hℱsub hℱsep).trans_eq ?_
        congr 1; refine sum_congr rfl fun x _ ↦ ?_
        have h1 : {A ∈ ℱ | x ∉ A} = {A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} := by ext A; simp [ℱ, and_assoc]
        have h2 : {A ∈ ℱ | x ∈ A} = {A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} := by ext A; simp [ℱ, and_assoc]
        rw [h1, h2]
      have hsum_card : ∑ T ∈ 𝒜.trace U, (#{A ∈ 𝒜 | U ∩ A = T} : ℝ) = (#𝒜 : ℝ) := by
        have hnat : ∑ T ∈ 𝒜.trace U, #{A ∈ 𝒜 | U ∩ A = T} = #𝒜 := by
          simpa only [trace_def] using (card_eq_sum_card_image (fun A ↦ U ∩ A) 𝒜).symm
        simpa only [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
      have htrace_le : (#(𝒜.trace U) : ℝ) ≤ B := htrace U hU
      calc
        s * ((#𝒜 : ℝ) - B)
            ≤ s * ((#𝒜 : ℝ) - (#(𝒜.trace U) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hs
        _ = ∑ T ∈ 𝒜.trace U, s * ((#{A ∈ 𝒜 | U ∩ A = T} : ℝ) - 1) := by
              rw [← mul_sum, sum_sub_distrib, hsum_card, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ T ∈ 𝒜.trace U, 2 * (∑ x ∈ X \ U,
              min (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} : ℝ) (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℝ)) :=
              sum_le_sum hT_bound
        _ = 2 * ((∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
              min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℕ) : ℝ) := by
              rw [← mul_sum, sum_comm]; simp only [Nat.cast_sum, Nat.cast_min]
    calc
      (((#X).choose (k - 1) : ℕ) : ℝ) * (s * ((#𝒜 : ℝ) - B))
          = ∑ _ ∈ X.powersetCard (k - 1), s * ((#𝒜 : ℝ) - B) := by
            rw [sum_const, nsmul_eq_mul, card_powersetCard]
      _ ≤ ∑ U ∈ X.powersetCard (k - 1),
            2 * ((∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
              min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℕ) : ℝ) :=
            sum_le_sum hU
      _ = 2 * (S : ℝ) := by rw [← mul_sum, hS_eq]; simp only [Nat.cast_sum]
  have hS_real_upper : (S : ℝ) ≤ ((#X).choose k : ℝ) * ((d : ℝ) * (#𝒜 : ℝ)) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hS_upper
  have hcomb : (((#X).choose (k - 1) : ℕ) : ℝ) * (s * ((#𝒜 : ℝ) - B)) ≤
      2 * (((#X).choose k : ℝ) * ((d : ℝ) * (#𝒜 : ℝ))) := hS_lower.trans (by linarith)
  have hchoose_pos : (0 : ℝ) < (((#X).choose (k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : ((#X).choose k : ℝ) / (((#X).choose (k - 1) : ℕ) : ℝ) =
      ((#X - k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hnat : (#X).choose k * k = (#X).choose (k - 1) * (#X - k + 1) := by
      have h2 := Nat.choose_succ_right_eq (#X) (k - 1)
      rwa [show k - 1 + 1 = k by omega, show #X - (k - 1) = #X - k + 1 by omega] at h2
    have hreal := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_mul] at hreal
    rw [div_eq_div_iff hchoose_pos.ne' hk_pos.ne']
    linarith
  have hdiv : s * ((#𝒜 : ℝ) - B) ≤
      2 * ((((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((d : ℝ) * (#𝒜 : ℝ))) := by
    have h1 := (le_div_iff₀' hchoose_pos).mpr hcomb
    rw [show 2 * (((#X).choose k : ℝ) * ((d : ℝ) * (#𝒜 : ℝ))) /
        (((#X).choose (k - 1) : ℕ) : ℝ) =
        2 * ((((#X).choose k : ℝ) / (((#X).choose (k - 1) : ℕ) : ℝ)) * ((d : ℝ) * (#𝒜 : ℝ))) by
      ring, hratio] at h1
    exact h1
  linarith

end DoubleCounting

/-! ### 3. Primal-shatter / shallow packing theorems -/

section ShallowPacking

variable {α : Type*} [DecidableEq α]

/-- **Mustafa–Chazelle–Welzl Primal-Shatter (Shallow) Packing Lemma** (general `max 1` form for
all `0 < s`): if `𝒜 ⊆ X.powerset` has VC-dimension at most `d`, satisfies the polynomial trace
bound `(#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁` for every `U ⊆ X` with `0 ≤ C₀` and `1 ≤ C₁`,
and has pairwise symmetric difference at least `s > 0`, then
`(#𝒜 : ℝ) ≤ max 1 (shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p)`. -/
theorem card_le_max_one_of_vcDim_le_of_card_trace_le_pow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) (hs : 0 < s)
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    (#𝒜 : ℝ) ≤ max 1 (shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p) := by
  by_cases hcard1 : #𝒜 ≤ 1
  · exact le_trans (by exact_mod_cast hcard1) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right 1 _)
    rw [shallowPackingConst_def]
    have htrace_X : 𝒜.trace X = 𝒜 := by
      ext A; simp only [mem_trace]
      exact ⟨fun ⟨B, hB, h⟩ ↦ by rwa [← h, inter_eq_right.mpr (mem_powerset.mp (hsub hB))],
        fun hA ↦ ⟨A, hA, inter_eq_right.mpr (mem_powerset.mp (hsub hA))⟩⟩
    have hsX : s ≤ (#X : ℝ) := by
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #𝒜)
      exact (hsep hA hB hAB).trans (Nat.cast_le.mpr (card_le_card
        (symmDiff_subset_union.trans (union_subset (mem_powerset.mp (hsub hA))
          (mem_powerset.mp (hsub hB))))))
    have hX_pos : (0 : ℝ) < (#X : ℝ) := lt_of_lt_of_le hs hsX
    have hX_ge_one : (1 : ℝ) ≤ (#X : ℝ) := by
      have hX1 : 1 ≤ #X := Nat.succ_le_of_lt (Nat.cast_pos.mp hX_pos)
      exact_mod_cast hX1
    have h8d4_ge_four : (4 : ℝ) ≤ 8 * (d : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h8d4_pos : (0 : ℝ) < 8 * (d : ℝ) + 4 := by linarith
    have hdiv_ge_one : (1 : ℝ) ≤ (#X : ℝ) / s := (one_le_div hs).mpr hsX
    have hbase_ge_one : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) * ((#X : ℝ) / s) := by nlinarith
    have hone_le_pow : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p := by
      rw [← mul_pow]
      exact one_le_pow₀ hbase_ge_one
    by_cases hs_small : s ≤ 8 * (d : ℝ) + 4
    · have hX_le_base : (#X : ℝ) ≤ (8 * (d : ℝ) + 4) * ((#X : ℝ) / s) := by
        have h1 : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) / s := (one_le_div hs).mpr hs_small
        calc
          (#X : ℝ) = (#X : ℝ) * 1 := (mul_one _).symm
          _ ≤ (#X : ℝ) * ((8 * (d : ℝ) + 4) / s) := mul_le_mul_of_nonneg_left h1 hX_pos.le
          _ = (8 * (d : ℝ) + 4) * ((#X : ℝ) / s) := by ring
      have hXpow : (#X : ℝ) ^ p ≤ (8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hX_pos.le hX_le_base p
      have hA_le : (#𝒜 : ℝ) ≤ C₀ * (#X : ℝ) ^ p + C₁ := by
        simpa only [htrace_X] using htrace X subset_rfl
      have hprod_nonneg : 0 ≤ (C₀ + C₁) * ((8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p) := by
        positivity
      nlinarith
    · push Not at hs_small
      set r : ℝ := (8 * (d : ℝ) + 4) * ((#X : ℝ) / s)
      set k : ℕ := Nat.ceil r
      have hr_pos : 0 < r := by positivity
      have hr_lt_X : r < (#X : ℝ) := by
        have h1 : (8 * (d : ℝ) + 4) / s < 1 := (div_lt_one hs).mpr hs_small
        calc
          r = ((8 * (d : ℝ) + 4) / s) * (#X : ℝ) := by simp only [r]; ring
          _ < 1 * (#X : ℝ) := mul_lt_mul_of_pos_right h1 hX_pos
          _ = (#X : ℝ) := one_mul _
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hr_pos)
      have hkX : k ≤ #X := Nat.ceil_le.mpr hr_lt_X.le
      have hk_ge_r : r ≤ (k : ℝ) := Nat.le_ceil r
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm1_lt_r : ((k - 1 : ℕ) : ℝ) < r := by
        have hlt := Nat.ceil_lt_add_one hr_pos.le
        rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith
      let B : ℝ := C₀ * ((k - 1 : ℕ) : ℝ) ^ p + C₁
      have hB : ∀ U ∈ X.powersetCard (k - 1), (#(𝒜.trace U) : ℝ) ≤ B := fun U hU ↦ by
        obtain ⟨hUX, hUcard⟩ := mem_powersetCard.mp hU
        simpa only [B, hUcard] using htrace U hUX
      have hdc := shallow_double_count_ineq hsub hvc hs.le hsep hk1 hkX hB
      have hcoef : s / 4 ≤ s / 2 - (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ) := by
        have hnum : ((#X - k + 1 : ℕ) : ℝ) ≤ (#X : ℝ) := by exact_mod_cast (by omega)
        have h1 : (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ) ≤ ((#X : ℝ) / r) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hnum hk_pos.le).trans
            (div_le_div_of_nonneg_left hX_pos.le hr_pos hk_ge_r)) (Nat.cast_nonneg d)
        have h2 : ((#X : ℝ) / r) * (d : ℝ) = (d : ℝ) * s / (8 * (d : ℝ) + 4) := by
          simp only [r]
          field_simp
        have h3 : (d : ℝ) * s / (8 * (d : ℝ) + 4) ≤ s / 4 := by
          rw [div_le_div_iff₀ h8d4_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith [Nat.cast_nonneg (α := ℝ) d, hs.le]
        linarith
      have hA_le_2B : (#𝒜 : ℝ) ≤ 2 * B := by
        have h1 : (s / 4) * (#𝒜 : ℝ) ≤ (s / 2) * B :=
          (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hdc
        exact le_of_mul_le_mul_left (by linarith : s * (#𝒜 : ℝ) ≤ s * (2 * B)) hs
      have hkm1_pow : ((k - 1 : ℕ) : ℝ) ^ p ≤ (8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hkm1_lt_r.le p
      dsimp only [B] at hA_le_2B
      nlinarith

/-- **Mustafa–Chazelle–Welzl Primal-Shatter (Shallow) Packing Lemma** (standard threshold form):
whenever `0 < s ≤ #X`, the `max 1` wrapper simplifies away and
`(#𝒜 : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p`. -/
theorem card_le_of_vcDim_le_of_card_trace_le_pow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ))
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    (#𝒜 : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p := by
  have h1 : (1 : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p := by
    have hpow : (1 : ℝ) ≤ ((#X : ℝ) / s) ^ p := one_le_pow₀ ((one_le_div hs).mpr hsX)
    have hC : (1 : ℝ) ≤ shallowPackingConst d p C₀ C₁ := one_le_shallowPackingConst hC₀ hC₁
    nlinarith
  exact (card_le_max_one_of_vcDim_le_of_card_trace_le_pow hsub hvc hC₀ hC₁ htrace hs hsep).trans
    (max_le h1 le_rfl)

/-- **Primal-Shatter (Shallow) Packing Lemma** for strictly `s`-Hamming-separated families
(general `max 1` form for all `0 < s`). -/
theorem IsHammingSeparated.card_le_max_one_of_vcDim_le_of_card_trace_le_pow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsep : IsHammingSeparated s 𝒜) (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) (hs : 0 < s) :
    (#𝒜 : ℝ) ≤ max 1 (shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p) :=
  Finset.card_le_max_one_of_vcDim_le_of_card_trace_le_pow hsub hvc hC₀ hC₁ htrace hs
    hsep.pairwise_le

/-- **Primal-Shatter (Shallow) Packing Lemma** for strictly `s`-Hamming-separated families under
`0 < s ≤ #X`. -/
theorem IsHammingSeparated.card_le_of_vcDim_le_of_card_trace_le_pow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsep : IsHammingSeparated s 𝒜) (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ)) :
    (#𝒜 : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p :=
  Finset.card_le_of_vcDim_le_of_card_trace_le_pow hsub hvc hC₀ hC₁ htrace hs hsX hsep.pairwise_le

end ShallowPacking

/-! ### 4. Greedy `s`-net and `2s`-diameter partition corollaries -/

section GreedyNet

variable {α : Type*} [DecidableEq α]

/-- Triangle inequality for symmetric-difference distance on `Finset α`. -/
private lemma card_symmDiff_triangle (A B C : Finset α) :
    #(symmDiff A C) ≤ #(symmDiff A B) + #(symmDiff B C) := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := fun x hx ↦ by
    simp only [mem_symmDiff, mem_union] at hx ⊢; by_cases hxB : x ∈ B <;> tauto
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- **Shallow `s`-net / maximal packing cover** (general `max 1` form for all `0 < s`): under a
degree-`p` trace bound on `𝒜 ⊆ X.powerset`, there exists a strictly `s`-Hamming-separated
subfamily `ℳ ⊆ 𝒜` of size at most `max 1 (shallowPackingConst d p C₀ C₁ * (#X / s) ^ p)` whose
closed `s`-Hamming balls cover `𝒜`. -/
theorem exists_subset_isHammingSeparated_card_le_max_one_of_card_trace_le_pow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) (hs : 0 < s) :
    ∃ ℳ ⊆ 𝒜, IsHammingSeparated s ℳ ∧
      (#ℳ : ℝ) ≤ max 1 (shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p) ∧
      ∀ A ∈ 𝒜, ∃ M ∈ ℳ, (#(symmDiff A M) : ℝ) ≤ s := by
  obtain ⟨ℳ, hℳ𝒜, hℳsep, hℳcov⟩ :=
    exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒜 hs
  have hℳtrace : ∀ U ⊆ X, (#(ℳ.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁ := fun U hUX ↦
    (Nat.cast_le.mpr (card_le_card (trace_mono_left hℳ𝒜 U))).trans (htrace U hUX)
  exact ⟨ℳ, hℳ𝒜, hℳsep, hℳsep.card_le_max_one_of_vcDim_le_of_card_trace_le_pow
    (hℳ𝒜.trans hsub) ((vcDim_mono hℳ𝒜).trans hvc) hC₀ hC₁ hℳtrace hs, hℳcov⟩

/-- **Shallow `s`-net / maximal packing cover** under `0 < s ≤ #X`: there exists a strictly
`s`-Hamming-separated subfamily `ℳ ⊆ 𝒜` of size at most
`shallowPackingConst d p C₀ C₁ * (#X / s) ^ p` whose closed `s`-Hamming balls cover `𝒜`. -/
theorem exists_subset_isHammingSeparated_card_le_of_card_trace_le_pow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ)) :
    ∃ ℳ ⊆ 𝒜, IsHammingSeparated s ℳ ∧
      (#ℳ : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p ∧
      ∀ A ∈ 𝒜, ∃ M ∈ ℳ, (#(symmDiff A M) : ℝ) ≤ s := by
  obtain ⟨ℳ, hℳ𝒜, hℳsep, hℳcard, hℳcov⟩ :=
    exists_subset_isHammingSeparated_card_le_max_one_of_card_trace_le_pow
      hsub hvc hC₀ hC₁ htrace hs
  have h1 : (1 : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p := by
    have hpow : (1 : ℝ) ≤ ((#X : ℝ) / s) ^ p := one_le_pow₀ ((one_le_div hs).mpr hsX)
    have hC : (1 : ℝ) ≤ shallowPackingConst d p C₀ C₁ := one_le_shallowPackingConst hC₀ hC₁
    nlinarith
  exact ⟨ℳ, hℳ𝒜, hℳsep, hℳcard.trans (max_le h1 le_rfl), hℳcov⟩

/-- **Shallow `2s`-diameter partition theorem**: whenever `0 < s ≤ #X` and the image family
`univ.image N ⊆ X.powerset` has VC-dimension at most `d` and degree-`p` polynomial trace growth,
`V` admits a partition into `m ≤ shallowPackingConst d p C₀ C₁ * (#X / s) ^ p` parts of symmetric
difference diameter at most `2 * s`. -/
theorem exists_partition_card_symmDiff_le_of_card_trace_le_pow
    {V : Type*} [Fintype V] {X : Finset α} {N : V → Finset α} {d p : ℕ} {C₀ C₁ s : ℝ}
    (hsub : ∀ v, N v ⊆ X) (hvc : (univ.image N).vcDim ≤ d) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#((univ.image N).trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ)) :
    ∃ (m : ℕ) (part : V → Fin m),
      (m : ℝ) ≤ shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p ∧
      ∀ u v, part u = part v → (#(symmDiff (N u) (N v)) : ℝ) ≤ 2 * s := by
  classical
  let 𝒜 : Finset (Finset α) := univ.image N
  have h𝒜sub : 𝒜 ⊆ X.powerset := fun A hA ↦ by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hA; exact mem_powerset.mpr (hsub v)
  obtain ⟨ℳ, _, _, hℳcard, hℳcov⟩ :=
    exists_subset_isHammingSeparated_card_le_of_card_trace_le_pow
      h𝒜sub hvc hC₀ hC₁ htrace hs hsX
  have hcenter : ∀ v : V, ∃ M ∈ ℳ, (#(symmDiff (N v) M) : ℝ) ≤ s := fun v ↦
    hℳcov (N v) (mem_image.mpr ⟨v, mem_univ v, rfl⟩)
  let c : V → ℳ := fun v ↦ ⟨Classical.choose (hcenter v), (Classical.choose_spec (hcenter v)).1⟩
  let e : ℳ ≃ Fin #ℳ := ℳ.equivFin
  refine ⟨#ℳ, fun v ↦ e (c v), hℳcard, fun u v huv ↦ ?_⟩
  have hc_eq : (c u : Finset α) = (c v : Finset α) := congrArg Subtype.val (e.injective huv)
  have hu : (#(symmDiff (N u) (c u : Finset α)) : ℝ) ≤ s := (Classical.choose_spec (hcenter u)).2
  have hv : (#(symmDiff (N v) (c v : Finset α)) : ℝ) ≤ s := (Classical.choose_spec (hcenter v)).2
  have htri : (#(symmDiff (N u) (N v)) : ℝ) ≤
      (#(symmDiff (N u) (c u : Finset α)) : ℝ) + (#(symmDiff (c u : Finset α) (N v)) : ℝ) := by
    exact_mod_cast card_symmDiff_triangle (N u) (c u : Finset α) (N v)
  rw [hc_eq] at hu htri; rw [symmDiff_comm (c v : Finset α) (N v)] at htri; linarith

end GreedyNet

/-! ### 5. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete joint non-vacuity witness on `Fin 4`: the 4-element singleton family
`𝒜 = {{0}, {1}, {2}, {3}}` on `X = univ` satisfies `#𝒜 = 4`, `𝒜.vcDim = 1`, strict
`1`-Hamming separation, `1 ≤ #X`, and the linear trace bound `#(𝒜.trace U) ≤ #U + 1` (`p = 1`)
simultaneously, together with the shallow-packing conclusion. -/
theorem exists_shallowPacking_witness_fin_four :
    ∃ (X : Finset (Fin 4)) (𝒜 : Finset (Finset (Fin 4))),
      𝒜 ⊆ X.powerset ∧ #𝒜 = 4 ∧ 𝒜.vcDim = 1 ∧ IsHammingSeparated 1 𝒜 ∧ (1 : ℝ) ≤ (#X : ℝ) ∧
      (∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ 1 * (#U : ℝ) ^ 1 + 1) ∧
      (#𝒜 : ℝ) ≤ shallowPackingConst 1 1 1 1 * ((#X : ℝ) / 1) ^ 1 := by
  let X : Finset (Fin 4) := univ
  let 𝒜 : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}
  have hsub : 𝒜 ⊆ X.powerset := fun A _ ↦ mem_powerset.mpr (subset_univ A)
  have hcard_all : ∀ A ∈ 𝒜, #A = 1 := by decide
  have hvc : 𝒜.vcDim = 1 := by
    apply le_antisymm
    · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim (⟨{0}, by simp [𝒜]⟩ : 𝒜.Nonempty)
      obtain ⟨A, hA, hSA⟩ := hS subset_rfl
      have hcardA : #A = 1 := hcard_all A hA
      have hSA_sub : S ⊆ A := inter_eq_left.mp hSA
      have hle := card_le_card hSA_sub
      omega
    · have hshat : 𝒜.Shatters ({0} : Finset (Fin 4)) := by rw [shatters_iff]; decide
      have hcard : #({0} : Finset (Fin 4)) = 1 := by decide
      exact hcard ▸ hshat.card_le_vcDim
  have hsep : IsHammingSeparated 1 𝒜 := by
    rw [isHammingSeparated_iff]
    intro A hA B hB hne
    have hnat : 1 < #(symmDiff A B) := by revert A B hA hB hne; decide
    exact_mod_cast hnat
  have hX1 : (1 : ℝ) ≤ (#X : ℝ) := by
    have h4 : #X = 4 := by decide
    rw [h4]; norm_num
  have htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ 1 * (#U : ℝ) ^ 1 + 1 := by
    intro U _
    have hsub_tr : 𝒜.trace U ⊆ insert ∅ (U.image fun x ↦ ({x} : Finset (Fin 4))) := by
      intro T hT
      obtain ⟨A, hA, rfl⟩ := mem_trace.mp hT
      obtain ⟨x, rfl⟩ := card_eq_one.mp (hcard_all A hA)
      by_cases hx : x ∈ U
      · exact mem_insert_of_mem (mem_image.mpr ⟨x, hx, (inter_singleton_of_mem hx).symm⟩)
      · rw [inter_singleton_of_notMem hx]
        exact mem_insert_self _ _
    have hnat : #(𝒜.trace U) ≤ #U + 1 := by
      calc
        #(𝒜.trace U) ≤ #(insert ∅ (U.image fun x ↦ ({x} : Finset (Fin 4)))) :=
          card_le_card hsub_tr
        _ ≤ #(U.image fun x ↦ ({x} : Finset (Fin 4))) + 1 := card_insert_le _ _
        _ ≤ #U + 1 := Nat.add_le_add_right card_image_le 1
    have hreal : (#(𝒜.trace U) : ℝ) ≤ ((#U + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith
  refine ⟨X, 𝒜, hsub, by decide, hvc, hsep, hX1, htrace,
    hsep.card_le_of_vcDim_le_of_card_trace_le_pow hsub hvc.le (by norm_num) (by norm_num)
      htrace (by norm_num) hX1⟩

/-- Hypothesis-sharpness witness showing that the polynomial trace bound `htrace` cannot be omitted
when `p < d`: on `Fin 110`, the `2`-uniform family `𝒜 = univ.powersetCard 2` has exact
VC-dimension `2`, is strictly `(3 / 2)`-Hamming-separated with `0 < 3 / 2 ≤ #univ`, yet at `p = 1`
with `C₀ = 1, C₁ = 1` satisfies
`shallowPackingConst 2 1 1 1 * (#univ / (3 / 2)) ^ 1 < #𝒜`. -/
theorem exists_shallowPacking_trace_sharpness :
    ∃ (X : Finset (Fin 110)) (𝒜 : Finset (Finset (Fin 110))),
      𝒜 ⊆ X.powerset ∧ 𝒜.vcDim = 2 ∧ IsHammingSeparated (3 / 2) 𝒜 ∧
      (3 / 2 : ℝ) ≤ (#X : ℝ) ∧
      shallowPackingConst 2 1 1 1 * ((#X : ℝ) / (3 / 2)) ^ 1 < (#𝒜 : ℝ) := by
  let X : Finset (Fin 110) := univ
  let 𝒜 : Finset (Finset (Fin 110)) := X.powersetCard 2
  have hsub : 𝒜 ⊆ X.powerset := fun A hA ↦ mem_powerset.mpr (mem_powersetCard.mp hA).1
  have hcard𝒜 : #𝒜 = 5995 := by
    simp only [𝒜, X, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hvc : 𝒜.vcDim = 2 := by
    apply le_antisymm
    · have h𝒜ne : 𝒜.Nonempty := card_pos.mp (by omega)
      obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim h𝒜ne
      obtain ⟨A, hA, hSA⟩ := hS subset_rfl
      have hcardA : #A = 2 := (mem_powersetCard.mp hA).2
      have hle := card_le_card (inter_eq_left.mp hSA)
      omega
    · let S : Finset (Fin 110) := {0, 1}
      have hScard : #S = 2 := by decide
      have hshat : 𝒜.Shatters S := by
        intro T hTS
        have hcases : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
          have hpow : T ∈ S.powerset := mem_powerset.mpr hTS
          revert T hpow; decide
        rcases hcases with rfl | rfl | rfl | rfl
        · refine ⟨{2, 3}, mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, by decide⟩
        · refine ⟨{0, 2}, mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, by decide⟩
        · refine ⟨{1, 2}, mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, by decide⟩
        · refine ⟨{0, 1}, mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, by decide⟩
      exact hScard ▸ hshat.card_le_vcDim
  have hsep : IsHammingSeparated (3 / 2) 𝒜 := by
    rw [isHammingSeparated_iff]
    intro A hA B hB hne
    have hcardA : #A = 2 := (mem_powersetCard.mp hA).2
    have hcardB : #B = 2 := (mem_powersetCard.mp hB).2
    have hnotAB : ¬ A ⊆ B := fun hAB ↦ hne (eq_of_subset_of_card_le hAB (by omega))
    have hnotBA : ¬ B ⊆ A := fun hBA ↦ hne (eq_of_subset_of_card_le hBA (by omega)).symm
    obtain ⟨x, hxA, hxB⟩ := not_subset.mp hnotAB
    obtain ⟨y, hyB, hyA⟩ := not_subset.mp hnotBA
    have hxy : x ≠ y := fun h ↦ hyA (h ▸ hxA)
    have hpair : ({x, y} : Finset (Fin 110)) ⊆ symmDiff A B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rw [mem_symmDiff]
      rcases hz with rfl | rfl
      · exact Or.inl ⟨hxA, hxB⟩
      · exact Or.inr ⟨hyB, hyA⟩
    have h2 : 2 ≤ #(symmDiff A B) := by
      calc
        2 = #({x, y} : Finset (Fin 110)) := (card_pair hxy).symm
        _ ≤ #(symmDiff A B) := card_le_card hpair
    have hreal : (2 : ℝ) ≤ (#(symmDiff A B) : ℝ) := by exact_mod_cast h2
    linarith
  have hXcard : #X = 110 := by simp [X]
  refine ⟨X, 𝒜, hsub, hvc, hsep, by rw [hXcard]; norm_num, ?_⟩
  rw [shallowPackingConst_def, hXcard, hcard𝒜]
  norm_num

/-- Threshold-sharpness witness showing that `s ≤ #X` (or the `max 1` guard) cannot be omitted in
`Finset.card_le_of_vcDim_le_of_card_trace_le_pow`: on `Fin 4` with `X = univ`, `𝒜 = {∅}`,
`d = 1, p = 1, C₀ = 1, C₁ = 1`, and `s = 200`, all remaining hypotheses hold while
`shallowPackingConst 1 1 1 1 * (#X / 200) ^ 1 < #𝒜`. -/
theorem exists_shallowPacking_threshold_sharpness :
    ∃ (X : Finset (Fin 4)) (𝒜 : Finset (Finset (Fin 4))) (d p : ℕ) (C₀ C₁ s : ℝ),
      𝒜 ⊆ X.powerset ∧ 𝒜.vcDim ≤ d ∧ 0 ≤ C₀ ∧ 1 ≤ C₁ ∧
      (∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) ∧
      0 < s ∧ IsHammingSeparated s 𝒜 ∧
      shallowPackingConst d p C₀ C₁ * ((#X : ℝ) / s) ^ p < (#𝒜 : ℝ) := by
  refine ⟨univ, {∅}, 1, 1, 1, 1, 200, ?_, ?_, by norm_num, by norm_num, ?_, by norm_num,
    isHammingSeparated_singleton 200 ∅, ?_⟩
  · intro A hA
    simp only [mem_singleton] at hA
    exact hA ▸ empty_mem_powerset _
  · simp
  · intro U _
    rw [trace_singleton_left, card_singleton]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) #U]
  · rw [shallowPackingConst_def, card_univ, Fintype.card_fin, card_singleton]
    norm_num

end Witnesses

end Finset
