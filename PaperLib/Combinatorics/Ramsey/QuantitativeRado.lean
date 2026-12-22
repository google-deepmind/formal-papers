module

public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Combinatorics.HypergraphRegularity.RadoDeuber
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Rado Theorem (Frankl--Graham--Rödl Lower Bounds)

This module establishes the classical Frankl--Graham--Rödl (FGR) quantitative solution-counting
lower bound for arbitrary full-row-rank partition-regular linear systems `A v = 0` over `ℕ+`
without irredundancy assumptions:

1. **Zero-irredundancy kernel bases (`Matrix.exists_deuber_kernel_basis_of_columnsCondition`)**:
   from any `ℓ × k` integer matrix `A` (`1 ≤ k`) of `ℚ`-rank `ℓ` satisfying Rado's columns
   condition over `ℚ`, extracts `ℓ < k` and a `ℚ`-linearly-independent upper-triangular integer
   kernel basis `u : Fin (k - ℓ) → Fin k → ℤ` with uniform positive block pivots `c₀ ≥ 1` and
   tail bound `p₀ ≥ 1`.
2. **Monochromatic solution sets and FGR lower bounds (`Matrix.monoSols`,
   `Matrix.exists_mono_sol_card_lower_bound`, `Matrix.exists_mono_sol_card_lower_bound_tendsto`)**:
   combines Gallai--Witt monochromatic Deuber levels on lacunary generator boxes `[L_t, 2 L_t]`
   with fiber counting via `ℚ`-linear independence and backward triangular substitution to prove
   that every `r`-coloring (`1 ≤ r`) of `{1, ..., N}` admits at least `c * N ^ (k - ℓ)`
   monochromatic solutions for `N ≥ N₀`, equivalently `c * N ^ (k - ℓ) * (1 + f N)` for all `N`
   with `f N → 0`.

## Main declarations

- `Matrix.exists_deuber_kernel_basis_of_columnsCondition`: full-size `ℚ`-linearly-independent
  upper-triangular integer kernel basis of dimension `k - ℓ`.
- `Matrix.monoSols`, `Matrix.monoSols_def`, `Matrix.mem_monoSols_iff`: finset of monochromatic
  solutions in `{1, ..., N}^k` to `A v = 0`.
- `Matrix.exists_mono_sol_card_lower_bound`, `Matrix.exists_mono_sol_card_lower_bound_tendsto`:
  Frankl--Graham--Rödl quantitative lower bounds in threshold and `1 + o(1)` forms.

## References

* Aaron Robertson, *A Multidimensional Rado Theorem*, arXiv:2406.17657 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace Matrix

/-! ### 1. Full-Rank Upper-Triangular Kernel Basis Without Irredundancy -/

section KernelBasis

private lemma clearDenoms {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (r : ι → ℤ), 0 < D ∧ ∀ i, (r i : ℚ) = D * q i := by
  cases nonempty_fintype ι
  let D := ∏ i, (q i).den
  refine ⟨D, fun i ↦ (q i).num * (D / (q i).den : ℕ),
    Finset.prod_pos fun i _ ↦ (q i).den_pos, fun i ↦ ?_⟩
  have h : ((D / (q i).den : ℕ) : ℚ) * (q i).den = D := by
    exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc,
    mul_comm ((q i).den : ℚ), h, mul_comm]

private lemma extendLI {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {t d : ℕ} (hd : Module.finrank ℚ V = d) {w : Fin t → V} (hw : LinearIndependent ℚ w) :
    ∃ (ht : t ≤ d) (u : Fin d → V),
      LinearIndependent ℚ u ∧ ∀ s : Fin t, u ⟨s.val, lt_of_lt_of_le s.isLt ht⟩ = w s := by
  have htd : t ≤ d := by simpa [hd] using hw.fintype_card_le_finrank
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span ℚ (Set.range w))
  have hTfin : Module.finrank ℚ T = d - t := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hT
    have h2 := finrank_span_eq_card hw; rw [Fintype.card_fin] at h2; omega
  let bT := Module.finBasisOfFinrankEq ℚ T hTfin
  let e := (finCongr (Nat.add_sub_of_le htd).symm).trans finSumFinEquiv.symm
  refine ⟨htd, Sum.elim w (fun k ↦ (bT k : V)) ∘ e, (hw.sum_type
    (bT.linearIndependent.map' T.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
    (hT.disjoint.mono_right <| Submodule.span_le.mpr <|
      by rintro _ ⟨k, rfl⟩; exact (bT k).property)).comp e e.injective, fun s ↦ by
    change Sum.elim w _ (finSumFinEquiv.symm (Fin.castAdd (d - t) s)) = w s
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl⟩

/-- Given a matrix `A : Matrix (Fin ℓ) (Fin k) ℤ` with `1 ≤ k`, full row rank `ℓ`, and rational
lift satisfying Rado's columns condition (with no irredundancy assumption), extracts `ℓ < k` and
a full `ℚ`-linearly-independent upper-triangular integer kernel basis of size `k - ℓ`. -/
theorem exists_deuber_kernel_basis_of_columnsCondition {ℓ k : ℕ}
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (hk : 1 ≤ k)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ)
    (hcc : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ℓ < k ∧ ∃ (c₀ p₀ : ℕ) (u : Fin (k - ℓ) → (Fin k → ℤ)) (blk : Fin k → Fin (k - ℓ)),
      1 ≤ c₀ ∧ 1 ≤ p₀ ∧
      (∀ s, A.mulVec (u s) = 0) ∧
      LinearIndependent ℚ (fun s j ↦ (u s j : ℚ)) ∧
      (∀ j, u (blk j) j = (c₀ : ℤ)) ∧
      (∀ j s, s < blk j → u s j = 0) ∧
      (∀ j s, blk j < s → (u s j).natAbs ≤ p₀) := by
  classical
  let AQ := A.map (Int.cast : ℤ → ℚ)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rcases satisfiesColumnsCondition_iff_head_zero_and_tail_span.mp hcc with
    ⟨t', B', hBne', _, _, hB0', -⟩
  have hdim : Module.finrank ℚ (LinearMap.ker AQ.mulVecLin) = k - ℓ := by
    have h := LinearMap.finrank_range_add_finrank_ker AQ.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hrank] at h
    simp only [Module.finrank_fin_fun] at h
    omega
  have hℓk : ℓ < k := by
    obtain ⟨j₀, hj₀⟩ := hBne' 0
    let v₀ : Fin k → ℚ := fun j ↦ if j ∈ B' 0 then 1 else 0
    have hv₀_ker : v₀ ∈ LinearMap.ker AQ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext i
      have h0 : ∑ j ∈ B' 0, AQ i j = 0 := by simpa [AQ, col_apply] using congrFun hB0' i
      simp [mulVec, dotProduct, v₀, h0]
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      have h1 := congrFun h j₀; simp [v₀, hj₀] at h1
    have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).mpr
      ⟨⟨v₀, hv₀_ker⟩, Subtype.coe_ne_coe.mp hv₀_ne⟩
    rw [hdim] at hpos; omega
  rcases satisfiesColumnsCondition_iff.mp hcc with ⟨t, B, hBne, hBdisj, hBcov, hBspan⟩
  have hα (s : Fin t) : ∃ α : Fin k → ℚ, (∀ j, α j ≠ 0 → ∃ u < s, j ∈ B u) ∧
      ∑ j ∈ B s, AQ.col j = ∑ j, α j • AQ.col j := by
    let prev := (univ.filter (· < s)).biUnion B
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (show ∑ j ∈ B s, AQ.col j ∈ Submodule.span ℚ (Set.range fun j : prev ↦ AQ.col j.val) by
        convert hBspan s using 2; ext v
        simp only [Set.mem_range, Subtype.exists, prev, mem_biUnion, mem_filter, mem_univ,
          true_and, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj, rfl⟩; obtain ⟨u, hu, hju⟩ := hj; exact ⟨u, hu, j, hju, rfl⟩
        · rintro ⟨u, hu, j, hju, rfl⟩; exact ⟨j, ⟨u, hu, hju⟩, rfl⟩)
    refine ⟨fun j ↦ if h : j ∈ prev then β ⟨j, h⟩ else 0, fun j hj ↦ ?_, ?_⟩
    · by_cases h : j ∈ prev
      · simpa [prev] using h
      · simp [h] at hj
    · rw [← hβ, ← sum_subset (subset_univ prev) (fun j _ hj ↦ by simp [hj]), ← sum_coe_sort prev]
      exact sum_congr rfl fun j _ ↦ by simp [j.property]
  let α s := (hα s).choose
  let wQ s j : ℚ := (if j ∈ B s then 1 else 0) - α s j
  have hwK (s : Fin t) : wQ s ∈ LinearMap.ker AQ.mulVecLin := by
    rw [LinearMap.mem_ker]; ext i
    have h := congrFun (hα s).choose_spec.2 i
    simp only [Finset.sum_apply, col_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [α, wQ, mulVec, dotProduct, mul_sub, sum_sub_distrib, mul_ite, h,
      show ∑ j, AQ i j * α s j = ∑ j, α s j * AQ i j from sum_congr rfl fun _ _ ↦ mul_comm _ _]
  have hα0 {s u : Fin t} (hsu : s ≤ u) {j} (hj : j ∈ B u) : α s j = 0 := by_contra fun h ↦
    let ⟨u', hu', hju⟩ := (hα s).choose_spec.1 j h
    hBdisj u' u (lt_of_lt_of_le hu' hsu).ne j hju hj
  have hwD (s : Fin t) {j} (hj : j ∈ B s) : wQ s j = 1 := by simp [wQ, hj, hα0 le_rfl hj]
  have hwL {s u : Fin t} (hsu : s < u) {j} (hj : j ∈ B u) : wQ s j = 0 := by
    have hns : j ∉ B s := fun h ↦ hBdisj s u hsu.ne j h hj
    simp [wQ, hns, hα0 hsu.le hj]
  let wK s : LinearMap.ker AQ.mulVecLin := ⟨wQ s, hwK s⟩
  have hwLI : LinearIndependent ℚ wK := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    suffices ∀ m (s : Fin t), t - 1 - s.val = m → g s = 0 from fun s ↦ this _ s rfl
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro s hm; obtain ⟨j, hj⟩ := hBne s
    have hv : ∑ u, g u * wQ u j = 0 := by
      simpa [wK, Submodule.coe_sum, Submodule.coe_smul] using congrFun (congrArg Subtype.val hg) j
    rw [sum_eq_single s (fun u _ hus ↦ by
      rcases lt_or_gt_of_ne hus with hlt | hgt
      · rw [hwL hlt hj, mul_zero]
      · rw [ih _ (by omega) u rfl, zero_mul]) (by simp), hwD s hj, mul_one] at hv
    exact hv
  obtain ⟨htd, uKer, huLI, huEq⟩ := extendLI hdim hwLI
  obtain ⟨c₀, rAll, hc₀, hrAll⟩ :=
    clearDenoms fun p : Fin (k - ℓ) × Fin k ↦ (uKer p.1).val p.2
  have hc0ne : (c₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₀.ne'
  let u s j := rAll (s, j)
  have huEq' s : (fun j ↦ (u s j : ℚ)) = (c₀ : ℚ) • (uKer s).val :=
    funext fun j ↦ hrAll (s, j)
  let blk (j : Fin k) : Fin (k - ℓ) :=
      ⟨(hBcov j).choose.val, lt_of_lt_of_le (hBcov j).choose.isLt htd⟩
  let p₀ := max 1 ((univ : Finset (Fin (k - ℓ) × Fin k)).sup fun p ↦ (u p.1 p.2).natAbs)
  refine ⟨hℓk, c₀, p₀, u, blk, hc₀, le_max_left _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; ext i
    have h1 : AQ.mulVec (fun j ↦ (u s j : ℚ)) = 0 := by
      rw [huEq' s, mulVec_smul, show AQ.mulVec (uKer s).val = 0 from
        LinearMap.mem_ker.mp (uKer s).property, smul_zero]
    have hcast : (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ (u s j : ℚ)) i =
        (A.mulVec (u s) i : ℚ) := by simp [mulVec, dotProduct]
    exact Int.cast_eq_zero.mp (hcast.symm.trans (congrFun h1 i))
  · convert (huLI.map' (LinearMap.ker AQ.mulVecLin).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).units_smul
      (fun _ ↦ Units.mk0 (c₀ : ℚ) hc0ne) using 1
    exact funext huEq'
  · intro j; exact_mod_cast (by
      rw [hrAll (blk j, j),
        show (uKer (blk j)).val = wQ (hBcov j).choose from congrArg Subtype.val (huEq _),
        hwD _ (hBcov j).choose_spec, mul_one] : (u (blk j) j : ℚ) = c₀)
  · intro j s hs; exact Int.cast_eq_zero (α := ℚ).mp <| by
      rw [hrAll (s, j), show (uKer s).val = wQ ⟨s.val, lt_trans hs (hBcov j).choose.isLt⟩ from
        congrArg Subtype.val (huEq ⟨s.val, lt_trans hs (hBcov j).choose.isLt⟩),
        hwL hs (hBcov j).choose_spec, mul_zero]
  · exact fun j s _ ↦ le_max_of_le_right
      (le_sup (f := fun p : _ × _ ↦ (u p.1 p.2).natAbs) (mem_univ (s, j)))

end KernelBasis

/-! ### 2. Frankl--Graham--Rödl Quantitative Counting Lower Bounds -/

section QuantitativeFGR

/-- The finset of monochromatic solutions `x : Fin k → ↥(Icc 1 N)` to `A x = 0` under an
`r`-coloring `χ : ↥(Icc 1 N) → Fin r`. -/
def monoSols {ℓ k r : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) (N : ℕ)
    (χ : ↥(Icc 1 N) → Fin r) : Finset (Fin k → ↥(Icc 1 N)) := by
  classical
  exact (univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
    (∃ γ : Fin r, ∀ i : Fin k, χ (x i) = γ) ∧
    A.mulVec (fun i : Fin k ↦ ((x i).val : ℤ)) = 0

/-- Definitional equality for `Matrix.monoSols`. -/
theorem monoSols_def {ℓ k r : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) (N : ℕ)
    (χ : ↥(Icc 1 N) → Fin r) :
    monoSols A N χ = (by
      classical
      exact (univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
        (∃ γ : Fin r, ∀ i : Fin k, χ (x i) = γ) ∧
        A.mulVec (fun i : Fin k ↦ ((x i).val : ℤ)) = 0) := by rfl

/-- Membership characterization for `Matrix.monoSols`. -/
@[simp, grind =] theorem mem_monoSols_iff {ℓ k r : ℕ} {A : Matrix (Fin ℓ) (Fin k) ℤ} {N : ℕ}
    {χ : ↥(Icc 1 N) → Fin r} {x : Fin k → ↥(Icc 1 N)} :
    x ∈ monoSols A N χ ↔
      (∃ γ : Fin r, ∀ i : Fin k, χ (x i) = γ) ∧
      A.mulVec (fun i : Fin k ↦ ((x i).val : ℤ)) = 0 := by
  classical
  simp [monoSols]

private lemma exists_mono_subset_fin {r t : ℕ} (hr : 1 ≤ r) :
    ∃ M : ℕ, t ≤ M ∧
      ∀ γ : Fin M → Fin r, ∃ (c₀ : Fin r) (κ : Fin t ↪o Fin M),
        ∀ s : Fin t, γ (κ s) = c₀ := by
  classical
  let M : ℕ := r * (t - 1) + 1
  have hM : t ≤ M := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · omega
    · have hmul : t - 1 ≤ r * (t - 1) := by
        simpa [one_mul] using Nat.mul_le_mul_right (t - 1) hr
      dsimp only [M]; omega
  refine ⟨M, hM, fun γ ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r, t ≤ #(univ.filter fun m : Fin M ↦ γ m = c₀) := by
    by_cases ht0 : t = 0
    · exact ⟨⟨0, hr⟩, by omega⟩
    · by_contra! h
      have h1 := card_eq_sum_card_fiberwise (f := γ) (s := univ) (t := univ) fun _ _ ↦ mem_univ _
      have h2 : ∑ c ∈ (univ : Finset (Fin r)), #(univ.filter fun m : Fin M ↦ γ m = c) ≤
          r * (t - 1) :=
        (sum_le_sum fun c _ ↦ Nat.le_sub_one_of_lt (h c)).trans_eq (by simp)
      rw [card_fin] at h1
      have hlt : r * (t - 1) < M := Nat.lt_succ_self _
      omega
  let S₀ := univ.filter fun m : Fin M ↦ γ m = c₀
  let κ : Fin t ↪o Fin M := (Fin.castLEOrderEmb hc₀).trans (S₀.orderEmbOfFin rfl)
  refine ⟨c₀, κ, fun s ↦ ?_⟩
  have hs : κ s ∈ S₀ := S₀.orderEmbOfFin_mem rfl ⟨s.val, s.isLt.trans_le hc₀⟩
  exact (mem_filter.mp hs).2

private lemma lacTail_oneDim {M Q R : ℕ} {L a : Fin M → ℕ} {c : Fin M → ℤ} {k : Fin M}
    (hs : ∀ {i j : Fin M}, i < j → Q * L j ≤ L i) (ha : ∀ i, a i ≤ 2 * L i)
    (hc0 : ∀ i ≤ k, c i = 0) (hcR : ∀ i, (c i).natAbs ≤ R)
    (hQ : 2 * M * R < Q) (hL : 1 ≤ L k) :
    (∑ i, c i * (a i : ℤ)).natAbs < L k := by
  let s := univ.filter (k < ·)
  rw [(sum_subset (filter_subset _ _) fun i _ hi ↦ by
    rw [hc0 i (not_lt.mp fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)), zero_mul]).symm]
  refine Nat.lt_of_mul_lt_mul_left (a := Q) (lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hQ hL))
  calc Q * (∑ i ∈ s, c i * (a i : ℤ)).natAbs
      ≤ ∑ i ∈ s, Q * (R * (2 * L i)) := by
        rw [← mul_sum]; gcongr
        exact (natAbs_sum_le _ _).trans <| sum_le_sum fun i _ ↦ by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul (hcR i) (ha i)
    _ ≤ ∑ _i ∈ s, 2 * R * L k := sum_le_sum fun i hi ↦ by
        rw [show Q * (R * (2 * L i)) = 2 * R * (Q * L i) by ring]
        gcongr; exact hs (mem_filter.mp hi).2
    _ ≤ 2 * M * R * L k := by
        rw [sum_const, smul_eq_mul, show 2 * M * R * L k = M * (2 * R * L k) by ring]
        gcongr; exact (card_le_univ _).trans_eq (card_fin M)

private lemma oneDim_overcount {ℓ k B M N : ℕ}
    (u : Fin (k - ℓ) → (Fin k → ℤ))
    (hu : LinearIndependent ℚ (fun s i ↦ (u s i : ℚ)))
    {L : Fin M → ℕ} (hLN : ∀ t, L t + 1 ≤ N)
    {E : Finset (Fin k → ↥(Icc 1 N))}
    (hW : ∀ a ∈ Fintype.piFinset (fun t : Fin M ↦ Icc (L t) (2 * L t)),
      ∃ (κ : Fin (k - ℓ) → Fin M) (α : Fin M → ℕ) (β : Fin M → Fin M → ℤ)
        (x : Fin k → ↥(Icc 1 N)),
        Function.Injective κ ∧
        (∀ t, 1 ≤ α t ∧ α t ≤ B) ∧
        (∀ t i, i ≤ t → β t i = 0) ∧
        (∀ t i, (β t i).natAbs ≤ B) ∧
        (∀ i, ((x i).val : ℤ) = ∑ s : Fin (k - ℓ), u s i *
          ((α (κ s) : ℤ) * a (κ s) + ∑ t, β (κ s) t * (a t : ℤ))) ∧
        x ∈ E) :
    let Box := Fintype.piFinset fun t : Fin M ↦ Icc (L t) (2 * L t);
    let C := M ^ (k - ℓ) * (B + 1) ^ M * (2 * B + 1) ^ (M * M);
    #Box ≤ #E * (C * N ^ (M - (k - ℓ))) := by
  classical
  intro Box C
  have hW' : ∀ a : Box, ∃ (κ : Fin (k - ℓ) → Fin M) (α : Fin M → ℕ)
      (β : Fin M → Fin M → ℤ) (x : Fin k → ↥(Icc 1 N)),
      Function.Injective κ ∧ (∀ t, 1 ≤ α t ∧ α t ≤ B) ∧
      (∀ t i, i ≤ t → β t i = 0) ∧ (∀ t i, (β t i).natAbs ≤ B) ∧
      (∀ i, ((x i).val : ℤ) = ∑ s : Fin (k - ℓ), u s i *
        ((α (κ s) : ℤ) * a.val (κ s) + ∑ t, β (κ s) t * (a.val t : ℤ))) ∧
      x ∈ E := fun a ↦ hW a.val a.property
  choose κ α β x hκi hα hβ0 hβb hx he using hW'
  let Ω := (Fin (k - ℓ) → Fin M) × (Fin M → Fin (B + 1)) ×
    (Fin M → Fin M → Icc (-(B : ℤ)) B) × E
  have hΩ : Fintype.card Ω = #E * C := by
    dsimp only [Ω, C]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
    rw [show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega]
    simp only [Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    ring
  let D (a : Box) : Ω :=
    (κ a, fun t ↦ ⟨α a t, Nat.lt_succ_of_le (hα a t).2⟩,
     fun t i ↦ ⟨β a t i, mem_Icc.mpr (by have := hβb a t i; omega)⟩,
     ⟨x a, he a⟩)
  have hf : ∀ y ∈ Box.attach.image D,
      #(Box.attach.filter fun a ↦ D a = y) ≤ N ^ (M - (k - ℓ)) := by
    intro y hy
    let T := Box.attach.filter fun a ↦ D a = y
    rcases mem_image.mp hy with ⟨a₀, _, rfl⟩
    let κ₀ := κ a₀
    let W : Finset (Fin M) := univ \ univ.image κ₀
    have hWcard : #W = M - (k - ℓ) := by
      rw [card_sdiff_of_subset (subset_univ _), card_fin,
        card_image_of_injective _ (hκi a₀), card_fin]
    let π (a : Box) (t : W) : ℕ := a.val t.val
    have hinj : Set.InjOn π (T : Set _) := by
      intro a₁ h1 a₂ h2 hπ
      have h10 := (mem_filter.mp h1).2; have h20 := (mem_filter.mp h2).2
      have h12 := h10.trans h20.symm
      ext t
      have hκ1 : κ a₁ = κ₀ := congrArg (·.1) h10
      have hκ2 : κ a₂ = κ₀ := congrArg (·.1) h20
      have hαe t' : α a₁ t' = α a₂ t' :=
        congrArg Fin.val (congrFun (congrArg (·.2.1) h12) t')
      have hβe t' i' : β a₁ t' i' = β a₂ t' i' :=
        congrArg Subtype.val (congrFun (congrFun (congrArg (·.2.2.1) h12) t') i')
      have hxe i : (x a₁ i).val = (x a₂ i).val :=
        congrArg (fun z : Ω ↦ (z.2.2.2.val i).val) h12
      let g (a : Box) t' : ℤ := (α a₁ t' : ℤ) * a.val t' + ∑ i, β a₁ t' i * (a.val i : ℤ)
      have hg s : g a₁ (κ₀ s) = g a₂ (κ₀ s) := by
        refine sub_eq_zero.mp (Int.cast_eq_zero.mp <| (Fintype.linearIndependent_iff.mp hu)
          (fun s ↦ ((g a₁ (κ₀ s) - g a₂ (κ₀ s) : ℤ) : ℚ)) ?_ s)
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hx1 := hx a₁ i; have hx2 := hx a₂ i
        rw [hκ1] at hx1; simp only [hκ2, ← hαe, ← hβe] at hx2
        have h3 : ∑ s, (u s i : ℚ) * g a₁ (κ₀ s) = ∑ s, (u s i : ℚ) * g a₂ (κ₀ s) := by
          exact_mod_cast hx1.symm.trans ((congrArg (Nat.cast : ℕ → ℤ) (hxe i)).trans hx2)
        push_cast; simp_rw [sub_mul, mul_comm _ (u _ i : ℚ)]
        rw [sum_sub_distrib, h3, sub_self]
      have hd : ∀ m (t' : Fin M), M - 1 - t'.val = m → a₁.val t' = a₂.val t' := fun m ↦
        Nat.strongRecOn m fun m ih t' hm ↦ by
          by_cases ht' : t' ∈ univ.image κ₀
          · rcases mem_image.mp ht' with ⟨s, -, rfl⟩
            have hs : ∑ i, β a₁ (κ₀ s) i * (a₁.val i : ℤ) =
                ∑ i, β a₁ (κ₀ s) i * (a₂.val i : ℤ) :=
              sum_congr rfl fun i _ ↦ if hik : i ≤ κ₀ s then by
                rw [hβ0 a₁ _ _ hik, zero_mul, zero_mul]
              else by rw [ih (M - 1 - i.val) (by omega) i rfl]
            have h1 := hg s
            exact Nat.cast_inj.mp <| mul_left_cancel₀
              (by have := (hα a₁ (κ₀ s)).1; omega : (α a₁ (κ₀ s) : ℤ) ≠ 0)
              (by dsimp only [g] at h1; linarith)
          · exact congrFun hπ ⟨t', mem_sdiff.mpr ⟨mem_univ _, ht'⟩⟩
      exact hd (M - 1 - t.val) t rfl
    calc #T = #(T.image π) := (card_image_of_injOn hinj).symm
      _ ≤ #(Fintype.piFinset fun t : W ↦ Icc (L t.val) (2 * L t.val)) :=
          card_le_card fun y hy ↦ by
            rcases mem_image.mp hy with ⟨a, _, rfl⟩
            exact Fintype.mem_piFinset.mpr fun t ↦ Fintype.mem_piFinset.mp a.property t.val
      _ = ∏ t : W, (L t.val + 1) := by
          simp only [Fintype.card_piFinset, Nat.card_Icc]
          exact prod_congr rfl fun t _ ↦ by omega
      _ ≤ ∏ _t : W, N := prod_le_prod fun t _ ↦ hLN t.val
      _ = N ^ (M - (k - ℓ)) := by simp [prod_const, hWcard]
  calc #Box = #Box.attach := card_attach.symm
    _ ≤ N ^ (M - (k - ℓ)) * #(Box.attach.image D) := card_le_mul_card_image Box.attach _ hf
    _ ≤ N ^ (M - (k - ℓ)) * Fintype.card Ω := by gcongr; exact card_le_univ _
    _ = #E * (C * N ^ (M - (k - ℓ))) := by rw [hΩ]; ring

/-- **Frankl--Graham--Rödl Quantitative Theorem**: for any full-row-rank partition-regular
matrix `A : Matrix (Fin ℓ) (Fin k) ℤ` and `1 ≤ r`, there exist `c > 0` and `N₀ ≥ 1` such that every
`r`-coloring of `{1, ..., N}` (`N₀ ≤ N`) admits at least `c * N ^ (k - ℓ)` monochromatic solutions
in `{1, ..., N}^k`. -/
theorem exists_mono_sol_card_lower_bound {ℓ k r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ)
    (hcc : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ χ : ↥(Icc 1 N) → Fin r,
        c * (N : ℝ) ^ (k - ℓ) ≤ #(monoSols A N χ) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hℓ0 : ℓ = 0 := by
      have h := Matrix.rank_le_card_width (A.map (Int.cast : ℤ → ℚ))
      rw [hrank, Fintype.card_fin] at h; omega
    subst hℓ0
    refine ⟨1, 1, one_pos, le_rfl, fun N _ χ ↦ ?_⟩
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hmem : (Fin.elim0 : Fin 0 → ↥(Icc 1 N)) ∈ monoSols A N χ := by
      rw [mem_monoSols_iff]
      exact ⟨⟨⟨0, hr⟩, fun i ↦ i.elim0⟩, funext fun i ↦ i.elim0⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  obtain ⟨hℓk, c₀, p₀, u, blk, hc₀, _, hsol, hli, hdg, hlt, hgt⟩ :=
    exists_deuber_kernel_basis_of_columnsCondition A hk hrank hcc
  obtain ⟨M, hM_le, hGrid⟩ := exists_mono_subset_fin (t := k - ℓ) hr
  obtain ⟨B, P, hB1, hP1, hD⟩ := exists_mono_deuber_levels (p := p₀) (c := c₀) (q := r) hc₀ M
  let b : ℕ := 2 * c₀ * P + 1
  let Q : ℕ := 2 * M * P + 1
  let K := lacunaryScale b Q
  have hK : ∀ t, 1 ≤ K t := lacunaryScale_pos (by dsimp only [b]; omega) (by dsimp only [Q]; omega)
  let Kmax : ℕ := max 1 (K M)
  let C : ℕ := M ^ (k - ℓ) * (B + 1) ^ M * (2 * B + 1) ^ (M * M)
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.sub_pos_of_lt hℓk) hM_le
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hMpos) (Nat.pow_pos (Nat.succ_pos _)))
      (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨1 / ((C : ℝ) * (Kmax : ℝ) ^ M), Kmax, by positivity, le_max_left _ _, fun N hN χ ↦ ?_⟩
  have hK_le : K M ≤ Kmax := le_max_right _ _
  let L (t : Fin M) : ℕ := N / K t.val
  have hL1 (t : Fin M) : 1 ≤ L t :=
    Nat.div_pos ((lacunaryScale_mono (by dsimp only [Q]; omega) t.isLt.le).trans (hK_le.trans hN))
      (hK t.val)
  have hLN_b (t : Fin M) : b * L t ≤ N :=
    (Nat.mul_le_mul_right (L t) ((lacunaryScale_zero b Q).symm.trans_le
      (lacunaryScale_mono (by dsimp only [Q]; omega) (Nat.zero_le _)))).trans (Nat.mul_div_le N _)
  have hLN (t : Fin M) : L t + 1 ≤ N := by
    have hb2 : 2 ≤ b := by
      have hcp : 1 ≤ c₀ * P := Nat.mul_pos hc₀ hP1
      dsimp only [b]; nlinarith
    have h1 := (Nat.mul_le_mul_right (L t) hb2).trans (hLN_b t)
    have h2 := hL1 t; omega
  have hLs {t₁ t₂ : Fin M} (h : t₁ < t₂) : Q * L t₂ ≤ L t₁ := by
    have h1 := Nat.div_le_div_left (a := N)
      (lacunaryScale_step_le (base := b) (by dsimp only [Q]; omega) h)
      (Nat.mul_pos (by dsimp only [Q]; omega) (hK t₁.val))
    rw [mul_comm, ← Nat.div_div_eq_div_mul] at h1
    exact (Nat.mul_le_mul_left Q h1).trans (Nat.mul_div_le _ _)
  let χZ (z : ℤ) : Fin r :=
    if hz : z ∈ Icc (1 : ℤ) (N : ℤ) then
      χ ⟨z.toNat, mem_Icc.mpr (by have := mem_Icc.mp hz; omega)⟩
    else ⟨0, hr⟩
  have hχZ (v : ↥(Icc 1 N)) : χZ (v.val : ℤ) = χ v := by
    have hv : (v.val : ℤ) ∈ Icc (1 : ℤ) (N : ℤ) := by
      have := mem_Icc.mp v.property; exact mem_Icc.mpr (by omega)
    dsimp only [χZ]; split_ifs
    exact congrArg χ (Subtype.ext (by simp))
  have hover := oneDim_overcount u hli hLN (E := monoSols A N χ) fun a ha ↦ by
    have ha' (t : Fin M) := mem_Icc.mp (Fintype.mem_piFinset.mp ha t)
    obtain ⟨α, β, γ, hα, hβ0, hβb, hDe⟩ := hD (fun t ↦ (a t : ℤ)) χZ
    obtain ⟨c_col, κ, hκ⟩ := hGrid γ
    let g (t : Fin M) : ℤ := (α t : ℤ) * (a t : ℤ) + ∑ m : Fin M, β t m * (a m : ℤ)
    let xZ (i : Fin k) : ℤ := ∑ s : Fin (k - ℓ), u s i * g (κ s)
    have hxP (i : Fin k) : χZ (xZ i) = c_col ∧ 1 ≤ xZ i ∧ xZ i ≤ (N : ℤ) := by
      let lvl : Fin M := κ (blk i)
      let lam (t : Fin M) : ℤ :=
        if h : ∃ s : Fin (k - ℓ), blk i < s ∧ κ s = t then u h.choose i else 0
      have hlam0 (t : Fin M) (ht : t ≤ lvl) : lam t = 0 := by
        dsimp only [lam]; split_ifs with hex
        · rcases hex with ⟨s, hs, hst⟩
          exact absurd (κ.lt_iff_lt.mpr hs) (not_lt.mpr (hst ▸ ht))
        · rfl
      have hlamb (t : Fin M) : (lam t).natAbs ≤ p₀ := by
        dsimp only [lam]; split_ifs with hex
        · exact hgt i hex.choose hex.choose_spec.1
        · simp
      have hx_eq : xZ i = (c₀ : ℤ) * g lvl + ∑ t, lam t * g t := by
        have h1 : ∑ t, lam t * g t = ∑ s ∈ univ.filter (blk i < ·), u s i * g (κ s) := by
          rw [← sum_subset (subset_univ ((univ.filter (blk i < ·)).image κ)) fun t _ ht ↦ by
            have hn : ¬ ∃ s, blk i < s ∧ κ s = t := fun ⟨s, hs, hst⟩ ↦
              ht (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩, hst⟩)
            simp only [lam, hn, ↓reduceDIte, zero_mul],
            sum_image fun _ _ _ _ he ↦ κ.injective he]
          refine sum_congr rfl fun s hs ↦ ?_
          have hex : ∃ s', blk i < s' ∧ κ s' = κ s := ⟨s, (mem_filter.mp hs).2, rfl⟩
          simp only [lam, hex, ↓reduceDIte, κ.injective hex.choose_spec.2]
        rw [h1, ← hdg i]
        dsimp only [xZ]
        rw [← add_sum_erase univ (fun s ↦ u s i * g (κ s)) (mem_univ (blk i))]
        congr 1
        refine (sum_subset (fun s hs ↦ mem_erase.mpr ⟨(mem_filter.mp hs).2.ne', mem_univ _⟩)
          fun s hs hns ↦ ?_).symm
        have hs_lt : s < blk i := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hns (mem_filter.mpr ⟨mem_univ _, h⟩)) (mem_erase.mp hs).1
        rw [hlt i s hs_lt, zero_mul]
      obtain ⟨hcol, μ₀, μ, hμ1, hμP, hμ0, hμb, hv⟩ := hDe lvl lam hlam0 hlamb
      have hveq : xZ i = (c₀ : ℤ) * (μ₀ : ℤ) * (a lvl : ℤ) + ∑ m : Fin M, μ m * (a m : ℤ) :=
        hx_eq.trans hv
      have htail := lacTail_oneDim hLs (fun m ↦ (ha' m).2) hμ0 hμb
        (by dsimp only [Q]; omega) (hL1 lvl)
      have h_low : (L lvl : ℤ) ≤ (c₀ : ℤ) * (μ₀ : ℤ) * (a lvl : ℤ) := by
        exact_mod_cast (one_mul _).symm.trans_le
          (Nat.mul_le_mul (Nat.mul_le_mul hc₀ hμ1) (ha' lvl).1)
      have h_up : (c₀ : ℤ) * (μ₀ : ℤ) * (a lvl : ℤ) + (L lvl : ℤ) ≤ (N : ℤ) := by
        have h1 : c₀ * μ₀ * a lvl ≤ 2 * c₀ * P * L lvl :=
          (Nat.mul_le_mul (Nat.mul_le_mul_left c₀ hμP) (ha' lvl).2).trans_eq (by ring)
        have h2 : (2 * c₀ * P + 1) * L lvl ≤ N := hLN_b lvl
        exact_mod_cast (by linarith : c₀ * μ₀ * a lvl + L lvl ≤ N)
      refine ⟨hx_eq ▸ hcol.trans (hκ (blk i)), ?_, ?_⟩
      · rw [hveq]; omega
      · rw [hveq]; omega
    let x (i : Fin k) : ↥(Icc 1 N) :=
      ⟨(xZ i).toNat, mem_Icc.mpr (by have := (hxP i).2; omega)⟩
    have hx_cast (i : Fin k) : ((x i).val : ℤ) = xZ i := by
      have := (hxP i).2; dsimp only [x]; omega
    refine ⟨κ, α, β, x, κ.injective, hα, hβ0, hβb, hx_cast,
      mem_monoSols_iff.mpr ⟨⟨c_col, fun i ↦ ?_⟩, ?_⟩⟩
    · exact (hχZ (x i)).symm.trans (hx_cast i ▸ (hxP i).1)
    · ext r₀
      simp only [mulVec, dotProduct, Pi.zero_apply, hx_cast, xZ, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun s _ ↦ ?_
      have h0 : ∑ i : Fin k, A r₀ i * u s i = 0 := by
        simpa [mulVec, dotProduct] using congrFun (hsol s) r₀
      simp_rw [← mul_assoc]; rw [← sum_mul, h0, zero_mul]
  have hover' : (#(Fintype.piFinset fun t : Fin M ↦ Icc (L t) (2 * L t)) : ℝ) ≤
      (#(monoSols A N χ) : ℝ) * ((C : ℝ) * (N : ℝ) ^ (M - (k - ℓ))) := by
    exact_mod_cast hover
  have hBoxCard : #(Fintype.piFinset fun t : Fin M ↦ Icc (L t) (2 * L t)) =
      ∏ t : Fin M, (L t + 1) := by
    simp only [Fintype.card_piFinset, Nat.card_Icc]
    exact prod_congr rfl fun t _ ↦ by omega
  have hNK (t : Fin M) : N ≤ Kmax * (L t + 1) :=
    (Nat.lt_mul_div_succ N (hK t.val)).le.trans (Nat.mul_le_mul_right _
      ((lacunaryScale_mono (by dsimp only [Q]; omega) t.isLt.le).trans hK_le))
  have hKmax : (0 : ℝ) < Kmax := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left 1 _))
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le ((le_max_left 1 _).trans hN))
  have hBge : ((N : ℝ) / Kmax) ^ M ≤
      (#(Fintype.piFinset fun t : Fin M ↦ Icc (L t) (2 * L t)) : ℝ) := by
    rw [hBoxCard, Nat.cast_prod, show ((N : ℝ) / Kmax) ^ M =
      ∏ _t : Fin M, ((N : ℝ) / Kmax) by rw [Finset.prod_const, card_fin]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ by
      rw [div_le_iff₀ hKmax, mul_comm]; exact_mod_cast hNK t
  refine le_of_mul_le_mul_right (a := (C : ℝ) * (N : ℝ) ^ (M - (k - ℓ))) ?_ (by positivity)
  calc (1 / ((C : ℝ) * (Kmax : ℝ) ^ M) * (N : ℝ) ^ (k - ℓ)) *
        ((C : ℝ) * (N : ℝ) ^ (M - (k - ℓ)))
      = ((N : ℝ) / Kmax) ^ M := by
        have hpow : (N : ℝ) ^ (k - ℓ) * (N : ℝ) ^ (M - (k - ℓ)) = (N : ℝ) ^ M := by
          rw [← pow_add, Nat.add_sub_of_le hM_le]
        rw [div_pow]
        calc (1 / ((C : ℝ) * (Kmax : ℝ) ^ M) * (N : ℝ) ^ (k - ℓ)) *
              ((C : ℝ) * (N : ℝ) ^ (M - (k - ℓ)))
            = ((N : ℝ) ^ (k - ℓ) * (N : ℝ) ^ (M - (k - ℓ))) / (Kmax : ℝ) ^ M *
                ((C : ℝ) / (C : ℝ)) := by ring
          _ = (N : ℝ) ^ M / (Kmax : ℝ) ^ M := by rw [hpow, div_self (by positivity), mul_one]
    _ ≤ (#(monoSols A N χ) : ℝ) * ((C : ℝ) * (N : ℝ) ^ (M - (k - ℓ))) :=
        hBge.trans hover'

/-- **Asymptotic `1 + o(1)` Frankl--Graham--Rödl Theorem**: expresses the quantitative lower bound
of `Matrix.exists_mono_sol_card_lower_bound` with an explicit vanishing error factor `1 + f N`
(`f N → 0`) valid for all `N : ℕ`. -/
theorem exists_mono_sol_card_lower_bound_tendsto {ℓ k r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ)
    (hcc : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : ↥(Icc 1 N) → Fin r),
        c * (N : ℝ) ^ (k - ℓ) * (1 + f N) ≤ #(monoSols A N χ) := by
  obtain ⟨c, N₀, hc, _, hsol⟩ := exists_mono_sol_card_lower_bound hr A hrank hcc
  let f : ℕ → ℝ := fun N ↦ if N < N₀ then -1 else 0
  refine ⟨c, f, hc, ?_, fun N χ ↦ ?_⟩
  · exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      simp [f, Nat.not_lt.mpr hN]⟩)
  · by_cases hN : N < N₀
    · simp [f, hN]
    · simp only [f, hN, ↓reduceIte, add_zero, mul_one]
      exact hsol N (Nat.le_of_not_lt hN) χ

end QuantitativeFGR

end Matrix
