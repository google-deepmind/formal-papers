module

public import PaperLib.Analysis.Normed.BanachLattice.BandProjection
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Disjoint Sequence Characterization of KB-Spaces and Positive Compact Series Operators

This module establishes the disjoint-sequence characterization of Kantorovich–Banach (`KB`-)
spaces among real Banach lattices with order-continuous norm, together with the construction of a
positive compact rank-one series operator whose monotone bounded image limit lies outside its
range whenever the Banach lattice is not a KB-space:

1. **Order-continuous vanishing of pairwise disjoint principal band projections**:
   - `BanachLattice.principalBandProj_inf_principalBandProj_eq_zero`,
     `BanachLattice.principalBandProj_inf_eq_zero_of_ne`: principal band projections attached to
     disjoint nonnegative elements have disjoint images on the positive cone.
   - `BanachLattice.sum_principalBandProj_le_of_nonneg`: finite partial sums of pairwise disjoint
     principal band projections applied to `x ≥ 0` are bounded above by `x`.
   - `BanachLattice.tendsto_principalBandProj_of_pairwise_inf_eq_zero`: for any pairwise disjoint
     sequence `u : ℕ → F` in the positive cone and every `x : F`, `principalBandProj (hu n) x → 0`
     in norm.
2. **Disjoint-sequence characterization of KB-spaces**:
   - `BanachLattice.exists_pairwise_disjoint_norm_bdd_of_not_isKBSpace`: if `F` has
     order-continuous norm and `¬ IsKBSpace F`, there exist `u : ℕ → F` and `δ > 0` in the
     positive cone, pairwise disjoint, with `δ ≤ ‖u n‖` and `‖∑ k ∈ Finset.range N, u k‖ ≤ 1`.
   - `BanachLattice.not_exists_pairwise_disjoint_norm_bdd_of_isKBSpace` and
     `BanachLattice.isKBSpace_iff_not_exists_pairwise_disjoint_norm_bdd`: full equivalence for
     order-continuous Banach lattices.
3. **Positive compact series operator outside its range**:
   - `BanachLattice.exists_positive_compact_not_in_range_of_not_isKBSpace`: on any
     order-continuous Banach lattice `F` with `¬ IsKBSpace F`, there exist a positive compact
     operator `T : F →L[ℝ] F`, an increasing norm-bounded sequence `s : ℕ → F` in `F_+`, and
     `w : F` such that `T (s n) → w` in norm with `IsLUB (Set.range fun n ↦ T (s n)) w`, while
     `∀ x : F, T x ≠ w`.
4. **Concrete separating witnesses**:
   - `Real.instIsKBSpace`, `Real.instHasOrderContinuousNorm`, `Real.instIsMonotonicallyComplete`,
     and `MeasureTheory.Lp.not_exists_pairwise_disjoint_norm_bdd` (`1 ≤ p < ∞`) on the positive
     KB side, paired with `ZeroAtInftyContinuousMap.exists_pairwise_disjoint_norm_bdd_nat` and
     `ZeroAtInftyContinuousMap.exists_positive_compact_not_in_range_nat` on `C₀(ℕ, ℝ)`.

## Main declarations

- `BanachLattice.principalBandProj_inf_principalBandProj_eq_zero`,
  `BanachLattice.principalBandProj_inf_eq_zero_of_ne`,
  `BanachLattice.sum_principalBandProj_le_of_nonneg`,
  `BanachLattice.tendsto_principalBandProj_of_pairwise_inf_eq_zero`
- `BanachLattice.exists_pairwise_disjoint_norm_bdd_of_not_isKBSpace`,
  `BanachLattice.not_exists_pairwise_disjoint_norm_bdd_of_isKBSpace`,
  `BanachLattice.isKBSpace_iff_not_exists_pairwise_disjoint_norm_bdd`
- `BanachLattice.exists_positive_compact_not_in_range_of_not_isKBSpace`
- `Real.instIsKBSpace`, `Real.instHasOrderContinuousNorm`, `Real.instIsMonotonicallyComplete`,
  `MeasureTheory.Lp.not_exists_pairwise_disjoint_norm_bdd`,
  `ZeroAtInftyContinuousMap.exists_pairwise_disjoint_norm_bdd_nat`,
  `ZeroAtInftyContinuousMap.exists_positive_compact_not_in_range_nat`

## References

* Eduard Emelyanov, *On Levi operators between normed and vector lattices*, arXiv:2506.12578
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace BanachLattice

/-! ### Disjoint Finite Sums in Lattice-Ordered Abelian Groups -/

section DisjointFiniteSums

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- If `v : ℕ → E` is a pairwise disjoint sequence in the positive cone, every partial sum over
`Finset.range N` is disjoint from `v m` whenever `N ≤ m`. -/
private lemma sum_range_inf_eq_zero_of_le {v : ℕ → E} (hv : ∀ n, 0 ≤ v n)
    (hdisj : Pairwise (fun i j ↦ v i ⊓ v j = 0)) :
    ∀ {N m : ℕ}, N ≤ m → (∑ k ∈ Finset.range N, v k) ⊓ v m = 0 := by
  intro N
  induction N with
  | zero =>
    intro m _
    simp [inf_eq_left.mpr (hv m)]
  | succ N ih =>
    intro m hNm
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, v k := Finset.sum_nonneg fun k _ ↦ hv k
    rw [Finset.sum_range_succ]
    refine le_antisymm ?_ (le_inf (add_nonneg hsum0 (hv N)) (hv m))
    calc (∑ k ∈ Finset.range N, v k + v N) ⊓ v m
        ≤ (∑ k ∈ Finset.range N, v k) ⊓ v m + v N ⊓ v m :=
          add_inf_le_add_inf hsum0 (hv N) (hv m)
      _ = 0 := by
          rw [ih (Nat.le_of_succ_le hNm), hdisj (Nat.ne_of_lt hNm), add_zero]

/-- If `v : ℕ → E` is a pairwise disjoint sequence in the positive cone and `b ≥ 0` dominates
`v k` for every `k < N`, then `∑ k ∈ Finset.range N, v k ≤ b` (since disjoint finite sums equal
finite suprema). -/
private lemma sum_range_le_of_pairwise_inf_eq_zero {v : ℕ → E} (hv : ∀ n, 0 ≤ v n)
    (hdisj : Pairwise (fun i j ↦ v i ⊓ v j = 0)) {b : E} (hb0 : 0 ≤ b) :
    ∀ {N : ℕ}, (∀ k < N, v k ≤ b) → ∑ k ∈ Finset.range N, v k ≤ b := by
  intro N
  induction N with
  | zero =>
    intro _
    simpa using hb0
  | succ N ih =>
    intro hb
    rw [Finset.sum_range_succ]
    have hS_le : ∑ k ∈ Finset.range N, v k ≤ b :=
      ih fun k hk ↦ hb k (Nat.lt_succ_of_lt hk)
    have hinf : (∑ k ∈ Finset.range N, v k) ⊓ v N = 0 :=
      sum_range_inf_eq_zero_of_le hv hdisj le_rfl
    have hadd_eq_sup :
        ∑ k ∈ Finset.range N, v k + v N = (∑ k ∈ Finset.range N, v k) ⊔ v N := by
      rw [← inf_add_sup (∑ k ∈ Finset.range N, v k) (v N), hinf, zero_add]
    rw [hadd_eq_sup]
    exact sup_le hS_le (hb N (Nat.lt_succ_self N))

end DisjointFiniteSums

/-! ### Order-Continuous Vanishing of Pairwise Disjoint Principal Band Projections -/

section DisjointBandProjections

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  [HasOrderContinuousNorm F]

/-- Principal band projections generated by disjoint nonnegative vectors `e₁` and `e₂` map any
nonnegative vector `x` to disjoint images. -/
theorem principalBandProj_inf_principalBandProj_eq_zero {e₁ e₂ x : F}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hdisj : e₁ ⊓ e₂ = 0) (hx : 0 ≤ x) :
    principalBandProj he₁ x ⊓ principalBandProj he₂ x = 0 := by
  have hlim₁ := tendsto_principalBandProj_of_nonneg he₁ hx
  have hlim₂ := tendsto_principalBandProj_of_nonneg he₂ hx
  have hlim_inf :
      Tendsto (fun n ↦ (x ⊓ n • e₁) ⊓ (x ⊓ n • e₂)) atTop
        (𝓝 (principalBandProj he₁ x ⊓ principalBandProj he₂ x)) :=
    (continuous_inf.tendsto (principalBandProj he₁ x, principalBandProj he₂ x)).comp
      (hlim₁.prodMk_nhds hlim₂)
  refine tendsto_nhds_unique hlim_inf ?_
  refine tendsto_const_nhds.congr fun n ↦ ?_
  symm
  refine le_antisymm ?_
    (le_inf (le_inf hx (nsmul_nonneg he₁ n)) (le_inf hx (nsmul_nonneg he₂ n)))
  calc (x ⊓ n • e₁) ⊓ (x ⊓ n • e₂)
      ≤ (n • e₁) ⊓ (n • e₂) := inf_le_inf inf_le_right inf_le_right
    _ = 0 := inf_nsmul_eq_zero (nsmul_nonneg he₁ n) he₂
        (by rw [inf_comm]; exact inf_nsmul_eq_zero he₂ he₁ (inf_comm e₁ e₂ ▸ hdisj) n) n

/-- For a pairwise disjoint sequence `u : ℕ → F` in the positive cone, distinct principal band
projections map any `x ≥ 0` to disjoint elements. -/
theorem principalBandProj_inf_eq_zero_of_ne {u : ℕ → F} (hu : ∀ n, 0 ≤ u n)
    (hdisj : Pairwise (fun i j ↦ u i ⊓ u j = 0)) {x : F} (hx : 0 ≤ x) {i j : ℕ} (hij : i ≠ j) :
    principalBandProj (hu i) x ⊓ principalBandProj (hu j) x = 0 :=
  principalBandProj_inf_principalBandProj_eq_zero (hu i) (hu j) (hdisj hij) hx

/-- Finite partial sums of pairwise disjoint principal band projections applied to `x ≥ 0` are
bounded above by `x`. -/
theorem sum_principalBandProj_le_of_nonneg {u : ℕ → F} (hu : ∀ n, 0 ≤ u n)
    (hdisj : Pairwise (fun i j ↦ u i ⊓ u j = 0)) {x : F} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, principalBandProj (hu k) x ≤ x :=
  sum_range_le_of_pairwise_inf_eq_zero
    (fun k ↦ principalBandProj_nonneg (hu k) hx)
    (fun _ _ hij ↦ principalBandProj_inf_eq_zero_of_ne hu hdisj hx hij)
    hx
    (fun k _ ↦ principalBandProj_le (hu k) hx)

/-- Absolute value bound `|P_e x| ≤ P_e |x|` for a principal band projection `P_e`. -/
private lemma abs_principalBandProj_le {e : F} (he : 0 ≤ e) (x : F) :
    |principalBandProj he x| ≤ principalBandProj he |x| := by
  have hdecomp : principalBandProj he x = principalBandProj he x⁺ - principalBandProj he x⁻ := by
    rw [← map_sub, posPart_sub_negPart]
  have habs_eq : principalBandProj he |x| = principalBandProj he x⁺ + principalBandProj he x⁻ := by
    rw [← map_add, posPart_add_negPart]
  have hp0 : 0 ≤ principalBandProj he x⁺ := principalBandProj_nonneg he (posPart_nonneg x)
  have hn0 : 0 ≤ principalBandProj he x⁻ := principalBandProj_nonneg he (negPart_nonneg x)
  rw [hdecomp, habs_eq, abs]
  refine sup_le ?_ ?_
  · exact (sub_le_self _ hn0).trans (le_add_of_nonneg_right hn0)
  · rw [neg_sub]
    exact (sub_le_self _ hp0).trans (le_add_of_nonneg_left hp0)

/-- Norm contractivity `‖P_e x‖ ≤ ‖x‖` of a principal band projection `P_e`. -/
private lemma norm_principalBandProj_apply_le {e : F} (he : 0 ≤ e) (x : F) :
    ‖principalBandProj he x‖ ≤ ‖x‖ := by
  have hle : |principalBandProj he x| ≤ |x| :=
    (abs_principalBandProj_le he x).trans (principalBandProj_le he (abs_nonneg x))
  exact HasSolidNorm.solid hle

/-- In a real normed Riesz space with solid, order-continuous norm, if `u : ℕ → F` is a pairwise
disjoint sequence in the positive cone, then `principalBandProj (hu n) x → 0` in norm as `n → ∞`
for every `x : F`. -/
theorem tendsto_principalBandProj_of_pairwise_inf_eq_zero {u : ℕ → F} (hu : ∀ n, 0 ≤ u n)
    (hdisj : Pairwise (fun i j ↦ u i ⊓ u j = 0)) (x : F) :
    Tendsto (fun n ↦ principalBandProj (hu n) x) atTop (𝓝 0) := by
  let z : ℕ → F := fun N ↦ ∑ k ∈ Finset.range N, principalBandProj (hu k) |x|
  have hz_mono : Monotone z := monotone_nat_of_le_succ fun N ↦ by
    dsimp only [z]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (principalBandProj_nonneg (hu N) (abs_nonneg x))
  have hz_bdd : BddAbove (range z) :=
    ⟨|x|, by rintro _ ⟨N, rfl⟩; exact sum_principalBandProj_le_of_nonneg hu hdisj (abs_nonneg x) N⟩
  obtain ⟨z₀, hz₀⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hz_mono hz_bdd
  have hdiff : Tendsto (fun n ↦ principalBandProj (hu n) |x|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 (z₀ - z₀)) :=
      (hz₀.comp (tendsto_add_atTop_nat 1)).sub hz₀
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [z]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiff_norm : Tendsto (fun n ↦ ‖principalBandProj (hu n) |x|‖) atTop (𝓝 0) := by
    simpa using hdiff.norm
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_norm
  have habs_le := abs_principalBandProj_le (hu n) x
  have hnonneg : 0 ≤ principalBandProj (hu n) |x| :=
    principalBandProj_nonneg (hu n) (abs_nonneg x)
  exact HasSolidNorm.solid (habs_le.trans_eq (abs_of_nonneg hnonneg).symm)

end DisjointBandProjections

/-! ### Disjoint Sequence Characterization of KB-Spaces -/

section DisjointSequenceCharacterization

/-- Forward implication of the disjoint-sequence characterization: in any KB-space normed ordered
group, no sequence in the positive cone with norm-bounded partial sums can have norms bounded away
from zero. -/
theorem not_exists_pairwise_disjoint_norm_bdd_of_isKBSpace {F : Type*} [NormedAddCommGroup F]
    [Lattice F] [IsOrderedAddMonoid F] [IsKBSpace F] :
    ¬ ∃ (u : ℕ → F) (δ : ℝ),
      0 < δ ∧ (∀ n, 0 ≤ u n) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
        (∀ n, δ ≤ ‖u n‖) ∧ (∀ N, ‖∑ k ∈ Finset.range N, u k‖ ≤ 1) := by
  rintro ⟨u, δ, hδ, hu0, _, hu_ge, hsum_le⟩
  let s : ℕ → F := fun N ↦ ∑ k ∈ Finset.range N, u k
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun N ↦ by
    dsimp only [s]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hu0 N)
  have hs_bdd : Bornology.IsBounded (range s) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨N, rfl⟩; exact hsum_le N⟩
  obtain ⟨w, hw⟩ := tendsto_of_monotone_norm_bdd_of_isKBSpace hs_mono hs_bdd
  have hu_lim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ s (n + 1) - s n) atTop (𝓝 (w - w)) :=
      (hw.comp (tendsto_add_atTop_nat 1)).sub hw
    rw [sub_self] at hsub
    refine (hsub.congr fun n ↦ ?_).norm.trans_eq (by simp)
    dsimp only [s]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  linarith [ge_of_tendsto' hu_lim hu_ge]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- Inductive peeling step for extracting pairwise disjoint positive elements from a non-Cauchy
monotone sequence in an order-continuous normed Riesz space. -/
private lemma peel_disjoint_step [HasOrderContinuousNorm F] {y : ℕ → F} {γ₁ γ₂ η : ℝ}
    (hη : 0 < η) (h2η : 2 * η < γ₁) (hγ : γ₂ < γ₁)
    (hy_mono : Monotone y) (hy0 : ∀ n, 0 ≤ y n) (hy_norm : ∀ n, ‖y n‖ ≤ 1)
    (hy_jump : ∀ n, γ₁ ≤ ‖y (n + 1) - y n‖) :
    ∃ (u : F) (y' : ℕ → F),
      0 ≤ u ∧ u ≤ y 1 ∧ η ≤ ‖u‖ ∧
      Monotone y' ∧ (∀ n, 0 ≤ y' n) ∧ (∀ n, ∃ k, y' n ≤ y k) ∧
      (∀ n, u ⊓ y' n = 0) ∧ (∀ n, γ₂ ≤ ‖y' (n + 1) - y' n‖) := by
  let yTil : ℕ → F := fun n ↦ y n - y 0
  have hyTil_mono : Monotone yTil := fun _ _ h ↦ sub_le_sub_right (hy_mono h) (y 0)
  have hyTil0 : ∀ n, 0 ≤ yTil n := fun n ↦ sub_nonneg.mpr (hy_mono (Nat.zero_le n))
  have hyTil_le_y : ∀ n, yTil n ≤ y n := fun n ↦ sub_le_self (y n) (hy0 0)
  have hyTil_norm : ∀ n, ‖yTil n‖ ≤ 1 := fun n ↦
    (norm_le_norm_of_nonneg_of_le (hyTil0 n) (hyTil_le_y n)).trans (hy_norm n)
  have hyTil_jump : ∀ n, γ₁ ≤ ‖yTil (n + 1) - yTil n‖ := fun n ↦ by
    dsimp only [yTil]
    rw [sub_sub_sub_cancel_right]
    exact hy_jump n
  have hyTil1_norm : γ₁ ≤ ‖yTil 1‖ := by
    have h0 := hy_jump 0
    simpa [yTil] using h0
  let z₁ : ℕ → F := fun n ↦ yTil 1 ⊓ (η • yTil n)
  have hz₁_mono : Monotone z₁ := fun _ _ hmn ↦
    inf_le_inf_left (yTil 1) (smul_le_smul_of_nonneg_left (hyTil_mono hmn) hη.le)
  have hz₁0 : ∀ n, 0 ≤ z₁ n := fun n ↦ le_inf (hyTil0 1) (smul_nonneg hη.le (hyTil0 n))
  have hz₁_bdd : BddAbove (range z₁) := ⟨yTil 1, by rintro _ ⟨n, rfl⟩; exact inf_le_left⟩
  obtain ⟨v₁, hv₁lim⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hz₁_mono hz₁_bdd
  let w : ℕ → F := fun n ↦ (yTil 1 - η • yTil n)⁺
  have hw_eq : ∀ n, w n = yTil 1 - z₁ n := fun n ↦ by
    dsimp only [w, z₁]
    rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
  let u : F := yTil 1 - v₁
  have hw_lim : Tendsto w atTop (𝓝 u) :=
    ((tendsto_const_nhds (x := yTil 1)).sub hv₁lim).congr fun n ↦ (hw_eq n).symm
  have hu0 : 0 ≤ u := ge_of_tendsto' hw_lim fun n ↦ posPart_nonneg _
  have hu_le_w : ∀ n, u ≤ w n := fun n ↦ by
    have hz_le : z₁ n ≤ v₁ :=
      ge_of_tendsto hv₁lim (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hz₁_mono hm⟩)
    rw [hw_eq n]
    exact sub_le_sub_left hz_le (yTil 1)
  have hv₁0 : 0 ≤ v₁ := ge_of_tendsto' hv₁lim hz₁0
  have hu_le_y1 : u ≤ y 1 := (sub_le_self (yTil 1) hv₁0).trans (hyTil_le_y 1)
  have hv₁_norm : ‖v₁‖ ≤ η := by
    refine le_of_tendsto' hv₁lim.norm fun n ↦ ?_
    have hle : ‖z₁ n‖ ≤ ‖η • yTil n‖ := norm_le_norm_of_nonneg_of_le (hz₁0 n) inf_le_right
    rw [norm_smul, Real.norm_of_nonneg hη.le] at hle
    exact hle.trans (mul_le_of_le_one_right hη.le (hyTil_norm n))
  have hu_norm : η ≤ ‖u‖ := by
    have htri : ‖yTil 1‖ ≤ ‖u‖ + ‖v₁‖ := by
      have heq : yTil 1 = u + v₁ := (sub_add_cancel (yTil 1) v₁).symm
      rw [heq]
      exact norm_add_le u v₁
    linarith
  let R : ℝ := η⁻¹
  have hR : 0 < R := inv_pos.mpr hη
  let yHat : ℕ → F := fun n ↦ (yTil n - R • yTil 1)⁺
  have hyHat0 : ∀ n, 0 ≤ yHat n := fun _ ↦ posPart_nonneg _
  have hyHat_mono : Monotone yHat := fun _ _ hmn ↦
    posPart_mono (sub_le_sub_right (hyTil_mono hmn) (R • yTil 1))
  have hyHat_le_y : ∀ n, yHat n ≤ y n := fun n ↦ by
    have hle_yTil : yHat n ≤ yTil n :=
      sup_le (sub_le_self (yTil n) (smul_nonneg hR.le (hyTil0 1))) (hyTil0 n)
    exact hle_yTil.trans (hyTil_le_y n)
  have hu_disj : ∀ n, u ⊓ yHat n = 0 := fun n ↦ by
    let a : F := yTil n - R • yTil 1
    have hw_smul : w n = η • a⁻ := by
      have hsmul_eq : yTil 1 - η • yTil n = η • (-a) := by
        dsimp only [a, R]
        rw [neg_sub, smul_sub η (η⁻¹ • yTil 1) (yTil n), smul_smul, mul_inv_cancel₀ hη.ne',
          one_smul]
      have hpos_smul : (η • (-a))⁺ = η • (-a)⁺ := by
        simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := F) hη).map_sup (-a) 0).symm
      dsimp only [w]
      rw [hsmul_eq, hpos_smul, posPart_neg]
    let M : ℝ := max η 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right η 1)
    have hle_neg : u ≤ M • a⁻ := by
      have h1 : η • a⁻ ≤ M • a⁻ := by
        have hdiff_nonneg : 0 ≤ (M - η) • a⁻ :=
          smul_nonneg (sub_nonneg.mpr (le_max_left η 1)) (negPart_nonneg a)
        rwa [sub_smul, sub_nonneg] at hdiff_nonneg
      exact (hu_le_w n).trans (hw_smul ▸ h1)
    have hle_pos : yHat n ≤ M • a⁺ := by
      have hdiff_nonneg : 0 ≤ (M - 1) • a⁺ :=
        smul_nonneg (sub_nonneg.mpr (le_max_right η 1)) (posPart_nonneg a)
      rw [sub_smul, one_smul, sub_nonneg] at hdiff_nonneg
      exact hdiff_nonneg
    refine le_antisymm ?_ (le_inf hu0 (hyHat0 n))
    calc u ⊓ yHat n
        ≤ (M • a⁻) ⊓ (M • a⁺) := inf_le_inf hle_neg hle_pos
      _ = M • (a⁻ ⊓ a⁺) := ((OrderIso.smulRight (β := F) hM_pos).map_inf a⁻ a⁺).symm
      _ = 0 := by rw [inf_comm, posPart_inf_negPart_eq_zero, smul_zero]
  let z₂ : ℕ → F := fun n ↦ yTil n ⊓ (R • yTil 1)
  have hz₂_eq : ∀ n, z₂ n = yTil n - yHat n := fun n ↦ inf_eq_sub_posPart_sub (yTil n) (R • yTil 1)
  have hz₂_mono : Monotone z₂ := fun _ _ hmn ↦ inf_le_inf_right (R • yTil 1) (hyTil_mono hmn)
  have hz₂_bdd : BddAbove (range z₂) := ⟨R • yTil 1, by rintro _ ⟨n, rfl⟩; exact inf_le_right⟩
  obtain ⟨v₂, hv₂lim⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hz₂_mono hz₂_bdd
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hv₂lim.cauchySeq (γ₁ - γ₂) (sub_pos.mpr hγ)
  let y' : ℕ → F := fun n ↦ yHat (K + n)
  refine ⟨u, y', hu0, hu_le_y1, hu_norm,
    fun _ _ hmn ↦ hyHat_mono (Nat.add_le_add_left hmn K),
    fun n ↦ hyHat0 (K + n),
    fun n ↦ ⟨K + n, hyHat_le_y (K + n)⟩,
    fun n ↦ hu_disj (K + n), fun n ↦ ?_⟩
  have hdist : ‖z₂ (K + (n + 1)) - z₂ (K + n)‖ ≤ γ₁ - γ₂ := by
    rw [← dist_eq_norm]
    exact (hK (K + (n + 1)) (Nat.le_add_right K _) (K + n) (Nat.le_add_right K _)).le
  have hsplit : yTil ((K + n) + 1) - yTil (K + n) =
      (y' (n + 1) - y' n) + (z₂ (K + (n + 1)) - z₂ (K + n)) := by
    dsimp only [y']
    rw [hz₂_eq (K + (n + 1)), hz₂_eq (K + n), Nat.add_assoc]
    abel
  have htri : ‖yTil ((K + n) + 1) - yTil (K + n)‖ ≤
      ‖y' (n + 1) - y' n‖ + ‖z₂ (K + (n + 1)) - z₂ (K + n)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  linarith [hyTil_jump (K + n)]

variable [CompleteSpace F] [HasOrderContinuousNorm F]

/-- **Disjoint sequence extraction for non-KB order-continuous Banach lattices**: if `F` is a real
Banach lattice with order-continuous norm that is not a KB-space, then there exist `u : ℕ → F` and
`δ : ℝ` with `0 < δ`, `0 ≤ u n`, `Pairwise (fun i j ↦ u i ⊓ u j = 0)`, `δ ≤ ‖u n‖`, and
`‖∑ k ∈ Finset.range N, u k‖ ≤ 1` for every `N`. -/
theorem exists_pairwise_disjoint_norm_bdd_of_not_isKBSpace (hnotKB : ¬ IsKBSpace F) :
    ∃ (u : ℕ → F) (δ : ℝ),
      0 < δ ∧ (∀ n, 0 ≤ u n) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
        (∀ n, δ ≤ ‖u n‖) ∧ (∀ N, ‖∑ k ∈ Finset.range N, u k‖ ≤ 1) := by
  rw [isKBSpace_iff_forall_monotone_norm_bdd] at hnotKB
  push Not at hnotKB
  obtain ⟨x_raw, hx_raw_mono, hx_raw0, hx_raw_bdd, hx_raw_nlim⟩ := hnotKB
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_raw_bdd
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let x₀ : ℕ → F := fun n ↦ M⁻¹ • x_raw n
  have hx₀_mono : Monotone x₀ := fun _ _ hmn ↦
    smul_le_smul_of_nonneg_left (hx_raw_mono hmn) (inv_nonneg.mpr hM_pos.le)
  have hx₀0 : ∀ n, 0 ≤ x₀ n := fun n ↦ smul_nonneg (inv_nonneg.mpr hM_pos.le) (hx_raw0 n)
  have hx₀_norm : ∀ n, ‖x₀ n‖ ≤ 1 := fun n ↦ by
    dsimp only [x₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    calc M⁻¹ * ‖x_raw n‖
        ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left
          ((hC (x_raw n) ⟨n, rfl⟩).trans (le_max_left C 1)) (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hx₀_nc : ¬ CauchySeq x₀ := fun hc ↦ by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    refine hx_raw_nlim (M • v) ?_
    exact (hv.const_smul M).congr fun n ↦ by
      dsimp only [x₀]
      rw [smul_inv_smul₀ hM_pos.ne']
  rw [Metric.cauchySeq_iff] at hx₀_nc
  push Not at hx₀_nc
  obtain ⟨ε₀, hε₀, hjump₀⟩ := hx₀_nc
  have hstep₀ : ∀ n : ℕ, ∃ m ≥ n, ε₀ / 2 ≤ ‖x₀ m - x₀ n‖ := fun n ↦ by
    obtain ⟨p, hpn, q, hqn, hpq⟩ := hjump₀ n
    rw [dist_eq_norm] at hpq
    have htri : ε₀ ≤ ‖x₀ p - x₀ n‖ + ‖x₀ q - x₀ n‖ := calc
      ε₀ ≤ ‖x₀ p - x₀ q‖ := hpq
      _ = ‖(x₀ p - x₀ n) - (x₀ q - x₀ n)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x₀ p - x₀ n‖ + ‖x₀ q - x₀ n‖ := norm_sub_le _ _
    by_cases hp : ε₀ / 2 ≤ ‖x₀ p - x₀ n‖
    · exact ⟨p, hpn, hp⟩
    · exact ⟨q, hqn, by linarith⟩
  choose nxt₀ hnxt₀_ge hnxt₀_norm using hstep₀
  let φ : ℕ → ℕ := Nat.rec 0 fun _ m ↦ nxt₀ m
  have hφ_mono : Monotone φ := monotone_nat_of_le_succ fun k ↦ hnxt₀_ge (φ k)
  let y₀ : ℕ → F := fun k ↦ x₀ (φ k)
  let ε : ℝ := ε₀ / 4
  have hε : 0 < ε := by positivity
  let γ : ℕ → ℝ := fun m ↦ ε * (1 + (2⁻¹ : ℝ) ^ m)
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  let Valid (m : ℕ) (y : ℕ → F) : Prop :=
    Monotone y ∧ (∀ n, 0 ≤ y n) ∧ (∀ n, ∃ N, y n ≤ x₀ N) ∧ (∀ n, γ m ≤ ‖y (n + 1) - y n‖)
  have hy₀_valid : Valid 0 y₀ := by
    refine ⟨hx₀_mono.comp hφ_mono, fun k ↦ hx₀0 (φ k), fun k ↦ ⟨φ k, le_rfl⟩, fun k ↦ ?_⟩
    have h1 : ε₀ / 2 ≤ ‖y₀ (k + 1) - y₀ k‖ := hnxt₀_norm (φ k)
    have hγ0 : γ 0 = ε₀ / 2 := by dsimp [γ, ε]; ring
    rwa [hγ0]
  have hpeel : ∀ (m : ℕ) (s : { y : ℕ → F // Valid m y }),
      ∃ (u : F) (y' : ℕ → F),
        0 ≤ u ∧ u ≤ s.val 1 ∧ η ≤ ‖u‖ ∧ Valid (m + 1) y' ∧
        (∀ n, ∃ k, y' n ≤ s.val k) ∧ (∀ n, u ⊓ y' n = 0) := fun m ⟨y, hy_m, hy_0, hy_dom, hy_j⟩ ↦ by
    have hy_norm : ∀ n, ‖y n‖ ≤ 1 := fun n ↦ by
      obtain ⟨N, hN⟩ := hy_dom n
      exact (norm_le_norm_of_nonneg_of_le (hy_0 n) hN).trans (hx₀_norm N)
    have h2η : 2 * η < γ m := by
      have hpow : 0 < (2⁻¹ : ℝ) ^ m := by positivity
      dsimp only [η, γ]
      nlinarith
    have hγ_lt : γ (m + 1) < γ m := by
      have hpow : (2⁻¹ : ℝ) ^ (m + 1) < (2⁻¹ : ℝ) ^ m := by
        rw [pow_succ]
        have hp : 0 < (2⁻¹ : ℝ) ^ m := by positivity
        linarith
      dsimp only [γ]
      nlinarith
    obtain ⟨u, y', hu0, hu_le, hu_n, hy'_m, hy'_0, hy'_sub, hu_d, hy'_j⟩ :=
      peel_disjoint_step hη h2η hγ_lt hy_m hy_0 hy_norm hy_j
    have hy'_dom : ∀ n, ∃ N, y' n ≤ x₀ N := fun n ↦ by
      obtain ⟨k, hk⟩ := hy'_sub n
      obtain ⟨N, hN⟩ := hy_dom k
      exact ⟨N, hk.trans hN⟩
    exact ⟨u, y', hu0, hu_le, hu_n, ⟨hy'_m, hy'_0, hy'_dom, hy'_j⟩, hy'_sub, hu_d⟩
  choose nxtU hnxtU_spec using hpeel
  choose nxtY hu0_step hu_le_step hu_norm_step hy_valid_step hy_sub_step hu_disj_step
    using hnxtU_spec
  let tower : ∀ m : ℕ, { y : ℕ → F // Valid m y } :=
    Nat.rec ⟨y₀, hy₀_valid⟩ fun m s ↦ ⟨nxtY m s, hy_valid_step m s⟩
  let u : ℕ → F := fun m ↦ nxtU m (tower m)
  have hsub_tower : ∀ {j m : ℕ}, j ≤ m → ∀ n : ℕ, ∃ k : ℕ, (tower m).val n ≤ (tower j).val k := by
    intro j m hjm
    induction hjm with
    | refl =>
      intro n
      exact ⟨n, le_rfl⟩
    | @step m _ ih =>
      intro n
      obtain ⟨k₁, hk₁⟩ := hy_sub_step m (tower m) n
      obtain ⟨k₂, hk₂⟩ := ih k₁
      exact ⟨k₂, hk₁.trans hk₂⟩
  have hu_lt_disj : ∀ {j m : ℕ}, j < m → u j ⊓ u m = 0 := fun {j m} hjm ↦ by
    obtain ⟨k, hk⟩ := hsub_tower (Nat.succ_le_of_lt hjm) 1
    have hum_le : u m ≤ nxtY j (tower j) k := (hu_le_step m (tower m)).trans hk
    refine le_antisymm ?_ (le_inf (hu0_step j (tower j)) (hu0_step m (tower m)))
    calc u j ⊓ u m
        ≤ u j ⊓ nxtY j (tower j) k := inf_le_inf_left (u j) hum_le
      _ = 0 := hu_disj_step j (tower j) k
  have hu_pairwise : Pairwise (fun i j ↦ u i ⊓ u j = 0) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hu_lt_disj hlt
    · rw [inf_comm]
      exact hu_lt_disj hgt
  have hu_dom : ∀ m : ℕ, ∃ N : ℕ, u m ≤ x₀ N := fun m ↦ by
    obtain ⟨N, hN⟩ := (tower m).property.2.2.1 1
    exact ⟨N, (hu_le_step m (tower m)).trans hN⟩
  choose idx hidx using hu_dom
  refine ⟨u, η, hη, fun m ↦ hu0_step m (tower m), hu_pairwise,
    fun m ↦ hu_norm_step m (tower m), fun N ↦ ?_⟩
  let M_N : ℕ := (Finset.range N).sup idx
  have hsum_le_x₀ : ∑ k ∈ Finset.range N, u k ≤ x₀ M_N :=
    sum_range_le_of_pairwise_inf_eq_zero (fun m ↦ hu0_step m (tower m)) hu_pairwise (hx₀0 M_N)
      fun k hk ↦ (hidx k).trans (hx₀_mono (Finset.le_sup (Finset.mem_range.mpr hk)))
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, u k :=
    Finset.sum_nonneg fun k _ ↦ hu0_step k (tower k)
  exact (norm_le_norm_of_nonneg_of_le hsum_nonneg hsum_le_x₀).trans (hx₀_norm M_N)

/-- **Disjoint sequence characterization of KB-spaces**: a real Banach lattice `F` with
order-continuous norm is a KB-space if and only if it admits no pairwise disjoint sequence in the
positive cone with norms uniformly bounded away from zero and partial sums bounded in norm by `1`.
-/
theorem isKBSpace_iff_not_exists_pairwise_disjoint_norm_bdd :
    IsKBSpace F ↔
      ¬ ∃ (u : ℕ → F) (δ : ℝ),
        0 < δ ∧ (∀ n, 0 ≤ u n) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
          (∀ n, δ ≤ ‖u n‖) ∧ (∀ N, ‖∑ k ∈ Finset.range N, u k‖ ≤ 1) :=
  ⟨fun _ ↦ not_exists_pairwise_disjoint_norm_bdd_of_isKBSpace, fun h ↦ by
    by_contra hnotKB
    exact h (exists_pairwise_disjoint_norm_bdd_of_not_isKBSpace hnotKB)⟩

end DisjointSequenceCharacterization

/-! ### Positive Compact Series Operator on Non-KB Order-Continuous Banach Lattices -/

section PositiveCompactSeriesOperator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- Construct positive contractive functionals `f m = (φ m)⁺ ∘ P_{u m}` norming a pairwise
disjoint positive sequence `u` and vanishing on `u j` for `j ≠ m`. -/
private lemma exists_band_norming_duals [HasOrderContinuousNorm F] {u : ℕ → F}
    (hu0 : ∀ n, 0 ≤ u n) (hdisj : Pairwise (fun i j ↦ u i ⊓ u j = 0))
    (hu_pos : ∀ m, 0 < ‖u m‖) :
    ∃ f : ℕ → StrongDual ℝ F,
      (∀ m x, 0 ≤ x → 0 ≤ f m x) ∧
      (∀ m x, |f m x| ≤ ‖principalBandProj (hu0 m) x‖) ∧
      (∀ m, ‖f m‖ ≤ 1) ∧
      (∀ m, f m (u m) = ‖u m‖) ∧
      (∀ {m j : ℕ}, j ≠ m → f m (u j) = 0) := by
  choose φ hφ_norm hφ_apply using fun m : ℕ ↦ exists_dual_vector ℝ (u m) (hu_pos m).ne'
  have hg_norm : ∀ m, ‖dualPosPart (φ m)‖ ≤ 1 :=
    fun m ↦ (norm_dualPosPart_le (φ m)).trans_eq (hφ_norm m)
  have hg_apply : ∀ m, dualPosPart (φ m) (u m) = ‖u m‖ := fun m ↦ by
    refine le_antisymm ?_ ((hφ_apply m).symm.trans_le (apply_le_dualPosPart (φ m) (hu0 m)))
    calc dualPosPart (φ m) (u m)
        ≤ ‖dualPosPart (φ m) (u m)‖ := Real.le_norm_self _
      _ ≤ ‖dualPosPart (φ m)‖ * ‖u m‖ := (dualPosPart (φ m)).le_opNorm (u m)
      _ ≤ 1 * ‖u m‖ := mul_le_mul_of_nonneg_right (hg_norm m) (norm_nonneg _)
      _ = ‖u m‖ := one_mul _
  have hf_abs : ∀ m x, |(dualPosPart (φ m)).comp (principalBandProj (hu0 m)) x| ≤
      ‖principalBandProj (hu0 m) x‖ := fun m x ↦ by
    rw [ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    calc ‖dualPosPart (φ m) (principalBandProj (hu0 m) x)‖
        ≤ ‖dualPosPart (φ m)‖ * ‖principalBandProj (hu0 m) x‖ :=
          (dualPosPart (φ m)).le_opNorm _
      _ ≤ 1 * ‖principalBandProj (hu0 m) x‖ :=
          mul_le_mul_of_nonneg_right (hg_norm m) (norm_nonneg _)
      _ = ‖principalBandProj (hu0 m) x‖ := one_mul _
  refine ⟨fun m ↦ (dualPosPart (φ m)).comp (principalBandProj (hu0 m)),
    fun m x hx ↦ dualPosPart_nonneg (φ m) (principalBandProj_nonneg (hu0 m) hx),
    hf_abs,
    fun m ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (hf_abs m x).trans (norm_principalBandProj_apply_le (hu0 m) x),
    fun m ↦ by
      rw [ContinuousLinearMap.comp_apply, principalBandProj_self (hu0 m), hg_apply m],
    fun {m j} hjm ↦ by
      rw [ContinuousLinearMap.comp_apply,
        principalBandProj_eq_zero_of_inf_eq_zero (hu0 m) (hu0 j) (hdisj hjm), map_zero]⟩

variable [CompleteSpace F]

/-- Assemble a norm-convergent compact positive rank-one operator series
`T x = ∑' m, (2⁻¹ ^ (m + 1)) • (f m x • e m)` from contractive positive functionals `f m` and
unit positive vectors `e m`. -/
private lemma exists_compact_rankOne_series {f : ℕ → StrongDual ℝ F} {e : ℕ → F}
    (hf_pos : ∀ m x, 0 ≤ x → 0 ≤ f m x) (hf_norm : ∀ m, ‖f m‖ ≤ 1)
    (he0 : ∀ m, 0 ≤ e m) (he_norm : ∀ m, ‖e m‖ ≤ 1) :
    ∃ T : F →L[ℝ] F,
      (∀ x, 0 ≤ x → 0 ≤ T x) ∧
      IsCompactOperator T ∧
      (∀ x, HasSum (fun m : ℕ ↦ ((2⁻¹ : ℝ) ^ (m + 1)) • (f m x • e m)) (T x)) := by
  let R : ℕ → F →L[ℝ] F := fun m ↦ ((2⁻¹ : ℝ) ^ (m + 1)) • (f m).smulRight (e m)
  have hgeom : Summable (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 1)) :=
    (summable_geometric_two.mul_left (2⁻¹ : ℝ)).congr fun m ↦ by ring
  have hR_norm : ∀ m, ‖R m‖ ≤ (2⁻¹ : ℝ) ^ (m + 1) := fun m ↦ by
    dsimp only [R]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_smulRight_apply]
    have hmul : ‖f m‖ * ‖e m‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) (he_norm m)).trans (hf_norm m)
    exact mul_le_of_le_one_right (by positivity) hmul
  have hR_sum : Summable R := .of_norm_bounded hgeom hR_norm
  have hR_fin : ∀ m : ℕ, (R m : F →ₗ[ℝ] F).HasFiniteRange := fun m ↦ by
    have hsmulR : ((f m).smulRight (e m) : F →ₗ[ℝ] F) =
        (LinearMap.toSpanSingleton ℝ F (e m)).comp (f m : F →ₗ[ℝ] ℝ) := by
      ext x
      rfl
    have h1 : ((f m).smulRight (e m) : F →ₗ[ℝ] F).HasFiniteRange := by
      rw [hsmulR]
      exact LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left _
    exact h1.smul ((2⁻¹ : ℝ) ^ (m + 1))
  have hpart_compact :
      ∀ N : ℕ, IsCompactOperator ((∑ m ∈ Finset.range N, R m : F →L[ℝ] F)) := fun N ↦
    (compactOperator (RingHom.id ℝ) F F).sum_mem fun m _ ↦ (hR_fin m).isCompactOperator
  have hT_hasSum : ∀ x : F,
      HasSum (fun m : ℕ ↦ ((2⁻¹ : ℝ) ^ (m + 1)) • (f m x • e m)) ((∑' m, R m) x) := fun x ↦
    (ContinuousLinearMap.apply ℝ F x).hasSum hR_sum.hasSum
  refine ⟨∑' m, R m, ?_, ?_, hT_hasSum⟩
  · intro x hx
    refine ge_of_tendsto' (hT_hasSum x).tendsto_sum_nat fun N ↦ Finset.sum_nonneg fun m _ ↦ ?_
    exact smul_nonneg (by positivity) (smul_nonneg (hf_pos m x hx) (he0 m))
  · exact isCompactOperator_of_tendsto hR_sum.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall hpart_compact)

variable [HasOrderContinuousNorm F]

/-- On any real Banach lattice `F` with order-continuous norm that is not a KB-space, there exist a
positive compact operator `T : F →L[ℝ] F`, an increasing norm-bounded sequence `s : ℕ → F` in the
positive cone, and `w : F` such that `T (s n) → w` in norm with
`IsLUB (Set.range fun n ↦ T (s n)) w`, while `w` does not lie in the range of `T`. -/
theorem exists_positive_compact_not_in_range_of_not_isKBSpace (hnotKB : ¬ IsKBSpace F) :
    ∃ (T : F →L[ℝ] F) (s : ℕ → F) (w : F),
      (∀ x, 0 ≤ x → 0 ≤ T x) ∧
      IsCompactOperator T ∧
      Monotone s ∧ (∀ n, 0 ≤ s n) ∧ Bornology.IsBounded (range s) ∧
      Tendsto (fun n ↦ T (s n)) atTop (𝓝 w) ∧
      IsLUB (range fun n ↦ T (s n)) w ∧
      (∀ x : F, T x ≠ w) := by
  obtain ⟨u, δ, hδ, hu0, hdisj, hu_ge, hsum_le⟩ :=
    exists_pairwise_disjoint_norm_bdd_of_not_isKBSpace hnotKB
  have hu_pos : ∀ m, 0 < ‖u m‖ := fun m ↦ lt_of_lt_of_le hδ (hu_ge m)
  have hu_le_one : ∀ m, ‖u m‖ ≤ 1 := fun m ↦ by
    have hle : u m ≤ ∑ k ∈ Finset.range (m + 1), u k :=
      Finset.single_le_sum (fun k _ ↦ hu0 k) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    exact (norm_le_norm_of_nonneg_of_le (hu0 m) hle).trans (hsum_le (m + 1))
  obtain ⟨f, hf_pos, hf_abs_le, hf_norm, hf_u_self, hf_u_ne⟩ :=
    exists_band_norming_duals hu0 hdisj hu_pos
  have he0 : ∀ m, 0 ≤ ‖u m‖⁻¹ • u m :=
    fun m ↦ smul_nonneg (inv_nonneg.mpr (hu_pos m).le) (hu0 m)
  have he_norm : ∀ m, ‖‖u m‖⁻¹ • u m‖ ≤ 1 := fun m ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos m).le),
      inv_mul_cancel₀ (hu_pos m).ne']
  obtain ⟨T, hT_pos, hT_compact, hT_hasSum⟩ :=
    exists_compact_rankOne_series hf_pos hf_norm he0 he_norm
  let s : ℕ → F := fun N ↦ ∑ k ∈ Finset.range N, u k
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun N ↦ by
    dsimp only [s]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hu0 N)
  have hs0 : ∀ n, 0 ≤ s n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hu0 k
  have hs_bdd : Bornology.IsBounded (range s) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨N, rfl⟩; exact hsum_le N⟩
  have hgeom : Summable (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 1)) :=
    (summable_geometric_two.mul_left (2⁻¹ : ℝ)).congr fun m ↦ by ring
  let termW : ℕ → F := fun m ↦ ((2⁻¹ : ℝ) ^ (m + 1)) • u m
  have htermW_sum : Summable termW := .of_norm_bounded hgeom fun m ↦ by
    dsimp only [termW]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hu_le_one m)
  let w : F := ∑' m, termW m
  have hR_s : ∀ m N : ℕ,
      ((2⁻¹ : ℝ) ^ (m + 1)) • (f m (s N) • (‖u m‖⁻¹ • u m)) =
        if m < N then termW m else 0 := fun m N ↦ by
    have hf_s : f m (s N) = if m < N then ‖u m‖ else 0 := by
      dsimp only [s]
      rw [map_sum]
      split_ifs with hmN
      · rw [Finset.sum_eq_single m (fun j _ hjm ↦ hf_u_ne hjm)
          (fun hm ↦ absurd (Finset.mem_range.mpr hmN) hm)]
        exact hf_u_self m
      · refine Finset.sum_eq_zero fun j hj ↦ hf_u_ne ?_
        have hjN : j < N := Finset.mem_range.mp hj
        omega
    rw [hf_s]
    split_ifs with hmN
    · rw [smul_inv_smul₀ (hu_pos m).ne']
    · simp
  have hTs_eq : ∀ N : ℕ, T (s N) = ∑ m ∈ Finset.range N, termW m := fun N ↦ by
    rw [← (hT_hasSum (s N)).tsum_eq, tsum_eq_sum fun m hm ↦ by
      rw [hR_s]
      have hmN : ¬ m < N := fun h ↦ hm (Finset.mem_range.mpr h)
      simp [hmN]]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [hR_s, Finset.mem_range.mp hm, ↓reduceIte]
  have hTs_lim : Tendsto (fun n ↦ T (s n)) atTop (𝓝 w) :=
    htermW_sum.hasSum.tendsto_sum_nat.congr fun N ↦ (hTs_eq N).symm
  have hTs_mono : Monotone (fun n ↦ T (s n)) := monotone_nat_of_le_succ fun N ↦ by
    rw [hTs_eq (N + 1), hTs_eq N, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) (hu0 N))
  refine ⟨T, s, w, hT_pos, hT_compact, hs_mono, hs0, hs_bdd, hTs_lim,
    isLUB_of_tendsto_atTop hTs_mono hTs_lim, ?_⟩
  intro x hTx
  have hPk_Tx : ∀ k : ℕ,
      principalBandProj (hu0 k) (T x) =
        ((2⁻¹ : ℝ) ^ (k + 1)) • (f k x • (‖u k‖⁻¹ • u k)) := fun k ↦ by
    have h1 := (principalBandProj (hu0 k)).hasSum (hT_hasSum x)
    rw [← h1.tsum_eq, tsum_eq_single k fun m hmk ↦ by
      rw [map_smul, map_smul, map_smul,
        principalBandProj_eq_zero_of_inf_eq_zero (hu0 k) (hu0 m) (hdisj hmk),
        smul_zero, smul_zero, smul_zero]]
    rw [map_smul, map_smul, map_smul, principalBandProj_self (hu0 k)]
  have hPk_w : ∀ k : ℕ, principalBandProj (hu0 k) w = termW k := fun k ↦ by
    have h1 := (principalBandProj (hu0 k)).hasSum htermW_sum.hasSum
    rw [← h1.tsum_eq, tsum_eq_single k fun m hmk ↦ by
      dsimp only [termW]
      rw [map_smul, principalBandProj_eq_zero_of_inf_eq_zero (hu0 k) (hu0 m) (hdisj hmk),
        smul_zero]]
    dsimp only [termW]
    rw [map_smul, principalBandProj_self (hu0 k)]
  have hfk_ge : ∀ k : ℕ, δ ≤ |f k x| := fun k ↦ by
    have heq : ((2⁻¹ : ℝ) ^ (k + 1)) • (f k x • (‖u k‖⁻¹ • u k)) = termW k := by
      rw [← hPk_Tx k, hTx, hPk_w k]
    have hsmul_eq : (((2⁻¹ : ℝ) ^ (k + 1)) * (f k x * ‖u k‖⁻¹)) • u k =
        ((2⁻¹ : ℝ) ^ (k + 1)) • u k := by
      simpa only [termW, smul_smul] using heq
    have hdiff0 :
        (((2⁻¹ : ℝ) ^ (k + 1)) * (f k x * ‖u k‖⁻¹) - (2⁻¹ : ℝ) ^ (k + 1)) • u k = 0 := by
      rw [sub_smul, hsmul_eq, sub_self]
    have hnorm0 := congrArg norm hdiff0
    rw [norm_smul, norm_zero, mul_eq_zero] at hnorm0
    have hcoef_eq : ((2⁻¹ : ℝ) ^ (k + 1)) * (f k x * ‖u k‖⁻¹) = (2⁻¹ : ℝ) ^ (k + 1) := by
      rcases hnorm0 with hc | hu0_eq
      · exact sub_eq_zero.mp (norm_eq_zero.mp hc)
      · exact absurd hu0_eq (hu_pos k).ne'
    have hpow_ne : ((2⁻¹ : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    have hmul_one : f k x * ‖u k‖⁻¹ = 1 :=
      mul_left_cancel₀ hpow_ne (hcoef_eq.trans (mul_one _).symm)
    have hfk_val : f k x = ‖u k‖ := by
      calc f k x = (f k x * ‖u k‖⁻¹) * ‖u k‖ := by
            rw [mul_assoc, inv_mul_cancel₀ (hu_pos k).ne', mul_one]
        _ = ‖u k‖ := by rw [hmul_one, one_mul]
    rw [hfk_val, abs_of_pos (hu_pos k)]
    exact hu_ge k
  have hPk_tendsto : Tendsto (fun k ↦ ‖principalBandProj (hu0 k) x‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_principalBandProj_of_pairwise_inf_eq_zero hu0 hdisj x)
  have hδ_le_Pk : ∀ k : ℕ, δ ≤ ‖principalBandProj (hu0 k) x‖ :=
    fun k ↦ (hfk_ge k).trans (hf_abs_le k x)
  linarith [ge_of_tendsto' hPk_tendsto hδ_le_Pk]

end PositiveCompactSeriesOperator

end BanachLattice

/-! ### Concrete Positive and Negative Benchmarks: `ℝ`, `Lᵖ(μ)`, and `c₀ = C₀(ℕ, ℝ)` -/

section ConcreteBenchmarks

namespace Real

/-- The real line `ℝ` is a KB-space: every norm-bounded increasing sequence in `ℝ` converges to its
supremum. -/
instance instIsKBSpace : IsKBSpace ℝ :=
  isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono _ hbdd ↦
    ⟨⨆ n, x n, tendsto_atTop_ciSup hx_mono hbdd.bddAbove⟩

/-- The real line `ℝ` has order-continuous norm. -/
instance instHasOrderContinuousNorm : HasOrderContinuousNorm ℝ :=
  IsKBSpace.hasOrderContinuousNorm

/-- The real line `ℝ` is monotonically complete. -/
instance instIsMonotonicallyComplete : IsMonotonicallyComplete ℝ :=
  IsKBSpace.isMonotonicallyComplete

end Real

namespace MeasureTheory.Lp

/-- For `1 ≤ p < ∞`, the KB-space `Lp ℝ p μ` admits no pairwise disjoint sequence in the positive
cone with norms uniformly bounded below and partial sums bounded in norm by `1`. -/
theorem not_exists_pairwise_disjoint_norm_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ ∃ (u : ℕ → Lp ℝ p μ) (δ : ℝ),
      0 < δ ∧ (∀ n, 0 ≤ u n) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
        (∀ n, δ ≤ ‖u n‖) ∧ (∀ N, ‖∑ k ∈ Finset.range N, u k‖ ≤ 1) := by
  have : IsKBSpace (Lp ℝ p μ) := isKBSpace hp
  exact BanachLattice.not_exists_pairwise_disjoint_norm_bdd_of_isKBSpace

end MeasureTheory.Lp

namespace ZeroAtInftyContinuousMap

/-- The order-continuous non-KB Banach lattice `C₀(ℕ, ℝ)` admits a pairwise disjoint sequence in
its positive cone with norms uniformly bounded away from zero and partial sums of norm at most `1`.
-/
theorem exists_pairwise_disjoint_norm_bdd_nat :
    ∃ (u : ℕ → C₀(ℕ, ℝ)) (δ : ℝ),
      0 < δ ∧ (∀ n, 0 ≤ u n) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
        (∀ n, δ ≤ ‖u n‖) ∧ (∀ N, ‖∑ k ∈ Finset.range N, u k‖ ≤ 1) := by
  have : HasOrderContinuousNorm C₀(ℕ, ℝ) := hasOrderContinuousNorm_nat
  exact BanachLattice.exists_pairwise_disjoint_norm_bdd_of_not_isKBSpace not_isKBSpace_nat

/-- The order-continuous non-KB Banach lattice `C₀(ℕ, ℝ)` admits a positive compact operator
`T : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)` and a norm-bounded increasing sequence in `C₀(ℕ, ℝ)_+` whose image
under `T` converges in norm to its supremum `w` outside the range of `T`. -/
theorem exists_positive_compact_not_in_range_nat :
    ∃ (T : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) (s : ℕ → C₀(ℕ, ℝ)) (w : C₀(ℕ, ℝ)),
      (∀ x, 0 ≤ x → 0 ≤ T x) ∧
      IsCompactOperator T ∧
      Monotone s ∧ (∀ n, 0 ≤ s n) ∧ Bornology.IsBounded (range s) ∧
      Tendsto (fun n ↦ T (s n)) atTop (𝓝 w) ∧
      IsLUB (range fun n ↦ T (s n)) w ∧
      (∀ x : C₀(ℕ, ℝ), T x ≠ w) := by
  have : HasOrderContinuousNorm C₀(ℕ, ℝ) := hasOrderContinuousNorm_nat
  exact BanachLattice.exists_positive_compact_not_in_range_of_not_isKBSpace not_isKBSpace_nat

end ZeroAtInftyContinuousMap

end ConcreteBenchmarks

end
