/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero
public import TauCeti.Algebra.Category.ModuleCat.Tower.Subsequence
public import TauCeti.Algebra.Category.ModuleCat.Tower.TensorProduct

import Mathlib.Algebra.Polynomial.Basis
import TauCeti.Algebra.Category.ModuleCat.Tower.Subsequence.LimOne

/-!
# Emmanouil's theorem and pro-zero criteria for module towers

This file develops the characterization of Mittag-Leffler and pro-zero towers of modules via
derived limits and base change along free modules of infinite rank (Emmanouil 1996), together
with cofinal subsequence invariance and sharpness witnesses.

For any tower of `R`-modules `F : ℕᵒᵖ ⥤ ModuleCat R`:
- A Mittag-Leffler tower with `lim F = 0` is pro-zero
  (`isProZero_of_lim_eq_bot_of_isMittagLeffler`), yielding the equivalence
  `F.IsProZero ↔ F.IsMittagLeffler ∧ F.lim = ⊥`.
- Over a commutative ring `R`, tensoring a Mittag-Leffler (resp. pro-zero) tower on the left with
  any `R`-module `M` preserves the Mittag-Leffler (resp. pro-zero) property and therefore yields
  vanishing `lim¹` (`isMittagLeffler_lTensor`, `isMittagLeffler_subsingleton_limOne_lTensor`).
- **Emmanouil's theorem**: conversely, if `M` admits an infinite `R`-basis (in particular
  `M = R[X]`), then vanishing of `lim¹ (M ⊗_R F)` forces `F` to be Mittag-Leffler
  (`isMittagLeffler_of_subsingleton_limOne_lTensor_of_basis`,
  `isMittagLeffler_iff_subsingleton_limOne_lTensor_polynomial`).
- Combining Emmanouil's theorem with the pro-zero criterion characterizes pro-zero towers solely
  in terms of vanishing of `lim` and `lim¹` after tensoring with `M` or `R[X]`
  (`isProZero_iff_lim_and_limOne_lTensor_of_basis`,
  `isProZero_iff_lim_and_limOne_lTensor_polynomial`).
- Sampling along a cofinal monotone sequence preserves and reflects `IsProZero`,
  `IsMittagLeffler`, `lim = ⊥`, and `Subsingleton lim¹` (complementing the equivalences
  `TauCeti.ModuleTower.limSubsequenceEquiv` and `TauCeti.ModuleTower.limOneSubsequenceEquiv`).

## Main declarations

* `PaperLib.ModuleTower.sub_transitionOfLE_eq_sum_shift`: finite telescoping identity expressing
  `a p - φ_{p,q}(a q)` as a sum of pulled-back shifts over `p ≤ m < q`.
* `PaperLib.ModuleTower.exists_limπ_eq_of_le_map`: any element in a compatible family of submodules
  `Bₙ ⊆ φₙ(Bₙ₊₁)` lifts to a compatible family in `lim F`.
* `PaperLib.ModuleTower.isProZero_of_lim_eq_bot_of_isMittagLeffler`,
  `PaperLib.ModuleTower.isProZero_iff_isMittagLeffler_and_lim_eq_bot`: a tower is pro-zero if and
  only if it is Mittag-Leffler and has vanishing limit.
* `PaperLib.ModuleTower.isProZero_subsequence_iff`,
  `PaperLib.ModuleTower.isProZero_iff_forall_pos_exists_transitionOfLE_eq_zero`,
  `PaperLib.ModuleTower.lim_eq_bot_subsequence_iff`,
  `PaperLib.ModuleTower.subsingleton_limOne_subsequence_iff`,
  `PaperLib.ModuleTower.isMittagLeffler_subsequence_iff`: cofinal subsequence invariance and
  positive-index pro-zero criterion.
* `PaperLib.ModuleTower.isMittagLeffler_lTensor`,
  `PaperLib.ModuleTower.isMittagLeffler_subsingleton_limOne_lTensor`,
  `PaperLib.ModuleTower.isProZero_lTensor`: stability of `IsMittagLeffler` and `IsProZero` under
  tensoring with an arbitrary `R`-module.
* `PaperLib.ModuleTower.isMittagLeffler_of_subsingleton_limOne_lTensor_of_basis`,
  `PaperLib.ModuleTower.isMittagLeffler_iff_subsingleton_limOne_lTensor_of_basis`,
  `PaperLib.ModuleTower.isMittagLeffler_iff_subsingleton_limOne_lTensor_polynomial`: Emmanouil's
  theorem for free modules of infinite rank and for `Polynomial R`.
* `PaperLib.ModuleTower.lim_eq_bot_of_lim_lTensor_eq_bot_of_basis`,
  `PaperLib.ModuleTower.isProZero_iff_lim_and_limOne_lTensor_of_basis`,
  `PaperLib.ModuleTower.isProZero_iff_lim_and_limOne_lTensor_polynomial`: homological pro-zero
  criterion via tensoring with a free module of infinite rank or `Polynomial R`.
* `PaperLib.ModuleTower.not_isMittagLeffler_multiplicationTower_of_not_isUnit`,
  `PaperLib.ModuleTower.not_isMittagLeffler_multiplicationTower_two_int`,
  `PaperLib.ModuleTower.not_subsingleton_limOne_lTensor_polynomial_multiplicationTower_two_int`,
  `PaperLib.ModuleTower.isMittagLeffler_and_not_isProZero_multiplicationTower_one_int`:
  sharpness and non-vacuity witnesses.

## References

* I. Emmanouil, *Mittag-Leffler condition and the vanishing of $\varprojlim^1$*,
  Topology 35 (1996), no. 1, 267--271.
* Peter Schenzel, *A note on Deligne's formula*, arXiv:2406.18185 (2024) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.ModuleTower

open CategoryTheory Opposite TensorProduct TauCeti TauCeti.ModuleTower

universe u v

section Ring

variable {R : Type u} [Ring R] (F : TauCeti.ModuleTower.{v} R)

/-- Finite telescoping identity for the shift map of a module tower: for `p ≤ q`, the difference
`a p - φ_{p,q}(a q)` equals the sum over `p ≤ m < q` of the pulled-back shifts `φ_{p,m}(δ(a)ₘ)`. -/
theorem sub_transitionOfLE_eq_sum_shift (a : F.Product) {p q : ℕ} (hpq : p ≤ q) :
    a p - F.transitionOfLE hpq (a q) =
      ∑ m ∈ Finset.Ico p q,
        if h : p ≤ m then F.transitionOfLE h (F.shift a m) else 0 := by
  induction q, hpq using Nat.le_induction with
  | base =>
    simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq, ← ih, dite_eq_left hpq, shift_apply,
      map_sub, transitionOfLE_transition]
    abel

/-- If submodules `Bₙ ⊆ Aₙ` satisfy `Bₙ ⊆ φₙ(Bₙ₊₁)` for every `n`, then every element of `B_{n₀}`
lifts to a compatible family in `lim F`. -/
theorem exists_limπ_eq_of_le_map (B : ∀ n, Submodule R (F.obj (op n)))
    (hB : ∀ n, B n ≤ (B (n + 1)).map (F.transition n)) (n₀ : ℕ)
    {y : F.obj (op n₀)} (hy : y ∈ B n₀) :
    ∃ x : F.lim, F.limπ n₀ x = y := by
  have hlift (n : ℕ) (u : B n) : ∃ v : B (n + 1), F.transition n v = u := by
    obtain ⟨v, hv, huv⟩ := hB n u.property
    exact ⟨⟨v, hv⟩, huv⟩
  choose s hs using hlift
  let g : ∀ j, B (n₀ + j) := fun j ↦
    Nat.rec (motive := fun j ↦ B (n₀ + j)) ⟨y, hy⟩ (fun j u ↦ s (n₀ + j) u) j
  have hg (j : ℕ) : F.transition (n₀ + j) (g (j + 1)).val = (g j).val := hs (n₀ + j) (g j)
  have hgy (j : ℕ) : F.transitionOfLE (Nat.le_add_right n₀ j) (g j).val = y := by
    induction j with
    | zero => exact LinearMap.congr_fun (F.transitionOfLE_refl n₀) y
    | succ j ih => rwa [← hg j, transitionOfLE_transition] at ih
  refine ⟨⟨fun k ↦ F.transitionOfLE (Nat.le_add_left k n₀) (g k).val, F.mem_lim.2 fun k ↦ ?_⟩, ?_⟩
  · rw [transition_transitionOfLE, ← hg k, transitionOfLE_transition]
  · simpa only [limπ_apply] using hgy n₀

/-- A Mittag-Leffler tower with vanishing inverse limit is pro-zero. -/
theorem isProZero_of_lim_eq_bot_of_isMittagLeffler (hML : F.IsMittagLeffler)
    (hlim : F.lim = ⊥) : F.IsProZero := by
  choose m hnm hm using F.isMittagLeffler_iff_ranges.1 hML
  let B (n : ℕ) : Submodule R (F.obj (op n)) := LinearMap.range (F.transitionOfLE (hnm n))
  have hB_eq (n k : ℕ) (hk : m n ≤ k) :
      B n = LinearMap.range (F.transitionOfLE ((hnm n).trans hk)) :=
    (hm n k hk).symm
  have hB (n : ℕ) : B n ≤ (B (n + 1)).map (F.transition n) := by
    let K := max (m n) (m (n + 1))
    have h₁ : m (n + 1) ≤ K := le_max_right _ _
    have h₂ : n + 1 ≤ K := (hnm (n + 1)).trans h₁
    intro x hx
    rw [hB_eq n K (le_max_left _ _)] at hx
    obtain ⟨a, rfl⟩ := hx
    refine ⟨F.transitionOfLE h₂ a, ?_, by simp⟩
    rw [hB_eq (n + 1) K h₁]
    exact ⟨a, rfl⟩
  refine F.isProZero_iff_exists_transitionOfLE_eq_zero.2 fun n₀ ↦ ⟨m n₀, hnm n₀, ?_⟩
  ext w
  obtain ⟨x, hx⟩ :=
    exists_limπ_eq_of_le_map F B hB n₀ (y := F.transitionOfLE (hnm n₀) w) ⟨w, rfl⟩
  have hx0 : x = 0 := Subtype.ext <| (Submodule.mem_bot R).1 (hlim ▸ x.property)
  rw [hx0, map_zero] at hx
  exact hx.symm

/-- A module tower is pro-zero if and only if it is Mittag-Leffler and has vanishing limit. -/
theorem isProZero_iff_isMittagLeffler_and_lim_eq_bot :
    F.IsProZero ↔ F.IsMittagLeffler ∧ F.lim = ⊥ :=
  ⟨fun hF ↦ ⟨isMittagLeffler_of_isProZero hF, lim_eq_bot_of_isProZero hF⟩,
    fun ⟨hML, hlim⟩ ↦ isProZero_of_lim_eq_bot_of_isMittagLeffler F hML hlim⟩

/-- Being pro-zero is invariant under sampling along a cofinal monotone sequence. -/
theorem isProZero_subsequence_iff (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ k, n ≤ φ k) :
    (F.subsequence φ).IsProZero ↔ F.IsProZero :=
  CategoryTheory.Functor.isProZero_monotone_comp_iff φ.monotone hφ F

/-- When the degree-zero term of a tower is subsingleton, checking the pro-zero condition at all
positive indices suffices. -/
theorem isProZero_iff_forall_pos_exists_transitionOfLE_eq_zero
    (h0 : Subsingleton (F.obj (op 0))) :
    F.IsProZero ↔ ∀ n, 0 < n → ∃ (m : ℕ) (h : n ≤ m), F.transitionOfLE h = 0 := by
  rw [F.isProZero_iff_exists_transitionOfLE_eq_zero]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, Subsingleton.elim _ _⟩
  · exact h n hn

/-- Vanishing of `lim` is invariant under sampling along a cofinal monotone sequence. -/
theorem lim_eq_bot_subsequence_iff (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ k, n ≤ φ k) :
    (F.subsequence φ).lim = ⊥ ↔ F.lim = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (F.limSubsequenceEquiv φ hφ).toEquiv.subsingleton_congr.symm

/-- Vanishing of `lim¹` is invariant under sampling along a cofinal monotone sequence. -/
theorem subsingleton_limOne_subsequence_iff (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ k, n ≤ φ k) :
    Subsingleton (F.subsequence φ).limOne ↔ Subsingleton F.limOne :=
  (F.limOneSubsequenceEquiv φ hφ).toEquiv.subsingleton_congr.symm

/-- The Mittag-Leffler condition is invariant under sampling along a cofinal monotone sequence. -/
theorem isMittagLeffler_subsequence_iff (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ k, n ≤ φ k) :
    (F.subsequence φ).IsMittagLeffler ↔ F.IsMittagLeffler := by
  rw [isMittagLeffler_iff_ranges, isMittagLeffler_iff_ranges]
  constructor
  · intro h n
    obtain ⟨i, hi⟩ := hφ n
    obtain ⟨j, hij, hj⟩ := h i
    refine ⟨φ j, hi.trans (φ.monotone hij), fun k hk ↦ ?_⟩
    obtain ⟨r, hr⟩ := hφ k
    let r' := max j r
    have hjr' : j ≤ r' := le_max_left j r
    have hkr' : k ≤ φ r' := hr.trans (φ.monotone (le_max_right j r))
    have hst := hj r' hjr'
    simp only [subsequence_transitionOfLE] at hst
    have htop :
        LinearMap.range (F.transitionOfLE ((hi.trans (φ.monotone hij)).trans (hk.trans hkr'))) =
          LinearMap.range (F.transitionOfLE (hi.trans (φ.monotone hij))) := by
      have h1 :
          F.transitionOfLE ((hi.trans (φ.monotone hij)).trans (hk.trans hkr')) =
            F.transitionOfLE hi ∘ₗ F.transitionOfLE (φ.monotone (hij.trans hjr')) := by
        rw [transitionOfLE_comp_transitionOfLE]
      have h2 :
          F.transitionOfLE (hi.trans (φ.monotone hij)) =
            F.transitionOfLE hi ∘ₗ F.transitionOfLE (φ.monotone hij) := by
        rw [transitionOfLE_comp_transitionOfLE]
      rw [h1, h2, LinearMap.range_comp, LinearMap.range_comp, hst]
    refine le_antisymm (F.range_transitionOfLE_le (hi.trans (φ.monotone hij)) hk) ?_
    rw [← htop]
    exact F.range_transitionOfLE_le ((hi.trans (φ.monotone hij)).trans hk) hkr'
  · intro h n
    obtain ⟨m, hnm, hm⟩ := h (φ n)
    obtain ⟨r, hr⟩ := hφ m
    let M := max n r
    have hnM : n ≤ M := le_max_left n r
    have hmM : m ≤ φ M := hr.trans (φ.monotone (le_max_right n r))
    refine ⟨M, hnM, fun k hk ↦ ?_⟩
    have hmk : m ≤ φ k := hmM.trans (φ.monotone hk)
    simp only [subsequence_transitionOfLE]
    have h1 := hm (φ k) hmk
    have h2 := hm (φ M) hmM
    exact h1.trans h2.symm

end Ring

section CommRing

variable {R : Type u} [CommRing R] (F : TauCeti.ModuleTower.{v} R)

/-- The composite transitions of `F.lTensor M` are obtained by tensoring the composite transitions
of `F` with `M` on the left. -/
private theorem lTensor_transitionOfLE (M : Type v) [AddCommGroup M] [Module R M]
    {n k : ℕ} (h : n ≤ k) :
    (F.lTensor M).transitionOfLE h = (F.transitionOfLE h).lTensor M := by
  rw [transitionOfLE_def, transitionOfLE_def]
  exact ModuleCat.hom_ofHom _

/-- Tensoring a Mittag-Leffler tower on the left with an arbitrary `R`-module preserves the
Mittag-Leffler condition. -/
theorem isMittagLeffler_lTensor (M : Type v) [AddCommGroup M] [Module R M]
    (hF : F.IsMittagLeffler) : (F.lTensor M).IsMittagLeffler := by
  rw [isMittagLeffler_iff_ranges] at hF ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hF n
  refine ⟨m, hnm, fun k hmk ↦ le_antisymm ((F.lTensor M).range_transitionOfLE_le hnm hmk) ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [lTensor_transitionOfLE, lTensor_transitionOfLE]
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    exact add_mem hx hy
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul]
    have hb : F.transitionOfLE hnm b ∈ LinearMap.range (F.transitionOfLE (hnm.trans hmk)) := by
      rw [hm k hmk]
      exact ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := hb
    exact ⟨a ⊗ₜ[R] c, by simp only [LinearMap.lTensor_tmul, hc]⟩

/-- Tensoring a Mittag-Leffler tower on the left with an arbitrary `R`-module yields vanishing
`lim¹`. -/
theorem isMittagLeffler_subsingleton_limOne_lTensor (M : Type v) [AddCommGroup M] [Module R M]
    (hF : F.IsMittagLeffler) : Subsingleton (F.lTensor M).limOne :=
  (F.lTensor M).subsingleton_limOne_of_isMittagLeffler (isMittagLeffler_lTensor F M hF)

/-- Tensoring a pro-zero tower on the left with an arbitrary `R`-module yields a pro-zero tower. -/
theorem isProZero_lTensor (M : Type v) [AddCommGroup M] [Module R M]
    (hF : F.IsProZero) : (F.lTensor M).IsProZero := by
  rw [isProZero_iff_exists_transitionOfLE_eq_zero] at hF ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hF n
  exact ⟨m, hnm, by rw [lTensor_transitionOfLE, hm, LinearMap.lTensor_zero]⟩

/-- **Emmanouil's theorem**: if `M` admits an infinite `R`-basis and `lim¹ (M ⊗_R F) = 0`, then
the tower `F` is Mittag-Leffler. -/
theorem isMittagLeffler_of_subsingleton_limOne_lTensor_of_basis
    {ι : Type*} [Infinite ι] {M : Type v} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (h : Subsingleton (F.lTensor M).limOne) :
    F.IsMittagLeffler := by
  classical
  by_contra hnot
  rw [isMittagLeffler_iff_ranges] at hnot
  push Not at hnot
  obtain ⟨n₀, hn₀⟩ := hnot
  -- From any `m ≥ n₀`, there is a strictly larger `k > m` and `y ∈ F_m` whose image in `F_{n₀}`
  -- misses the image of `F_k`.
  have hstep (m : ℕ) (hm : n₀ ≤ m) :
      ∃ k : ℕ, ∃ hmk : m < k, ∃ y : F.obj (op m),
        F.transitionOfLE hm y ∉ LinearMap.range (F.transitionOfLE (hm.trans hmk.le)) := by
    obtain ⟨k, hmk, hne⟩ := hn₀ m hm
    have hlt : m < k := by
      by_contra hle
      have hkm : k = m := le_antisymm (not_lt.1 hle) hmk
      subst hkm
      exact hne rfl
    have hnotle : ¬ LinearMap.range (F.transitionOfLE hm) ≤
        LinearMap.range (F.transitionOfLE (hm.trans hlt.le)) :=
      fun hle ↦ hne (le_antisymm (F.range_transitionOfLE_le hm hmk) hle)
    rw [not_le_iff_exists_mem_notMem] at hnotle
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hnotle
    exact ⟨k, hlt, y, hy⟩
  -- Build a strictly increasing sequence `n k ≥ n₀` with witnesses `y k ∈ F_{n k}`.
  let seq : ℕ → {m : ℕ // n₀ ≤ m} :=
    Nat.rec ⟨n₀, le_rfl⟩ fun _ p ↦
      ⟨(hstep p.val p.property).choose, p.property.trans (hstep p.val p.property).choose_spec.1.le⟩
  let n (k : ℕ) : ℕ := (seq k).val
  have hn_ge (k : ℕ) : n₀ ≤ n k := (seq k).property
  have hn_lt (k : ℕ) : n k < n (k + 1) := (hstep (seq k).val (seq k).property).choose_spec.1
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ hn_lt
  let y (k : ℕ) : F.obj (op (n k)) := (hstep (seq k).val (seq k).property).choose_spec.2.choose
  have hy (k : ℕ) :
      F.transitionOfLE (hn_ge k) (y k) ∉ LinearMap.range (F.transitionOfLE (hn_ge (k + 1))) :=
    (hstep (seq k).val (seq k).property).choose_spec.2.choose_spec
  -- Embed `ℕ` into the infinite basis index set `ι` and place `b (e k) ⊗ y k` at level `n k`.
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let c : (F.lTensor M).Product := fun m ↦
    if hm : ∃ k, n k = m then
      b (e hm.choose) ⊗ₜ[R] F.transitionOfLE hm.choose_spec.ge (y hm.choose)
    else 0
  -- Solve `δ(a) = c` in `M ⊗_R F`.
  obtain ⟨a, ha⟩ := (F.lTensor M).subsingleton_limOne_iff.1 h c
  -- Pick `K : ℕ` whose basis vector `e K` lies outside the finite support of `a n₀`.
  have hK_ex : ∃ K : ℕ, e K ∉ (TensorProduct.equivFinsuppOfBasisLeft b (a n₀)).support := by
    by_contra! hsub
    exact (Set.infinite_range_of_injective e.injective)
      ((TensorProduct.equivFinsuppOfBasisLeft b (a n₀)).support.finite_toSet.subset
        (Set.range_subset_iff.2 hsub))
  obtain ⟨K, hK⟩ := hK_ex
  have ha0 : TensorProduct.equivFinsuppOfBasisLeft b (a n₀) (e K) = 0 :=
    Finsupp.notMem_support_iff.1 hK
  -- Compute the `e K`-coordinate of the pulled-back term `c m` in `F_{n₀}`.
  have hcoord_c (m : ℕ) (hm : n₀ ≤ m) :
      TensorProduct.equivFinsuppOfBasisLeft b ((F.lTensor M).transitionOfLE hm (c m)) (e K) =
        if m = n K then F.transitionOfLE (hn_ge K) (y K) else 0 := by
    rw [lTensor_transitionOfLE, b.equivFinsuppOfBasisLeft_lTensor_apply]
    by_cases hmeq : m = n K
    · subst hmeq
      have hex : ∃ k, n k = n K := ⟨K, rfl⟩
      simp only [c, dite_eq_left hex, ↓reduceIte]
      have hpull (j : ℕ) (hj : n j = n K) :
          F.transitionOfLE hm
            ((TensorProduct.equivFinsuppOfBasisLeft b)
              (b (e j) ⊗ₜ[R] F.transitionOfLE hj.ge (y j)) (e K)) =
            F.transitionOfLE (hn_ge K) (y K) := by
        have hjk : j = K := hn_strict.injective hj
        subst hjk
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, one_smul, transitionOfLE_transitionOfLE]
      exact hpull hex.choose hex.choose_spec
    · simp only [c, ite_eq_right hmeq]
      split_ifs with hex
      · have hne : e K ≠ e hex.choose :=
          fun hjk ↦ hmeq (hex.choose_spec.symm.trans (congrArg n (e.injective hjk).symm))
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hne, zero_smul, map_zero]
      · simp
  -- Telescope from `n₀` to `n (K + 1)` and extract the `e K`-coordinate.
  have htel := sub_transitionOfLE_eq_sum_shift (F.lTensor M) a (hn_ge (K + 1))
  rw [ha] at htel
  let projK : (M ⊗[R] F.obj (op n₀)) →ₗ[R] F.obj (op n₀) :=
    (FunLike.evalLinearMap R _ (e K)).comp (TensorProduct.equivFinsuppOfBasisLeft b).toLinearMap
  have hcoord := congrArg projK htel
  simp only [projK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    map_sub, map_sum, ha0, zero_sub] at hcoord
  rw [lTensor_transitionOfLE, b.equivFinsuppOfBasisLeft_lTensor_apply, ← map_neg] at hcoord
  have hrhs :
      ∑ m ∈ Finset.Ico n₀ (n (K + 1)),
        TensorProduct.equivFinsuppOfBasisLeft b
          (if hm : n₀ ≤ m then (F.lTensor M).transitionOfLE hm (c m) else 0) (e K) =
        F.transitionOfLE (hn_ge K) (y K) := by
    rw [Finset.sum_eq_single_of_mem (n K) (Finset.mem_Ico.2 ⟨hn_ge K, hn_lt K⟩)]
    · rw [dite_eq_left (hn_ge K), hcoord_c (n K) (hn_ge K), ite_eq_left rfl]
    · intro m hm hne
      have hnm : n₀ ≤ m := (Finset.mem_Ico.1 hm).1
      rw [dite_eq_left hnm, hcoord_c m hnm, ite_eq_right hne]
  rw [hrhs] at hcoord
  exact hy K ⟨-TensorProduct.equivFinsuppOfBasisLeft b (a (n (K + 1))) (e K), hcoord⟩

/-- **Emmanouil's theorem (iff form)**: for any `R`-module `M` admitting an infinite basis, `F` is
Mittag-Leffler if and only if `lim¹ (M ⊗_R F) = 0`. -/
theorem isMittagLeffler_iff_subsingleton_limOne_lTensor_of_basis
    {ι : Type*} [Infinite ι] {M : Type v} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) :
    F.IsMittagLeffler ↔ Subsingleton (F.lTensor M).limOne :=
  ⟨isMittagLeffler_subsingleton_limOne_lTensor F M,
    isMittagLeffler_of_subsingleton_limOne_lTensor_of_basis F b⟩

/-- If `M` admits a nonempty `R`-basis and `lim (M ⊗_R F) = 0`, then `lim F = 0`. -/
theorem lim_eq_bot_of_lim_lTensor_eq_bot_of_basis
    {ι : Type*} [Nonempty ι] {M : Type v} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (h : (F.lTensor M).lim = ⊥) :
    F.lim = ⊥ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot R).2 <| funext fun n ↦ ?_
  have hy : (fun k ↦ b i₀ ⊗ₜ[R] x k) ∈ (F.lTensor M).lim :=
    (F.lTensor M).mem_lim.2 fun k ↦ by
      rw [lTensor_transition, LinearMap.lTensor_tmul, F.mem_lim.1 hx k]
  have hy0 : (fun k ↦ b i₀ ⊗ₜ[R] x k) = 0 := (Submodule.mem_bot R).1 (h ▸ hy)
  have hn : b i₀ ⊗ₜ[R] x n = 0 := congrFun hy0 n
  have hc := congrArg (fun z ↦ TensorProduct.equivFinsuppOfBasisLeft b z i₀) hn
  simpa [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] using hc

/-- A tower `F` is pro-zero if and only if both `lim (M ⊗_R F)` and `lim¹ (M ⊗_R F)` vanish for a
free `R`-module `M` of infinite rank. -/
theorem isProZero_iff_lim_and_limOne_lTensor_of_basis
    {ι : Type*} [Infinite ι] {M : Type v} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) :
    F.IsProZero ↔ (F.lTensor M).lim = ⊥ ∧ Subsingleton (F.lTensor M).limOne := by
  refine ⟨fun hF ↦ ?_, fun ⟨hlim, hlimOne⟩ ↦ ?_⟩
  · have hFM := isProZero_lTensor F M hF
    exact ⟨lim_eq_bot_of_isProZero hFM, subsingleton_limOne_of_isProZero hFM⟩
  · exact isProZero_of_lim_eq_bot_of_isMittagLeffler F
      (isMittagLeffler_of_subsingleton_limOne_lTensor_of_basis F b hlimOne)
      (lim_eq_bot_of_lim_lTensor_eq_bot_of_basis F b hlim)

end CommRing

section Polynomial

variable {R : Type u} [CommRing R] (F : TauCeti.ModuleTower.{u} R)

/-- **Emmanouil's theorem for `R[X]`**: a tower `F` of `R`-modules is Mittag-Leffler if and only
if `lim¹ (R[X] ⊗_R F) = 0`. -/
theorem isMittagLeffler_iff_subsingleton_limOne_lTensor_polynomial :
    F.IsMittagLeffler ↔ Subsingleton (F.lTensor (Polynomial R)).limOne :=
  isMittagLeffler_iff_subsingleton_limOne_lTensor_of_basis F (Polynomial.basisMonomials R)

/-- **Homological pro-zero criterion for `R[X]`**: a tower `F` of `R`-modules is pro-zero if and
only if both `lim (R[X] ⊗_R F) = 0` and `lim¹ (R[X] ⊗_R F) = 0`. -/
theorem isProZero_iff_lim_and_limOne_lTensor_polynomial :
    F.IsProZero ↔
      (F.lTensor (Polynomial R)).lim = ⊥ ∧ Subsingleton (F.lTensor (Polynomial R)).limOne :=
  isProZero_iff_lim_and_limOne_lTensor_of_basis F (Polynomial.basisMonomials R)

end Polynomial

section Witnesses

/-- Over a domain, the multiplication tower by a nonzero non-unit element is never
Mittag-Leffler. -/
theorem not_isMittagLeffler_multiplicationTower_of_not_isUnit {R : Type u} [Ring R] [IsDomain R]
    {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ¬ (multiplicationTower a).IsMittagLeffler := by
  intro hML
  obtain ⟨m, h0m, hm⟩ := (multiplicationTower a).isMittagLeffler_iff_ranges.1 hML 0
  have hstep := hm (m + 1) (Nat.le_succ m)
  have hmem : (a ^ m : R) ∈ LinearMap.range ((multiplicationTower a).transitionOfLE h0m) := by
    refine ⟨(1 : R), ?_⟩
    rw [multiplicationTower_transitionOfLE, Nat.sub_zero]
    exact one_mul (a ^ m)
  rw [← hstep] at hmem
  obtain ⟨x, hx⟩ := hmem
  rw [multiplicationTower_transitionOfLE, Nat.sub_zero] at hx
  let r : R := x
  have hmul : r * a ^ (m + 1) = a ^ m := hx
  rw [pow_succ', ← mul_assoc] at hmul
  have hxa : r * a = 1 := mul_right_cancel₀ (pow_ne_zero m ha) (by rwa [one_mul])
  have hax : a * r = 1 := mul_right_cancel₀ ha (by rw [mul_assoc, hxa, mul_one, one_mul])
  exact hu ⟨⟨a, r, hax, hxa⟩, rfl⟩

/-- The multiplication-by-`2` tower on `ℤ` is not Mittag-Leffler, even though its limit vanishes. -/
theorem not_isMittagLeffler_multiplicationTower_two_int :
    ¬ (multiplicationTower (2 : ℤ)).IsMittagLeffler :=
  not_isMittagLeffler_multiplicationTower_of_not_isUnit (by decide)
    (fun h ↦ by rcases Int.isUnit_iff.1 h with h1 | h1 <;> omega)

/-- By Emmanouil's theorem, `lim¹ (ℤ[X] ⊗_ℤ F)` is nontrivial for the multiplication-by-`2` tower
`F` on `ℤ`, witnessing that `lim F = 0` alone does not imply `IsMittagLeffler` or `IsProZero`. -/
theorem not_subsingleton_limOne_lTensor_polynomial_multiplicationTower_two_int :
    ¬ Subsingleton ((multiplicationTower (2 : ℤ)).lTensor (Polynomial ℤ)).limOne :=
  fun h ↦ not_isMittagLeffler_multiplicationTower_two_int
    ((isMittagLeffler_iff_subsingleton_limOne_lTensor_polynomial
      (multiplicationTower (2 : ℤ))).2 h)

/-- The identity tower `multiplicationTower (1 : ℤ)` is Mittag-Leffler and has vanishing
`lim¹ (ℤ[X] ⊗_ℤ F)`, yet is not pro-zero, witnessing that vanishing `lim¹` alone does not imply
`IsProZero`. -/
theorem isMittagLeffler_and_not_isProZero_multiplicationTower_one_int :
    (multiplicationTower (1 : ℤ)).IsMittagLeffler ∧
      Subsingleton ((multiplicationTower (1 : ℤ)).lTensor (Polynomial ℤ)).limOne ∧
      ¬ (multiplicationTower (1 : ℤ)).IsProZero := by
  have hML : (multiplicationTower (1 : ℤ)).IsMittagLeffler :=
    (multiplicationTower (1 : ℤ)).isMittagLeffler_of_surjective fun n y ↦
      ⟨y, by
        rw [multiplicationTower_transition]
        let z : ℤ := y
        exact mul_one z⟩
  refine ⟨hML,
    isMittagLeffler_subsingleton_limOne_lTensor (multiplicationTower (1 : ℤ)) _ hML, ?_⟩
  rw [isProZero_multiplicationTower_iff_eq_zero]
  omega

end Witnesses

end PaperLib.ModuleTower
