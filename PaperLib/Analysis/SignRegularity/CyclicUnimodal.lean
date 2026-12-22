module

public import PaperLib.Analysis.SignRegularity.CyclicSignVariations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Basic

/-!
# Cyclic Unimodality and Sign-Pattern Classifications

Theory of cyclically (periodically) unimodal finite vectors `v : Fin n → R`, their
characterization `S_c⁻(Δ_c v) ≤ 2`, boundedness of cyclic sign variations (`S_c⁻(v) ≤ 2`),
variation-preservation for adjacent sums/differences
`i ↦ (v i + v (rot^{d₁} i)) - (v (rot^r i) + v (rot^{r+d₂} i))`, adjacent-zero criterion when
`S_c⁺(v) > 2`, and complete sign-pattern classifications under `S_c⁺(v) ≤ 2`.

## Main declarations

* `Matrix.IsCyclicUnimodal`, `Matrix.isCyclicUnimodal_def`, `Matrix.isCyclicUnimodal_const`,
  `Matrix.isCyclicUnimodal_zero`, `Matrix.isCyclicUnimodal_of_le_three`,
  `Matrix.isCyclicUnimodal_comp_finRotate_pow`, `Matrix.IsCyclicUnimodal.exists_canonical_shift`,
  `Matrix.IsCyclicUnimodal.neg`.
* `Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal`.
* `Matrix.IsCyclicUnimodal.cyclicWeakSignChanges_le_two`,
  `Matrix.IsCyclicUnimodal.cyclicWeakSignChanges_adjSum_sub_le_two`,
  `Matrix.IsCyclicUnimodal.exists_adj_eq_zero_of_two_lt_cyclicStrongSignChanges`.
* `Matrix.exists_finRotate_sign_eq_of_cyclicWeak_eq_two_of_strong_le_two`,
  `Matrix.exists_finRotate_sign_eq_of_cyclicStrongSignChanges_le_two`.

## References

* Kang Tong, Christian Grussler, Michelle S. Chong, *Self-sustained oscillations in
  discrete-time relay feedback systems*, arXiv:2504.05941 (2025) (source licensed under CC0
  1.0).
-/

public section

open scoped BigOperators

namespace Matrix

/-! ### 1. Cyclic Unimodality and Canonical Cyclic Shifts -/

section IsCyclicUnimodalDefs

/-- A vector `v : Fin n → R` is *cyclically (periodically) unimodal* if `n = 0` or some cyclic
rotation `u = v ∘ ⇑(finRotate n ^ k.1)` is nondecreasing on `[0, m]` and nonincreasing on
`[m, n - 1]` for some peak index `m : Fin n`. -/
def IsCyclicUnimodal {n : ℕ} {R : Type*} [Preorder R] (v : Fin n → R) : Prop :=
  n = 0 ∨ ∃ (k m : Fin n),
    let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
    (∀ i j : Fin n, i ≤ j → j ≤ m → u i ≤ u j) ∧
      (∀ i j : Fin n, m ≤ i → i ≤ j → u j ≤ u i)

theorem isCyclicUnimodal_def {n : ℕ} {R : Type*} [Preorder R] (v : Fin n → R) :
    IsCyclicUnimodal v ↔
      n = 0 ∨ ∃ (k m : Fin n),
        let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
        (∀ i j : Fin n, i ≤ j → j ≤ m → u i ≤ u j) ∧
          (∀ i j : Fin n, m ≤ i → i ≤ j → u j ≤ u i) := Iff.rfl

private lemma finRotate_pow_add_mod {n a b : ℕ} :
    finRotate n ^ a * finRotate n ^ b = finRotate n ^ ((a + b) % n) := by
  ext i
  simp only [Equiv.Perm.mul_apply, Fin.coe_finRotate_pow]
  rw [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

private lemma finRotate_pow_eq_mod {n a : ℕ} :
    finRotate n ^ a = finRotate n ^ (a % n) := by
  ext i
  simp only [Fin.coe_finRotate_pow, Nat.add_mod_mod]

/-- Constant vectors are cyclically unimodal. -/
theorem isCyclicUnimodal_const {n : ℕ} {R : Type*} [Preorder R] (c : R) :
    IsCyclicUnimodal (fun _ : Fin n ↦ c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨0, hn⟩, ⟨0, hn⟩, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩

/-- The zero vector is cyclically unimodal. -/
theorem isCyclicUnimodal_zero {n : ℕ} {R : Type*} [Zero R] [Preorder R] :
    IsCyclicUnimodal (0 : Fin n → R) :=
  isCyclicUnimodal_const (0 : R)

/-- Every vector of length at most `3` over a linear order is cyclically unimodal. -/
theorem isCyclicUnimodal_of_le_three {n : ℕ} {R : Type*} [LinearOrder R] (hn : n ≤ 3)
    (v : Fin n → R) : IsCyclicUnimodal v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Or.inl rfl
  · obtain ⟨k₀, hk₀⟩ := Finset.exists_min_image Finset.univ v ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
    let w : Fin n → R := v ∘ ⇑(finRotate n ^ k₀.val)
    have hw0 : ∀ j : Fin n, w ⟨0, hn0⟩ ≤ w j := fun j ↦ by
      have h0 : (finRotate n ^ k₀.val) ⟨0, hn0⟩ = k₀ := by
        ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k₀.isLt]
      simpa [w, Function.comp_apply, h0] using hk₀.2 _ (Finset.mem_univ _)
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · refine Or.inr ⟨k₀, 0, fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩
      · fin_cases i; fin_cases j; exact le_rfl
      · fin_cases i; fin_cases j; exact le_rfl
    · refine Or.inr ⟨k₀, 1, fun i j hij _ ↦ ?_, fun i j hi hij ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact hw0 1
        · exact absurd hij (by decide)
        · exact le_rfl
      · fin_cases i <;> fin_cases j
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hij (by decide)
        · exact le_rfl
    · rcases le_total (w 1) (w 2) with h12 | h21
      · refine Or.inr ⟨k₀, 2, fun i j hij _ ↦ ?_, fun i j hi hij ↦ ?_⟩
        · fin_cases i <;> fin_cases j
          · exact le_rfl
          · exact hw0 1
          · exact hw0 2
          · exact absurd hij (by decide)
          · exact le_rfl
          · exact h12
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact le_rfl
        · fin_cases i <;> fin_cases j <;>
            first | exact le_rfl | exact absurd hi (by decide) | exact absurd hij (by decide)
      · refine Or.inr ⟨k₀, 1, fun i j hij hj ↦ ?_, fun i j hi hij ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;>
            first | exact le_rfl | exact hw0 1 | exact absurd hj (by decide) |
              exact absurd hij (by decide)
        · fin_cases i <;> fin_cases j <;>
            first | exact le_rfl | exact h21 | exact absurd hi (by decide) |
              exact absurd hij (by decide)

/-- Cyclic unimodality is invariant under cyclic index rotation. -/
@[simp]
theorem isCyclicUnimodal_comp_finRotate_pow {n : ℕ} {R : Type*} [Preorder R]
    (v : Fin n → R) (r : ℕ) :
    IsCyclicUnimodal (v ∘ ⇑(finRotate n ^ r)) ↔ IsCyclicUnimodal v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> intro _ <;> exact Or.inl rfl
  · constructor
    · rintro (h0 | ⟨k, m, hinc, hdec⟩)
      · exact absurd h0 (Nat.ne_of_gt hn)
      · let k' : Fin n := ⟨(r + k.val) % n, Nat.mod_lt _ hn⟩
        have hcomp : (v ∘ ⇑(finRotate n ^ r)) ∘ ⇑(finRotate n ^ k.val) =
            v ∘ ⇑(finRotate n ^ k'.val) := by
          ext i
          simp only [Function.comp_apply]
          congr 1
          change (finRotate n ^ r * finRotate n ^ k.val) i = (finRotate n ^ k'.val) i
          rw [finRotate_pow_add_mod]
        rw [hcomp] at hinc hdec
        exact Or.inr ⟨k', m, hinc, hdec⟩
    · rintro (h0 | ⟨k, m, hinc, hdec⟩)
      · exact absurd h0 (Nat.ne_of_gt hn)
      · let k' : Fin n := ⟨(k.val + n - r % n) % n, Nat.mod_lt _ hn⟩
        have hcomp : (v ∘ ⇑(finRotate n ^ r)) ∘ ⇑(finRotate n ^ k'.val) =
            v ∘ ⇑(finRotate n ^ k.val) := by
          ext i
          simp only [Function.comp_apply]
          congr 1
          change (finRotate n ^ r * finRotate n ^ k'.val) i = (finRotate n ^ k.val) i
          rw [finRotate_pow_add_mod]
          have hmod : (r + k'.val) % n = k.val := by
            dsimp [k']
            rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
            have hrm := Nat.mod_lt r hn
            have hk' : r % n + (k.val + n - r % n) = k.val + n := by omega
            rw [hk', Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          rw [hmod]
        refine Or.inr ⟨k', m, ?_, ?_⟩
        · intro i j hij hjm
          rw [hcomp]; exact hinc i j hij hjm
        · intro i j hmi hij
          rw [hcomp]; exact hdec i j hmi hij

/-- Any cyclically unimodal vector of positive length has a cyclic rotation `u` that is
nondecreasing on `[0, m]`, nonincreasing on `[m, n - 1]`, and satisfies
`u ⟨0, hn⟩ ≤ u ⟨n - 1, _⟩`. -/
theorem IsCyclicUnimodal.exists_canonical_shift {n : ℕ} {R : Type*} [LinearOrder R]
    (hn : 0 < n) {v : Fin n → R} (hv : IsCyclicUnimodal v) :
    ∃ (k m : Fin n),
      let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
      (∀ i j : Fin n, i ≤ j → j ≤ m → u i ≤ u j) ∧
        (∀ i j : Fin n, m ≤ i → i ≤ j → u j ≤ u i) ∧
        u ⟨0, hn⟩ ≤ u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  rcases hv with rfl | ⟨k₀, m₀, hinc, hdec⟩
  · exact absurd rfl (Nat.ne_of_gt hn)
  · let u₀ : Fin n → R := v ∘ ⇑(finRotate n ^ k₀.val)
    by_cases h0n : u₀ ⟨0, hn⟩ ≤ u₀ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    · exact ⟨k₀, m₀, hinc, hdec, h0n⟩
    · have hn0 : u₀ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < u₀ ⟨0, hn⟩ := lt_of_not_ge h0n
      have hm_lt : m₀.val < n - 1 := by
        by_contra hge
        have hmeq : m₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp; omega
        have hle := hinc ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (Nat.zero_le _) (by rw [hmeq])
        exact (not_lt_of_ge hle) hn0
      let k₁ : Fin n := ⟨(k₀.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
      let m₁ : Fin n := ⟨m₀.val + 1, by omega⟩
      let u₁ : Fin n → R := v ∘ ⇑(finRotate n ^ k₁.val)
      have hu₁ : u₁ = u₀ ∘ ⇑(finRotate n ^ (n - 1)) := by
        ext i
        simp only [u₁, u₀, Function.comp_apply]
        congr 1
        change (finRotate n ^ k₁.val) i = (finRotate n ^ k₀.val * finRotate n ^ (n - 1)) i
        rw [finRotate_pow_add_mod]
      have hval0 : (v ∘ ⇑(finRotate n ^ k₁.val)) ⟨0, hn⟩ =
          u₀ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        change u₁ ⟨0, hn⟩ = _
        rw [hu₁]
        simp only [Function.comp_apply]
        congr 1; ext
        rw [Fin.coe_finRotate_pow, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hval_pos : ∀ {i : Fin n}, 0 < i.val →
          (v ∘ ⇑(finRotate n ^ k₁.val)) i = u₀ ⟨i.val - 1, by omega⟩ := fun {i} hi ↦ by
        change u₁ i = _
        rw [hu₁]
        simp only [Function.comp_apply]
        congr 1; ext
        rw [Fin.coe_finRotate_pow, show i.val + (n - 1) = (i.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨k₁, m₁, ?_, ?_, ?_⟩
      · intro i j hij hjm
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
        · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
          rw [hi_eq, hval0]
          rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
          · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
            rw [hj_eq, hval0]
          · rw [hval_pos hj_pos]
            have h0j : u₀ ⟨0, hn⟩ ≤ u₀ ⟨j.val - 1, by omega⟩ := by
              refine hinc ⟨0, hn⟩ ⟨j.val - 1, by omega⟩ (Nat.zero_le _) ?_
              change j.val - 1 ≤ m₀.val
              have hj_le : j.val ≤ m₁.val := hjm
              dsimp [m₁] at hj_le; omega
            exact hn0.le.trans h0j
        · have hj_pos : 0 < j.val := by have : i.val ≤ j.val := hij; omega
          rw [hval_pos hi_pos, hval_pos hj_pos]
          refine hinc _ _ ?_ ?_
          · exact Nat.sub_le_sub_right hij 1
          · change j.val - 1 ≤ m₀.val
            have hj_le : j.val ≤ m₁.val := hjm
            dsimp [m₁] at hj_le; omega
      · intro i j hmi hij
        have hi_pos : 0 < i.val := by
          have : m₁.val ≤ i.val := hmi
          dsimp [m₁] at this; omega
        have hj_pos : 0 < j.val := by have : i.val ≤ j.val := hij; omega
        rw [hval_pos hi_pos, hval_pos hj_pos]
        refine hdec _ _ ?_ ?_
        · change m₀.val ≤ i.val - 1
          have : m₁.val ≤ i.val := hmi
          dsimp [m₁] at this; omega
        · exact Nat.sub_le_sub_right hij 1
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
        · have h0eq : (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
            ext; simp; omega
          rw [h0eq]
        · rw [hval0,
            hval_pos (by simp; omega : 0 < (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).val)]
          exact hdec ⟨(n - 1) - 1, by omega⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
            (by change m₀.val ≤ (n - 1) - 1; omega) (by change (n - 1) - 1 ≤ n - 1; omega)

end IsCyclicUnimodalDefs

/-! ### 2. Characterization via `cyclicForwardDiff` and Negation/Difference Invariance -/

section ForwardDiffCharacterization
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma four_le_cyclicWeakSignChanges_neg_iff {n : ℕ} (v : Fin n → R) :
    4 ≤ cyclicWeakSignChanges (-v) ↔ 4 ≤ cyclicWeakSignChanges v := by
  have hflip : ∀ x : R, SignType.sign (-x) = -SignType.sign x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hx' : 0 < -x := neg_pos.mpr hx
      simp [sign_eq_neg_one_iff.mpr hx, sign_eq_one_iff.mpr hx']
    · simp
    · have hx' : -x < 0 := neg_neg_of_pos hx
      simp [sign_eq_one_iff.mpr hx, sign_eq_neg_one_iff.mpr hx']
  simp only [four_le_cyclicWeakSignChanges_iff, Pi.neg_apply, hflip]
  constructor <;> rintro ⟨i₀, i₁, i₂, i₃, θ, h01, h12, h23, s0, s1, s2, s3⟩ <;>
    refine ⟨i₀, i₁, i₂, i₃, -θ, h01, h12, h23, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_neg, Left.sign_neg, neg_neg]
  · exact neg_eq_iff_eq_neg.mp s0
  · exact neg_inj.mp s1
  · exact neg_eq_iff_eq_neg.mp s2
  · exact neg_inj.mp s3
  · exact congrArg Neg.neg s0
  · rw [s1, neg_neg]
  · exact congrArg Neg.neg s2
  · rw [s3, neg_neg]

private lemma cyclicWeakSignChanges_le_two_neg_iff {n : ℕ} (v : Fin n → R) :
    cyclicWeakSignChanges (-v) ≤ 2 ↔ cyclicWeakSignChanges v ≤ 2 := by
  have h1 := even_cyclicWeakSignChanges (-v)
  have h2 := even_cyclicWeakSignChanges v
  have h4 := four_le_cyclicWeakSignChanges_neg_iff v
  obtain ⟨m₁, hm₁⟩ := h1
  obtain ⟨m₂, hm₂⟩ := h2
  omega

private lemma cyclicWeakSignChanges_cyclicForwardDiff_le_two_of_isCyclicUnimodal {n : ℕ}
    {v : Fin n → R} (hv : IsCyclicUnimodal v) :
    cyclicWeakSignChanges (cyclicForwardDiff v) ≤ 2 := by
  rcases le_or_gt n 3 with hn3 | hn4
  · exact cyclicWeakSignChanges_le_two_of_le_three hn3 _
  · rcases hv with rfl | ⟨k, m, hinc, hdec⟩
    · omega
    · let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
      have hdiff_eq : cyclicWeakSignChanges (cyclicForwardDiff v) =
          cyclicWeakSignChanges (cyclicForwardDiff u) := by
        change _ = cyclicWeakSignChanges (cyclicForwardDiff (v ∘ ⇑(finRotate n ^ k.val)))
        rw [cyclicForwardDiff_comp_finRotate_pow, cyclicWeakSignChanges_comp_finRotate_pow]
      rw [hdiff_eq]
      have hev := even_cyclicWeakSignChanges (cyclicForwardDiff u)
      by_contra hgt
      have h4 : 4 ≤ cyclicWeakSignChanges (cyclicForwardDiff u) := by
        obtain ⟨t, ht⟩ := hev; omega
      obtain ⟨i₀, i₁, i₂, i₃, θ, h01, h12, h23, s0, s1, s2, s3⟩ :=
        (four_le_cyclicWeakSignChanges_iff _).mp h4
      have hi₂_lt : i₂.val + 1 < n := by
        have hlt : i₂.val < i₃.val := h23
        have h3 : i₃.val < n := i₃.isLt
        omega
      have hi₁_lt : i₁.val + 1 < n := by
        have hlt : i₁.val < i₂.val := h12; omega
      have hnonneg : ∀ {j : Fin n}, j < m → 0 ≤ cyclicForwardDiff u j := fun {j} hj ↦ by
        rw [cyclicForwardDiff_apply, sub_nonneg]
        have hjlt : j.val + 1 < n := by have : j.val < m.val := hj; omega
        have hrot : finRotate n j = ⟨j.val + 1, hjlt⟩ := by
          ext; rw [Fin.coe_finRotate_of_add_one_lt hjlt]
        rw [hrot]
        exact hinc j ⟨j.val + 1, hjlt⟩ (by change j.val ≤ j.val + 1; omega)
          (by change j.val + 1 ≤ m.val; exact hj)
      have hnonpos : ∀ {j : Fin n}, j.val + 1 < n → m ≤ j → cyclicForwardDiff u j ≤ 0 :=
        fun {j} hjlt hmj ↦ by
          rw [cyclicForwardDiff_apply, sub_nonpos]
          have hrot : finRotate n j = ⟨j.val + 1, hjlt⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt hjlt]
          rw [hrot]
          exact hdec j ⟨j.val + 1, hjlt⟩ hmj (by change j.val ≤ j.val + 1; omega)
      rcases Int.units_eq_one_or θ with rfl | rfl
      · have hpos₂ : 0 < cyclicForwardDiff u i₂ :=
          sign_eq_one_iff.mp (by simpa using s2)
        have hneg₁ : cyclicForwardDiff u i₁ < 0 :=
          sign_eq_neg_one_iff.mp (by simpa using s1)
        have hmi₁ : m ≤ i₁ := by
          by_contra hlt
          exact not_le_of_gt hneg₁ (hnonneg (lt_of_not_ge hlt))
        have hle₂ : cyclicForwardDiff u i₂ ≤ 0 :=
          hnonpos hi₂_lt (le_trans hmi₁ h12.le)
        exact not_le_of_gt hpos₂ hle₂
      · have hneg₀ : cyclicForwardDiff u i₀ < 0 :=
          sign_eq_neg_one_iff.mp (by simpa using s0)
        have hpos₁ : 0 < cyclicForwardDiff u i₁ :=
          sign_eq_one_iff.mp (by simpa using s1)
        have hmi₀ : m ≤ i₀ := by
          by_contra hlt
          exact not_le_of_gt hneg₀ (hnonneg (lt_of_not_ge hlt))
        have hle₁ : cyclicForwardDiff u i₁ ≤ 0 :=
          hnonpos hi₁_lt (le_trans hmi₀ h01.le)
        exact not_le_of_gt hpos₁ hle₁

private lemma isCyclicUnimodal_of_cyclicWeakSignChanges_cyclicForwardDiff_le_two {n : ℕ}
    {v : Fin n → R} (hv : cyclicWeakSignChanges (cyclicForwardDiff v) ≤ 2) :
    IsCyclicUnimodal v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  · let d : Fin n → R := cyclicForwardDiff v
    by_cases hall0 : ∀ j : Fin n, d j = 0
    · have hconst : ∀ j : Fin n, v j = v ⟨0, hn⟩ := by
        intro j
        have hstep : ∀ (t : ℕ) (ht : t < n), v ⟨t, ht⟩ = v ⟨0, hn⟩ := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro ht
            have ht0 : t < n := by omega
            have hdt := hall0 ⟨t, ht0⟩
            have hrot : finRotate n ⟨t, ht0⟩ = ⟨t + 1, ht⟩ := by
              ext; rw [Fin.coe_finRotate_of_add_one_lt ht]
            rw [show d ⟨t, ht0⟩ = v (finRotate n ⟨t, ht0⟩) - v ⟨t, ht0⟩ from rfl, hrot,
              sub_eq_zero] at hdt
            exact hdt.trans (ih ht0)
        exact hstep j.val j.isLt
      exact Or.inr ⟨⟨0, hn⟩, ⟨0, hn⟩, fun i j _ _ ↦ by simp [hconst],
        fun i j _ _ ↦ by simp [hconst]⟩
    · have hex_neg : ∃ k₀ : Fin n, d k₀ < 0 := by
        by_contra hno
        push Not at hno
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, d j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hall0 h
        have hpos₀ : 0 < d j₀ := lt_of_le_of_ne (hno j₀) hj₀.symm
        have hsum_pos : 0 < ∑ j : Fin n, d j :=
          Finset.sum_pos' (fun j _ ↦ hno j) ⟨j₀, Finset.mem_univ j₀, hpos₀⟩
        have hsum0 : ∑ j : Fin n, d j = 0 := sum_cyclicForwardDiff v
        exact hsum_pos.ne' hsum0
      obtain ⟨k₀, hk₀⟩ := hex_neg
      let v₁ : Fin n → R := v ∘ ⇑(finRotate n ^ k₀.val)
      let d₁ : Fin n → R := cyclicForwardDiff v₁
      have hd₁_0 : d₁ ⟨0, hn⟩ < 0 := by
        have hrot0 : (finRotate n ^ k₀.val) ⟨0, hn⟩ = k₀ := by
          ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k₀.isLt]
        have hdeq : d₁ = d ∘ ⇑(finRotate n ^ k₀.val) :=
          cyclicForwardDiff_comp_finRotate_pow v k₀.val
        simpa [hdeq, hrot0] using hk₀
      have hex_pos : ∃ j₁ : Fin n, 0 < d₁ j₁ := by
        by_contra hno
        push Not at hno
        have hsum_neg : ∑ j : Fin n, d₁ j < 0 :=
          Finset.sum_neg' (fun j _ ↦ hno j) ⟨⟨0, hn⟩, Finset.mem_univ _, hd₁_0⟩
        exact hsum_neg.ne (sum_cyclicForwardDiff v₁)
      let P : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < d₁ j
      have hP : P.Nonempty :=
        let ⟨j₁, hj₁⟩ := hex_pos; ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
      let k₁ : Fin n := P.min' hP
      have hk₁_pos : 0 < d₁ k₁ := (Finset.mem_filter.mp (P.min'_mem hP)).2
      have hk₁_gt0 : 0 < k₁.val := by
        by_contra h0
        have hk0 : k₁ = ⟨0, hn⟩ := Fin.ext (by simp; omega)
        rw [hk0] at hk₁_pos
        exact not_lt_of_gt hd₁_0 hk₁_pos
      let k₂ : Fin n := ⟨(k₀.val + k₁.val) % n, Nat.mod_lt _ hn⟩
      let u : Fin n → R := v ∘ ⇑(finRotate n ^ k₂.val)
      let d₂ : Fin n → R := cyclicForwardDiff u
      have hu_eq : u = v₁ ∘ ⇑(finRotate n ^ k₁.val) := by
        ext i
        simp only [u, v₁, Function.comp_apply]
        congr 1
        change (finRotate n ^ k₂.val) i = (finRotate n ^ k₀.val * finRotate n ^ k₁.val) i
        rw [finRotate_pow_add_mod]
      have hd₂_eq : d₂ = d₁ ∘ ⇑(finRotate n ^ k₁.val) := by
        change cyclicForwardDiff u = _
        rw [hu_eq, cyclicForwardDiff_comp_finRotate_pow]
      have hd₂_sc : cyclicWeakSignChanges d₂ ≤ 2 := by
        rw [hd₂_eq, cyclicWeakSignChanges_comp_finRotate_pow]
        change cyclicWeakSignChanges (cyclicForwardDiff (v ∘ ⇑(finRotate n ^ k₀.val))) ≤ 2
        rw [cyclicForwardDiff_comp_finRotate_pow, cyclicWeakSignChanges_comp_finRotate_pow]
        exact hv
      have hd₂_0 : 0 < d₂ ⟨0, hn⟩ := by
        have hrot0 : (finRotate n ^ k₁.val) ⟨0, hn⟩ = k₁ := by
          ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k₁.isLt]
        simpa [hd₂_eq, hrot0] using hk₁_pos
      let q₀ : Fin n := ⟨n - k₁.val, by omega⟩
      have hq₀_val : q₀.val = n - k₁.val := rfl
      have hq₀_neg : d₂ q₀ < 0 := by
        have hrotq : (finRotate n ^ k₁.val) q₀ = ⟨0, hn⟩ := by
          ext; simp [Fin.coe_finRotate_pow, hq₀_val, Nat.sub_add_cancel k₁.isLt.le]
        simpa [hd₂_eq, hrotq] using hd₁_0
      have hd₂_tail : ∀ j : Fin n, q₀ ≤ j → d₂ j ≤ 0 := fun j hqj ↦ by
        have hj_val : q₀.val ≤ j.val := hqj
        have hj_lt : j.val < n := j.isLt
        have hrot_j : (finRotate n ^ k₁.val) j = ⟨j.val - q₀.val, by omega⟩ := by
          ext; simp only [Fin.coe_finRotate_pow]
          rw [show j.val + k₁.val = (j.val - q₀.val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hd₂_eq, Function.comp_apply, hrot_j]
        by_contra hpos
        push Not at hpos
        have hmem : ⟨j.val - q₀.val, by omega⟩ ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have hle := P.min'_le _ hmem
        change k₁.val ≤ j.val - q₀.val at hle
        omega
      let N : Finset (Fin n) := Finset.univ.filter fun j ↦ d₂ j < 0
      have hN : N.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀_neg⟩⟩
      let m : Fin n := N.min' hN
      have hm_neg : d₂ m < 0 := (Finset.mem_filter.mp (N.min'_mem hN)).2
      have hm_gt0 : 0 < m.val := by
        by_contra h0
        have hm0 : m = ⟨0, hn⟩ := Fin.ext (by simp; omega)
        rw [hm0] at hm_neg
        exact not_lt_of_gt hd₂_0 hm_neg
      have hm_le_q₀ : m ≤ q₀ := N.min'_le q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀_neg⟩)
      have hmono_pre : ∀ i j : Fin n, i ≤ j → j ≤ m → u i ≤ u j := by
        have hstep : ∀ t (ht : t + 1 ≤ m.val), u ⟨t, by omega⟩ ≤ u ⟨t + 1, by omega⟩ := by
          intro t ht
          have hm_lt : m.val < n := m.isLt
          have hnot : ⟨t, by omega⟩ ∉ N := fun hmem ↦ by
            have := N.min'_le _ hmem
            change m.val ≤ t at this; omega
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have ht1_n : t + 1 < n := by omega
          have hrot : finRotate n ⟨t, by omega⟩ = ⟨t + 1, ht1_n⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt (by simpa using ht1_n)]
          have hdt : d₂ ⟨t, by omega⟩ = u ⟨t + 1, ht1_n⟩ - u ⟨t, by omega⟩ := by
            rw [← hrot]; rfl
          exact sub_nonneg.mp (hdt ▸ hnot)
        intro i j hij hjm
        have hind : ∀ k : ℕ, (hk : i.val + k ≤ m.val) →
            u i ≤ u ⟨i.val + k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            refine (ih (by omega)).trans (hstep (i.val + k) hk)
        have hij' : i.val ≤ j.val := hij
        have hjm' : j.val ≤ m.val := hjm
        have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := by
          ext; simp; omega
        simpa [heq] using hind (j.val - i.val) (by omega)
      have hanti_post : ∀ i j : Fin n, m ≤ i → i ≤ j → u j ≤ u i := by
        have hle0 : ∀ t : Fin n, m ≤ t → t.val + 1 < n → d₂ t ≤ 0 := fun t hmt ht1 ↦ by
          rcases le_or_gt q₀ t with hqt | htq
          · exact hd₂_tail t hqt
          · rcases eq_or_lt_of_le hmt with rfl | hmlt
            · exact hm_neg.le
            · by_contra hpos
              push Not at hpos
              have h4 : 4 ≤ cyclicWeakSignChanges d₂ :=
                (four_le_cyclicWeakSignChanges_iff d₂).mpr
                  ⟨⟨0, hn⟩, m, t, q₀, 1, hm_gt0, hmlt, htq,
                    by simpa using sign_eq_one_iff.mpr hd₂_0,
                    by simpa using sign_eq_neg_one_iff.mpr hm_neg,
                    by simpa using sign_eq_one_iff.mpr hpos,
                    by simpa using sign_eq_neg_one_iff.mpr hq₀_neg⟩
              omega
        have hstep : ∀ t (ht1 : t + 1 < n) (hmt : m.val ≤ t),
            u ⟨t + 1, ht1⟩ ≤ u ⟨t, by omega⟩ := fun t ht1 hmt ↦ by
          have hle := hle0 ⟨t, by omega⟩ (by change m.val ≤ t; exact hmt) ht1
          have hrot : finRotate n ⟨t, by omega⟩ = ⟨t + 1, ht1⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt ht1]
          have hdt : d₂ ⟨t, by omega⟩ = u ⟨t + 1, ht1⟩ - u ⟨t, by omega⟩ := by
            rw [← hrot]; rfl
          exact sub_nonpos.mp (hdt ▸ hle)
        intro i j hmi hij
        have hind : ∀ k : ℕ, (hk : i.val + k < n) →
            u ⟨i.val + k, hk⟩ ≤ u i := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            refine (hstep (i.val + k) hk (by have : m.val ≤ i.val := hmi; omega)).trans
              (ih (by omega))
        have hij' : i.val ≤ j.val := hij
        have hj' : j.val < n := j.isLt
        have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := by
          ext; simp; omega
        simpa [heq] using hind (j.val - i.val) (by omega)
      exact Or.inr ⟨k₂, m, hmono_pre, hanti_post⟩

/-- A vector `v : Fin n → R` is cyclically unimodal iff its cyclic forward difference satisfies
`cyclicWeakSignChanges (cyclicForwardDiff v) ≤ 2`. -/
theorem cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal {n : ℕ}
    (v : Fin n → R) :
    cyclicWeakSignChanges (cyclicForwardDiff v) ≤ 2 ↔ IsCyclicUnimodal v :=
  ⟨isCyclicUnimodal_of_cyclicWeakSignChanges_cyclicForwardDiff_le_two,
    cyclicWeakSignChanges_cyclicForwardDiff_le_two_of_isCyclicUnimodal⟩

/-- Cyclic unimodality is preserved under negation. -/
theorem IsCyclicUnimodal.neg {n : ℕ} {v : Fin n → R} (hv : IsCyclicUnimodal v) :
    IsCyclicUnimodal (-v) := by
  rw [← cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal] at hv ⊢
  rw [cyclicForwardDiff_neg, cyclicWeakSignChanges_le_two_neg_iff]
  exact hv

end ForwardDiffCharacterization

/-! ### 3. Variation Bounds and Adjacent-Sum Differences -/

section UnimodalSignBounds

/-- Every cyclically unimodal vector has at most `2` cyclic weak sign variations. -/
theorem IsCyclicUnimodal.cyclicWeakSignChanges_le_two {n : ℕ} {R : Type*} [Zero R]
    [LinearOrder R] {v : Fin n → R} (hv : IsCyclicUnimodal v) :
    cyclicWeakSignChanges v ≤ 2 := by
  rcases hv with rfl | ⟨k, m, hinc, hdec⟩
  · simp [cyclicWeakSignChanges_of_n_eq_zero]
  · let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
    rw [← cyclicWeakSignChanges_comp_finRotate_pow v k.val]
    change cyclicWeakSignChanges u ≤ 2
    have hev := even_cyclicWeakSignChanges u
    by_contra hgt
    have h4 : 4 ≤ cyclicWeakSignChanges u := by obtain ⟨t, ht⟩ := hev; omega
    obtain ⟨i₀, i₁, i₂, i₃, θ, h01, h12, h23, s0, s1, s2, s3⟩ :=
      (four_le_cyclicWeakSignChanges_iff u).mp h4
    rcases Int.units_eq_one_or θ with rfl | rfl
    · have hp₀ : 0 < u i₀ := sign_eq_one_iff.mp (by simpa using s0)
      have hn₁ : u i₁ < 0 := sign_eq_neg_one_iff.mp (by simpa using s1)
      have hp₂ : 0 < u i₂ := sign_eq_one_iff.mp (by simpa using s2)
      rcases le_or_gt i₁ m with h1m | hm1
      · exact not_lt_of_ge (hinc i₀ i₁ h01.le h1m) (hn₁.trans hp₀)
      · exact not_lt_of_ge (hdec i₁ i₂ hm1.le h12.le) (hn₁.trans hp₂)
    · have hp₁ : 0 < u i₁ := sign_eq_one_iff.mp (by simpa using s1)
      have hn₂ : u i₂ < 0 := sign_eq_neg_one_iff.mp (by simpa using s2)
      have hp₃ : 0 < u i₃ := sign_eq_one_iff.mp (by simpa using s3)
      rcases le_or_gt i₂ m with h2m | hm2
      · exact not_lt_of_ge (hinc i₁ i₂ h12.le h2m) (hn₂.trans hp₁)
      · exact not_lt_of_ge (hdec i₂ i₃ hm2.le h23.le) (hn₂.trans hp₃)

/-- For any cyclically unimodal vector `v : Fin n → R`, shift `r : ℕ`, and adjacency offsets
`d₁, d₂ ≤ 1`, the difference of adjacent sums
`i ↦ (v i + v ((finRotate n ^ d₁) i)) - (v ((finRotate n ^ r) i) + v ((finRotate n ^ (r + d₂)) i))`
has at most `2` cyclic weak sign variations. -/
theorem IsCyclicUnimodal.cyclicWeakSignChanges_adjSum_sub_le_two {n : ℕ} {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {v : Fin n → R}
    (hv : IsCyclicUnimodal v) (r : ℕ) {d₁ d₂ : ℕ} (hd₁ : d₁ ≤ 1) (hd₂ : d₂ ≤ 1) :
    cyclicWeakSignChanges (fun i : Fin n ↦
      (v i + v ((finRotate n ^ d₁) i)) -
        (v ((finRotate n ^ r) i) + v ((finRotate n ^ (r + d₂)) i))) ≤ 2 := by
  rcases le_or_gt n 3 with hn3 | hn4
  · exact cyclicWeakSignChanges_le_two_of_le_three hn3 _
  · have hn : 0 < n := by omega
    obtain ⟨k, m, hinc, hdec, h0last⟩ := hv.exists_canonical_shift hn
    let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
    let r' : ℕ := r % n
    have hr_lt : r' < n := Nat.mod_lt r hn
    let z : Fin n → R := fun i ↦
      (u i + u ((finRotate n ^ d₁) i)) -
        (u ((finRotate n ^ r') i) + u ((finRotate n ^ (r' + d₂)) i))
    have hz_eq : (fun i : Fin n ↦
        (v i + v ((finRotate n ^ d₁) i)) -
          (v ((finRotate n ^ r) i) + v ((finRotate n ^ (r + d₂)) i))) ∘
        ⇑(finRotate n ^ k.val) = z := by
      ext i
      simp only [z, u, Function.comp_apply]
      have hcomm : ∀ s (i : Fin n),
          (finRotate n ^ s) ((finRotate n ^ k.val) i) =
            (finRotate n ^ k.val) ((finRotate n ^ (s % n)) i) := fun s i ↦ by
        change (finRotate n ^ s * finRotate n ^ k.val) i =
          (finRotate n ^ k.val * finRotate n ^ (s % n)) i
        rw [finRotate_pow_add_mod, finRotate_pow_add_mod]
        congr 2
        rw [Nat.add_comm s k.val, ← Nat.add_mod_mod]
      rw [hcomm d₁ i, hcomm r i, hcomm (r + d₂) i]
      rw [Nat.mod_eq_of_lt (by omega : d₁ < n)]
      change _ = v ((finRotate n ^ k.val) i) + v ((finRotate n ^ k.val) ((finRotate n ^ d₁) i)) -
        (v ((finRotate n ^ k.val) ((finRotate n ^ r') i)) +
          v ((finRotate n ^ k.val) ((finRotate n ^ (r' + d₂)) i)))
      have hpow2 : finRotate n ^ ((r + d₂) % n) = finRotate n ^ (r' + d₂) := by
        have hmod2 : (r + d₂) % n = (r' + d₂) % n := by
          dsimp [r']
          rw [Nat.mod_add_mod]
        rw [hmod2, ← finRotate_pow_eq_mod]
      rw [hpow2]
    rw [← cyclicWeakSignChanges_comp_finRotate_pow _ k.val, hz_eq]
    rcases Nat.eq_zero_or_pos r' with hr0 | hr_pos
    · have hdz : z = fun i ↦ u ((finRotate n ^ d₁) i) - u ((finRotate n ^ d₂) i) := by
        ext i; simp only [z, hr0, zero_add, pow_zero, Equiv.Perm.one_apply]
        abel
      rw [hdz]
      rcases le_or_gt d₁ 0 with hd10 | hd11 <;> rcases le_or_gt d₂ 0 with hd20 | hd21
      · have hd1z : d₁ = 0 := by omega
        have hd2z : d₂ = 0 := by omega
        have hz0 : (fun i ↦ u ((finRotate n ^ d₁) i) - u ((finRotate n ^ d₂) i)) = 0 := by
          ext i; simp [hd1z, hd2z]
        rw [hz0]; simp
      · have hd1z : d₁ = 0 := by omega
        have hd2o : d₂ = 1 := by omega
        have hneg : (fun i ↦ u ((finRotate n ^ 0) i) - u ((finRotate n ^ 1) i)) =
            -cyclicForwardDiff u := by
          ext i; simp [cyclicForwardDiff_apply]
        rw [hd1z, hd2o, hneg, cyclicWeakSignChanges_le_two_neg_iff]
        exact cyclicWeakSignChanges_cyclicForwardDiff_le_two_of_isCyclicUnimodal
          ((isCyclicUnimodal_comp_finRotate_pow v k.val).mpr hv)
      · have hd1o : d₁ = 1 := by omega
        have hd2z : d₂ = 0 := by omega
        have hpos : (fun i ↦ u ((finRotate n ^ 1) i) - u ((finRotate n ^ 0) i)) =
            cyclicForwardDiff u := by
          ext i; simp [cyclicForwardDiff_apply]
        rw [hd1o, hd2z, hpos]
        exact cyclicWeakSignChanges_cyclicForwardDiff_le_two_of_isCyclicUnimodal
          ((isCyclicUnimodal_comp_finRotate_pow v k.val).mpr hv)
      · have hd1o : d₁ = 1 := by omega
        have hd2o : d₂ = 1 := by omega
        have hz0 : (fun i ↦ u ((finRotate n ^ d₁) i) - u ((finRotate n ^ d₂) i)) = 0 := by
          ext i; simp [hd1o, hd2o]
        rw [hz0]; simp
    · have h0last' : u ⟨0, hn⟩ ≤ u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := h0last
      let P_fn : Fin n → R := fun i ↦ u i + u ((finRotate n ^ d₁) i)
      let M_fn : Fin n → R := fun i ↦ u ((finRotate n ^ r') i) + u ((finRotate n ^ (r' + d₂)) i)
      have hz_pm : ∀ i, z i = P_fn i - M_fn i := fun _ ↦ rfl
      have hrot_d₁ : ∀ {j : Fin n} (hj : j.val + d₁ < n),
          (finRotate n ^ d₁) j = ⟨j.val + d₁, hj⟩ := fun hj ↦ by
        ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt hj]
      have hrot_step : ∀ {j : Fin n} (s : ℕ) (hs : j.val + s < n),
          (finRotate n ^ s) j = ⟨j.val + s, hs⟩ := fun s hs ↦ by
        ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt hs]
      have hno_pre : ¬ ∃ a b : Fin n, a < b ∧ b < m ∧ 0 < z a ∧ z b < 0 := by
        rintro ⟨a, b, hab, hbm, hza, hzb⟩
        have ha_lt_b : a.val < b.val := hab
        have hb_lt_m : b.val < m.val := hbm
        have hm_lt_n : m.val < n := m.isLt
        rcases le_or_gt n (b.val + r') with hbn | hbn
        · have hrb_lt : (finRotate n ^ r') b < b := by
            rw [Fin.lt_def, Fin.coe_finRotate_pow,
              show b.val + r' = (b.val + r' - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
          have h1 : u ((finRotate n ^ r') b) ≤ u b :=
            hinc _ _ hrb_lt.le hbm.le
          have hb1_lt : b.val + d₁ < n := by omega
          have hr2b_le : (finRotate n ^ (r' + d₂)) b ≤ (finRotate n ^ d₁) b := by
            rw [hrot_d₁ hb1_lt, Fin.le_def, Fin.coe_finRotate_pow,
              show b.val + (r' + d₂) = (b.val + r' + d₂ - n) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp; omega
          have hb1_le_m : (finRotate n ^ d₁) b ≤ m := by
            rw [hrot_d₁ hb1_lt]; change b.val + d₁ ≤ m.val; omega
          have h2 : u ((finRotate n ^ (r' + d₂)) b) ≤ u ((finRotate n ^ d₁) b) :=
            hinc _ _ hr2b_le hb1_le_m
          have hle : M_fn b ≤ P_fn b := add_le_add h1 h2
          exact (not_lt_of_ge (sub_nonneg.mpr hle)) hzb
        · rcases lt_or_ge (a.val + r') m.val with ham | ham
          · have hra_lt : a.val + r' < n := by omega
            have h1 : u a ≤ u ((finRotate n ^ r') a) := by
              rw [hrot_step r' hra_lt]
              exact hinc a ⟨a.val + r', hra_lt⟩ (by change a.val ≤ a.val + r'; omega)
                (by change a.val + r' ≤ m.val; omega)
            have ha1_lt : a.val + d₁ < n := by omega
            have hra2_lt : a.val + (r' + d₂) < n := by omega
            have h2 : u ((finRotate n ^ d₁) a) ≤ u ((finRotate n ^ (r' + d₂)) a) := by
              rw [hrot_d₁ ha1_lt, hrot_step (r' + d₂) hra2_lt]
              exact hinc _ _ (by change a.val + d₁ ≤ a.val + (r' + d₂); omega)
                (by change a.val + (r' + d₂) ≤ m.val; omega)
            have hle : P_fn a ≤ M_fn a := add_le_add h1 h2
            exact (not_lt_of_ge (sub_nonpos.mpr hle)) hza
          · have hP : P_fn a ≤ P_fn b := by
              have ha1_lt : a.val + d₁ < n := by omega
              have hb1_lt : b.val + d₁ < n := by omega
              have h1 : u a ≤ u b := hinc a b hab.le hbm.le
              have h2 : u ((finRotate n ^ d₁) a) ≤ u ((finRotate n ^ d₁) b) := by
                rw [hrot_d₁ ha1_lt, hrot_d₁ hb1_lt]
                exact hinc _ _ (by change a.val + d₁ ≤ b.val + d₁; omega)
                  (by change b.val + d₁ ≤ m.val; omega)
              exact add_le_add h1 h2
            have hM : M_fn b ≤ M_fn a := by
              have ha_lt : a.val + r' < n := by omega
              have h1 : u ((finRotate n ^ r') b) ≤ u ((finRotate n ^ r') a) := by
                rw [hrot_step r' ha_lt, hrot_step r' hbn]
                exact hdec _ _ ham (by change a.val + r' ≤ b.val + r'; omega)
              have ha2_lt : a.val + (r' + d₂) < n := by omega
              have h2 : u ((finRotate n ^ (r' + d₂)) b) ≤ u ((finRotate n ^ (r' + d₂)) a) := by
                rw [hrot_step (r' + d₂) ha2_lt]
                rcases lt_or_ge (b.val + (r' + d₂)) n with hbn2 | hbn2
                · rw [hrot_step (r' + d₂) hbn2]
                  exact hdec _ _ (by change m.val ≤ a.val + (r' + d₂); omega)
                    (by change a.val + (r' + d₂) ≤ b.val + (r' + d₂); omega)
                · have hwrap : (finRotate n ^ (r' + d₂)) b = ⟨0, hn⟩ := by
                    ext; simp [Fin.coe_finRotate_pow, show b.val + (r' + d₂) = n by omega]
                  rw [hwrap]
                  exact h0last'.trans (hdec _ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
                    (by change m.val ≤ a.val + (r' + d₂); omega)
                    (by change a.val + (r' + d₂) ≤ n - 1; omega))
              exact add_le_add h1 h2
            have hlt_a : M_fn a < P_fn a := sub_pos.mp (hz_pm a ▸ hza)
            have hlt_b : M_fn b < P_fn b := hM.trans_lt (hlt_a.trans_le hP)
            exact (not_lt_of_gt (sub_pos.mpr hlt_b)) hzb
      have hno_post : ¬ ∃ a b : Fin n, m ≤ a ∧ a < b ∧ z a < 0 ∧ 0 < z b := by
        rintro ⟨a, b, hma, hab, hza, hzb⟩
        have hm_le_a : m.val ≤ a.val := hma
        have ha_lt_b : a.val < b.val := hab
        have hb_lt_n : b.val < n := b.isLt
        have hnot_lt_n : ∀ {c : Fin n}, m ≤ c → c.val + r' < n → 0 ≤ z c := fun {c} hmc hcn ↦ by
          have hm_le_c : m.val ≤ c.val := hmc
          have h1 : u ((finRotate n ^ r') c) ≤ u c := by
            rw [hrot_step r' hcn]
            exact hdec c _ hmc (by change c.val ≤ c.val + r'; omega)
          have hc1_lt : c.val + d₁ < n := by omega
          have h2 : u ((finRotate n ^ (r' + d₂)) c) ≤ u ((finRotate n ^ d₁) c) := by
            rw [hrot_d₁ hc1_lt]
            rcases lt_or_ge (c.val + (r' + d₂)) n with hcn2 | hcn2
            · rw [hrot_step (r' + d₂) hcn2]
              exact hdec _ _ (by change m.val ≤ c.val + d₁; omega)
                (by change c.val + d₁ ≤ c.val + (r' + d₂); omega)
            · have hwrap : (finRotate n ^ (r' + d₂)) c = ⟨0, hn⟩ := by
                ext; simp [Fin.coe_finRotate_pow, show c.val + (r' + d₂) = n by omega]
              rw [hwrap]
              exact h0last'.trans (hdec _ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
                (by change m.val ≤ c.val + d₁; omega) (by change c.val + d₁ ≤ n - 1; omega))
          exact sub_nonneg.mpr (add_le_add h1 h2)
        rcases lt_or_ge (a.val + r') n with han | han
        · exact (not_lt_of_ge (hnot_lt_n hma han)) hza
        · have hbn : n ≤ b.val + r' := by omega
          have hnot_post_rot : ∀ {c : Fin n}, m ≤ c → n ≤ c.val + r' →
              m ≤ (finRotate n ^ r') c → z c ≤ 0 := fun {c} hmc hcn hmrc ↦ by
            have hc_lt_n : c.val < n := c.isLt
            have hmrc_val : m.val ≤ c.val + r' - n := by
              have hval : m.val ≤ ((finRotate n ^ r') c).val := hmrc
              rw [Fin.coe_finRotate_pow, show c.val + r' = (c.val + r' - n) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              exact hval
            have hrc_lt : (finRotate n ^ r') c < c := by
              rw [Fin.lt_def, Fin.coe_finRotate_pow,
                show c.val + r' = (c.val + r' - n) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
              omega
            have h1 : u c ≤ u ((finRotate n ^ r') c) := hdec _ c hmrc hrc_lt.le
            have hrc2_lt_n : c.val + r' - n + d₂ < n := by omega
            have hrc2_eq : (finRotate n ^ (r' + d₂)) c = ⟨c.val + r' - n + d₂, hrc2_lt_n⟩ := by
              ext; simp only [Fin.coe_finRotate_pow]
              rw [show c.val + (r' + d₂) = (c.val + r' - n + d₂) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hrc2_lt_n]
            have h2 : u ((finRotate n ^ d₁) c) ≤ u ((finRotate n ^ (r' + d₂)) c) := by
              rw [hrc2_eq]
              rcases lt_or_ge (c.val + d₁) n with hc1 | hc1
              · rw [hrot_d₁ hc1]
                exact hdec _ _ (by change m.val ≤ c.val + r' - n + d₂; omega)
                  (by change c.val + r' - n + d₂ ≤ c.val + d₁; omega)
              · have hwrap : (finRotate n ^ d₁) c = ⟨0, hn⟩ := by
                  ext; simp [Fin.coe_finRotate_pow, show c.val + d₁ = n by omega]
                rw [hwrap]
                exact h0last'.trans (hdec _ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
                  (by change m.val ≤ c.val + r' - n + d₂; omega)
                  (by change c.val + r' - n + d₂ ≤ n - 1; omega))
            exact sub_nonpos.mpr (add_le_add h1 h2)
          rcases le_or_gt m ((finRotate n ^ r') b) with hmrb | hmrb
          · exact (not_lt_of_ge (hnot_post_rot (hma.trans hab.le) hbn hmrb)) hzb
          · have hmrb_val : b.val + r' - n < m.val := by
              have hval : ((finRotate n ^ r') b).val < m.val := hmrb
              rw [Fin.coe_finRotate_pow, show b.val + r' = (b.val + r' - n) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              exact hval
            have hP : P_fn b ≤ P_fn a := by
              have h1 : u b ≤ u a := hdec a b hma hab.le
              have ha1_lt : a.val + d₁ < n := by omega
              have h2 : u ((finRotate n ^ d₁) b) ≤ u ((finRotate n ^ d₁) a) := by
                rw [hrot_d₁ ha1_lt]
                rcases lt_or_ge (b.val + d₁) n with hb1 | hb1
                · rw [hrot_d₁ hb1]
                  exact hdec _ _ (by change m.val ≤ a.val + d₁; omega)
                    (by change a.val + d₁ ≤ b.val + d₁; omega)
                · have hwrap : (finRotate n ^ d₁) b = ⟨0, hn⟩ := by
                    ext; simp [Fin.coe_finRotate_pow, show b.val + d₁ = n by omega]
                  rw [hwrap]
                  exact h0last'.trans (hdec _ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
                    (by change m.val ≤ a.val + d₁; omega) (by change a.val + d₁ ≤ n - 1; omega))
              exact add_le_add h1 h2
            have hM : M_fn a ≤ M_fn b := by
              have h1 : u ((finRotate n ^ r') a) ≤ u ((finRotate n ^ r') b) := by
                have hlt : (finRotate n ^ r') a < (finRotate n ^ r') b := by
                  rw [Fin.lt_def, Fin.coe_finRotate_pow, Fin.coe_finRotate_pow,
                    show a.val + r' = (a.val + r' - n) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega),
                    show b.val + r' = (b.val + r' - n) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                  omega
                exact hinc _ _ hlt.le hmrb.le
              have h2 : u ((finRotate n ^ (r' + d₂)) a) ≤ u ((finRotate n ^ (r' + d₂)) b) := by
                have ha2_lt : a.val + r' - n + d₂ < n := by omega
                have hb2_lt : b.val + r' - n + d₂ < n := by omega
                have ha2_eq : (finRotate n ^ (r' + d₂)) a = ⟨a.val + r' - n + d₂, ha2_lt⟩ := by
                  ext; simp only [Fin.coe_finRotate_pow]
                  rw [show a.val + (r' + d₂) = (a.val + r' - n + d₂) + n by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt ha2_lt]
                have hb2_eq : (finRotate n ^ (r' + d₂)) b = ⟨b.val + r' - n + d₂, hb2_lt⟩ := by
                  ext; simp only [Fin.coe_finRotate_pow]
                  rw [show b.val + (r' + d₂) = (b.val + r' - n + d₂) + n by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hb2_lt]
                rw [ha2_eq, hb2_eq]
                exact hinc _ _ (by change a.val + r' - n + d₂ ≤ b.val + r' - n + d₂; omega)
                  (by change b.val + r' - n + d₂ ≤ m.val; omega)
              exact add_le_add h1 h2
            have hlt_a : P_fn a < M_fn a := sub_neg.mp (hz_pm a ▸ hza)
            have hlt_b : P_fn b < M_fn b := hP.trans_lt (hlt_a.trans_le hM)
            exact (not_lt_of_gt (sub_neg.mpr hlt_b)) hzb
      have hev := even_cyclicWeakSignChanges z
      by_contra hgt
      have h4 : 4 ≤ cyclicWeakSignChanges z := by obtain ⟨t, ht⟩ := hev; omega
      obtain ⟨i₀, i₁, i₂, i₃, θ, h01, h12, h23, s0, s1, s2, s3⟩ :=
        (four_le_cyclicWeakSignChanges_iff z).mp h4
      rcases Int.units_eq_one_or θ with rfl | rfl
      · have hp₀ : 0 < z i₀ := sign_eq_one_iff.mp (by simpa using s0)
        have hn₁ : z i₁ < 0 := sign_eq_neg_one_iff.mp (by simpa using s1)
        have hp₂ : 0 < z i₂ := sign_eq_one_iff.mp (by simpa using s2)
        rcases lt_or_ge i₁ m with h1m | hm1
        · exact hno_pre ⟨i₀, i₁, h01, h1m, hp₀, hn₁⟩
        · exact hno_post ⟨i₁, i₂, hm1, h12, hn₁, hp₂⟩
      · have hp₁ : 0 < z i₁ := sign_eq_one_iff.mp (by simpa using s1)
        have hn₂ : z i₂ < 0 := sign_eq_neg_one_iff.mp (by simpa using s2)
        have hp₃ : 0 < z i₃ := sign_eq_one_iff.mp (by simpa using s3)
        rcases lt_or_ge i₂ m with h2m | hm2
        · exact hno_pre ⟨i₁, i₂, h12, h2m, hp₁, hn₂⟩
        · exact hno_post ⟨i₂, i₃, hm2, h23, hn₂, hp₃⟩

end UnimodalSignBounds

/-! ### 4. Adjacent-Zero Criterion and Sign-Pattern Classifications -/

section SignPatternClassifications
variable {R : Type*} [Zero R] [LinearOrder R]

/-- If a cyclically unimodal vector `v : Fin n → R` has `2 < cyclicStrongSignChanges v`, then `v`
has two cyclically adjacent zero entries. -/
theorem IsCyclicUnimodal.exists_adj_eq_zero_of_two_lt_cyclicStrongSignChanges {n : ℕ}
    {v : Fin n → R} (hv : IsCyclicUnimodal v) (hgt : 2 < cyclicStrongSignChanges v) :
    ∃ j : Fin n, v j = 0 ∧ v (finRotate n j) = 0 := by
  have hn4 : 4 ≤ n := by
    by_contra hle
    exact not_le_of_gt hgt (cyclicStrongSignChanges_le_two_of_le_three (by omega) v)
  rcases hv with rfl | ⟨k, m, hinc, hdec⟩
  · omega
  · let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
    have hgt_u : 2 < cyclicStrongSignChanges u := by
      simpa [u, cyclicStrongSignChanges_comp_finRotate_pow] using hgt
    have hev := even_cyclicStrongSignChanges u
    have h4 : 4 ≤ cyclicStrongSignChanges u := by obtain ⟨t, ht⟩ := hev; omega
    obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges u
    rw [← hmax] at h4
    obtain ⟨i₀, i₁, i₂, i₃, θ, h01, h12, h23, s0, s1, s2, s3⟩ :=
      (four_le_cyclicWeakSignChanges_iff (fun i ↦ (s i : ℤ))).mp h4
    have hpos_imp : ∀ i, s i = 1 → 0 ≤ u i := fun i hsi ↦ by
      by_contra hneg
      push Not at hneg
      have hne : u i ≠ 0 := ne_of_lt hneg
      have hcmp := hs i hne
      rw [hsi, sign_eq_neg_one_iff.mpr hneg] at hcmp
      exact absurd hcmp (by decide)
    have hneg_imp : ∀ i, s i = -1 → u i ≤ 0 := fun i hsi ↦ by
      by_contra hpos
      push Not at hpos
      have hne : u i ≠ 0 := ne_of_gt hpos
      have hcmp := hs i hne
      rw [hsi, sign_eq_one_iff.mpr hpos] at hcmp
      exact absurd hcmp (by decide)
    have hzero_triple : ∀ a b c : Fin n, a < b → b < c → 0 ≤ u a → u b ≤ 0 → 0 ≤ u c →
        ∃ t : Fin n, u t = 0 ∧ u (finRotate n t) = 0 := by
      intro a b c hab hbc hua hub huc
      have ha_lt_b : a.val < b.val := hab
      have hb_lt_c : b.val < c.val := hbc
      have hc_lt_n : c.val < n := c.isLt
      rcases le_or_gt b m with hbm | hmb
      · have ha0 : u a = 0 := le_antisymm ((hinc a b hab.le hbm).trans hub) hua
        have hlt_n : a.val + 1 < n := by omega
        let a1 : Fin n := ⟨a.val + 1, hlt_n⟩
        have hrot : finRotate n a = a1 := by
          ext; rw [Fin.coe_finRotate_of_add_one_lt hlt_n]
        have ha1 : u a1 = 0 := le_antisymm
          ((hinc a1 b (by change a.val + 1 ≤ b.val; omega) hbm).trans hub)
          (hua.trans (hinc a a1 (by change a.val ≤ a.val + 1; omega)
            (le_trans (by change a1.val ≤ b.val; exact Nat.succ_le_of_lt ha_lt_b) hbm)))
        exact ⟨a, ha0, hrot ▸ ha1⟩
      · have hb0 : u b = 0 := le_antisymm hub (huc.trans (hdec b c hmb.le hbc.le))
        have hlt_n : b.val + 1 < n := by omega
        let b1 : Fin n := ⟨b.val + 1, hlt_n⟩
        have hrot : finRotate n b = b1 := by
          ext; rw [Fin.coe_finRotate_of_add_one_lt hlt_n]
        have hb1 : u b1 = 0 := le_antisymm
          ((hdec b b1 hmb.le (by change b.val ≤ b.val + 1; omega)).trans hub)
          (huc.trans (hdec b1 c (by have : m.val < b.val := hmb; change m.val ≤ b.val + 1; omega)
            (by change b.val + 1 ≤ c.val; omega)))
        exact ⟨b, hb0, hrot ▸ hb1⟩
    obtain ⟨t, ht0, ht1⟩ : ∃ t : Fin n, u t = 0 ∧ u (finRotate n t) = 0 := by
      rcases Int.units_eq_one_or θ with rfl | rfl
      · have hs0 : s i₀ = 1 := by
          rcases Int.units_eq_one_or (s i₀) with h | h <;> [exact h; simp_all]
        have hs1 : s i₁ = -1 := by
          rcases Int.units_eq_one_or (s i₁) with h | h <;> [simp_all; exact h]
        have hs2 : s i₂ = 1 := by
          rcases Int.units_eq_one_or (s i₂) with h | h <;> [exact h; simp_all]
        exact hzero_triple i₀ i₁ i₂ h01 h12 (hpos_imp i₀ hs0) (hneg_imp i₁ hs1) (hpos_imp i₂ hs2)
      · have hs1 : s i₁ = 1 := by
          rcases Int.units_eq_one_or (s i₁) with h | h <;> [exact h; simp_all]
        have hs2 : s i₂ = -1 := by
          rcases Int.units_eq_one_or (s i₂) with h | h <;> [simp_all; exact h]
        have hs3 : s i₃ = 1 := by
          rcases Int.units_eq_one_or (s i₃) with h | h <;> [exact h; simp_all]
        exact hzero_triple i₁ i₂ i₃ h12 h23 (hpos_imp i₁ hs1) (hneg_imp i₂ hs2) (hpos_imp i₃ hs3)
    have hcomm : (finRotate n ^ k.val) (finRotate n t) = finRotate n ((finRotate n ^ k.val) t) :=
      DFunLike.congr_fun (Commute.pow_self (finRotate n) k.val) t
    change v ((finRotate n ^ k.val) (finRotate n t)) = 0 at ht1
    rw [hcomm] at ht1
    exact ⟨(finRotate n ^ k.val) t, ht0, ht1⟩

private lemma four_le_cyclicWeakSignChanges_of_completion_alt {n : ℕ} {v : Fin n → R}
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) (θ : ℤˣ)
    (ha : v a = 0 ∨ SignType.sign (v a) = SignType.sign (θ : ℤ))
    (hb : v b = 0 ∨ SignType.sign (v b) = -SignType.sign (θ : ℤ))
    (hc : v c = 0 ∨ SignType.sign (v c) = SignType.sign (θ : ℤ))
    (hd : v d = 0 ∨ SignType.sign (v d) = -SignType.sign (θ : ℤ)) :
    4 ≤ cyclicStrongSignChanges v := by
  classical
  let s₀ : Fin n → ℤˣ := fun i ↦
    if i = a then θ else if i = b then -θ else if i = c then θ else if i = d then -θ
    else if 0 < v i then 1 else -1
  have hs₀ : IsSignCompletion v s₀ := by
    intro i hi
    by_cases hia : i = a
    · subst hia
      rcases ha with h0 | hsg
      · exact absurd h0 hi
      · simpa [s₀] using hsg
    · by_cases hib : i = b
      · subst hib
        rcases hb with h0 | hsg
        · exact absurd h0 hi
        · simpa [s₀, hia, Units.val_neg, Left.sign_neg] using hsg
      · by_cases hic : i = c
        · subst hic
          rcases hc with h0 | hsg
          · exact absurd h0 hi
          · simpa [s₀, hia, hib] using hsg
        · by_cases hid : i = d
          · subst hid
            rcases hd with h0 | hsg
            · exact absurd h0 hi
            · simpa [s₀, hia, hib, hic, Units.val_neg, Left.sign_neg] using hsg
          · simp only [s₀, hia, hib, hic, hid, ↓reduceIte]
            rcases lt_trichotomy (v i) 0 with hlt | heq | hgt
            · simp [not_lt_of_gt hlt, sign_eq_neg_one_iff.mpr hlt]
            · exact absurd heq hi
            · simp [hgt, sign_eq_one_iff.mpr hgt]
  have h4 : 4 ≤ cyclicWeakSignChanges (fun i ↦ (s₀ i : ℤ)) :=
    (four_le_cyclicWeakSignChanges_iff (fun i ↦ (s₀ i : ℤ))).mpr
      ⟨a, b, c, d, θ, hab, hbc, hcd,
        by simp [s₀],
        by simp [s₀, hab.ne', Units.val_neg, Left.sign_neg],
        by simp [s₀, (hab.trans hbc).ne', hbc.ne'],
        by simp [s₀, (hab.trans (hbc.trans hcd)).ne', (hbc.trans hcd).ne', hcd.ne',
          Units.val_neg, Left.sign_neg]⟩
  exact h4.trans (cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion hs₀)

/-- Any vector `v : Fin n → R` with `cyclicWeakSignChanges v = 2` and
`cyclicStrongSignChanges v ≤ 2` has a cyclic rotation whose sign vector equals
`[1_p, 0_{z₁}, -1_q, 0_{z₂}]` with `1 ≤ p`, `1 ≤ q`, `z₁ ≤ 1`, `z₂ ≤ 1`, and
`p + z₁ + q + z₂ = n`. -/
theorem exists_finRotate_sign_eq_of_cyclicWeak_eq_two_of_strong_le_two
    {n : ℕ} {v : Fin n → R} (hw : cyclicWeakSignChanges v = 2)
    (hs : cyclicStrongSignChanges v ≤ 2) :
    ∃ (k : Fin n) (p q z₁ z₂ : ℕ),
      1 ≤ p ∧ 1 ≤ q ∧ z₁ ≤ 1 ∧ z₂ ≤ 1 ∧ p + z₁ + q + z₂ = n ∧
        ∀ i : Fin n, SignType.sign ((v ∘ ⇑(finRotate n ^ k.val)) i) =
          if i.val < p then 1
          else if i.val < p + z₁ then 0
          else if i.val < p + z₁ + q then -1
          else 0 := by
  obtain ⟨i₀, i₁, θ, hsg₀, hsg₁⟩ := (two_le_cyclicWeakSignChanges_iff v).mp (by omega)
  have hn : 0 < n := i₀.pos
  have hex_pos_neg : (∃ ip : Fin n, 0 < v ip) ∧ (∃ jn : Fin n, v jn < 0) := by
    rcases Int.units_eq_one_or θ with rfl | rfl
    · exact ⟨⟨i₀, sign_eq_one_iff.mp (by simpa using hsg₀)⟩,
        ⟨i₁, sign_eq_neg_one_iff.mp (by simpa using hsg₁)⟩⟩
    · exact ⟨⟨i₁, sign_eq_one_iff.mp (by simpa using hsg₁)⟩,
        ⟨i₀, sign_eq_neg_one_iff.mp (by simpa using hsg₀)⟩⟩
  obtain ⟨⟨ip, hip⟩, ⟨j_neg, hj_neg⟩⟩ := hex_pos_neg
  let w : Fin n → R := v ∘ ⇑(finRotate n ^ j_neg.val)
  have hw_0 : w ⟨0, hn⟩ < 0 := by
    have h0 : (finRotate n ^ j_neg.val) ⟨0, hn⟩ = j_neg := by
      ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt j_neg.isLt]
    simpa [w, Function.comp_apply, h0] using hj_neg
  have hex_wpos : ∃ j : Fin n, 0 < w j :=
    ⟨(finRotate n ^ j_neg.val).symm ip, by simpa [w] using hip⟩
  let P_w : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < w j
  have hP_w : P_w.Nonempty :=
    let ⟨j, hj⟩ := hex_wpos; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let k₀ : Fin n := P_w.min' hP_w
  have hk₀_pos : 0 < w k₀ := (Finset.mem_filter.mp (P_w.min'_mem hP_w)).2
  have hk₀_gt0 : 0 < k₀.val := by
    by_contra h0
    have hk0 : k₀ = ⟨0, hn⟩ := Fin.ext (by simp; omega)
    rw [hk0] at hk₀_pos
    exact not_lt_of_gt hw_0 hk₀_pos
  let k : Fin n := ⟨(j_neg.val + k₀.val) % n, Nat.mod_lt _ hn⟩
  let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
  have hu_eq : u = w ∘ ⇑(finRotate n ^ k₀.val) := by
    ext i
    simp only [u, w, Function.comp_apply]
    congr 1
    change (finRotate n ^ k.val) i = (finRotate n ^ j_neg.val * finRotate n ^ k₀.val) i
    rw [finRotate_pow_add_mod]
  have hu_w : cyclicWeakSignChanges u = 2 := by
    simpa [u, cyclicWeakSignChanges_comp_finRotate_pow] using hw
  have hu_s : cyclicStrongSignChanges u ≤ 2 := by
    simpa [u, cyclicStrongSignChanges_comp_finRotate_pow] using hs
  have hu_0 : 0 < u ⟨0, hn⟩ := by
    have h0 : (finRotate n ^ k₀.val) ⟨0, hn⟩ = k₀ := by
      ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k₀.isLt]
    simpa [hu_eq, h0] using hk₀_pos
  let q₀ : Fin n := ⟨n - k₀.val, by omega⟩
  have hq₀_val : q₀.val = n - k₀.val := rfl
  have hu_q₀ : u q₀ < 0 := by
    have hq : (finRotate n ^ k₀.val) q₀ = ⟨0, hn⟩ := by
      ext; simp [Fin.coe_finRotate_pow, hq₀_val, Nat.sub_add_cancel k₀.isLt.le]
    simpa [hu_eq, hq] using hw_0
  have hu_tail_le : ∀ j : Fin n, q₀ ≤ j → u j ≤ 0 := fun j hqj ↦ by
    have hj_val : q₀.val ≤ j.val := hqj
    have hj_lt : j.val < n := j.isLt
    have hrj : (finRotate n ^ k₀.val) j = ⟨j.val - q₀.val, by omega⟩ := by
      ext; simp only [Fin.coe_finRotate_pow]
      rw [show j.val + k₀.val = (j.val - q₀.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hu_eq, Function.comp_apply, hrj]
    by_contra hpos
    push Not at hpos
    have hle := P_w.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    change k₀.val ≤ j.val - q₀.val at hle
    omega
  let Q_u : Finset (Fin n) := Finset.univ.filter fun j ↦ u j < 0
  have hQ_u : Q_u.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_q₀⟩⟩
  let a_neg : Fin n := Q_u.min' hQ_u
  have ha_neg : u a_neg < 0 := (Finset.mem_filter.mp (Q_u.min'_mem hQ_u)).2
  have ha_gt0 : 0 < a_neg.val := by
    by_contra h0
    have ha0 : a_neg = ⟨0, hn⟩ := Fin.ext (by simp; omega)
    rw [ha0] at ha_neg
    exact not_lt_of_gt hu_0 ha_neg
  have ha_le_q₀ : a_neg ≤ q₀ := Q_u.min'_le q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_q₀⟩)
  have hu_pre_ge : ∀ j : Fin n, j < a_neg → 0 ≤ u j := fun j hj ↦ by
    by_contra hlt
    push Not at hlt
    have hle := Q_u.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact not_le_of_gt hj hle
  have hu_post_le : ∀ j : Fin n, a_neg ≤ j → u j ≤ 0 := fun j haj ↦ by
    by_contra hpos
    push Not at hpos
    have hj_lt : j < q₀ := by
      by_contra hqj
      exact (not_le_of_gt hpos) (hu_tail_le j (le_of_not_gt hqj))
    have haj_lt : a_neg < j := lt_of_le_of_ne haj fun heq ↦ by
      subst heq; exact not_lt_of_gt ha_neg hpos
    have h4 : 4 ≤ cyclicWeakSignChanges u :=
      (four_le_cyclicWeakSignChanges_iff u).mpr
        ⟨⟨0, hn⟩, a_neg, j, q₀, 1, ha_gt0, haj_lt, hj_lt,
          by simpa using sign_eq_one_iff.mpr hu_0,
          by simpa using sign_eq_neg_one_iff.mpr ha_neg,
          by simpa using sign_eq_one_iff.mpr hpos,
          by simpa using sign_eq_neg_one_iff.mpr hu_q₀⟩
    omega
  let P_u : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < u j
  have hP_u : P_u.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_0⟩⟩
  let p_last : Fin n := P_u.max' hP_u
  have hp_last_pos : 0 < u p_last := (Finset.mem_filter.mp (P_u.max'_mem hP_u)).2
  have hp_last_lt_a : p_last < a_neg := by
    by_contra hle
    exact (not_lt_of_ge (hu_post_le p_last (le_of_not_gt hle))) hp_last_pos
  let q_last : Fin n := Q_u.max' hQ_u
  have hq_last_neg : u q_last < 0 := (Finset.mem_filter.mp (Q_u.max'_mem hQ_u)).2
  have ha_le_q_last : a_neg ≤ q_last :=
    Q_u.le_max' a_neg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_neg⟩)
  let p : ℕ := p_last.val + 1
  let z₁ : ℕ := a_neg.val - p
  let q : ℕ := q_last.val + 1 - a_neg.val
  let z₂ : ℕ := n - (q_last.val + 1)
  have hp_val : p = p_last.val + 1 := rfl
  have hz₁_val : z₁ = a_neg.val - p := rfl
  have hq_val : q = q_last.val + 1 - a_neg.val := rfl
  have hz₂_val : z₂ = n - (q_last.val + 1) := rfl
  have hpa_lt : p_last.val < a_neg.val := hp_last_lt_a
  have haq_le : a_neg.val ≤ q_last.val := ha_le_q_last
  have hq_lt_n : q_last.val < n := q_last.isLt
  have hp_pos_block : ∀ j : Fin n, j.val < p → 0 < u j := fun j hjp ↦ by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
    · have : j = ⟨0, hn⟩ := Fin.ext hj0; simpa [this] using hu_0
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjp) with heq | hlt
      · have : j = p_last := Fin.ext heq; simpa [this] using hp_last_pos
      · have hj_ge : 0 ≤ u j := hu_pre_ge j (by change j.val < a_neg.val; omega)
        by_contra hno
        have hj0 : u j = 0 := le_antisymm (le_of_not_gt hno) hj_ge
        have h4 : 4 ≤ cyclicStrongSignChanges u :=
          four_le_cyclicWeakSignChanges_of_completion_alt
            (a := ⟨0, hn⟩) (b := j) (c := p_last) (d := a_neg)
            hj_pos hlt hp_last_lt_a 1
            (Or.inr (by simpa using sign_eq_one_iff.mpr hu_0))
            (Or.inl hj0)
            (Or.inr (by simpa using sign_eq_one_iff.mpr hp_last_pos))
            (Or.inr (by simpa using sign_eq_neg_one_iff.mpr ha_neg))
        omega
  have hz₁_zero_block : ∀ j : Fin n, p ≤ j.val → j.val < p + z₁ → u j = 0 := fun j hpj hja ↦ by
    have hja' : j < a_neg := by change j.val < a_neg.val; omega
    have hge : 0 ≤ u j := hu_pre_ge j hja'
    have hnot_pos : ¬ (0 < u j) := fun hpos ↦ by
      have hle := P_u.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      change j.val ≤ p_last.val at hle; omega
    exact le_antisymm (le_of_not_gt hnot_pos) hge
  have hz₁_le : z₁ ≤ 1 := by
    by_contra hz
    have hp_lt_n : p < n := by omega
    have hp1_lt_n : p + 1 < n := by omega
    have hp0_eq : u ⟨p, hp_lt_n⟩ = 0 :=
      hz₁_zero_block ⟨p, hp_lt_n⟩ (le_refl p) (by change p < p + z₁; omega)
    have hp1_eq : u ⟨p + 1, hp1_lt_n⟩ = 0 :=
      hz₁_zero_block ⟨p + 1, hp1_lt_n⟩ (by change p ≤ p + 1; omega)
        (by change p + 1 < p + z₁; omega)
    have h4 : 4 ≤ cyclicStrongSignChanges u :=
      four_le_cyclicWeakSignChanges_of_completion_alt
        (a := ⟨0, hn⟩) (b := ⟨p, hp_lt_n⟩) (c := ⟨p + 1, hp1_lt_n⟩) (d := a_neg)
        (by change 0 < p; omega) (by change p < p + 1; omega) (by change p + 1 < a_neg.val; omega) 1
        (Or.inr (by simpa using sign_eq_one_iff.mpr hu_0))
        (Or.inl hp0_eq)
        (Or.inl hp1_eq)
        (Or.inr (by simpa using sign_eq_neg_one_iff.mpr ha_neg))
    omega
  have hq_neg_block : ∀ j : Fin n, p + z₁ ≤ j.val → j.val < p + z₁ + q → u j < 0 := by
    intro j haj hjq
    have haj' : a_neg ≤ j := by change a_neg.val ≤ j.val; omega
    have hjq' : j ≤ q_last := by change j.val ≤ q_last.val; omega
    rcases eq_or_lt_of_le haj' with rfl | haj_lt
    · exact ha_neg
    · rcases eq_or_lt_of_le hjq' with rfl | hjq_lt
      · exact hq_last_neg
      · have hj_le : u j ≤ 0 := hu_post_le j haj'
        by_contra hno
        have hj0 : u j = 0 := le_antisymm hj_le (le_of_not_gt hno)
        have h4 : 4 ≤ cyclicStrongSignChanges u :=
          four_le_cyclicWeakSignChanges_of_completion_alt
            (a := ⟨0, hn⟩) (b := a_neg) (c := j) (d := q_last)
            ha_gt0 haj_lt hjq_lt 1
            (Or.inr (by simpa using sign_eq_one_iff.mpr hu_0))
            (Or.inr (by simpa using sign_eq_neg_one_iff.mpr ha_neg))
            (Or.inl hj0)
            (Or.inr (by simpa using sign_eq_neg_one_iff.mpr hq_last_neg))
        omega
  have hz₂_zero_block : ∀ j : Fin n, p + z₁ + q ≤ j.val → u j = 0 := fun j hjq ↦ by
    have hj_gt : q_last < j := by change q_last.val < j.val; omega
    have hj_le : u j ≤ 0 := hu_post_le j (ha_le_q_last.trans hj_gt.le)
    have hnot_neg : ¬ (u j < 0) := fun hneg ↦ by
      have hle := Q_u.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
      exact not_lt_of_ge hle hj_gt
    exact le_antisymm hj_le (le_of_not_gt hnot_neg)
  have hz₂_le : z₂ ≤ 1 := by
    by_contra hz
    have hq1_lt : q_last.val + 1 < n := by omega
    have hq2_lt : q_last.val + 2 < n := by omega
    have hq1_eq : u ⟨q_last.val + 1, hq1_lt⟩ = 0 :=
      hz₂_zero_block ⟨q_last.val + 1, hq1_lt⟩ (by change p + z₁ + q ≤ q_last.val + 1; omega)
    have hq2_eq : u ⟨q_last.val + 2, hq2_lt⟩ = 0 :=
      hz₂_zero_block ⟨q_last.val + 2, hq2_lt⟩ (by change p + z₁ + q ≤ q_last.val + 2; omega)
    have h4 : 4 ≤ cyclicStrongSignChanges u :=
      four_le_cyclicWeakSignChanges_of_completion_alt
        (a := ⟨0, hn⟩) (b := a_neg) (c := ⟨q_last.val + 1, hq1_lt⟩)
        (d := ⟨q_last.val + 2, hq2_lt⟩)
        ha_gt0 (by change a_neg.val < q_last.val + 1; omega)
        (by change q_last.val + 1 < q_last.val + 2; omega) 1
        (Or.inr (by simpa using sign_eq_one_iff.mpr hu_0))
        (Or.inr (by simpa using sign_eq_neg_one_iff.mpr ha_neg))
        (Or.inl hq1_eq)
        (Or.inl hq2_eq)
    omega
  refine ⟨k, p, q, z₁, z₂, by omega, by omega, hz₁_le, hz₂_le, by omega, fun i ↦ ?_⟩
  change SignType.sign (u i) = _
  split_ifs with hp h1 h2
  · exact sign_eq_one_iff.mpr (hp_pos_block i hp)
  · rw [hz₁_zero_block i (le_of_not_gt hp) h1, sign_zero]
  · exact sign_eq_neg_one_iff.mpr (hq_neg_block i (le_of_not_gt h1) h2)
  · rw [hz₂_zero_block i (le_of_not_gt h2), sign_zero]

/-- Complete sign-pattern classification for vectors `v : Fin n → R` of length `4 ≤ n` satisfying
`cyclicStrongSignChanges v ≤ 2`: either `v` has constant nonzero sign up to at most `2` trailing
adjacent zeros after a cyclic rotation, or it has a cyclic rotation with sign pattern
`[1_p, 0_{z₁}, -1_q, 0_{z₂}]` (`1 ≤ p`, `1 ≤ q`, `z₁, z₂ ≤ 1`). -/
theorem exists_finRotate_sign_eq_of_cyclicStrongSignChanges_le_two {n : ℕ} (hn : 4 ≤ n)
    {v : Fin n → R} (hs : cyclicStrongSignChanges v ≤ 2) :
    (∃ (k : Fin n) (θ : ℤˣ) (z : ℕ), z ≤ 2 ∧ z < n ∧
      ∀ i : Fin n, SignType.sign ((v ∘ ⇑(finRotate n ^ k.val)) i) =
        if i.val < n - z then SignType.sign (θ : ℤ) else 0) ∨
    (∃ (k : Fin n) (p q z₁ z₂ : ℕ),
      1 ≤ p ∧ 1 ≤ q ∧ z₁ ≤ 1 ∧ z₂ ≤ 1 ∧ p + z₁ + q + z₂ = n ∧
        ∀ i : Fin n, SignType.sign ((v ∘ ⇑(finRotate n ^ k.val)) i) =
          if i.val < p then 1
          else if i.val < p + z₁ then 0
          else if i.val < p + z₁ + q then -1
          else 0) := by
  have hw_le : cyclicWeakSignChanges v ≤ 2 :=
    (cyclicWeakSignChanges_le_cyclicStrongSignChanges v).trans hs
  obtain ⟨m, hm⟩ := even_cyclicWeakSignChanges v
  rcases (by omega : cyclicWeakSignChanges v = 0 ∨ cyclicWeakSignChanges v = 2) with hw0 | hw2
  · left
    have hne : v ≠ 0 := ne_zero_of_cyclicStrongSignChanges_le_two hn hs
    obtain ⟨θ, hθ⟩ := (cyclicWeakSignChanges_eq_zero_iff v).mp hw0
    let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = 0
    have hz_card : Z.card ≤ 2 := (card_zero_le_cyclicStrongSignChanges hne).trans hs
    have hsnz : ∀ i : Fin n, v i ≠ 0 → SignType.sign (v i) = SignType.sign (θ : ℤ) := hθ
    rcases (by omega : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2) with hz0 | hz1 | hz2
    · refine ⟨⟨0, by omega⟩, θ, 0, by omega, by omega, fun i ↦ ?_⟩
      have hi_nz : v i ≠ 0 := fun h ↦ by
        have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [Finset.card_eq_zero.mp hz0] at hmem; simp at hmem
      simp [i.isLt, hsnz i hi_nz]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hz1
      have hj₀_mem : j₀ ∈ Z := hj₀ ▸ Finset.mem_singleton_self j₀
      have hj₀_eq : v j₀ = 0 := (Finset.mem_filter.mp hj₀_mem).2
      let k : Fin n := finRotate n j₀
      let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
      have hn_pos : 0 < n := by omega
      have hrot_last : (finRotate n ^ k.val) ⟨n - 1, by omega⟩ = j₀ := by
        ext; simp only [k, Fin.coe_finRotate_pow]
        have hk' : (finRotate n j₀).val = (j₀.val + 1) % n := by
          rw [Fin.coe_finRotate_eq_ite]; split_ifs with h
          · rw [h, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by have := j₀.isLt; omega)]
        rw [hk', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show n - 1 + (j₀.val + 1) = j₀.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j₀.isLt]
      refine ⟨k, θ, 1, by omega, by omega, fun i ↦ ?_⟩
      change SignType.sign (u i) = _
      split_ifs with h
      · have hne_i : u i ≠ 0 := fun h0 ↦ by
          have hmem : (finRotate n ^ k.val) i ∈ Z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          rw [hj₀, Finset.mem_singleton, ← hrot_last] at hmem
          have heq := (finRotate n ^ k.val).injective hmem
          have : i.val = n - 1 := congrArg Fin.val heq
          omega
        exact hsnz _ hne_i
      · have hi_last : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; have := i.isLt; omega)
        rw [hi_last,
          show u ⟨n - 1, by omega⟩ = v ((finRotate n ^ k.val) ⟨n - 1, by omega⟩) from rfl,
          hrot_last, hj₀_eq, sign_zero]
    · obtain ⟨j₁, j₂, hjne, hj12⟩ := Finset.card_eq_two.mp hz2
      wlog hlt12 : j₁ < j₂
      · exact this hn hs hw_le m hm hw0 hne θ hθ hz_card hsnz hz2 j₂ j₁ hjne.symm
          (by dsimp only [Z] at hj12; rw [hj12, Finset.pair_comm])
          (lt_of_le_of_ne (le_of_not_gt hlt12) hjne.symm)
      have hj₁_mem : j₁ ∈ Z := hj12 ▸ Finset.mem_insert_self j₁ {j₂}
      have hj₂_mem : j₂ ∈ Z := hj12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
      have hj₁_eq : v j₁ = 0 := (Finset.mem_filter.mp hj₁_mem).2
      have hj₂_eq : v j₂ = 0 := (Finset.mem_filter.mp hj₂_mem).2
      have hadj : j₁.val + 1 = j₂.val ∨ (j₁.val = 0 ∧ j₂.val = n - 1) := by
        by_contra hnot
        push Not at hnot
        have hgap1 : j₁.val + 1 < j₂.val := lt_of_le_of_ne (Nat.succ_le_of_lt hlt12) hnot.1
        let mid : Fin n := ⟨j₁.val + 1, by have := j₂.isLt; omega⟩
        have hmid_nz : v mid ≠ 0 := fun h0 ↦ by
          have hmem : mid ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          rw [hj12, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have : mid.val = j₁.val := congrArg Fin.val h1; dsimp [mid] at this; omega
          · have : mid.val = j₂.val := congrArg Fin.val h2; dsimp [mid] at this; omega
        have hex_out : ∃ out : Fin n, (out < j₁ ∨ j₂ < out) ∧ v out ≠ 0 := by
          rcases Nat.eq_zero_or_pos j₁.val with h0 | hpos
          · have hj₂_lt : j₂.val < n - 1 := by
              by_contra hge
              exact hnot.2 h0 (by have := j₂.isLt; omega)
            refine ⟨⟨n - 1, by omega⟩, Or.inr hj₂_lt, fun h0' ↦ ?_⟩
            have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ Z :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩
            rw [hj12, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · have : n - 1 = j₁.val := congrArg Fin.val h1; omega
            · have : n - 1 = j₂.val := congrArg Fin.val h2; omega
          · refine ⟨⟨0, by omega⟩, Or.inl hpos, fun h0' ↦ ?_⟩
            have hmem : (⟨0, by omega⟩ : Fin n) ∈ Z :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩
            rw [hj12, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · have : 0 = j₁.val := congrArg Fin.val h1; omega
            · have : 0 = j₂.val := congrArg Fin.val h2; omega
        obtain ⟨out, hout_ord, hout_nz⟩ := hex_out
        have h4 : 4 ≤ cyclicStrongSignChanges v := by
          rcases hout_ord with hout1 | hout2
          · exact four_le_cyclicWeakSignChanges_of_completion_alt hout1
              (by change j₁.val < mid.val; dsimp [mid]; omega) hgap1 θ
              (Or.inr (hsnz out hout_nz)) (Or.inl hj₁_eq)
              (Or.inr (hsnz mid hmid_nz)) (Or.inl hj₂_eq)
          · exact four_le_cyclicWeakSignChanges_of_completion_alt
              (by change j₁.val < mid.val; dsimp [mid]; omega) hgap1 hout2 (-θ)
              (Or.inl hj₁_eq) (Or.inr (by
                simpa [Units.val_neg, Left.sign_neg] using
                  (congrArg Neg.neg (hsnz mid hmid_nz)).trans (neg_neg _).symm))
              (Or.inl hj₂_eq) (Or.inr (by
                simpa [Units.val_neg, Left.sign_neg] using
                  (congrArg Neg.neg (hsnz out hout_nz)).trans (neg_neg _).symm))
        omega
      let k : Fin n := if j₁.val = 0 ∧ j₂.val = n - 1 then ⟨1, by omega⟩ else finRotate n j₂
      let u : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
      have hn_pos : 0 < n := by omega
      have hzeros : (finRotate n ^ k.val) ⟨n - 2, by omega⟩ =
          (if j₁.val = 0 ∧ j₂.val = n - 1 then j₂ else j₁) ∧
          (finRotate n ^ k.val) ⟨n - 1, by omega⟩ =
          (if j₁.val = 0 ∧ j₂.val = n - 1 then j₁ else j₂) := by
        rcases hadj with hinc12 | ⟨h0, hl⟩
        · have hne' : ¬ (j₁.val = 0 ∧ j₂.val = n - 1) := fun ⟨h0, hl⟩ ↦ by omega
          simp only [k, hne', ↓reduceIte]
          have hk' : (finRotate n j₂).val = (j₂.val + 1) % n := by
            rw [Fin.coe_finRotate_eq_ite]; split_ifs with h
            · rw [h, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by have := j₂.isLt; omega)]
          constructor
          · ext; simp only [Fin.coe_finRotate_pow, hk']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show n - 2 + (j₂.val + 1) = j₁.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j₁.isLt]
          · ext; simp only [Fin.coe_finRotate_pow, hk']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show n - 1 + (j₂.val + 1) = j₂.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j₂.isLt]
        · have hcond : j₁.val = 0 ∧ j₂.val = n - 1 := ⟨h0, hl⟩
          simp only [k, hcond, and_self, ↓reduceIte]
          constructor
          · ext; simp only [Fin.coe_finRotate_pow]
            rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega), hl]
          · ext; simp only [Fin.coe_finRotate_pow]
            rw [show n - 1 + 1 = n by omega, Nat.mod_self, h0]
      refine ⟨k, θ, 2, by omega, by omega, fun i ↦ ?_⟩
      change SignType.sign (u i) = _
      split_ifs with h
      · have hne_i : u i ≠ 0 := fun h0 ↦ by
          have hmem : (finRotate n ^ k.val) i ∈ Z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          rw [hj12, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hinj := (finRotate n ^ k.val).injective
          rcases hmem with h1 | h2
          · by_cases hc : j₁.val = 0 ∧ j₂.val = n - 1
            · have hz : (finRotate n ^ k.val) ⟨n - 1, by omega⟩ = j₁ := by
                simpa [hc] using hzeros.2
              rw [← hz] at h1
              have : i.val = n - 1 := congrArg Fin.val (hinj h1); omega
            · have hz : (finRotate n ^ k.val) ⟨n - 2, by omega⟩ = j₁ := by
                simpa [hc] using hzeros.1
              rw [← hz] at h1
              have : i.val = n - 2 := congrArg Fin.val (hinj h1); omega
          · by_cases hc : j₁.val = 0 ∧ j₂.val = n - 1
            · have hz : (finRotate n ^ k.val) ⟨n - 2, by omega⟩ = j₂ := by
                simpa [hc] using hzeros.1
              rw [← hz] at h2
              have : i.val = n - 2 := congrArg Fin.val (hinj h2); omega
            · have hz : (finRotate n ^ k.val) ⟨n - 1, by omega⟩ = j₂ := by
                simpa [hc] using hzeros.2
              rw [← hz] at h2
              have : i.val = n - 1 := congrArg Fin.val (hinj h2); omega
        exact hsnz _ hne_i
      · rcases (by have := i.isLt; omega : i.val = n - 2 ∨ i.val = n - 1) with hi2 | hi1
        · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
          rw [hi_eq]; dsimp [u]; rw [hzeros.1]
          split_ifs <;> simp [hj₁_eq, hj₂_eq]
        · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi1
          rw [hi_eq]; dsimp [u]; rw [hzeros.2]
          split_ifs <;> simp [hj₁_eq, hj₂_eq]
  · exact Or.inr (exists_finRotate_sign_eq_of_cyclicWeak_eq_two_of_strong_le_two hw2 hs)

end SignPatternClassifications

end Matrix
