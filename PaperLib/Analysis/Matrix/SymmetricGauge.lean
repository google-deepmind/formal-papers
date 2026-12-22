/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Matrix.SchattenNorm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Convex.PermutationOrbit

/-!
# Symmetric Gauge Operations, Hölder/Quasi-Triangle Inequalities, and Bhatia–Davis Quotients

For finite real tuples and symmetric gauge functions `Φ: Seminorm ℝ (Fin n → ℝ)`
(`Seminorm.IsSymmetricGauge`), this module establishes under standard Lean axioms:

1. **Rearrangement weak submajorization, positivity, and definiteness**: Hardy–Littlewood–Pólya
   rearrangement weak submajorization `Seminorm.IsSymmetricGauge.weaklySubmajorizedBy_mul_decSort`
   and `Seminorm.IsSymmetricGauge.weaklySubmajorizedBy_abs_mul_decSort_abs`
   ($a \cdot b \prec_w a^{\downarrow} \cdot b^{\downarrow}$), coordinate-unit positivity
   `Seminorm.IsSymmetricGauge.single_pos_of_ne_zero`, definiteness
   `Seminorm.IsSymmetricGauge.eq_zero_of_apply_eq_zero`, strict positivity on nonzero tuples
   `Seminorm.IsSymmetricGauge.pos_of_ne_zero`, decreasing-rearrangement invariance
   `Seminorm.IsSymmetricGauge.apply_decSort_eq`, and weak-submajorization monotonicity
   `Seminorm.IsSymmetricGauge.apply_le_of_weaklySubmajorizedBy`.
2. **$p$-convexification, Hölder, Cauchy–Schwarz, and sub-$1$ quasi-triangle inequalities**:
   `Seminorm.IsSymmetricGauge.pNorm` ($p \ge 1$) with
   `Seminorm.IsSymmetricGauge.isSymmetricGauge_pNorm`,
   Hölder (`Seminorm.IsSymmetricGauge.apply_mul_le_rpow`), Cauchy–Schwarz
   (`Seminorm.IsSymmetricGauge.apply_mul_le_sqrt`), and the sub-$1$ quasi-triangle inequality
   `Seminorm.IsSymmetricGauge.rpow_add_le_quasi` ($0 < p < 1$).
3. **Bhatia–Davis quotient gauges**: `Seminorm.IsSymmetricGauge.quotientGauge`
   ($(f \div g)(x) = \sup_{y \neq 0} f(y \cdot x) / g(y)$), symmetric-gauge preservation
   `Seminorm.IsSymmetricGauge.isSymmetricGauge_quotientGauge`, sorted-cone reduction
   `Seminorm.IsSymmetricGauge.quotientGauge_apply_eq_sSup_decSort`, and the self-quotient bound
   `Seminorm.IsSymmetricGauge.quotientGauge_self_le`.

## Main declarations

* `Seminorm.IsSymmetricGauge.weaklySubmajorizedBy_mul_decSort`,
  `Seminorm.IsSymmetricGauge.weaklySubmajorizedBy_abs_mul_decSort_abs`:
  Hardy–Littlewood–Pólya product rearrangement weak submajorization.
* `Seminorm.IsSymmetricGauge.single_pos_of_ne_zero`,
  `Seminorm.IsSymmetricGauge.eq_zero_of_apply_eq_zero`,
  `Seminorm.IsSymmetricGauge.pos_of_ne_zero`,
  `Seminorm.IsSymmetricGauge.apply_decSort_eq`,
  `Seminorm.IsSymmetricGauge.apply_le_of_weaklySubmajorizedBy`: definiteness and weak
  submajorization monotonicity of symmetric gauges.
* `Seminorm.IsSymmetricGauge.pNorm`, `Seminorm.IsSymmetricGauge.pNorm_def`,
  `Seminorm.IsSymmetricGauge.pNorm_apply`, `Seminorm.IsSymmetricGauge.isSymmetricGauge_pNorm`,
  `Seminorm.IsSymmetricGauge.apply_mul_le_rpow`, `Seminorm.IsSymmetricGauge.apply_mul_le_sqrt`,
  `Seminorm.IsSymmetricGauge.rpow_add_le_quasi`: $p$-convexification, Hölder, Cauchy–Schwarz,
  and quasi-triangle inequalities.
* `Seminorm.IsSymmetricGauge.quotientGauge`, `Seminorm.IsSymmetricGauge.quotientGauge_def`,
  `Seminorm.IsSymmetricGauge.quotientGauge_apply`,
  `Seminorm.IsSymmetricGauge.isSymmetricGauge_quotientGauge`,
  `Seminorm.IsSymmetricGauge.quotientGauge_apply_eq_sSup_decSort`,
  `Seminorm.IsSymmetricGauge.quotientGauge_self_le`: Bhatia–Davis quotient symmetric gauges.




; see also R. Bhatia, *Matrix Analysis*, Springer, 1997,
Chapter IV, and R. Bhatia and C. Davis, *A Cauchy–Schwarz inequality for operators with
applications*, Linear Algebra Appl. 223/224 (1995), 119–129.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Function Module TauCeti
open scoped BigOperators

namespace Seminorm.IsSymmetricGauge

/-! ### 1. Rearrangement Weak Submajorization, Definiteness, and Monotonicity -/

section RearrangementAndMonotonicity

/-- **Hardy–Littlewood–Pólya rearrangement weak submajorization**: for nonnegative tuples
`a, b : Fin n → ℝ`, the coordinatewise product `a * b` is weakly submajorized by
`decSort a * decSort b`. -/
theorem weaklySubmajorizedBy_mul_decSort {n : ℕ} {a b : Fin n → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    WeaklySubmajorizedBy (fun i ↦ a i * b i) (fun i ↦ decSort a i * decSort b i) := by
  have hdec_anti : Antitone (fun i : Fin n ↦ decSort a i * decSort b i) := fun i j hij ↦ by
    have ha_nn : 0 ≤ decSort a i := by rw [decSort_eq_comp_sortDesc]; exact ha _
    have hb_nn : 0 ≤ decSort b j := by rw [decSort_eq_comp_sortDesc]; exact hb _
    exact mul_le_mul (decSort_antitone a hij) (decSort_antitone b hij) hb_nn ha_nn
  rw [weaklySubmajorizedBy_def]; intro k
  rw [decSort_eq_self_of_antitone hdec_anti, ← prefixSum_min k,
    ← prefixSum_min k (fun i ↦ decSort a i * decSort b i)]
  set m : ℕ := min k n
  have hm : m ≤ n := min_le_right k n
  set ab : Fin n → ℝ := fun i ↦ a i * b i
  set S : Finset (Fin n) :=
    (univ.filter fun i : Fin n ↦ i.val < m).map (Tuple.sortDesc ab).toEmbedding
  have hbij : (univ.filter fun i : Fin n ↦ i.val < m) = univ.map (Fin.castLEEmb hm) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hScard : S.card = m := by rw [card_map, hbij, card_map, card_fin]
  have hps : prefixSum m (decSort ab) = ∑ i ∈ S, ab i := by
    rw [prefixSum_def, sum_map]
    exact sum_congr rfl fun i _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl
  rw [hps]
  let e₀ : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let τ : Equiv.Perm (Fin m) := Tuple.sortDesc (fun r : Fin m ↦ b (e₀ r))
  let e : Fin m ≃ S := τ.trans e₀
  have hb_anti : Antitone (fun r : Fin m ↦ b (e r)) := by
    simpa [e, τ, Function.comp_def] using Tuple.antitone_sortDesc (fun r : Fin m ↦ b (e₀ r))
  have hb_le_dec : ∀ r : Fin m, b (e r) ≤ decSort b ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ := fun r ↦ by
    set x := b (e r)
    have hcard1 : r.val < #{j : Fin n | x ≤ b j} := by
      have hinj : Function.Injective (fun s : Fin (r.val + 1) ↦ (e ⟨s.val, by omega⟩ : Fin n)) :=
        fun s₁ s₂ hs ↦ Fin.ext (Fin.mk.inj (e.injective (Subtype.ext hs)))
      have hsub : univ.image (fun s : Fin (r.val + 1) ↦ (e ⟨s.val, by omega⟩ : Fin n)) ⊆
          univ.filter (fun j : Fin n ↦ x ≤ b j) := by
        rintro j hj; obtain ⟨s, -, rfl⟩ := mem_image.mp hj
        simp only [mem_filter, mem_univ, true_and, x]
        exact hb_anti (Fin.mk_le_mk.mpr (by omega))
      have hle := card_le_card hsub; rw [card_image_of_injective _ hinj, card_fin] at hle; omega
    have hcard2 : #{j : Fin n | x ≤ b j} = #{j : Fin n | x ≤ decSort b j} := by
      apply Finset.card_bij (fun j _ ↦ (Tuple.sortDesc b).symm j)
      · intro j hj
        simp only [mem_filter, mem_univ, true_and, decSort_eq_comp_sortDesc, Function.comp_apply,
          Equiv.apply_symm_apply] at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact (Tuple.sortDesc b).symm.injective h
      · intro j hj
        simp only [mem_filter, mem_univ, true_and, decSort_eq_comp_sortDesc, Function.comp_apply]
          at hj
        exact ⟨Tuple.sortDesc b j, by simp [hj], (Tuple.sortDesc b).symm_apply_apply j⟩
    exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (decSort_antitone b)).mp (hcard2 ▸ hcard1)
  have hstep1 :
      ∑ i ∈ S, ab i ≤ ∑ r : Fin m, a (e r) * decSort b ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ := by
    rw [← Finset.sum_attach S ab, ← Finset.univ_eq_attach, ← e.sum_comp (fun s : S ↦ ab s.val)]
    exact sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hb_le_dec r) (ha _)
  let c : Fin m → ℝ := fun r ↦ decSort b ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
  let w : Fin m → ℝ := fun s ↦ if h : s.val + 1 < m then c s - c ⟨s.val + 1, h⟩ else c s
  have hw_nn : ∀ s : Fin m, 0 ≤ w s := fun s ↦ by
    dsimp only [w]; split_ifs with h
    · exact sub_nonneg.mpr (decSort_antitone b (Fin.mk_le_mk.mpr (Nat.le_succ s.val)))
    · simp only [c, decSort_eq_comp_sortDesc]; exact hb _
  have hc_eq_sum : ∀ r : Fin m, c r = ∑ s : Fin m, if r ≤ s then w s else 0 := fun r ↦ by
    have hind : ∀ d : ℕ, ∀ r : Fin m, r.val + d = m →
        c r = ∑ s : Fin m, if r ≤ s then w s else 0 := by
      intro d; induction d with
      | zero => intro r hr; omega
      | succ d ih =>
        intro r hr; rw [← Finset.sum_filter]
        by_cases hlt : r.val + 1 < m
        · let r' : Fin m := ⟨r.val + 1, hlt⟩
          have hfilt : univ.filter (fun s : Fin m ↦ r ≤ s) =
              insert r (univ.filter (fun s : Fin m ↦ r' ≤ s)) := by
            ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff,
              r']; omega
          have hnotmem : r ∉ univ.filter (fun s : Fin m ↦ r' ≤ s) := by simp [Fin.le_def, r']
          rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_filter, ← ih r' (by simp [r']; omega)]
          simp [w, hlt, r']
        · have hfilt : univ.filter (fun s : Fin m ↦ r ≤ s) = {r} := by
            ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def,
              Fin.ext_iff]; omega
          rw [hfilt, Finset.sum_singleton]; simp [w, hlt]
    exact hind (m - r.val) r (Nat.add_sub_of_le r.isLt.le)
  have ha_le : ∀ s : Fin m,
      (∑ r : Fin m, if r ≤ s then a (e r) else 0) ≤
        ∑ r : Fin m, if r ≤ s then decSort a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ else 0 := fun s ↦ by
    let U : Finset (Fin n) := (Iic s).map ⟨fun r ↦ (e r : Fin n), fun r₁ r₂ h ↦
      e.injective (Subtype.ext h)⟩
    have hfilt : univ.filter (fun r : Fin m ↦ r ≤ s) = Iic s := by ext r; simp [mem_Iic]
    have hsum1 : (∑ r : Fin m, if r ≤ s then a (e r) else 0) = ∑ i ∈ U, a i := by
      rw [← sum_filter, hfilt, sum_map]; rfl
    have hsum2 : (∑ r : Fin m, if r ≤ s then decSort a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ else 0) =
        prefixSum (s.val + 1) (decSort a) := by
      rw [← sum_filter, prefixSum_def]
      refine sum_bij (fun r _ ↦ ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
        (fun r hr ↦ mem_filter.mpr
          ⟨mem_univ _, Nat.lt_succ_of_le (Fin.le_def.mp (mem_filter.mp hr).2)⟩)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using h)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      have hi_le : i.val ≤ s.val := Nat.lt_add_one_iff.mp (mem_filter.mp hi).2
      exact ⟨⟨i.val, Nat.lt_of_le_of_lt hi_le s.isLt⟩,
        mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr hi_le⟩, rfl⟩
    rw [hsum1, hsum2, ← show U.card = s.val + 1 from by rw [card_map, Fin.card_Iic]]
    exact sum_le_prefixSum_decSort a U
  have hstep2 :
      (∑ r : Fin m, a (e r) * c r) ≤
        ∑ r : Fin m, decSort a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ * c r := by
    calc ∑ r : Fin m, a (e r) * c r
        = ∑ r : Fin m, ∑ s : Fin m, a (e r) * (if r ≤ s then w s else 0) :=
            sum_congr rfl fun r _ ↦ by rw [hc_eq_sum r, mul_sum]
      _ = ∑ s : Fin m, w s * (∑ r : Fin m, if r ≤ s then a (e r) else 0) := by
            rw [sum_comm]; refine sum_congr rfl fun s _ ↦ ?_
            rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
      _ ≤ ∑ s : Fin m, w s *
            (∑ r : Fin m, if r ≤ s then decSort a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ else 0) :=
            sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (ha_le s) (hw_nn s)
      _ = ∑ r : Fin m, decSort a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ * c r := by
            simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun r _ ↦ ?_
            rw [hc_eq_sum r, mul_sum]; refine sum_congr rfl fun s _ ↦ ?_; split_ifs <;> ring
  have hps_rhs :
      prefixSum m (fun i : Fin n ↦ decSort a i * decSort b i) =
        ∑ r : Fin m, decSort a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ * c r := by
    rw [prefixSum_def]
    refine (sum_bij (fun r _ ↦ ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
      (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, r.isLt⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using h))
      (fun i hi ↦ ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm
  exact hstep1.trans (hstep2.trans_eq hps_rhs.symm)

/-- **Absolute-value rearrangement weak submajorization**: for any tuples `x, y : Fin n → ℝ`, the
coordinatewise absolute product `fun i ↦ |x i * y i|` is weakly submajorized by
`fun i ↦ decSort (fun j ↦ |x j|) i * decSort (fun j ↦ |y j|) i`. -/
theorem weaklySubmajorizedBy_abs_mul_decSort_abs {n : ℕ} (x y : Fin n → ℝ) :
    WeaklySubmajorizedBy (fun i ↦ |x i * y i|)
      (fun i ↦ decSort (fun j ↦ |x j|) i * decSort (fun j ↦ |y j|) i) := by
  simpa only [abs_mul] using
    weaklySubmajorizedBy_mul_decSort (a := fun i ↦ |x i|) (b := fun i ↦ |y i|)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)

end RearrangementAndMonotonicity

/-! ### 2. Symmetric Gauge Operations, Hölder, Quasi-Triangle, and Quotient Gauges -/

section GaugeOperations

private lemma single_one_ne_zero {n : ℕ} (i₀ : Fin n) :
    (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
  have h1 : (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i₀ = (0 : Fin n → ℝ) i₀ := congrFun h i₀
  rw [Pi.single_eq_same, Pi.zero_apply] at h1; exact one_ne_zero h1

private lemma seminorm_sum_le {n : ℕ} (Φ : Seminorm ℝ (Fin n → ℝ)) (s : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) : Φ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, Φ (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add Φ (f a) (∑ j ∈ s, f j)).trans (add_le_add_right ih (Φ (f a)))

private lemma seminorm_nonneg_mul_add_le {n : ℕ} (Φ : Seminorm ℝ (Fin n → ℝ))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (f g : Fin n → ℝ) :
    Φ (fun i ↦ c₁ * f i + c₂ * g i) ≤ c₁ * Φ f + c₂ * Φ g := by
  calc Φ (fun i ↦ c₁ * f i + c₂ * g i)
      ≤ Φ (c₁ • f) + Φ (c₂ • g) := map_add_le_add Φ (c₁ • f) (c₂ • g)
    _ = c₁ * Φ f + c₂ * Φ g := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hc₁, abs_of_nonneg hc₂]

/-- Every nonzero symmetric gauge on `Fin n → ℝ` is strictly positive on every coordinate unit
vector `Pi.single i 1`. -/
theorem single_pos_of_ne_zero {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) (hΦ0 : Φ ≠ 0) (i : Fin n) :
    0 < Φ (Pi.single i 1) := by
  by_contra! hle
  have hzero_i : Φ (Pi.single i 1) = 0 := le_antisymm hle (apply_nonneg Φ _)
  have hzero_all : ∀ j : Fin n, Φ (Pi.single j 1) = 0 := fun j ↦ by
    have hperm : (Pi.single j (1 : ℝ)) = (Pi.single i (1 : ℝ)) ∘ Equiv.swap i j := by
      ext r; rcases eq_or_ne r j with rfl | hrj
      · simp
      · have hne : Equiv.swap i j r ≠ i := fun h ↦
          hrj ((Equiv.swap i j).injective (h.trans (Equiv.swap_apply_right i j).symm))
        simp [hrj, hne]
    rw [hperm, hΦ.map_comp_perm, hzero_i]
  apply hΦ0; ext x
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hle_x : Φ x ≤ 0 := by
    calc Φ x = Φ (∑ j : Fin n, x j • Pi.single j (1 : ℝ)) := by rw [← hx]
      _ ≤ ∑ j : Fin n, Φ (x j • Pi.single j (1 : ℝ)) := seminorm_sum_le Φ _ _
      _ = ∑ j : Fin n, |x j| * Φ (Pi.single j (1 : ℝ)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ = 0 := by simp [hzero_all]
  exact le_antisymm hle_x (apply_nonneg Φ x)

/-- Every nonzero symmetric gauge on `Fin n → ℝ` is definite: `Φ x = 0 → x = 0`. -/
theorem eq_zero_of_apply_eq_zero {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) (hΦ0 : Φ ≠ 0) {x : Fin n → ℝ} (hx : Φ x = 0) : x = 0 := by
  ext i
  have habs_le : |x i • Pi.single i (1 : ℝ)| ≤ |x| := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  have hle : |x i| * Φ (Pi.single i 1) ≤ 0 := by
    calc |x i| * Φ (Pi.single i 1) = Φ (x i • Pi.single i (1 : ℝ)) := by
          rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ Φ x := hΦ.apply_le_of_abs_le habs_le
      _ = 0 := hx
  have hprod0 : |x i| * Φ (Pi.single i 1) = 0 :=
    le_antisymm hle (mul_nonneg (abs_nonneg _) (apply_nonneg Φ _))
  rcases mul_eq_zero.mp hprod0 with hxi | hi
  · exact abs_eq_zero.mp hxi
  · exact absurd hi (hΦ.single_pos_of_ne_zero hΦ0 i).ne'

/-- Every nonzero symmetric gauge on `Fin n → ℝ` is strictly positive on nonzero tuples. -/
theorem pos_of_ne_zero {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) (hΦ0 : Φ ≠ 0) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < Φ x :=
  lt_of_le_of_ne (apply_nonneg Φ x) fun h ↦ hx (hΦ.eq_zero_of_apply_eq_zero hΦ0 h.symm)

/-- A symmetric gauge takes the same value at `x` and at its decreasing rearrangement `decSort x`.
-/
theorem apply_decSort_eq {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) (x : Fin n → ℝ) :
    Φ (decSort x) = Φ x := by rw [decSort_eq_comp_sortDesc, hΦ.map_comp_perm]

/-- A symmetric gauge is monotone under weak submajorization on nonnegative tuples. -/
theorem apply_le_of_weaklySubmajorizedBy {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) {x y : Fin n → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : WeaklySubmajorizedBy x y) : Φ x ≤ Φ y := by
  have hdx : (0 : Fin n → ℝ) ≤ decSort x := fun i ↦ by
    rw [decSort_eq_comp_sortDesc]; exact hx ((Tuple.sortDesc x) i)
  have hdy : (0 : Fin n → ℝ) ≤ decSort y := fun i ↦ by
    rw [decSort_eq_comp_sortDesc]; exact hy ((Tuple.sortDesc y) i)
  have hwm : IsWeaklyMajorizedBy (decSort x) (decSort y) :=
    isWeaklyMajorizedBy_iff_weaklySubmajorizedBy.mpr
      ⟨decSort_antitone x, decSort_antitone y, hdx, hdy,
        by simpa only [weaklySubmajorizedBy_def, decSort_decSort] using hxy⟩
  simpa only [hΦ.apply_decSort_eq] using hwm.apply_le hΦ

private lemma phi_rpow_pos_of_ne_zero {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) (hΦ0 : Φ ≠ 0) {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ}
    (hx : x ≠ 0) : 0 < Φ (fun i ↦ |x i| ^ p) := by
  refine hΦ.pos_of_ne_zero hΦ0 fun hzero ↦ hx ?_
  ext i
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (x i)) hp.ne').mp (congrFun hzero i))

private lemma phi_div_rpow_le_iff {n : ℕ} (Φ : Seminorm ℝ (Fin n → ℝ))
    {p A : ℝ} (hA_pos : 0 < A) (x : Fin n → ℝ) :
    Φ (fun i ↦ (|x i| / A) ^ p) ≤ 1 ↔ Φ (fun i ↦ |x i| ^ p) ≤ A ^ p := by
  have heq : (fun i : Fin n ↦ (|x i| / A) ^ p) = (A⁻¹ ^ p) • (fun i ↦ |x i| ^ p) := by
    ext i; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul,
      Real.mul_rpow (inv_nonneg.mpr hA_pos.le) (abs_nonneg _)]
  rw [heq, map_smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hA_pos.le) p),
    Real.inv_rpow hA_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hA_pos p), mul_one]

/-- The $p$-convexified symmetric gauge `x ↦ (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p)` for `1 ≤ p`. -/
@[expose]
def pNorm {n : ℕ} (p : ℝ) (hp : 1 ≤ p) (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ : Φ.IsSymmetricGauge) : Seminorm ℝ (Fin n → ℝ) where
  toFun x := (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p)
  map_zero' := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne']
    change Φ 0 ^ (1 / p) = 0; rw [map_zero, one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
  add_le' x y := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hinv_nn : 0 ≤ 1 / p := one_div_nonneg.mpr hp_pos.le
    by_cases hΦ0 : Φ = 0
    · simp only [hΦ0, zero_apply, one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne'),
        add_zero, le_rfl]
    by_cases hx : x = 0
    · simp only [hx, zero_add, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne']
      change (Φ (fun i ↦ |y i| ^ p)) ^ (1 / p) ≤
        Φ 0 ^ (1 / p) + (Φ (fun i ↦ |y i| ^ p)) ^ (1 / p)
      rw [map_zero, one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne'), zero_add]
    by_cases hy : y = 0
    · simp only [hy, add_zero, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne']
      change (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) ≤
        (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) + Φ 0 ^ (1 / p)
      rw [map_zero, one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne'), add_zero]
    set A : ℝ := (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p)
    set B : ℝ := (Φ (fun i ↦ |y i| ^ p)) ^ (1 / p)
    have hAx_pos : 0 < Φ (fun i ↦ |x i| ^ p) := hΦ.phi_rpow_pos_of_ne_zero hΦ0 hp_pos hx
    have hBy_pos : 0 < Φ (fun i ↦ |y i| ^ p) := hΦ.phi_rpow_pos_of_ne_zero hΦ0 hp_pos hy
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hAx_pos _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hBy_pos _
    have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
    set t : ℝ := A / (A + B)
    have ht_nn : 0 ≤ t := div_nonneg hA_pos.le hAB_pos.le
    have h1t_nn : 0 ≤ 1 - t :=
      sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_right hB_pos.le) hAB_pos.le)
    have habs_coord : |(fun i : Fin n ↦ (|(x + y) i| / (A + B)) ^ p)| ≤
        |(fun i : Fin n ↦ t * (|x i| / A) ^ p + (1 - t) * (|y i| / B) ^ p)| := fun i ↦ by
      have hl : 0 ≤ (|(x + y) i| / (A + B)) ^ p :=
        Real.rpow_nonneg (div_nonneg (abs_nonneg _) hAB_pos.le) p
      have hr : 0 ≤ t * (|x i| / A) ^ p + (1 - t) * (|y i| / B) ^ p :=
        add_nonneg (mul_nonneg ht_nn (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA_pos.le) p))
          (mul_nonneg h1t_nn (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hB_pos.le) p))
      simp only [Pi.abs_apply, abs_of_nonneg hl, abs_of_nonneg hr]
      have h1 : |(x + y) i| / (A + B) ≤ t * (|x i| / A) + (1 - t) * (|y i| / B) := by
        have hcalc : t * (|x i| / A) + (1 - t) * (|y i| / B) = (|x i| + |y i|) / (A + B) := by
          dsimp only [t]; field_simp; ring
        rw [Pi.add_apply, hcalc]; exact div_le_div_of_nonneg_right (abs_add_le _ _) hAB_pos.le
      exact (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hAB_pos.le) h1 hp_pos.le).trans
        ((convexOn_rpow hp).2 (div_nonneg (abs_nonneg _) hA_pos.le)
          (div_nonneg (abs_nonneg _) hB_pos.le) ht_nn h1t_nn (add_sub_cancel t 1))
    have hnorm_x : Φ (fun i ↦ (|x i| / A) ^ p) ≤ 1 := (phi_div_rpow_le_iff Φ hA_pos x).mpr
      (le_of_eq (by rw [← Real.rpow_mul hAx_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]))
    have hnorm_y : Φ (fun i ↦ (|y i| / B) ^ p) ≤ 1 := (phi_div_rpow_le_iff Φ hB_pos y).mpr
      (le_of_eq (by rw [← Real.rpow_mul hBy_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]))
    have hphi_le_one : Φ (fun i ↦ (|(x + y) i| / (A + B)) ^ p) ≤ 1 := by
      calc Φ (fun i ↦ (|(x + y) i| / (A + B)) ^ p)
          ≤ Φ (fun i ↦ t * (|x i| / A) ^ p + (1 - t) * (|y i| / B) ^ p) :=
              hΦ.apply_le_of_abs_le habs_coord
        _ ≤ t * Φ (fun i ↦ (|x i| / A) ^ p) + (1 - t) * Φ (fun i ↦ (|y i| / B) ^ p) :=
              seminorm_nonneg_mul_add_le Φ ht_nn h1t_nn _ _
        _ ≤ t * 1 + (1 - t) * 1 := add_le_add (mul_le_mul_of_nonneg_left hnorm_x ht_nn)
              (mul_le_mul_of_nonneg_left hnorm_y h1t_nn)
        _ = 1 := by ring
    have hphi_xy : Φ (fun i ↦ |(x + y) i| ^ p) ≤ (A + B) ^ p :=
      (phi_div_rpow_le_iff Φ hAB_pos (x + y)).mp hphi_le_one
    calc (Φ (fun i ↦ |(x + y) i| ^ p)) ^ (1 / p)
        ≤ ((A + B) ^ p) ^ (1 / p) := Real.rpow_le_rpow (apply_nonneg Φ _) hphi_xy hinv_nn
      _ = A + B := by rw [← Real.rpow_mul hAB_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  neg' x := by simp
  smul' c x := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have heq : (fun i : Fin n ↦ |(c • x) i| ^ p) = (|c| ^ p) • (fun i ↦ |x i| ^ p) := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
      rfl
    have hcp_nn : 0 ≤ |c| ^ p := Real.rpow_nonneg (abs_nonneg c) p
    rw [heq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hcp_nn,
      Real.mul_rpow hcp_nn (apply_nonneg Φ _), ← Real.rpow_mul (abs_nonneg c),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.norm_eq_abs]

/-- Unapplied function expansion of `Seminorm.IsSymmetricGauge.pNorm`. -/
theorem pNorm_def {n : ℕ} (p : ℝ) (hp : 1 ≤ p) (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ : Φ.IsSymmetricGauge) :
    ⇑(pNorm p hp Φ hΦ) = fun x ↦ (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) := rfl

/-- Evaluation of `Seminorm.IsSymmetricGauge.pNorm` at a tuple `x`. -/
@[simp, grind =]
theorem pNorm_apply {n : ℕ} (p : ℝ) (hp : 1 ≤ p) (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ : Φ.IsSymmetricGauge) (x : Fin n → ℝ) :
    (pNorm p hp Φ hΦ) x = (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) := rfl

/-- The $p$-convexified seminorm `pNorm p hp Φ hΦ` is a symmetric gauge for every `1 ≤ p`. -/
theorem isSymmetricGauge_pNorm {n : ℕ} (p : ℝ) (hp : 1 ≤ p) (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ : Φ.IsSymmetricGauge) :
    (pNorm p hp Φ hΦ).IsSymmetricGauge where
  map_comp_perm σ x := by
    simp only [pNorm_apply]; exact congrArg (· ^ (1 / p)) (hΦ.map_comp_perm σ (fun i ↦ |x i| ^ p))
  map_update_neg x i := by
    simp only [pNorm_apply]; congr 2; ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]

/-- **Symmetric gauge Hölder inequality**: for `1 < p, q` with `1 / p + 1 / q = 1`,
`Φ (fun i ↦ x i * y i) ≤ (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) * (Φ (fun i ↦ |y i| ^ q)) ^ (1 / q)`.
-/
theorem apply_mul_le_rpow {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (x y : Fin n → ℝ) :
    Φ (fun i ↦ x i * y i) ≤
      (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) * (Φ (fun i ↦ |y i| ^ q)) ^ (1 / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  set A : ℝ := (Φ (fun i ↦ |x i| ^ p)) ^ (1 / p)
  set B : ℝ := (Φ (fun i ↦ |y i| ^ q)) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (apply_nonneg Φ _) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (apply_nonneg Φ _) _
  by_cases hΦ0 : Φ = 0
  · simp [hΦ0, mul_nonneg hA_nn hB_nn]
  by_cases hx : x = 0
  · simp only [hx, Pi.zero_apply, zero_mul]
    change Φ 0 ≤ A * B; simpa only [map_zero] using mul_nonneg hA_nn hB_nn
  by_cases hy : y = 0
  · simp only [hy, Pi.zero_apply, mul_zero]
    change Φ 0 ≤ A * B; simpa only [map_zero] using mul_nonneg hA_nn hB_nn
  have hAx_pos : 0 < Φ (fun i ↦ |x i| ^ p) := hΦ.phi_rpow_pos_of_ne_zero hΦ0 hp_pos hx
  have hBy_pos : 0 < Φ (fun i ↦ |y i| ^ q) := hΦ.phi_rpow_pos_of_ne_zero hΦ0 hq_pos hy
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hAx_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hBy_pos _
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  have habs_coord : |(fun i : Fin n ↦ (x i * y i) / (A * B))| ≤
      |(fun i : Fin n ↦ (1 / p) * (|x i| / A) ^ p + (1 / q) * (|y i| / B) ^ q)| := fun i ↦ by
    have hyoung := Real.young_inequality_of_nonneg
      (div_nonneg (abs_nonneg (x i)) hA_pos.le) (div_nonneg (abs_nonneg (y i)) hB_pos.le) hconj
    rw [div_eq_inv_mul ((|x i| / A) ^ p) p, div_eq_inv_mul ((|y i| / B) ^ q) q] at hyoung
    have hrhs_nn : 0 ≤ (1 / p) * (|x i| / A) ^ p + (1 / q) * (|y i| / B) ^ q :=
      add_nonneg (mul_nonneg (one_div_nonneg.mpr hp_pos.le)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA_pos.le) p))
        (mul_nonneg (one_div_nonneg.mpr hq_pos.le)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hB_pos.le) q))
    have hlhs : |(x i * y i) / (A * B)| = (|x i| / A) * (|y i| / B) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hA_pos hB_pos)]; ring
    rw [Pi.abs_apply, Pi.abs_apply, hlhs, abs_of_nonneg hrhs_nn, one_div p, one_div q]
    exact hyoung
  have hnorm_x : Φ (fun i ↦ (|x i| / A) ^ p) ≤ 1 := (phi_div_rpow_le_iff Φ hA_pos x).mpr
    (le_of_eq (by rw [← Real.rpow_mul hAx_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]))
  have hnorm_y : Φ (fun i ↦ (|y i| / B) ^ q) ≤ 1 := (phi_div_rpow_le_iff Φ hB_pos y).mpr
    (le_of_eq (by rw [← Real.rpow_mul hBy_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]))
  have hphi_le : Φ (fun i ↦ (x i * y i) / (A * B)) ≤ 1 := by
    calc Φ (fun i ↦ (x i * y i) / (A * B))
        ≤ Φ (fun i ↦ (1 / p) * (|x i| / A) ^ p + (1 / q) * (|y i| / B) ^ q) :=
            hΦ.apply_le_of_abs_le habs_coord
      _ ≤ (1 / p) * Φ (fun i ↦ (|x i| / A) ^ p) + (1 / q) * Φ (fun i ↦ (|y i| / B) ^ q) :=
            seminorm_nonneg_mul_add_le Φ (one_div_nonneg.mpr hp_pos.le)
              (one_div_nonneg.mpr hq_pos.le) _ _
      _ ≤ (1 / p) * 1 + (1 / q) * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hnorm_x (one_div_nonneg.mpr hp_pos.le))
            (mul_le_mul_of_nonneg_left hnorm_y (one_div_nonneg.mpr hq_pos.le))
      _ = 1 := by rw [mul_one, mul_one, hpq]
  have heq :
      (fun i : Fin n ↦ (x i * y i) / (A * B)) = (A * B)⁻¹ • (fun i : Fin n ↦ x i * y i) := by
    ext i; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [heq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hA_pos hB_pos)),
    inv_mul_le_iff₀ (mul_pos hA_pos hB_pos), mul_one] at hphi_le
  exact hphi_le

/-- **Symmetric gauge Cauchy–Schwarz inequality**:
`Φ (fun i ↦ x i * y i) ≤ (Φ (fun i ↦ x i ^ 2)) ^ (1 / 2) * (Φ (fun i ↦ y i ^ 2)) ^ (1 / 2)`. -/
theorem apply_mul_le_sqrt {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) (x y : Fin n → ℝ) :
    Φ (fun i ↦ x i * y i) ≤
      (Φ (fun i ↦ x i ^ 2)) ^ (1 / 2 : ℝ) * (Φ (fun i ↦ y i ^ 2)) ^ (1 / 2 : ℝ) := by
  have h := hΦ.apply_mul_le_rpow (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num) x y
  simpa only [Real.rpow_two, sq_abs] using h

private lemma add_rpow_le_rpow_add_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg ha hab.le) (div_le_one_of_le₀ (by linarith) hab.le) hp0.le hp1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hb hab.le) (div_le_one_of_le₀ (by linarith) hab.le) hp0.le hp1
    have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by rw [← add_div, div_self hab.ne']
        _ ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := add_le_add h1 h2
    calc (a + b) ^ p = 1 * (a + b) ^ p := (one_mul _).symm
      _ ≤ ((a / (a + b)) ^ p + (b / (a + b)) ^ p) * (a + b) ^ p :=
            mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab.le p)
      _ = (a / (a + b)) ^ p * (a + b) ^ p + (b / (a + b)) ^ p * (a + b) ^ p := add_mul _ _ _
      _ = a ^ p + b ^ p := by
            rw [← Real.mul_rpow (div_nonneg ha hab.le) hab.le,
              ← Real.mul_rpow (div_nonneg hb hab.le) hab.le,
              div_mul_cancel₀ a hab.ne', div_mul_cancel₀ b hab.ne']

/-- **Sub-$1$ quasi-triangle inequality for symmetric gauges**: for `0 < p < 1`,
`(Φ (fun i ↦ |x i + y i| ^ p)) ^ (1 / p) ≤`
`2 ^ (1 / p - 1) * ((Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) + (Φ (fun i ↦ |y i| ^ p)) ^ (1 / p))`. -/
theorem rpow_add_le_quasi {n : ℕ} {Φ : Seminorm ℝ (Fin n → ℝ)}
    (hΦ : Φ.IsSymmetricGauge) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : Fin n → ℝ) :
    (Φ (fun i ↦ |x i + y i| ^ p)) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p - 1) *
        ((Φ (fun i ↦ |x i| ^ p)) ^ (1 / p) + (Φ (fun i ↦ |y i| ^ p)) ^ (1 / p)) := by
  have habs_coord :
      |(fun i : Fin n ↦ |x i + y i| ^ p)| ≤
        |(fun i : Fin n ↦ |x i| ^ p + |y i| ^ p)| := fun i ↦ by
    have hl : 0 ≤ |x i + y i| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have hr : 0 ≤ |x i| ^ p + |y i| ^ p :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)
    simp only [Pi.abs_apply, abs_of_nonneg hl, abs_of_nonneg hr]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le).trans
      (add_rpow_le_rpow_add_of_le_one (abs_nonneg _) (abs_nonneg _) hp0 hp1.le)
  set u : ℝ := Φ (fun i ↦ |x i| ^ p)
  set v : ℝ := Φ (fun i ↦ |y i| ^ p)
  have hu : 0 ≤ u := apply_nonneg Φ _
  have hv : 0 ≤ v := apply_nonneg Φ _
  have hphi_le : Φ (fun i ↦ |x i + y i| ^ p) ≤ u + v :=
    (hΦ.apply_le_of_abs_le habs_coord).trans (map_add_le_add Φ _ _)
  set r : ℝ := 1 / p
  have hr1 : 1 ≤ r := one_le_one_div hp0 hp1.le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hconv := (convexOn_rpow hr1).2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  have hmid : (u + v) ^ r ≤ (2 : ℝ) ^ (r - 1) * (u ^ r + v ^ r) := by
    have hdiv : ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ^ r = (u + v) ^ r / (2 : ℝ) ^ r := by
      rw [← mul_add, mul_comm (1 / 2 : ℝ), ← div_eq_mul_one_div,
        Real.div_rpow (add_nonneg hu hv) (by norm_num)]
    rw [smul_eq_mul, smul_eq_mul, hdiv, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) r)] at hconv
    have hpow : (2 : ℝ) ^ r * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 1) := by
      rw [one_div, ← Real.rpow_neg_one 2, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
    calc (u + v) ^ r ≤ (1 / 2 * u ^ r + 1 / 2 * v ^ r) * (2 : ℝ) ^ r := hconv
      _ = ((2 : ℝ) ^ r * (1 / 2 : ℝ)) * (u ^ r + v ^ r) := by ring
      _ = (2 : ℝ) ^ (r - 1) * (u ^ r + v ^ r) := by rw [hpow]
  exact (Real.rpow_le_rpow (apply_nonneg Φ _) hphi_le hr_pos.le).trans hmid

private lemma sSup_image_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    sSup ((c * ·) '' S) = c * sSup S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have himg : ((0 : ℝ) * ·) '' S = {0} := by
        ext z; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x, hx, h.symm⟩⟩
      rw [himg, csSup_singleton, zero_mul]
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · by_cases hbdd : BddAbove S
      · obtain ⟨M, hM⟩ := hbdd
        have hbdd' : BddAbove ((c * ·) '' S) := ⟨c * M, by
          rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hx) hc_pos.le⟩
        refine le_antisymm (csSup_le (hne.image _) ?_) ?_
        · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ hx) hc_pos.le
        · rw [← le_div_iff₀' hc_pos]; refine csSup_le hne fun x hx ↦ ?_
          rw [le_div_iff₀' hc_pos]; exact le_csSup hbdd' ⟨x, hx, rfl⟩
      · have hnbdd' : ¬ BddAbove ((c * ·) '' S) := by
          rintro ⟨M, hM⟩; apply hbdd; refine ⟨M / c, fun x hx ↦ ?_⟩
          rw [le_div_iff₀ hc_pos, mul_comm]; exact hM ⟨x, hx, rfl⟩
        rw [Real.sSup_of_not_bddAbove hnbdd', Real.sSup_of_not_bddAbove hbdd, mul_zero]

private lemma quotientGauge_set_eq_empty (f g : Seminorm ℝ (Fin 0 → ℝ)) (x : Fin 0 → ℝ) :
    { f (fun i ↦ y i * x i) / g y | (y : Fin 0 → ℝ) (_ : y ≠ 0) } = ∅ := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun y hy ↦ False.elim (hy (Subsingleton.elim y 0))

private lemma quotientGauge_set_zero {n : ℕ} (hn : 0 < n) (f g : Seminorm ℝ (Fin n → ℝ)) :
    { f (fun i ↦ y i * (0 : Fin n → ℝ) i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) } = {0} := by
  ext z
  simp only [Pi.zero_apply, mul_zero, show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl,
    map_zero, zero_div, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨Pi.single ⟨0, hn⟩ 1, single_one_ne_zero ⟨0, hn⟩, h.symm⟩⟩

private lemma quotientGauge_term_le {n : ℕ} {f g : Seminorm ℝ (Fin n → ℝ)}
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) (i₀ : Fin n) (x y : Fin n → ℝ)
    (hy : y ≠ 0) :
    f (fun i ↦ y i * x i) / g y ≤ (g (Pi.single i₀ 1))⁻¹ * f x := by
  have hc₀ : 0 < g (Pi.single i₀ 1) := hg_pos _ (single_one_ne_zero i₀)
  have hy_coord : ∀ i : Fin n, |y i| ≤ (g (Pi.single i₀ 1))⁻¹ * g y := fun i ↦ by
    have hperm : (Pi.single i (1 : ℝ)) = (Pi.single i₀ (1 : ℝ)) ∘ Equiv.swap i₀ i := by
      ext r; rcases eq_or_ne r i with rfl | hri
      · simp
      · have hne : Equiv.swap i₀ i r ≠ i₀ := fun h ↦
          hri ((Equiv.swap i₀ i).injective (h.trans (Equiv.swap_apply_right i₀ i).symm))
        simp [hri, hne]
    have hgi : g (Pi.single i 1) = g (Pi.single i₀ 1) := by rw [hperm, hg.map_comp_perm]
    have habs_le : |y i • Pi.single i (1 : ℝ)| ≤ |y| := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    have hmul : g (Pi.single i₀ 1) * |y i| ≤ g y := by
      calc g (Pi.single i₀ 1) * |y i| = |y i| * g (Pi.single i 1) := by rw [hgi, mul_comm]
        _ = g (y i • Pi.single i (1 : ℝ)) := by rw [map_smul_eq_mul, Real.norm_eq_abs]
        _ ≤ g y := hg.apply_le_of_abs_le habs_le
    exact (le_inv_mul_iff₀ hc₀).mpr hmul
  have habs_yx : |(fun i : Fin n ↦ y i * x i)| ≤ |(((g (Pi.single i₀ 1))⁻¹ * g y) • x)| := by
    intro i; have hnn : 0 ≤ (g (Pi.single i₀ 1))⁻¹ * g y :=
      mul_nonneg (inv_nonneg.mpr hc₀.le) (apply_nonneg g y)
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hy_coord i) (abs_nonneg (x i))
  have hgy_pos : 0 < g y := hg_pos y hy
  have hf_le : f (fun i ↦ y i * x i) ≤ ((g (Pi.single i₀ 1))⁻¹ * g y) * f x := by
    calc f (fun i ↦ y i * x i)
        ≤ f (((g (Pi.single i₀ 1))⁻¹ * g y) • x) := hf.apply_le_of_abs_le habs_yx
      _ = ((g (Pi.single i₀ 1))⁻¹ * g y) * f x := by
            rw [map_smul_eq_mul, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc₀.le) hgy_pos.le)]
  rw [div_le_iff₀ hgy_pos]; nlinarith

private lemma bddAbove_quotientGauge_set {n : ℕ} {f g : Seminorm ℝ (Fin n → ℝ)}
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) (x : Fin n → ℝ) :
    BddAbove { f (fun i ↦ y i * x i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) } := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [quotientGauge_set_eq_empty]; exact bddAbove_empty
  · refine ⟨(g (Pi.single ⟨0, hn⟩ 1))⁻¹ * f x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; exact quotientGauge_term_le hf hg hg_pos ⟨0, hn⟩ x y hy

/-- The **Bhatia–Davis quotient gauge** `(f ÷ g) x = sup_{y ≠ 0} f(y * x) / g(y)`. -/
@[expose]
def quotientGauge {n : ℕ} (f g : Seminorm ℝ (Fin n → ℝ))
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) : Seminorm ℝ (Fin n → ℝ) where
  toFun x := sSup { f (fun i ↦ y i * x i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) }
  map_zero' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [quotientGauge_set_eq_empty, Real.sSup_empty]
    · rw [quotientGauge_set_zero hn f g, csSup_singleton]
  add_le' x z := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [quotientGauge_set_eq_empty, quotientGauge_set_eq_empty, quotientGauge_set_eq_empty,
        Real.sSup_empty, add_zero]
    · refine csSup_le ⟨_, Pi.single ⟨0, hn⟩ 1, single_one_ne_zero ⟨0, hn⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hgy : 0 < g y := hg_pos y hy
      have hadd_f :
          f (fun i ↦ y i * (x + z) i) ≤ f (fun i ↦ y i * x i) + f (fun i ↦ y i * z i) := by
        have heq : (fun i : Fin n ↦ y i * (x + z) i) =
            (fun i ↦ y i * x i) + (fun i ↦ y i * z i) := by ext i; simp [mul_add]
        rw [heq]; exact map_add_le_add f _ _
      calc f (fun i ↦ y i * (x + z) i) / g y
          ≤ (f (fun i ↦ y i * x i) + f (fun i ↦ y i * z i)) / g y :=
              div_le_div_of_nonneg_right hadd_f hgy.le
        _ = f (fun i ↦ y i * x i) / g y + f (fun i ↦ y i * z i) / g y := add_div _ _ _
        _ ≤ sSup { f (fun i ↦ y' i * x i) / g y' | (y' : Fin n → ℝ) (_ : y' ≠ 0) } +
              sSup { f (fun i ↦ y' i * z i) / g y' | (y' : Fin n → ℝ) (_ : y' ≠ 0) } :=
              add_le_add
                (le_csSup (bddAbove_quotientGauge_set hf hg hg_pos x) ⟨y, hy, rfl⟩)
                (le_csSup (bddAbove_quotientGauge_set hf hg hg_pos z) ⟨y, hy, rfl⟩)
  neg' x := by
    congr 1; ext z; simp only [Set.mem_ofPred_eq, Pi.neg_apply, mul_neg]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, ?_⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, ?_⟩⟩
    · rwa [show (fun i : Fin n ↦ -(y i * x i)) = -(fun i ↦ y i * x i) from rfl,
        map_neg_eq_map] at h
    · rw [show (fun i : Fin n ↦ -(y i * x i)) = -(fun i ↦ y i * x i) from rfl, map_neg_eq_map]
      exact h
  smul' c x := by
    rw [Real.norm_eq_abs]
    rcases eq_or_ne c 0 with rfl | hc
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [quotientGauge_set_eq_empty, Real.sSup_empty, abs_zero, zero_mul]
      · have hzero : { f (fun i ↦ y i * ((0 : ℝ) • x) i) / g y |
            (y : Fin n → ℝ) (_ : y ≠ 0) } = {0} := by
          simpa [Pi.smul_apply] using quotientGauge_set_zero hn f g
        rw [hzero, csSup_singleton, abs_zero, zero_mul]
    · have hset : { f (fun i ↦ y i * (c • x) i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) } =
          (|c| * ·) '' { f (fun i ↦ y i * x i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) } := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Pi.smul_apply, smul_eq_mul]
        have hmul_eq : ∀ y : Fin n → ℝ,
            f (fun i ↦ y i * (c * x i)) / g y = |c| * (f (fun i ↦ y i * x i) / g y) := fun y ↦ by
          have heq : (fun i : Fin n ↦ y i * (c * x i)) = c • (fun i ↦ y i * x i) := by
            ext i; simp [mul_left_comm]
          rw [heq, map_smul_eq_mul, Real.norm_eq_abs, mul_div_assoc]
        exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, h ▸ (hmul_eq y).symm⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h ▸ hmul_eq y⟩⟩
      rw [hset, sSup_image_mul_of_nonneg (abs_nonneg c)]

/-- Unapplied function expansion of `Seminorm.IsSymmetricGauge.quotientGauge`. -/
theorem quotientGauge_def {n : ℕ} (f g : Seminorm ℝ (Fin n → ℝ))
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) :
    ⇑(quotientGauge f g hf hg hg_pos) =
      fun x ↦ sSup { f (fun i ↦ y i * x i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) } := rfl

/-- Evaluation of `Seminorm.IsSymmetricGauge.quotientGauge` at `x`. -/
@[simp, grind =]
theorem quotientGauge_apply {n : ℕ} (f g : Seminorm ℝ (Fin n → ℝ))
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) (x : Fin n → ℝ) :
    (quotientGauge f g hf hg hg_pos) x =
      sSup { f (fun i ↦ y i * x i) / g y | (y : Fin n → ℝ) (_ : y ≠ 0) } := rfl

/-- The Bhatia–Davis quotient `f ÷ g` of two symmetric gauges is a symmetric gauge. -/
theorem isSymmetricGauge_quotientGauge {n : ℕ} (f g : Seminorm ℝ (Fin n → ℝ))
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) :
    (quotientGauge f g hf hg hg_pos).IsSymmetricGauge where
  map_comp_perm σ x := by
    simp only [quotientGauge_apply]; congr 1; ext z
    simp only [Set.mem_ofPred_eq, Function.comp_apply]; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y ∘ σ.symm, fun h0 ↦ hy (funext fun i ↦ by simpa using congrFun h0 (σ i)), ?_⟩
      have hcomp : (fun i : Fin n ↦ (y ∘ σ.symm) i * x i) ∘ σ = fun i ↦ y i * x (σ i) := by
        ext i; simp
      rw [← hcomp, hf.map_comp_perm, hg.map_comp_perm]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y ∘ σ, fun h0 ↦ hy (funext fun i ↦ by simpa using congrFun h0 (σ.symm i)), ?_⟩
      have hcomp : (fun i : Fin n ↦ (y ∘ σ) i * x (σ i)) = (fun i ↦ y i * x i) ∘ σ := rfl
      rw [hcomp, hf.map_comp_perm, hg.map_comp_perm]
  map_update_neg x i₀ := by
    simp only [quotientGauge_apply]; congr 1; ext z; simp only [Set.mem_ofPred_eq]
    have hupd_eq : ∀ y : Fin n → ℝ,
        (fun i ↦ Function.update y i₀ (-y i₀) i * Function.update x i₀ (-x i₀) i) =
          fun i ↦ y i * x i := fun y ↦ by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [hi]
    have hupd_symm : ∀ y : Fin n → ℝ,
        (fun i ↦ Function.update y i₀ (-y i₀) i * x i) =
          fun i ↦ y i * Function.update x i₀ (-x i₀) i := fun y ↦ by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [hi]
    have hupd_ne : ∀ y : Fin n → ℝ, y ≠ 0 → Function.update y i₀ (-y i₀) ≠ 0 := fun y hy h0 ↦
      hy (funext fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hi
        · simpa using congrFun h0 i
        · simpa [hi] using congrFun h0 i)
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Function.update y i₀ (-y i₀), hupd_ne y hy, by rw [hupd_symm y, hg.map_update_neg]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Function.update y i₀ (-y i₀), hupd_ne y hy, by rw [hupd_eq y, hg.map_update_neg]⟩

/-- **Sorted-cone reduction of the Bhatia–Davis quotient**: the supremum defining
`(f ÷ g) x` over all nonzero `y : Fin n → ℝ` equals the supremum over nonzero antitone nonnegative
tuples `y` paired with `decSort |x|`. -/
theorem quotientGauge_apply_eq_sSup_decSort {n : ℕ} (f g : Seminorm ℝ (Fin n → ℝ))
    (hf : f.IsSymmetricGauge) (hg : g.IsSymmetricGauge)
    (hg_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < g y) (x : Fin n → ℝ) :
    (quotientGauge f g hf hg hg_pos) x =
      sSup { f (fun i ↦ y i * decSort (fun j ↦ |x j|) i) / g y |
        (y : Fin n → ℝ) (_ : y ≠ 0 ∧ Antitone y ∧ 0 ≤ y) } := by
  rw [quotientGauge_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 : { f (fun i ↦ y i * decSort (fun j ↦ |x j|) i) / g y |
        (y : Fin 0 → ℝ) (_ : y ≠ 0 ∧ Antitone y ∧ 0 ≤ y) } = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun y hy ↦ False.elim (hy.1 (Subsingleton.elim y 0))
    rw [quotientGauge_set_eq_empty, h2]
  have hy₀_ne : (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) ≠ 0 :=
    single_one_ne_zero ⟨0, hn⟩
  have hy₀_anti : Antitone (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) := fun i j hij ↦ by
    by_cases hi : i = ⟨0, hn⟩
    · by_cases hj : j = ⟨0, hn⟩
      · simp [hi, hj]
      · simp [hi, hj]
    · have hj : j ≠ ⟨0, hn⟩ := fun h ↦
        hi (Fin.ext (Nat.eq_zero_of_le_zero (by rw [h] at hij; exact hij)))
      simp [hi, hj]
  have hy₀_nn : (0 : Fin n → ℝ) ≤ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := fun i ↦ by
    by_cases hi : i = ⟨0, hn⟩
    · simp [hi]
    · simp [hi]
  have hbdd_rhs : BddAbove { f (fun i ↦ y i * decSort (fun j ↦ |x j|) i) / g y |
      (y : Fin n → ℝ) (_ : y ≠ 0 ∧ Antitone y ∧ 0 ≤ y) } := by
    refine ⟨(g (Pi.single ⟨0, hn⟩ 1))⁻¹ * f (decSort (fun j ↦ |x j|)), ?_⟩
    rintro _ ⟨y, ⟨hy, _, _⟩, rfl⟩
    exact quotientGauge_term_le hf hg hg_pos ⟨0, hn⟩ (decSort (fun j ↦ |x j|)) y hy
  refine le_antisymm
    (csSup_le ⟨_, Pi.single ⟨0, hn⟩ 1, hy₀_ne, rfl⟩ ?_)
    (csSup_le ⟨_, Pi.single ⟨0, hn⟩ 1, ⟨hy₀_ne, hy₀_anti, hy₀_nn⟩, rfl⟩ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    set ay : Fin n → ℝ := fun j ↦ |y j|
    set ax : Fin n → ℝ := fun j ↦ |x j|
    set y' : Fin n → ℝ := decSort ay
    have hy'_ne : y' ≠ 0 := fun h0 ↦ hy (funext fun j ↦ abs_eq_zero.mp <| by
      have hcomp : |y j| = y' ((Tuple.sortDesc ay).symm j) := by
        dsimp only [y', ay]; rw [decSort_eq_comp_sortDesc]; simp
      rw [hcomp, h0, Pi.zero_apply])
    have hy'_nn : (0 : Fin n → ℝ) ≤ y' := fun i ↦ by
      dsimp only [y', ay]; rw [decSort_eq_comp_sortDesc]; exact abs_nonneg _
    have hgy : g y' = g y := by
      change g (decSort ay) = g y; rw [hg.apply_decSort_eq]; exact hg.map_abs y
    have hfy : f (fun i ↦ y i * x i) ≤ f (fun i ↦ y' i * decSort ax i) := by
      have hax_nn : ∀ i : Fin n, 0 ≤ decSort ax i := fun i ↦ by
        rw [decSort_eq_comp_sortDesc]; exact abs_nonneg _
      calc f (fun i ↦ y i * x i)
          = f (fun i ↦ |y i * x i|) := (hf.map_abs (fun i ↦ y i * x i)).symm
        _ ≤ f (fun i ↦ y' i * decSort ax i) :=
              hf.apply_le_of_weaklySubmajorizedBy
                (fun _ ↦ abs_nonneg _)
                (fun i ↦ mul_nonneg (hy'_nn i) (hax_nn i))
                (weaklySubmajorizedBy_abs_mul_decSort_abs y x)
    calc f (fun i ↦ y i * x i) / g y
        ≤ f (fun i ↦ y' i * decSort ax i) / g y' := by
            rw [hgy]; exact div_le_div_of_nonneg_right hfy (hg_pos y hy).le
      _ ≤ sSup { f (fun i ↦ y'' i * decSort ax i) / g y'' |
            (y'' : Fin n → ℝ) (_ : y'' ≠ 0 ∧ Antitone y'' ∧ 0 ≤ y'') } :=
            le_csSup hbdd_rhs ⟨y', ⟨hy'_ne, decSort_antitone ay, hy'_nn⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, _, _⟩, rfl⟩
    set σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun j ↦ |x j|)
    set y' : Fin n → ℝ := y ∘ σ.symm
    have hy'_ne : y' ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by simpa [y'] using congrFun h0 (σ i))
    have hgy : g y' = g y := hg.map_comp_perm σ.symm y
    have hfy : f (fun i ↦ y i * decSort (fun j ↦ |x j|) i) = f (fun j ↦ y' j * x j) := by
      have hperm_rhs : f (fun j ↦ y' j * x j) = f ((fun j ↦ y' j * x j) ∘ σ) :=
        (hf.map_comp_perm σ (fun j ↦ y' j * x j)).symm
      rw [hperm_rhs, ← hf.map_abs (fun i ↦ y i * decSort (fun j ↦ |x j|) i),
        ← hf.map_abs ((fun j ↦ y' j * x j) ∘ σ)]
      congr 1; ext i; simp [y', σ, decSort_eq_comp_sortDesc, abs_mul]
    rw [hfy, ← hgy]
    exact le_csSup (bddAbove_quotientGauge_set hf hg hg_pos x) ⟨y', hy'_ne, rfl⟩

/-- **Self-quotient bound for symmetric gauges**: on nonempty `Fin n`,
`(f ÷ f) x ≤ (f (e_{i₀}))⁻¹ * f x`. -/
theorem quotientGauge_self_le {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (hf : f.IsSymmetricGauge) (hf_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < f y)
    (i₀ : Fin n) (x : Fin n → ℝ) :
    (quotientGauge f f hf hf hf_pos) x ≤ (f (Pi.single i₀ 1))⁻¹ * f x := by
  rw [quotientGauge_apply]; refine csSup_le ⟨_, Pi.single i₀ 1, single_one_ne_zero i₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; exact quotientGauge_term_le hf hf hf_pos i₀ x y hy

end GaugeOperations

end Seminorm.IsSymmetricGauge
