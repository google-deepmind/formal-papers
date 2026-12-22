/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.FrobeniusDeterminant
public import PaperLib.Analysis.RuijsenaarsMacdonald.ThetaVanishing

/-!
# String Specialization of Kajihara--Noumi Multiple Elliptic Hypergeometric Duality

This module defines the Kajihara--Noumi multiple elliptic hypergeometric summand
`RuijsenaarsMacdonald.kajiharaNoumiTerm` and sum `RuijsenaarsMacdonald.kajiharaNoumiSum`, and
proves the terminating string specialization `RuijsenaarsMacdonald.kajiharaNoumi_duality_neg_nat`
at $a_i = -M_i \delta$ and $b_k = -N_k \delta$ ($\sum M_i = \sum N_k$) by specializing
`RuijsenaarsMacdonald.ruijsenaars_kernel_DD_sum` to the strings $x_i + s \delta$
($0 \le s < M_i$) and $y_k + (t + 1) \delta$ ($0 \le t < N_k$).

## Main declarations

* `RuijsenaarsMacdonald.kajiharaNoumiTerm`, `RuijsenaarsMacdonald.kajiharaNoumiTerm_def`: single
  multi-index summand of the Kajihara--Noumi elliptic hypergeometric series.
* `RuijsenaarsMacdonald.kajiharaNoumiSum`, `RuijsenaarsMacdonald.kajiharaNoumiSum_def`: sum of
  `kajiharaNoumiTerm` over all $\mu : \mathrm{Fin}\,m \to \mathbb{N}$ with $\sum_i \mu_i = r$.
* `RuijsenaarsMacdonald.kajiharaNoumi_duality_neg_nat`: terminating string specialization of
  Kajihara--Noumi duality at $a_i = -M_i \delta$, $b_k = -N_k \delta$ derived from
  `RuijsenaarsMacdonald.ruijsenaars_kernel_DD_sum` under string non-vanishing hypotheses.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

open scoped BigOperators

namespace RuijsenaarsMacdonald

/-! ### 1. Kajihara--Noumi sums and string specialization from the `(DD)` kernel sum -/

section StringSpecialization

/-- Single $\mu$-summand of the Kajihara--Noumi multiple elliptic hypergeometric series. -/
@[expose] public noncomputable def kajiharaNoumiTerm (f : ℂ → ℂ) {m n : ℕ} (x a : Fin m → ℂ)
    (y b : Fin n → ℂ) (δ : ℂ) (μ : Fin m → ℕ) : ℂ :=
  (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
    (∏ i : Fin m, ∏ j : Fin m,
      thetaShiftFac f (x i - x j + a j) δ (μ i) /
        thetaShiftFac f (x i - x j + δ) δ (μ i)) *
    (∏ i : Fin m, ∏ k : Fin n,
      thetaShiftFac f (x i + y k - b k) δ (μ i) /
        thetaShiftFac f (x i + y k) δ (μ i))

/-- Definitional expansion of `kajiharaNoumiTerm`. -/
public theorem kajiharaNoumiTerm_def (f : ℂ → ℂ) {m n : ℕ} (x a : Fin m → ℂ) (y b : Fin n → ℂ)
    (δ : ℂ) (μ : Fin m → ℕ) :
    kajiharaNoumiTerm f x a y b δ μ =
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin m, ∏ j : Fin m,
          thetaShiftFac f (x i - x j + a j) δ (μ i) /
            thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin m, ∏ k : Fin n,
          thetaShiftFac f (x i + y k - b k) δ (μ i) /
            thetaShiftFac f (x i + y k) δ (μ i)) := rfl

/-- The $(m, n, r)$ Kajihara--Noumi multiple elliptic hypergeometric sum over
$\mu \in \mathbb{N}^m$ with $\sum_i \mu_i = r$. -/
@[expose] public noncomputable def kajiharaNoumiSum (f : ℂ → ℂ) {m n : ℕ} (r : ℕ)
    (x a : Fin m → ℂ) (y b : Fin n → ℂ) (δ : ℂ) : ℂ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r, kajiharaNoumiTerm f x a y b δ μ

/-- Definitional expansion of `kajiharaNoumiSum`. -/
public theorem kajiharaNoumiSum_def (f : ℂ → ℂ) {m n : ℕ} (r : ℕ)
    (x a : Fin m → ℂ) (y b : Fin n → ℂ) (δ : ℂ) :
    kajiharaNoumiSum f r x a y b δ =
      ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r, kajiharaNoumiTerm f x a y b δ μ := rfl

private lemma prod_Ico_div_succ {K : Type*} [Field K] (g : ℕ → K) {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ i, a ≤ i → i ≤ b → g i ≠ 0) :
    (∏ i ∈ Finset.Ico a b, g (i + 1) / g i) = g b / g a := by
  induction b, hab using Nat.le_induction with
  | base => simp [hg a le_rfl le_rfl]
  | succ b hab ih =>
    rw [Finset.prod_Ico_succ_top hab, ih (fun i hi1 hi2 ↦ hg i hi1 (Nat.le_succ_of_le hi2))]
    have ha := hg a le_rfl (Nat.le_succ_of_le hab)
    have hb := hg b hab (Nat.le_succ b)
    have hb1 := hg (b + 1) (Nat.le_succ_of_le hab) le_rfl
    field_simp [ha, hb, hb1]

private lemma prod_Ico_mul_self_mul_Ioc (g : ℤ → ℂ) {l m r : ℤ} (hlm : l ≤ m) (hmr : m ≤ r) :
    (∏ k ∈ Finset.Ico l m, g k) * g m * (∏ k ∈ Finset.Ioc m r, g k) =
      ∏ k ∈ Finset.Icc l r, g k := by
  have h1 : insert m (Finset.Ico l m) = Finset.Icc l m := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
  have h2 : Finset.Icc l m ∪ Finset.Ioc m r = Finset.Icc l r := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc l m) (Finset.Ioc m r) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
  rw [mul_comm (∏ k ∈ Finset.Ico l m, g k) (g m),
    ← Finset.prod_insert (Finset.right_notMem_Ico), h1, ← Finset.prod_union hdisj, h2]

private lemma prod_fin_sq_split {m : ℕ} (P : Fin m → Fin m → ℂ) :
    (∏ i : Fin m, ∏ j : Fin m, P i j) =
      (∏ i : Fin m, P i i) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, P i j * P j i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIoi0 : (∏ j ∈ Finset.Ioi (0 : Fin (m + 1)), P 0 j * P j 0) =
        ∏ j : Fin m, P 0 j.succ * P j.succ 0 := by
      refine (Finset.prod_bij (fun (j : Fin m) _ ↦ j.succ)
        (fun j _ ↦ Finset.mem_Ioi.mpr (Fin.succ_pos j))
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun j hj ↦ ⟨j.pred (ne_of_gt (Finset.mem_Ioi.mp hj)), Finset.mem_univ _,
          Fin.succ_pred _ _⟩) (fun _ _ ↦ rfl)).symm
    have hIoi_succ : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i.succ, P i.succ j * P j i.succ) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, P i.succ j.succ * P j.succ i.succ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      refine (Finset.prod_bij (fun (j : Fin m) _ ↦ j.succ)
        (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
      have hj_pos : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj))
      exact ⟨j.pred hj_pos, Finset.mem_Ioi.mpr
        (Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using Finset.mem_Ioi.mp hj)),
        Fin.succ_pred _ _⟩
    have h1 : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), P i j) =
        P 0 0 * (∏ j : Fin m, P 0 j.succ) * (∏ i : Fin m, P i.succ 0) *
          ∏ i : Fin m, ∏ j : Fin m, P i.succ j.succ := by
      rw [Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ (fun j ↦ P _ j), Finset.prod_mul_distrib]
      ring
    have h2 : (∏ i : Fin (m + 1), P i i) = P 0 0 * ∏ i : Fin m, P i.succ i.succ :=
      Fin.prod_univ_succ _
    have h3 : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, P i j * P j i) =
        (∏ j : Fin m, P 0 j.succ * P j.succ 0) *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, P i.succ j.succ * P j.succ i.succ := by
      rw [Fin.prod_univ_succ, hIoi0, hIoi_succ]
    rw [h1, h2, h3, Finset.prod_mul_distrib]
    have ih' := ih (fun i j ↦ P i.succ j.succ)
    linear_combination (P 0 0 * (∏ j : Fin m, P 0 j.succ) * (∏ i : Fin m, P i.succ 0)) * ih'

private lemma finset_fin_eq_Iio_of_downClosed {M : ℕ} (S : Finset (Fin M))
    (hdown : ∀ s : Fin M, (hs : s.val + 1 < M) → ⟨s.val + 1, hs⟩ ∈ S → s ∈ S) :
    ∀ s : Fin M, s ∈ S ↔ s.val < S.card := by
  have hle_closed : ∀ a b : Fin M, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    have hnat : ∀ d : ℕ, ∀ x y : Fin M, y.val = x.val + d → y ∈ S → x ∈ S := fun d ↦ by
      induction d with
      | zero =>
        intro x y hxy hy
        exact (Fin.ext (by omega) : x = y) ▸ hy
      | succ d ih =>
        intro x y hxy hy
        have hlt : x.val + d < M := by omega
        have hy_lt : y.val < M := y.isLt
        have hs1 : (⟨x.val + d, hlt⟩ : Fin M).val + 1 < M := by simp only; omega
        have heq : (⟨x.val + d + 1, hs1⟩ : Fin M) = y := Fin.ext hxy.symm
        exact ih x ⟨x.val + d, hlt⟩ rfl (hdown ⟨x.val + d, hlt⟩ hs1 (heq ▸ hy))
    exact hnat (b.val - a.val) a b (by omega) hb
  intro s
  constructor
  · intro hs
    have hsub : Finset.univ.filter (fun a : Fin M ↦ a.val ≤ s.val) ⊆ S := fun a ha ↦
      hle_closed a s (Fin.le_def.mpr (Finset.mem_filter.mp ha).2) hs
    have hcard : (Finset.univ.filter (fun a : Fin M ↦ a.val ≤ s.val)).card = s.val + 1 := by
      refine Finset.card_eq_of_equiv_fin (Equiv.ofBijective
        (fun a ↦ ⟨a.val.val, Nat.lt_succ_of_le (Finset.mem_filter.mp a.property).2⟩) ⟨?_, ?_⟩)
      · intro a b hab
        exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hab))
      · intro k
        have hk : k.val < M := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) s.isLt
        exact ⟨⟨⟨k.val, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.isLt⟩⟩,
          Fin.ext rfl⟩
    have hle := Finset.card_le_card hsub
    omega
  · intro hs
    by_contra hns
    have hsub : S ⊆ Finset.univ.filter (fun b : Fin M ↦ b.val < s.val) := fun b hb ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact hns (hle_closed s b (Fin.le_def.mpr (by omega)) hb)
    have hcard : (Finset.univ.filter (fun b : Fin M ↦ b.val < s.val)).card = s.val := by
      refine Finset.card_eq_of_equiv_fin (Equiv.ofBijective
        (fun b ↦ ⟨b.val.val, (Finset.mem_filter.mp b.property).2⟩) ⟨?_, ?_⟩)
      · intro a b hab
        exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hab))
      · intro k
        have hk : k.val < M := lt_trans k.isLt s.isLt
        exact ⟨⟨⟨k.val, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩, Fin.ext rfl⟩
    have hle := Finset.card_le_card hsub
    omega

private lemma prefixSet_card {m : ℕ} (M μ : Fin m → ℕ) (hμ : ∀ i, μ i ≤ M i) :
    (Finset.univ.filter fun u : (i : Fin m) × Fin (M i) ↦ u.2.val < μ u.1).card =
      ∑ i : Fin m, μ i := by
  have heq : (Finset.univ.filter fun u : (i : Fin m) × Fin (M i) ↦ u.2.val < μ u.1) =
      Finset.univ.sigma fun i : Fin m ↦ Finset.univ.filter fun s : Fin (M i) ↦ s.val < μ i := by
    ext ⟨i, s⟩; simp
  rw [heq, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.card_eq_of_equiv_fin (Equiv.ofBijective
    (fun s ↦ ⟨s.val.val, (Finset.mem_filter.mp s.property).2⟩) ⟨?_, ?_⟩)
  · intro a b hab; exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hab))
  · intro k
    have hk : k.val < M i := Nat.lt_of_lt_of_le k.isLt (hμ i)
    exact ⟨⟨⟨k.val, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩, Fin.ext rfl⟩

private lemma dd_prefix_diff_denom_pair {f : ℂ → ℂ}
    [hθ : EllipticDynamicalRMatrix.IsOddRiemannTheta f] (u δ : ℂ) (a b : ℕ)
    (hne : f (u + (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * δ) ≠ 0) :
    (∏ s ∈ Finset.range a, f (u + (((s : ℤ) - (b : ℤ) : ℤ) : ℂ) * δ)) *
        (∏ t ∈ Finset.range b, f (-u + (((t : ℤ) - (a : ℤ) : ℤ) : ℂ) * δ)) =
      (f u / f (u + (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * δ)) *
        thetaShiftFac f (u + δ) δ a * thetaShiftFac f (-u + δ) δ b := by
  apply mul_right_cancel₀ hne
  let g : ℤ → ℂ := fun k ↦ f (u + (k : ℂ) * δ)
  have h1 : (∏ s ∈ Finset.range a, f (u + (((s : ℤ) - (b : ℤ) : ℤ) : ℂ) * δ)) =
      ∏ k ∈ Finset.Ico (-(b : ℤ)) ((a : ℤ) - (b : ℤ)), g k := by
    refine Finset.prod_bij (fun (s : ℕ) _ ↦ (s : ℤ) - (b : ℤ))
      (fun s hs ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨(k + (b : ℤ)).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∏ t ∈ Finset.range b, f (-u + (((t : ℤ) - (a : ℤ) : ℤ) : ℂ) * δ)) =
      (-1 : ℂ) ^ b * ∏ k ∈ Finset.Ioc ((a : ℤ) - (b : ℤ)) (a : ℤ), g k := by
    have hneg : ∀ t : ℕ, f (-u + (((t : ℤ) - (a : ℤ) : ℤ) : ℂ) * δ) = -g ((a : ℤ) - (t : ℤ)) := by
      intro t
      rw [show -u + (((t : ℤ) - (a : ℤ) : ℤ) : ℂ) * δ =
        -(u + (((a : ℤ) - (t : ℤ) : ℤ) : ℂ) * δ) by push_cast; ring, hθ.neg]
    simp_rw [hneg, Finset.prod_neg, Finset.card_range]
    congr 1
    refine Finset.prod_bij (fun (t : ℕ) _ ↦ (a : ℤ) - (t : ℤ))
      (fun t ht ↦ Finset.mem_Ioc.mpr ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨((a : ℤ) - k).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega),
        by have := Finset.mem_Ioc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have h3 : thetaShiftFac f (u + δ) δ a = ∏ k ∈ Finset.Ioc (0 : ℤ) (a : ℤ), g k := by
    rw [thetaShiftFac_def]
    refine Finset.prod_bij (fun (s : ℕ) _ ↦ (s : ℤ) + 1)
      (fun s hs ↦ Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨(k - 1).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega),
        by have := Finset.mem_Ioc.mp hk; omega⟩)
      (fun s _ ↦ by simp only [g]; push_cast; ring_nf)
  have h4 : thetaShiftFac f (-u + δ) δ b =
      (-1 : ℂ) ^ b * ∏ k ∈ Finset.Ico (-(b : ℤ)) 0, g k := by
    rw [thetaShiftFac_def]
    have hneg : ∀ t : ℕ, f (-u + δ + (t : ℂ) * δ) = -g (-((t : ℤ) + 1)) := by
      intro t
      rw [show -u + δ + (t : ℂ) * δ = -(u + ((-((t : ℤ) + 1) : ℤ) : ℂ) * δ) by
        push_cast; ring, hθ.neg]
    simp_rw [hneg, Finset.prod_neg, Finset.card_range]
    congr 1
    refine Finset.prod_bij (fun (t : ℕ) _ ↦ -((t : ℤ) + 1))
      (fun t ht ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨(-k - 1).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hL := prod_Ico_mul_self_mul_Ioc g (l := -(b : ℤ)) (m := (a : ℤ) - b) (r := a)
    (by omega) (by omega)
  have hR := prod_Ico_mul_self_mul_Ioc g (l := -(b : ℤ)) (m := (0 : ℤ)) (r := (a : ℤ))
    (by omega) (by omega)
  have hg0 : g 0 = f u := by simp [g]
  have hga : g ((a : ℤ) - (b : ℤ)) = f (u + (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * δ) := rfl
  have hg_ne : g ((a : ℤ) - (b : ℤ)) ≠ 0 := hne
  rw [h1, h2, h3, h4]
  have hcalc : (∏ k ∈ Finset.Ico (-(b : ℤ)) ((a : ℤ) - b), g k) *
          ((-1 : ℂ) ^ b * ∏ k ∈ Finset.Ioc ((a : ℤ) - b) (a : ℤ), g k) * g ((a : ℤ) - b) =
      (f u / g ((a : ℤ) - b) * ∏ k ∈ Finset.Ioc (0 : ℤ) (a : ℤ), g k) *
        ((-1 : ℂ) ^ b * ∏ k ∈ Finset.Ico (-(b : ℤ)) 0, g k) * g ((a : ℤ) - b) := by
    calc (∏ k ∈ Finset.Ico (-(b : ℤ)) ((a : ℤ) - b), g k) *
            ((-1 : ℂ) ^ b * ∏ k ∈ Finset.Ioc ((a : ℤ) - b) (a : ℤ), g k) * g ((a : ℤ) - b)
        = (-1 : ℂ) ^ b *
            ((∏ k ∈ Finset.Ico (-(b : ℤ)) ((a : ℤ) - b), g k) * g ((a : ℤ) - b) *
              ∏ k ∈ Finset.Ioc ((a : ℤ) - b) (a : ℤ), g k) := by ring
      _ = (-1 : ℂ) ^ b * ∏ k ∈ Finset.Icc (-(b : ℤ)) (a : ℤ), g k := by rw [hL]
      _ = (-1 : ℂ) ^ b *
            ((∏ k ∈ Finset.Ico (-(b : ℤ)) (0 : ℤ), g k) * g 0 *
              ∏ k ∈ Finset.Ioc (0 : ℤ) (a : ℤ), g k) := by rw [hR]
      _ = (f u / g ((a : ℤ) - b) * ∏ k ∈ Finset.Ioc (0 : ℤ) (a : ℤ), g k) *
            ((-1 : ℂ) ^ b * ∏ k ∈ Finset.Ico (-(b : ℤ)) 0, g k) * g ((a : ℤ) - b) := by
          rw [hg0]; field_simp [hg_ne]
  simpa only [hga] using hcalc

private lemma dd_prefix_diff_prod_eq {f : ℂ → ℂ}
    [hθ : EllipticDynamicalRMatrix.IsOddRiemannTheta f]
    {m : ℕ} (M μ : Fin m → ℕ) (hμ : ∀ i, μ i ≤ M i) (x : Fin m → ℂ) (δ : ℂ)
    (hδ : ∀ s : ℤ, s ≠ 0 → s.natAbs ≤ ∑ i, M i → f ((s : ℂ) * δ) ≠ 0)
    (hx : ∀ i j : Fin m, i ≠ j → ∀ s : ℤ, s.natAbs ≤ ∑ i, M i →
      f (x i - x j + (s : ℂ) * δ) ≠ 0) :
    (∏ u ∈ Finset.univ.filter (fun u : (i : Fin m) × Fin (M i) ↦ u.2.val < μ u.1),
        ∏ v ∈ Finset.univ \
            Finset.univ.filter (fun u : (i : Fin m) × Fin (M i) ↦ u.2.val < μ u.1),
          f ((x u.1 + (u.2.val : ℂ) * δ) - (x v.1 + (v.2.val : ℂ) * δ) - δ) /
            f ((x u.1 + (u.2.val : ℂ) * δ) - (x v.1 + (v.2.val : ℂ) * δ))) =
      (-1 : ℂ) ^ (∑ i, μ i) *
        (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin m, ∏ j : Fin m,
          thetaShiftFac f (x i - x j + -(M j : ℂ) * δ) δ (μ i) /
            thetaShiftFac f (x i - x j + δ) δ (μ i)) := by
  let I : Finset ((i : Fin m) × Fin (M i)) :=
    Finset.univ.filter fun u ↦ u.2.val < μ u.1
  have hI_eq :
      I = Finset.univ.sigma fun i ↦ Finset.univ.filter fun s : Fin (M i) ↦ s.val < μ i := by
    ext ⟨i, s⟩; simp [I]
  have hIc_eq : Finset.univ \ I =
      Finset.univ.sigma fun j ↦ Finset.univ.filter fun t : Fin (M j) ↦ μ j ≤ t.val := by
    ext ⟨j, t⟩; simp [I]
  change (∏ u ∈ I, ∏ v ∈ Finset.univ \ I, _) = _
  rw [hIc_eq, hI_eq, Finset.prod_sigma]
  simp_rw [Finset.prod_sigma]
  have hswap : (∏ i : Fin m, ∏ s ∈ Finset.univ.filter (fun s : Fin (M i) ↦ s.val < μ i),
      ∏ j : Fin m, ∏ t ∈ Finset.univ.filter (fun t : Fin (M j) ↦ μ j ≤ t.val),
        f ((x i + (s.val : ℂ) * δ) - (x j + (t.val : ℂ) * δ) - δ) /
          f ((x i + (s.val : ℂ) * δ) - (x j + (t.val : ℂ) * δ))) =
      ∏ i : Fin m, ∏ j : Fin m,
        (∏ s ∈ Finset.range (μ i),
          f (x i - x j + (((s : ℤ) - (M j : ℤ) : ℤ) : ℂ) * δ) /
            f (x i - x j + (((s : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    refine Finset.prod_bij (fun (s : Fin (M i)) _ ↦ s.val)
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) (hμ i)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩, rfl⟩)
      (fun s hs ↦ ?_)
    have hs_lt : s.val < μ i := (Finset.mem_filter.mp hs).2
    have htele : (∏ t ∈ Finset.univ.filter (fun t : Fin (M j) ↦ μ j ≤ t.val),
        f ((x i + (s.val : ℂ) * δ) - (x j + (t.val : ℂ) * δ) - δ) /
          f ((x i + (s.val : ℂ) * δ) - (x j + (t.val : ℂ) * δ))) =
        ∏ t ∈ Finset.Ico (μ j) (M j),
          (fun k : ℕ ↦ f (x i - x j + (((s.val : ℤ) - (k : ℤ) : ℤ) : ℂ) * δ)) (t + 1) /
            (fun k : ℕ ↦ f (x i - x j + (((s.val : ℤ) - (k : ℤ) : ℤ) : ℂ) * δ)) t := by
      refine Finset.prod_bij (fun (t : Fin (M j)) _ ↦ t.val)
        (fun t ht ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun t ht ↦ ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)
        (fun t _ ↦ by congr 2 <;> push_cast <;> ring)
    rw [htele]
    refine prod_Ico_div_succ (K := ℂ)
      (fun k : ℕ ↦ f (x i - x j + (((s.val : ℤ) - (k : ℤ) : ℤ) : ℂ) * δ))
      (hμ j) fun k hk1 hk2 ↦ ?_
    have hle_sum : ((s.val : ℤ) - (k : ℤ)).natAbs ≤ ∑ l, M l := by
      have hmi : M i ≤ ∑ l, M l :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h1 : s.val < M i := Nat.lt_of_lt_of_le hs_lt (hμ i)
      by_cases hij : i = j
      · subst hij; omega
      · have hij_le : M i + M j ≤ ∑ l, M l := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) M (Finset.mem_univ i)
          have hne_ij : j ≠ i := fun h ↦ hij h.symm
          have := Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ j⟩)
          omega
        omega
    by_cases hij : i = j
    · subst hij
      have hne0 : (s.val : ℤ) - (k : ℤ) ≠ 0 := by omega
      simpa using hδ _ hne0 hle_sum
    · exact hx i j hij _ hle_sum
  rw [hswap]
  simp_rw [Finset.prod_div_distrib]
  have hnum : (∏ i : Fin m, ∏ j : Fin m, ∏ s ∈ Finset.range (μ i),
      f (x i - x j + (((s : ℤ) - (M j : ℤ) : ℤ) : ℂ) * δ)) =
      ∏ i : Fin m, ∏ j : Fin m, thetaShiftFac f (x i - x j + -(M j : ℂ) * δ) δ (μ i) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [thetaShiftFac_def]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    congr 1; push_cast; ring
  have hden : (∏ i : Fin m, ∏ j : Fin m, ∏ s ∈ Finset.range (μ i),
      f (x i - x j + (((s : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ)) =
      (-1 : ℂ) ^ (∑ i, μ i) *
        (diffProd f x / diffProd f (fun i ↦ x i + (μ i : ℂ) * δ)) *
        (∏ i : Fin m, ∏ j : Fin m, thetaShiftFac f (x i - x j + δ) δ (μ i)) := by
    rw [prod_fin_sq_split (fun i j ↦ ∏ s ∈ Finset.range (μ i),
        f (x i - x j + (((s : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ)),
      prod_fin_sq_split (fun i j ↦ thetaShiftFac f (x i - x j + δ) δ (μ i))]
    have hdiag : (∏ i : Fin m, ∏ s ∈ Finset.range (μ i),
        f (x i - x i + (((s : ℤ) - (μ i : ℤ) : ℤ) : ℂ) * δ)) =
        (-1 : ℂ) ^ (∑ i, μ i) * ∏ i : Fin m, thetaShiftFac f (x i - x i + δ) δ (μ i) := by
      have hterm (i : Fin m) : (∏ s ∈ Finset.range (μ i),
          f (x i - x i + (((s : ℤ) - (μ i : ℤ) : ℤ) : ℂ) * δ)) =
          (-1 : ℂ) ^ (μ i) * thetaShiftFac f (x i - x i + δ) δ (μ i) := by
        rw [thetaShiftFac_def, ← Finset.prod_range_reflect]
        have hneg (s : ℕ) (hs : s ∈ Finset.range (μ i)) :
            f (x i - x i + ((((μ i - 1 - s : ℕ) : ℤ) - (μ i : ℤ) : ℤ) : ℂ) * δ) =
              -f (x i - x i + δ + (s : ℂ) * δ) := by
          have hslt : s < μ i := Finset.mem_range.mp hs
          have hsub : ((μ i - 1 - s : ℕ) : ℂ) = (μ i : ℂ) - 1 - (s : ℂ) := by
            rw [Nat.cast_sub (by omega : s ≤ μ i - 1), Nat.cast_sub (by omega : 1 ≤ μ i)]
            push_cast; ring
          rw [show x i - x i + ((((μ i - 1 - s : ℕ) : ℤ) - (μ i : ℤ) : ℤ) : ℂ) * δ =
              -(x i - x i + δ + (s : ℂ) * δ) by
            push_cast; rw [hsub]; ring, hθ.neg]
        rw [Finset.prod_congr rfl hneg, Finset.prod_neg, Finset.card_range]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hoff : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
        (∏ s ∈ Finset.range (μ i), f (x i - x j + (((s : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ)) *
          (∏ t ∈ Finset.range (μ j), f (x j - x i + (((t : ℤ) - (μ i : ℤ) : ℤ) : ℂ) * δ))) =
        (diffProd f x / diffProd f (fun i ↦ x i + (μ i : ℂ) * δ)) *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
            thetaShiftFac f (x i - x j + δ) δ (μ i) * thetaShiftFac f (x j - x i + δ) δ (μ j) := by
      have hpair : ∀ i : Fin m, ∀ j ∈ Finset.Ioi i,
          (∏ s ∈ Finset.range (μ i), f (x i - x j + (((s : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ)) *
            (∏ t ∈ Finset.range (μ j), f (x j - x i + (((t : ℤ) - (μ i : ℤ) : ℤ) : ℂ) * δ)) =
          (f (x i - x j) / f ((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ))) *
            (thetaShiftFac f (x i - x j + δ) δ (μ i) *
              thetaShiftFac f (x j - x i + δ) δ (μ j)) := fun i j hj ↦ by
        have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
        have hle_sum : ((μ i : ℤ) - (μ j : ℤ)).natAbs ≤ ∑ l, M l := by
          have h1 : μ i ≤ M i := hμ i
          have h2 : μ j ≤ M j := hμ j
          have hij_le : M i + M j ≤ ∑ l, M l := by
            have := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) M (Finset.mem_univ i)
            have hne_ij : j ≠ i := fun h ↦ hij h.symm
            have := Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ j⟩)
            omega
          omega
        have hne := hx i j hij ((μ i : ℤ) - (μ j : ℤ)) hle_sum
        have hp := dd_prefix_diff_denom_pair (f := f) (x i - x j) δ (μ i) (μ j) hne
        rw [show x j - x i = -(x i - x j) by ring,
          show (x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ) =
            x i - x j + (((μ i : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ by push_cast; ring]
        linear_combination hp
      rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hpair i j hj]
      simp_rw [Finset.prod_mul_distrib, diffProd_def, ← Finset.prod_div_distrib]
    rw [hdiag, hoff]; ring
  have hdx_ne : diffProd f x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      simpa using hx i j (ne_of_lt (Finset.mem_Ioi.mp hj)) 0 (Nat.zero_le _)
  have hdμ_ne : diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have hij := ne_of_lt (Finset.mem_Ioi.mp hj)
      have hle_sum : ((μ i : ℤ) - (μ j : ℤ)).natAbs ≤ ∑ l, M l := by
        have h1 := hμ i; have h2 := hμ j
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) M (Finset.mem_univ i)
        have hne_ij : j ≠ i := fun h ↦ hij h.symm
        have := Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ j⟩)
        omega
      simpa [show (x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ) =
          x i - x j + (((μ i : ℤ) - (μ j : ℤ) : ℤ) : ℂ) * δ by push_cast; ring] using
        hx i j hij _ hle_sum
  have hfac_ne : (∏ i : Fin m, ∏ j : Fin m, thetaShiftFac f (x i - x j + δ) δ (μ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ by
        have hle_sum : ((s : ℤ) + 1).natAbs ≤ ∑ l, M l := by
          have := Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have := hμ i
          omega
        rw [show x i - x j + δ + (s : ℂ) * δ =
          x i - x j + (((s : ℤ) + 1 : ℤ) : ℂ) * δ by push_cast; ring]
        by_cases hij : i = j
        · subst hij
          rw [sub_self, zero_add]
          exact hδ ((s : ℤ) + 1) (by omega) hle_sum
        · exact hx i j hij ((s : ℤ) + 1) hle_sum
  rw [hnum, hden]
  have hm1_ne : (-1 : ℂ) ^ (∑ i, μ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm1_sq : ((-1 : ℂ) ^ (∑ i, μ i)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp [hdx_ne, hdμ_ne, hfac_ne, hm1_ne]
  rw [hm1_sq, one_mul, mul_comm (∏ x_1 : Fin m, ∏ x_2 : Fin m,
    thetaShiftFac f (x x_1 - x x_2 + -((M x_2 : ℂ) * δ)) δ (μ x_1))]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  ring

private lemma dd_prefix_cross_prod_eq {f : ℂ → ℂ} {m n : ℕ}
    (M μ : Fin m → ℕ) (N : Fin n → ℕ) (hμ : ∀ i, μ i ≤ M i)
    (x : Fin m → ℂ) (y : Fin n → ℂ) (δ : ℂ)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, s ≤ M i + N k →
      f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    (∏ u ∈ Finset.univ.filter (fun u : (i : Fin m) × Fin (M i) ↦ u.2.val < μ u.1),
        ∏ q : (k : Fin n) × Fin (N k),
          f ((x u.1 + (u.2.val : ℂ) * δ) + (y q.1 + ((q.2.val : ℂ) + 1) * δ)) /
            f ((x u.1 + (u.2.val : ℂ) * δ) + (y q.1 + ((q.2.val : ℂ) + 1) * δ) - δ)) =
      ∏ i : Fin m, ∏ k : Fin n,
        thetaShiftFac f (x i + y k - -(N k : ℂ) * δ) δ (μ i) /
          thetaShiftFac f (x i + y k) δ (μ i) := by
  have hI_eq : (Finset.univ.filter fun u : (i : Fin m) × Fin (M i) ↦ u.2.val < μ u.1) =
      Finset.univ.sigma fun i ↦ Finset.univ.filter fun s : Fin (M i) ↦ s.val < μ i := by
    ext ⟨i, s⟩; simp
  rw [hI_eq, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hswap : (∏ s ∈ Finset.univ.filter (fun s : Fin (M i) ↦ s.val < μ i),
      ∏ q : (k : Fin n) × Fin (N k),
        f ((x i + (s.val : ℂ) * δ) + (y q.1 + ((q.2.val : ℂ) + 1) * δ)) /
          f ((x i + (s.val : ℂ) * δ) + (y q.1 + ((q.2.val : ℂ) + 1) * δ) - δ)) =
      ∏ k : Fin n, ∏ s ∈ Finset.range (μ i),
        f (x i + y k + (N k : ℂ) * δ + (s : ℂ) * δ) / f (x i + y k + (s : ℂ) * δ) := by
    simp_rw [Fintype.prod_sigma]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    refine Finset.prod_bij (fun (s : Fin (M i)) _ ↦ s.val)
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) (hμ i)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩, rfl⟩)
      (fun s hs ↦ ?_)
    have hs_lt : s.val < μ i := (Finset.mem_filter.mp hs).2
    have htele : (∏ t : Fin (N k),
        f ((x i + (s.val : ℂ) * δ) + (y k + ((t.val : ℂ) + 1) * δ)) /
          f ((x i + (s.val : ℂ) * δ) + (y k + ((t.val : ℂ) + 1) * δ) - δ)) =
        ∏ t ∈ Finset.Ico 0 (N k),
          (fun j : ℕ ↦ f (x i + y k + ((s.val + j : ℕ) : ℂ) * δ)) (t + 1) /
            (fun j : ℕ ↦ f (x i + y k + ((s.val + j : ℕ) : ℂ) * δ)) t := by
      rw [Nat.Ico_zero_eq_range]
      refine Finset.prod_bij (fun (t : Fin (N k)) _ ↦ t.val)
        (fun t _ ↦ Finset.mem_range.mpr t.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun t ht ↦ ⟨⟨t, Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩)
        (fun t _ ↦ by congr 2 <;> push_cast <;> ring)
    rw [htele]
    have hdiv := prod_Ico_div_succ (K := ℂ)
      (fun j : ℕ ↦ f (x i + y k + ((s.val + j : ℕ) : ℂ) * δ))
      (Nat.zero_le (N k)) fun j _ hj ↦ hxy i k (s.val + j) (by have := hμ i; omega)
    rw [hdiv]
    congr 1
    congr 1; push_cast; ring
  rw [hswap]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_div_distrib, thetaShiftFac_def, thetaShiftFac_def]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add]

/-- **Terminating string specialization of Kajihara--Noumi duality**: for any
$M : \mathrm{Fin}\,m \to \mathbb{N}$ and $N : \mathrm{Fin}\,n \to \mathbb{N}$ with
$\sum M_i = \sum N_k$, setting $a_i = -M_i \delta$ and $b_k = -N_k \delta$ gives the
Kajihara--Noumi $(m, n, r)$ duality identity under the string non-vanishing hypotheses
$f(s\delta) \ne 0$ ($0 < |s| \le \sum M_i$), $f(x_i - x_j + s\delta) \ne 0$ ($i \ne j$,
$|s| \le \sum M_i$), $f(y_k - y_l + s\delta) \ne 0$ ($k \ne l$, $|s| \le \sum M_i$), and
$f(x_i + y_k + s\delta) \ne 0$ ($0 \le s \le M_i + N_k$), derived from
`RuijsenaarsMacdonald.ruijsenaars_kernel_DD_sum`. -/
public theorem kajiharaNoumi_duality_neg_nat {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} (r : ℕ) (M : Fin m → ℕ) (N : Fin n → ℕ)
    (hMN : ∑ i, M i = ∑ k, N k) (x : Fin m → ℂ) (y : Fin n → ℂ) (δ : ℂ)
    (hδ : ∀ s : ℤ, s ≠ 0 → s.natAbs ≤ ∑ i, M i → f ((s : ℂ) * δ) ≠ 0)
    (hx : ∀ i j : Fin m, i ≠ j → ∀ s : ℤ, s.natAbs ≤ ∑ i, M i →
      f (x i - x j + (s : ℂ) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → ∀ s : ℤ, s.natAbs ≤ ∑ i, M i →
      f (y k - y l + (s : ℂ) * δ) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, s ≤ M i + N k →
      f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    kajiharaNoumiSum f r x (fun i ↦ -(M i : ℂ) * δ) y (fun k ↦ -(N k : ℂ) * δ) δ =
      kajiharaNoumiSum f r y (fun k ↦ -(N k : ℂ) * δ) x (fun i ↦ -(M i : ℂ) * δ) δ := by
  classical
  let instθ : EllipticDynamicalRMatrix.IsOddRiemannTheta f := hf.isOddRiemannTheta
  set S : ℕ := ∑ i, M i
  let α := (i : Fin m) × Fin (M i)
  let β := (k : Fin n) × Fin (N k)
  let eα : α ≃ Fin S := Fintype.equivFinOfCardEq (by simp [α, S])
  let eβ : β ≃ Fin S := Fintype.equivFinOfCardEq (by simp [β, S, hMN])
  let z₀ : α → ℂ := fun u ↦ x u.1 + (u.2.val : ℂ) * δ
  let w₀ : β → ℂ := fun q ↦ y q.1 + ((q.2.val : ℂ) + 1) * δ
  let z : Fin S → ℂ := z₀ ∘ eα.symm
  let w : Fin S → ℂ := w₀ ∘ eβ.symm
  have hDD := ruijsenaars_kernel_DD_sum (z := z) (w := w) (δ := -δ)
    hf.differentiable hf.exists_ne_zero r ?_ ?_ ?_
  · have hside {p₁ p₂ : ℕ} (M' : Fin p₁ → ℕ) (N' : Fin p₂ → ℕ)
        (u₀ : ((i : Fin p₁) × Fin (M' i)) → ℂ) (v₀ : ((k : Fin p₂) × Fin (N' k)) → ℂ)
        (e₁ : ((i : Fin p₁) × Fin (M' i)) ≃ Fin S)
        (e₂ : ((k : Fin p₂) × Fin (N' k)) ≃ Fin S)
        (x' : Fin p₁ → ℂ) (y' : Fin p₂ → ℂ) (off₂ : ℂ)
        (hu₀ : ∀ u, u₀ u = x' u.1 + (u.2.val : ℂ) * δ + off₂)
        (hv₀ : ∀ q, v₀ q = y' q.1 + ((q.2.val : ℂ) + 1) * δ - off₂)
        (hδ' : ∀ s : ℤ, s ≠ 0 → s.natAbs ≤ ∑ i, M' i → f ((s : ℂ) * δ) ≠ 0)
        (hx' : ∀ i j : Fin p₁, i ≠ j → ∀ s : ℤ, s.natAbs ≤ ∑ i, M' i →
          f (x' i - x' j + (s : ℂ) * δ) ≠ 0)
        (hxy' : ∀ i : Fin p₁, ∀ k : Fin p₂, ∀ s : ℕ, s ≤ M' i + N' k →
          f (x' i + y' k + (s : ℂ) * δ) ≠ 0) :
        (∑ I : Finset (Fin S) with I.card = r,
          (∏ p ∈ I, ∏ q ∈ Finset.univ \ I,
            f ((u₀ ∘ e₁.symm) p - (u₀ ∘ e₁.symm) q + -δ) /
              f ((u₀ ∘ e₁.symm) p - (u₀ ∘ e₁.symm) q)) *
            (∏ p ∈ I, ∏ q : Fin S,
              f ((u₀ ∘ e₁.symm) p + (v₀ ∘ e₂.symm) q) /
                f ((u₀ ∘ e₁.symm) p + (v₀ ∘ e₂.symm) q + -δ))) =
          (-1 : ℂ) ^ r *
            kajiharaNoumiSum f r x' (fun i ↦ -(M' i : ℂ) * δ) y' (fun k ↦ -(N' k : ℂ) * δ) δ := by
      let termDD (I : Finset ((i : Fin p₁) × Fin (M' i))) : ℂ :=
        (∏ u ∈ I, ∏ v ∈ Finset.univ \ I, f (u₀ u - u₀ v - δ) / f (u₀ u - u₀ v)) *
          (∏ u ∈ I, ∏ q : (k : Fin p₂) × Fin (N' k),
            f (u₀ u + v₀ q) / f (u₀ u + v₀ q - δ))
      have hreidx : (∑ I : Finset (Fin S) with I.card = r,
          (∏ p ∈ I, ∏ q ∈ Finset.univ \ I,
            f ((u₀ ∘ e₁.symm) p - (u₀ ∘ e₁.symm) q + -δ) /
              f ((u₀ ∘ e₁.symm) p - (u₀ ∘ e₁.symm) q)) *
            (∏ p ∈ I, ∏ q : Fin S,
              f ((u₀ ∘ e₁.symm) p + (v₀ ∘ e₂.symm) q) /
                f ((u₀ ∘ e₁.symm) p + (v₀ ∘ e₂.symm) q + -δ))) =
          ∑ I : Finset ((i : Fin p₁) × Fin (M' i)) with I.card = r, termDD I := by
        refine Finset.sum_bij (fun I _ ↦ I.map e₁.symm.toEmbedding) ?_ ?_ ?_ ?_
        · intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hI ⊢
          exact hI
        · intro I₁ _ I₂ _ h
          exact Finset.map_injective e₁.symm.toEmbedding h
        · intro I' hI'
          refine ⟨I'.map e₁.toEmbedding, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hI' ⊢
            exact hI'
          · ext p; simp
        · intro I _
          dsimp only [termDD]
          congr 1
          · rw [Finset.prod_map]
            refine Finset.prod_congr rfl fun p _ ↦ ?_
            refine Finset.prod_bij (fun (q : Fin S) _ ↦ e₁.symm q) ?_ ?_ ?_ ?_
            · intro q hq
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
                Equiv.coe_toEmbedding] at hq ⊢
              exact fun ⟨a, ha, hea⟩ ↦ hq (e₁.symm.injective hea ▸ ha)
            · intro _ _ _ _ h; exact e₁.symm.injective h
            · intro v hv
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
                Equiv.coe_toEmbedding] at hv
              refine ⟨e₁ v, ?_, e₁.symm_apply_apply v⟩
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact fun ha ↦ hv ⟨e₁ v, ha, e₁.symm_apply_apply v⟩
            · intro q _; rfl
          · rw [Finset.prod_map]
            refine Finset.prod_congr rfl fun p _ ↦ ?_
            simp only [Equiv.coe_toEmbedding, Function.comp_apply]
            simp_rw [← sub_eq_add_neg]
            exact Equiv.prod_comp e₂.symm fun q ↦
              f (u₀ (e₁.symm p) + v₀ q) / f (u₀ (e₁.symm p) + v₀ q - δ)
      rw [hreidx]
      let downPred (I : Finset ((i : Fin p₁) × Fin (M' i))) : Prop :=
        ∀ (i : Fin p₁) (s : Fin (M' i)) (hs : s.val + 1 < M' i),
          ⟨i, ⟨s.val + 1, hs⟩⟩ ∈ I → ⟨i, s⟩ ∈ I
      have hnon_down : ∀ I : Finset ((i : Fin p₁) × Fin (M' i)),
          ¬ downPred I → termDD I = 0 := fun I hnd ↦ by
        simp only [downPred, not_forall] at hnd
        obtain ⟨i, s, hs, hmem, hnmem⟩ := hnd
        have hzero : (∏ u ∈ I, ∏ v ∈ Finset.univ \ I,
            f (u₀ u - u₀ v - δ) / f (u₀ u - u₀ v)) = 0 := by
          refine Finset.prod_eq_zero hmem ?_
          refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnmem⟩) ?_
          have harg : u₀ ⟨i, ⟨s.val + 1, hs⟩⟩ - u₀ ⟨i, s⟩ - δ = 0 := by
            rw [hu₀, hu₀]; push_cast; ring
          rw [harg, hf.map_zero, zero_div]
        dsimp only [termDD]
        rw [hzero, zero_mul]
      have hfilt_eq : (∑ I : Finset ((i : Fin p₁) × Fin (M' i)) with I.card = r, termDD I) =
          ∑ I ∈ (Finset.univ : Finset (Finset ((i : Fin p₁) × Fin (M' i)))).filter
              (fun I ↦ I.card = r ∧ downPred I), termDD I := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        by_cases hc : I.card = r
        · by_cases hd : downPred I
          · simp [hc, hd]
          · simp [hc, hd, hnon_down I hd]
        · simp [hc]
      rw [hfilt_eq]
      let pref (μ : Fin p₁ → ℕ) : Finset ((i : Fin p₁) × Fin (M' i)) :=
        Finset.univ.filter fun u ↦ u.2.val < μ u.1
      have hbij : (∑ I ∈ (Finset.univ : Finset (Finset ((i : Fin p₁) × Fin (M' i)))).filter
              (fun I ↦ I.card = r ∧ downPred I), termDD I) =
          ∑ μ ∈ ((Finset.univ : Finset (Fin p₁)).piAntidiag r).filter (fun μ ↦ ∀ i, μ i ≤ M' i),
            termDD (pref μ) := by
        refine (Finset.sum_bij (fun μ _ ↦ pref μ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro μ hμ
          simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, true_and] at hμ ⊢
          refine ⟨by rw [prefixSet_card M' μ hμ.2, hμ.1.1], fun i s hs hmem ↦ ?_⟩
          simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          omega
        · intro μ₁ hμ₁ μ₂ hμ₂ heq
          simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hμ₁ hμ₂
          ext i
          have hc1 : (Finset.univ.filter fun s : Fin (M' i) ↦ s.val < μ₁ i).card =
              (Finset.univ.filter fun s : Fin (M' i) ↦ s.val < μ₂ i).card := by
            have hslice : Finset.univ.filter (fun s : Fin (M' i) ↦ ⟨i, s⟩ ∈ pref μ₁) =
                Finset.univ.filter (fun s : Fin (M' i) ↦ ⟨i, s⟩ ∈ pref μ₂) := by
              rw [heq]
            simpa [pref] using congrArg Finset.card hslice
          have hcard (μ : Fin p₁ → ℕ) (hμ : μ i ≤ M' i) :
              (Finset.univ.filter fun s : Fin (M' i) ↦ s.val < μ i).card = μ i := by
            refine Finset.card_eq_of_equiv_fin (Equiv.ofBijective
              (fun s ↦ ⟨s.val.val, (Finset.mem_filter.mp s.property).2⟩) ⟨?_, ?_⟩)
            · intro a b hab; exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hab))
            · intro k
              exact ⟨⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hμ⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩, Fin.ext rfl⟩
          rw [hcard μ₁ (hμ₁.2 i), hcard μ₂ (hμ₂.2 i)] at hc1
          exact hc1
        · intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
          let slice (i : Fin p₁) : Finset (Fin (M' i)) := Finset.univ.filter fun s ↦ ⟨i, s⟩ ∈ I
          let μ : Fin p₁ → ℕ := fun i ↦ (slice i).card
          have hμ_le : ∀ i, μ i ≤ M' i := fun i ↦ by
            simpa [μ] using (slice i).card_le_univ
          have hI_eq : I = Finset.univ.sigma slice := by ext ⟨i, s⟩; simp [slice]
          have hsum_μ : ∑ i, μ i = r := by
            rw [← hI.1, hI_eq, Finset.card_sigma]
          refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hsum_μ, by simp⟩, hμ_le⟩,
            ?_⟩
          ext ⟨i, s⟩
          simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and]
          have hs_iff := (finset_fin_eq_Iio_of_downClosed (slice i)
            (fun t ht hmem ↦ by
              simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
              exact hI.2 i t ht hmem) s).symm
          simpa [slice, μ] using hs_iff
      rw [hbij]
      have hterm_eq : ∀ μ ∈ ((Finset.univ : Finset (Fin p₁)).piAntidiag r).filter
            (fun μ ↦ ∀ i, μ i ≤ M' i),
          termDD (pref μ) =
            (-1 : ℂ) ^ r * kajiharaNoumiTerm f x' (fun i ↦ -(M' i : ℂ) * δ) y'
              (fun k ↦ -(N' k : ℂ) * δ) δ μ := fun μ hμ ↦ by
        simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ] at hμ
        have hdiff_arg : termDD (pref μ) =
            (∏ u ∈ pref μ, ∏ v ∈ Finset.univ \ pref μ,
              f ((x' u.1 + (u.2.val : ℂ) * δ) - (x' v.1 + (v.2.val : ℂ) * δ) - δ) /
                f ((x' u.1 + (u.2.val : ℂ) * δ) - (x' v.1 + (v.2.val : ℂ) * δ))) *
              (∏ u ∈ pref μ, ∏ q : (k : Fin p₂) × Fin (N' k),
                f ((x' u.1 + (u.2.val : ℂ) * δ) + (y' q.1 + ((q.2.val : ℂ) + 1) * δ)) /
                  f ((x' u.1 + (u.2.val : ℂ) * δ) + (y' q.1 + ((q.2.val : ℂ) + 1) * δ) - δ)) := by
          dsimp only [termDD]
          congr 1
          · refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
            rw [hu₀ u, hu₀ v]
            congr 2 <;> ring
          · refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
            rw [hu₀ u, hv₀ q]
            congr 2 <;> ring
        rw [hdiff_arg, dd_prefix_diff_prod_eq M' μ hμ.2 x' δ hδ' hx',
          dd_prefix_cross_prod_eq M' μ N' hμ.2 x' y' δ hxy', hμ.1.1]
        dsimp only [kajiharaNoumiTerm]
        ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hkn_zero : ∀ μ ∈ (Finset.univ : Finset (Fin p₁)).piAntidiag r,
          ¬ (∀ i, μ i ≤ M' i) →
          kajiharaNoumiTerm f x' (fun i ↦ -(M' i : ℂ) * δ) y'
            (fun k ↦ -(N' k : ℂ) * δ) δ μ = 0 := by
        intro μ _ hnot
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        have hfac0 : (∏ i : Fin p₁, ∏ j : Fin p₁,
            thetaShiftFac f (x' i - x' j + -(M' j : ℂ) * δ) δ (μ i) /
              thetaShiftFac f (x' i - x' j + δ) δ (μ i)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hth0 : thetaShiftFac f (x' i₀ - x' i₀ + -(M' i₀ : ℂ) * δ) δ (μ i₀) = 0 := by
            rw [thetaShiftFac_def]
            refine Finset.prod_eq_zero (Finset.mem_range.mpr hi₀) ?_
            rw [show x' i₀ - x' i₀ + -(M' i₀ : ℂ) * δ + (M' i₀ : ℂ) * δ = 0 by ring,
              hf.map_zero]
          rw [hth0, zero_div]
        dsimp only [kajiharaNoumiTerm]
        rw [hfac0, mul_zero, zero_mul]
      rw [kajiharaNoumiSum_def, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      by_cases hle : ∀ i, μ i ≤ M' i
      · rw [ite_eq_left hle]
      · rw [ite_eq_right hle, hkn_zero μ hμ hle, mul_zero]
    have hL := hside M N z₀ w₀ eα eβ x y 0
      (fun u ↦ by simp [z₀]) (fun q ↦ by simp [w₀]) hδ hx hxy
    have hR := hside N M w₀ z₀ eβ eα y x δ
      (fun q ↦ by simp only [w₀]; ring) (fun u ↦ by simp only [z₀]; ring)
      (fun s hs hle ↦ hδ s hs (by simpa [hMN] using hle))
      (fun k l hkl s hle ↦ hy k l hkl s (by simpa [hMN] using hle))
      (fun k i s hs ↦ by
        rw [add_comm (y k) (x i)]
        exact hxy i k s (by omega))
    have hL' : (∑ I : Finset (Fin S) with I.card = r,
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + -δ) / f (z i - z j)) *
          (∏ i ∈ I, ∏ k : Fin S, f (z i + w k) / f (z i + w k + -δ))) =
        (-1 : ℂ) ^ r *
          kajiharaNoumiSum f r x (fun i ↦ -(M i : ℂ) * δ) y (fun k ↦ -(N k : ℂ) * δ) δ := hL
    have hR' : (∑ Kset : Finset (Fin S) with Kset.card = r,
        (∏ k ∈ Kset, ∏ l ∈ Finset.univ \ Kset, f (w k - w l + -δ) / f (w k - w l)) *
          (∏ k ∈ Kset, ∏ i : Fin S, f (w k + z i) / f (w k + z i + -δ))) =
        (-1 : ℂ) ^ r *
          kajiharaNoumiSum f r y (fun k ↦ -(N k : ℂ) * δ) x (fun i ↦ -(M i : ℂ) * δ) δ := hR
    rw [hL', hR'] at hDD
    exact mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : ℂ) ≠ 0)) hDD
  · intro p q hpq
    obtain ⟨⟨i, s⟩, hpe⟩ : ∃ u, eα.symm p = u := ⟨eα.symm p, rfl⟩
    obtain ⟨⟨j, s'⟩, hqe⟩ : ∃ v, eα.symm q = v := ⟨eα.symm q, rfl⟩
    have hne : (⟨i, s⟩ : α) ≠ ⟨j, s'⟩ :=
      fun h ↦ hpq (eα.symm.injective (hpe.trans (h.trans hqe.symm)))
    rw [show z p = x i + (s.val : ℂ) * δ from congrArg z₀ hpe,
      show z q = x j + (s'.val : ℂ) * δ from congrArg z₀ hqe]
    have hle : ((s.val : ℤ) - (s'.val : ℤ)).natAbs ≤ ∑ l, M l := by
      have hmi : M i ≤ ∑ l, M l :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      by_cases hij : i = j
      · subst hij; omega
      · have hij_le : M i + M j ≤ ∑ l, M l := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) M (Finset.mem_univ i)
          have hne_ij : j ≠ i := fun h ↦ hij h.symm
          have := Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ j⟩)
          omega
        omega
    by_cases hij : i = j
    · subst hij
      have hss' : s ≠ s' := fun h ↦ hne (by subst h; rfl)
      have hne0 : (s.val : ℤ) - (s'.val : ℤ) ≠ 0 := fun h ↦ hss' (Fin.ext (by omega))
      rw [show (x i + (s.val : ℂ) * δ) - (x i + (s'.val : ℂ) * δ) =
        (((s.val : ℤ) - (s'.val : ℤ) : ℤ) : ℂ) * δ by push_cast; ring]
      exact hδ _ hne0 hle
    · rw [show (x i + (s.val : ℂ) * δ) - (x j + (s'.val : ℂ) * δ) =
        x i - x j + (((s.val : ℤ) - (s'.val : ℤ) : ℤ) : ℂ) * δ by push_cast; ring]
      exact hx i j hij _ hle
  · intro p q hpq
    obtain ⟨⟨k, t⟩, hpe⟩ : ∃ u, eβ.symm p = u := ⟨eβ.symm p, rfl⟩
    obtain ⟨⟨l, t'⟩, hqe⟩ : ∃ v, eβ.symm q = v := ⟨eβ.symm q, rfl⟩
    have hne : (⟨k, t⟩ : β) ≠ ⟨l, t'⟩ :=
      fun h ↦ hpq (eβ.symm.injective (hpe.trans (h.trans hqe.symm)))
    rw [show w p = y k + ((t.val : ℂ) + 1) * δ from congrArg w₀ hpe,
      show w q = y l + ((t'.val : ℂ) + 1) * δ from congrArg w₀ hqe]
    have hle : ((t.val : ℤ) - (t'.val : ℤ)).natAbs ≤ ∑ i, M i := by
      have hSum : ∑ i, M i = ∑ l', N l' := hMN
      rw [hSum]
      have hnk : N k ≤ ∑ l', N l' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      by_cases hkl : k = l
      · subst hkl; omega
      · have hkl_le : N k + N l ≤ ∑ l', N l' := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) N (Finset.mem_univ k)
          have hne_kl : l ≠ k := fun h ↦ hkl h.symm
          have := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hne_kl, Finset.mem_univ l⟩)
          omega
        omega
    by_cases hkl : k = l
    · subst hkl
      have htt' : t ≠ t' := fun h ↦ hne (by subst h; rfl)
      have hne0 : (t.val : ℤ) - (t'.val : ℤ) ≠ 0 := fun h ↦ htt' (Fin.ext (by omega))
      rw [show (y k + ((t.val : ℂ) + 1) * δ) - (y k + ((t'.val : ℂ) + 1) * δ) =
        (((t.val : ℤ) - (t'.val : ℤ) : ℤ) : ℂ) * δ by push_cast; ring]
      exact hδ _ hne0 hle
    · rw [show (y k + ((t.val : ℂ) + 1) * δ) - (y l + ((t'.val : ℂ) + 1) * δ) =
        y k - y l + (((t.val : ℤ) - (t'.val : ℤ) : ℤ) : ℂ) * δ by push_cast; ring]
      exact hy k l hkl _ hle
  · intro p q
    obtain ⟨⟨i, s⟩, hpe⟩ : ∃ u, eα.symm p = u := ⟨eα.symm p, rfl⟩
    obtain ⟨⟨k, t⟩, hqe⟩ : ∃ v, eβ.symm q = v := ⟨eβ.symm q, rfl⟩
    rw [show z p = x i + (s.val : ℂ) * δ from congrArg z₀ hpe,
      show w q = y k + ((t.val : ℂ) + 1) * δ from congrArg w₀ hqe,
      show (x i + (s.val : ℂ) * δ) + (y k + ((t.val : ℂ) + 1) * δ) + -δ =
        x i + y k + ((s.val + t.val : ℕ) : ℂ) * δ by push_cast; ring]
    exact hxy i k (s.val + t.val) (by omega)

end StringSpecialization

end RuijsenaarsMacdonald
