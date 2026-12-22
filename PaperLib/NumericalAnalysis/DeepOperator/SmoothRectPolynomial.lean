module

public import PaperLib.NumericalAnalysis.DeepOperator.SmoothRectClosure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Bivariate Polynomial FTC $C^{1,1}$ and $C^{0,1}$ Density on Rectangles

This module proves simultaneous uniform approximation on compact rectangles `[a, b] × [c, d]` by
bivariate polynomials (`DeepOperator.exists_bivariatePoly_c11_approx`,
`DeepOperator.exists_bivariatePoly_c01_approx`) and by zero-outer-bias single-hidden-layer neural
networks (`DeepOperator.exists_singleHiddenLayerZeroBias_c11_approx_rect`,
`DeepOperator.exists_singleHiddenLayerZeroBias_c01_approx_rect`).

## Main declarations

- `DeepOperator.exists_bivariatePoly_c11_approx`
- `DeepOperator.exists_bivariatePoly_c01_approx`
- `DeepOperator.exists_singleHiddenLayerZeroBias_c11_approx_rect`
- `DeepOperator.exists_singleHiddenLayerZeroBias_c01_approx_rect`

## References

* Maxence Lamarque, Luke Bhan, Rafael Vazquez, Miroslav Krstic, *Gain Scheduling with a Neural
  Operator for a Transport PDE with Nonlinear Recirculation*, arXiv:2401.02511 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace DeepOperator

private noncomputable def rectSet (a b c d : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d

private lemma isCompact_rectSet (a b c d : ℝ) : IsCompact (rectSet a b c d) :=
  isCompact_Icc.prod isCompact_Icc

private lemma subalgebra_bivariatePoly_approx {a b c d : ℝ} (_hab : a ≤ b) (_hcd : c ≤ d)
    {φ : ℝ → ℝ → ℝ} (hφ : ContinuousOn (Function.uncurry φ) (Icc a b ×ˢ Icc c d))
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (coeff : Fin N → Fin N → ℝ),
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |((∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * ν ^ n.val) - φ x ν)| < η := by
  classical
  let K := rectSet a b c d
  have hK : IsCompact K := isCompact_rectSet a b c d
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let mono : ℕ × ℕ → C(K, ℝ) := fun mn ↦ ⟨fun p ↦ p.val.1 ^ mn.1 * p.val.2 ^ mn.2, by fun_prop⟩
  let G : Set C(K, ℝ) := Set.range mono
  have hone : (1 : C(K, ℝ)) ∈ Submodule.span ℝ G :=
    Submodule.subset_span ⟨(0, 0), by ext p; simp [mono]⟩
  have hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G := by
    rintro _ ⟨⟨m₁, n₁⟩, rfl⟩ _ ⟨⟨m₂, n₂⟩, rfl⟩
    refine Submodule.subset_span ⟨(m₁ + m₂, n₁ + n₂), ?_⟩
    ext p; simp [mono, pow_add]; ring
  let A : Subalgebra ℝ C(K, ℝ) := (Submodule.span ℝ G).toSubalgebra hone fun _ _ ha hb ↦ by
    induction ha using Submodule.span_induction with
    | mem g₁ hg₁ =>
      induction hb using Submodule.span_induction with
      | mem g₂ hg₂ => exact hmul g₁ hg₁ g₂ hg₂
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
      | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
    | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    by_cases hx : p.val.1 ≠ q.val.1
    · refine ⟨mono (1, 0), ⟨mono (1, 0), Submodule.subset_span (Set.mem_range_self (1, 0)), rfl⟩,
        by simpa [mono] using hx⟩
    · have hy : p.val.2 ≠ q.val.2 := by
        intro hy'; exact hpq (Subtype.ext (Prod.ext (not_not.mp hx) hy'))
      refine ⟨mono (0, 1), ⟨mono (0, 1), Submodule.subset_span (Set.mem_range_self (0, 1)), rfl⟩,
        by simpa [mono] using hy⟩
  let φK : C(K, ℝ) :=
    ⟨K.domRestrict (Function.uncurry φ), continuousOn_iff_continuous_domRestrict.mp hφ⟩
  obtain ⟨⟨p, hp⟩, hpf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep φK η hη
  have hspan_mem : ∀ q ∈ Submodule.span ℝ G, ∃ (N : ℕ) (coeff : Fin N → Fin N → ℝ),
      ∀ (x ν : ℝ) (hx : x ∈ Icc a b) (hν : ν ∈ Icc c d),
        q ⟨(x, ν), hx, hν⟩ = ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * ν ^ n.val := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨⟨m₀, n₀⟩, rfl⟩
      refine ⟨max m₀ n₀ + 1, fun m n ↦ if m.val = m₀ ∧ n.val = n₀ then 1 else 0,
        fun x ν hx hν ↦ ?_⟩
      let m' : Fin (max m₀ n₀ + 1) := ⟨m₀, by omega⟩
      let n' : Fin (max m₀ n₀ + 1) := ⟨n₀, by omega⟩
      rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single n']
        · simp [mono, m', n']
        · intro n _ hn
          have hne : n.val ≠ n₀ := fun h ↦ hn (Fin.ext h)
          simp [hne]
        · intro hn; exact False.elim (hn (Finset.mem_univ _))
      · intro m _ hm
        have hne : m.val ≠ m₀ := fun h ↦ hm (Fin.ext h)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    | zero => exact ⟨0, 0, fun _ _ _ _ ↦ by simp⟩
    | add q₁ q₂ _ _ ih₁ ih₂ =>
      obtain ⟨N₁, c₁, hc₁⟩ := ih₁
      obtain ⟨N₂, c₂, hc₂⟩ := ih₂
      refine ⟨max N₁ N₂, fun m n ↦
        (if h1 : m.val < N₁ ∧ n.val < N₁ then c₁ ⟨m.val, h1.1⟩ ⟨n.val, h1.2⟩ else 0) +
        (if h2 : m.val < N₂ ∧ n.val < N₂ then c₂ ⟨m.val, h2.1⟩ ⟨n.val, h2.2⟩ else 0),
        fun x ν hx hν ↦ ?_⟩
      simp only [add_apply, hc₁ x ν hx hν, hc₂ x ν hx hν, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · let e₁ : Fin N₁ ↪ Fin (max N₁ N₂) := Fin.castLEEmb (le_max_left _ _)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₁))]
        · simp_rw [Finset.sum_map, e₁]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₁))]
          · simp_rw [Finset.sum_map, e₁]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp [m.isLt, n.isLt]
          · intro n _ hn
            have hn' : ¬ n.val < N₁ := fun hlt ↦
              hn (Finset.mem_map.mpr ⟨⟨n.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
            simp [hn']
        · intro m _ hm
          have hm' : ¬ m.val < N₁ := fun hlt ↦
            hm (Finset.mem_map.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
          simp [hm']
      · let e₂ : Fin N₂ ↪ Fin (max N₁ N₂) := Fin.castLEEmb (le_max_right _ _)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₂))]
        · simp_rw [Finset.sum_map, e₂]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₂))]
          · simp_rw [Finset.sum_map, e₂]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp [m.isLt, n.isLt]
          · intro n _ hn
            have hn' : ¬ n.val < N₂ := fun hlt ↦
              hn (Finset.mem_map.mpr ⟨⟨n.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
            simp [hn']
        · intro m _ hm
          have hm' : ¬ m.val < N₂ := fun hlt ↦
            hm (Finset.mem_map.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
          simp [hm']
    | smul c q _ ih =>
      obtain ⟨N, cf, hcf⟩ := ih
      refine ⟨N, fun m n ↦ c * cf m n, fun x ν hx hν ↦ ?_⟩
      simp only [smul_apply, smul_eq_mul, hcf x ν hx hν, Finset.mul_sum, mul_assoc]
  obtain ⟨N, coeff, hcoeff⟩ := hspan_mem p hp
  refine ⟨N, coeff, fun x hx ν hν ↦ ?_⟩
  have hle := ContinuousMap.norm_coe_le_norm (p - φK) ⟨(x, ν), hx, hν⟩
  rw [sub_apply, Real.norm_eq_abs, hcoeff x ν hx hν] at hle
  exact lt_of_le_of_lt (by simpa [φK] using hle) hpf

private lemma univariate_poly_approx {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (c : Fin N → ℝ),
      ∀ x ∈ Icc a b, |(∑ m : Fin N, c m * x ^ m.val) - φ x| < η := by
  have hφ2 : ContinuousOn (Function.uncurry (fun x (_ : ℝ) ↦ φ x)) (Icc a b ×ˢ Icc 0 1) :=
    hφ.comp continuousOn_fst fun p hp ↦ hp.1
  obtain ⟨N, coeff, hbd⟩ := subalgebra_bivariatePoly_approx hab zero_le_one hφ2 hη
  refine ⟨N, fun m ↦ ∑ n : Fin N, coeff m n * (0 : ℝ) ^ n.val, fun x hx ↦ ?_⟩
  have hpt := hbd x hx 0 (left_mem_Icc.mpr zero_le_one)
  have heq : (∑ m : Fin N, (∑ n : Fin N, coeff m n * (0 : ℝ) ^ n.val) * x ^ m.val) =
      ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * (0 : ℝ) ^ n.val := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rwa [heq]

private lemma sum_shift1_1d {N₀ N : ℕ} (hN : N₀ < N) (f : Fin N₀ → ℝ) (x : ℝ) :
    (∑ m : Fin N, (if hm : 1 ≤ m.val ∧
        m.val - 1 < N₀ then f ⟨m.val - 1, hm.2⟩ else 0) * x ^ m.val) =
      ∑ k : Fin N₀, f k * x ^ (k.val + 1) := by
  let e : Fin N₀ ↪ Fin N := ⟨fun k ↦ ⟨k.val + 1, by omega⟩, fun u v h ↦
    Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
  have he_val : ∀ k : Fin N₀, (e k).val = k.val + 1 := fun _ ↦ rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 1 ≤ (e k).val ∧ (e k).val - 1 < N₀ := by
      rw [he_val]; exact ⟨Nat.succ_pos _, by simp⟩
    rw [dite_eq_left hk]
    simp [he_val]
  · intro m _ hm
    by_cases hcond : 1 ≤ m.val ∧ m.val - 1 < N₀
    · exfalso; apply hm
      have h1 : 1 ≤ m.val := hcond.1
      exact Finset.mem_map.mpr
        ⟨⟨m.val - 1, hcond.2⟩, Finset.mem_univ _, Fin.ext (by rw [he_val]; dsimp; omega)⟩
    · rw [dite_eq_right hcond, zero_mul]

private lemma sum_shift1_at_zero {N₀ N : ℕ} (hN : N₀ < N) (f : Fin N₀ → ℝ) (x ν : ℝ) :
    (∑ m : Fin N, ∑ n : Fin N,
      (if h : 1 ≤ m.val ∧ m.val - 1 < N₀ ∧ n.val = 0 then f ⟨m.val - 1, h.2.1⟩ else 0) *
        x ^ m.val * ν ^ n.val) =
      ∑ k : Fin N₀, f k * x ^ (k.val + 1) := by
  let z0 : Fin N := ⟨0, by omega⟩
  have hrow : ∀ m : Fin N, (∑ n : Fin N,
      (if h : 1 ≤ m.val ∧ m.val - 1 < N₀ ∧ n.val = 0 then f ⟨m.val - 1, h.2.1⟩ else 0) *
        x ^ m.val * ν ^ n.val) =
      (if hm : 1 ≤ m.val ∧ m.val - 1 < N₀ then f ⟨m.val - 1, hm.2⟩ else 0) * x ^ m.val := by
    intro m
    rw [Finset.sum_eq_single z0]
    · by_cases hm : 1 ≤ m.val ∧ m.val - 1 < N₀
      · have h : 1 ≤ m.val ∧ m.val - 1 < N₀ ∧ z0.val = 0 := ⟨hm.1, hm.2, rfl⟩
        rw [dite_eq_left h, dite_eq_left hm]
        simp [z0]
      · have h : ¬ (1 ≤ m.val ∧ m.val - 1 < N₀ ∧ z0.val = 0) := fun h' ↦ hm ⟨h'.1, h'.2.1⟩
        rw [dite_eq_right h, dite_eq_right hm]
        ring
    · intro n _ hn
      have hn0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
      have h : ¬ (1 ≤ m.val ∧ m.val - 1 < N₀ ∧ n.val = 0) := fun h' ↦ hn0 h'.2.2
      rw [dite_eq_right h, zero_mul, zero_mul]
    · intro hz; exact False.elim (hz (Finset.mem_univ _))
  simp_rw [hrow]
  exact sum_shift1_1d hN f x

private lemma sum_zero_at_shift1 {N₀ N : ℕ} (hN : N₀ < N) (f : Fin N₀ → ℝ) (x ν : ℝ) :
    (∑ m : Fin N, ∑ n : Fin N,
      (if h : m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₀ then f ⟨n.val - 1, h.2.2⟩ else 0) *
        x ^ m.val * ν ^ n.val) =
      ∑ l : Fin N₀, f l * ν ^ (l.val + 1) := by
  let z0 : Fin N := ⟨0, by omega⟩
  rw [Finset.sum_eq_single z0]
  · have hcol : ∀ n : Fin N,
        (if h : z0.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₀ then f ⟨n.val - 1, h.2.2⟩ else 0) *
          x ^ z0.val * ν ^ n.val =
        (if hn : 1 ≤ n.val ∧ n.val - 1 < N₀ then f ⟨n.val - 1, hn.2⟩ else 0) * ν ^ n.val := by
      intro n
      by_cases hn : 1 ≤ n.val ∧ n.val - 1 < N₀
      · have h : z0.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₀ := ⟨rfl, hn.1, hn.2⟩
        rw [dite_eq_left h, dite_eq_left hn]
        simp [z0]
      · have h : ¬ (z0.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₀) := fun h' ↦ hn ⟨h'.2.1, h'.2.2⟩
        rw [dite_eq_right h, dite_eq_right hn]
        ring
    simp_rw [hcol]
    exact sum_shift1_1d hN f ν
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
    have h : ¬ (m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₀) := fun h' ↦ hm0 h'.1
    rw [dite_eq_right h, zero_mul, zero_mul]
  · intro hz; exact False.elim (hz (Finset.mem_univ _))

private lemma sum_shift1_2d {N₃ N : ℕ} (hN : N₃ < N) (f : Fin N₃ → Fin N₃ → ℝ) (x ν : ℝ) :
    (∑ m : Fin N, ∑ n : Fin N,
      (if h : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ 1 ≤ n.val ∧ n.val - 1 < N₃ then
        f ⟨m.val - 1, h.2.1⟩ ⟨n.val - 1, h.2.2.2⟩ else 0) * x ^ m.val * ν ^ n.val) =
      ∑ i : Fin N₃, ∑ j : Fin N₃, f i j * x ^ (i.val + 1) * ν ^ (j.val + 1) := by
  let e : Fin N₃ ↪ Fin N := ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun u v h ↦
    Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
  have he_val : ∀ i : Fin N₃, (e i).val = i.val + 1 := fun _ ↦ rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : 1 ≤ (e i).val ∧ (e i).val - 1 < N₃ ∧ 1 ≤ (e j).val ∧ (e j).val - 1 < N₃ := by
        rw [he_val, he_val]; exact ⟨Nat.succ_pos _, by simp, Nat.succ_pos _, by simp⟩
      rw [dite_eq_left hij]
      simp [he_val]
    · intro n _ hn
      by_cases hcond : 1 ≤ (e i).val ∧ (e i).val - 1 < N₃ ∧ 1 ≤ n.val ∧ n.val - 1 < N₃
      · exfalso; apply hn
        have hn1 : 1 ≤ n.val := hcond.2.2.1
        exact Finset.mem_map.mpr
          ⟨⟨n.val - 1, hcond.2.2.2⟩, Finset.mem_univ _, Fin.ext (by rw [he_val]; dsimp; omega)⟩
      · rw [dite_eq_right hcond, zero_mul, zero_mul]
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hcond : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ 1 ≤ n.val ∧ n.val - 1 < N₃
    · exfalso; apply hm
      have hm1 : 1 ≤ m.val := hcond.1
      exact Finset.mem_map.mpr
        ⟨⟨m.val - 1, hcond.2.1⟩, Finset.mem_univ _, Fin.ext (by rw [he_val]; dsimp; omega)⟩
    · rw [dite_eq_right hcond, zero_mul, zero_mul]

/-- Bivariate polynomial $C^{1,1}$ approximation on a rectangle `[a, b] × [c, d]`:
given continuous $(f_x, f_\nu, f_{x\nu})$ with $\partial_x f = f_x$, $\partial_\nu f = f_\nu$,
and $\partial_\nu f_x = f_{x\nu}$ within `[a, b] × [c, d]`, there exists a bivariate polynomial $P$
uniformly $\varepsilon$-close to $(f, f_x, f_\nu, f_{x\nu}, f_{x\nu})$ together with its first
and mixed coordinate derivatives. -/
theorem exists_bivariatePoly_c11_approx {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f f_x f_nu f_xnu : ℝ → ℝ → ℝ}
    (hfx : ContinuousOn (Function.uncurry f_x) (Icc a b ×ˢ Icc c d))
    (hfnu : ContinuousOn (Function.uncurry f_nu) (Icc a b ×ˢ Icc c d))
    (hfxnu : ContinuousOn (Function.uncurry f_xnu) (Icc a b ×ˢ Icc c d))
    (hdx : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d, HasDerivWithinAt (fun ξ ↦ f ξ ν) (f_x x ν) (Icc a b) x)
    (hdnu : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f x η) (f_nu x ν) (Icc c d) ν)
    (hdxnu : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f_x x η) (f_xnu x ν) (Icc c d) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (coeff : Fin N → Fin N → ℝ),
      let P : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * ν ^ n.val
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |P x ν - f x ν| < ε ∧
        |deriv (fun ξ ↦ P ξ ν) x - f_x x ν| < ε ∧
        |deriv (fun η ↦ P x η) ν - f_nu x ν| < ε ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ P ξ η) x) ν - f_xnu x ν| < ε ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ P ξ η) ν) x - f_xnu x ν| < ε := by
  let L₁ := b - a
  let L₂ := d - c
  have hL1 : 0 < L₁ := sub_pos.mpr hab
  have hL2 : 0 < L₂ := sub_pos.mpr hcd
  let Kmax := max 1 L₁ * max 1 L₂ + max 1 L₁ + max 1 L₂
  have hKmax : 0 < Kmax := by dsimp [Kmax]; positivity
  let η : ℝ := ε / (4 * Kmax)
  have hη : 0 < η := div_pos hε (by positivity)
  have hfx_line : ContinuousOn (fun x ↦ f_x x c) (Icc a b) :=
    hfx.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, left_mem_Icc.mpr hcd.le⟩
  have hfnu_line : ContinuousOn (fun ν ↦ f_nu a ν) (Icc c d) :=
    hfnu.comp (continuousOn_const.prodMk continuousOn_id) fun ν hν ↦
      ⟨left_mem_Icc.mpr hab.le, hν⟩
  obtain ⟨N₁, c₁, hc₁⟩ := univariate_poly_approx hab.le hfx_line hη
  obtain ⟨N₂, c₂, hc₂⟩ := univariate_poly_approx hcd.le hfnu_line hη
  obtain ⟨N₃, c₃, hc₃⟩ := subalgebra_bivariatePoly_approx hab.le hcd.le hfxnu hη
  let N := max (max N₁ N₂) N₃ + 1
  have hN1 : N₁ < N := by dsimp [N]; omega
  have hN2 : N₂ < N := by dsimp [N]; omega
  have hN3 : N₃ < N := by dsimp [N]; omega
  let P₁ : ℝ → ℝ := fun x ↦ f a c +
    ∑ m : Fin N₁, (c₁ m / ((m.val : ℝ) + 1)) * (x ^ (m.val + 1) - a ^ (m.val + 1))
  let P₂ : ℝ → ℝ := fun ν ↦
    ∑ n : Fin N₂, (c₂ n / ((n.val : ℝ) + 1)) * (ν ^ (n.val + 1) - c ^ (n.val + 1))
  let R : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N₃, ∑ n : Fin N₃,
    (c₃ m n / (((m.val : ℝ) + 1) * ((n.val : ℝ) + 1))) *
      (x ^ (m.val + 1) - a ^ (m.val + 1)) * (ν ^ (n.val + 1) - c ^ (n.val + 1))
  let q₁ : ℝ → ℝ := fun x ↦ ∑ m : Fin N₁, c₁ m * x ^ m.val
  let q₂ : ℝ → ℝ := fun ν ↦ ∑ n : Fin N₂, c₂ n * ν ^ n.val
  let Q : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N₃, ∑ n : Fin N₃, c₃ m n * x ^ m.val * ν ^ n.val
  let R_x : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N₃, ∑ n : Fin N₃,
    (c₃ m n / ((n.val : ℝ) + 1)) * x ^ m.val * (ν ^ (n.val + 1) - c ^ (n.val + 1))
  let R_nu : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N₃, ∑ n : Fin N₃,
    (c₃ m n / ((m.val : ℝ) + 1)) * (x ^ (m.val + 1) - a ^ (m.val + 1)) * ν ^ n.val
  have hP1_at_a : P₁ a = f a c := by simp [P₁]
  have hP2_at_c : P₂ c = 0 := by simp [P₂]
  have hR_at_a : ∀ ν, R a ν = 0 := fun ν ↦ by simp [R]
  have hRx_at_c : ∀ x, R_x x c = 0 := fun x ↦ by simp [R_x]
  have hRnu_at_a : ∀ ν, R_nu a ν = 0 := fun ν ↦ by simp [R_nu]
  have hP1_deriv : ∀ x, HasDerivAt P₁ (q₁ x) x := fun x ↦ by
    have hs : HasDerivAt (fun ξ ↦ ∑ m : Fin N₁,
        (c₁ m / ((m.val : ℝ) + 1)) * (ξ ^ (m.val + 1) - a ^ (m.val + 1))) (q₁ x) x := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hd : HasDerivAt (fun ξ ↦ ξ ^ (m.val + 1) - a ^ (m.val + 1))
          (((m.val + 1 : ℕ) : ℝ) * x ^ m.val) x := by
        simpa using (hasDerivAt_pow (m.val + 1) x).sub_const (a ^ (m.val + 1))
      have hd' := hd.const_mul (c₁ m / ((m.val : ℝ) + 1))
      have hne : (m.val : ℝ) + 1 ≠ 0 := by positivity
      have heq : (c₁ m / ((m.val : ℝ) + 1)) * (((m.val + 1 : ℕ) : ℝ) * x ^ m.val) =
          c₁ m * x ^ m.val := by push_cast; field_simp [hne]
      rwa [heq] at hd'
    simpa [P₁] using hs.const_add (f a c)
  have hP2_deriv : ∀ ν, HasDerivAt P₂ (q₂ ν) ν := fun ν ↦ by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hd : HasDerivAt (fun η ↦ η ^ (n.val + 1) - c ^ (n.val + 1))
        (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) ν := by
      simpa using (hasDerivAt_pow (n.val + 1) ν).sub_const (c ^ (n.val + 1))
    have hd' := hd.const_mul (c₂ n / ((n.val : ℝ) + 1))
    have hne : (n.val : ℝ) + 1 ≠ 0 := by positivity
    have heq : (c₂ n / ((n.val : ℝ) + 1)) * (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) =
        c₂ n * ν ^ n.val := by push_cast; field_simp [hne]
    rwa [heq] at hd'
  have hR_dx : ∀ x ν, HasDerivAt (fun ξ ↦ R ξ ν) (R_x x ν) x := fun x ν ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_
    have hd : HasDerivAt (fun ξ ↦ ξ ^ (m.val + 1) - a ^ (m.val + 1))
        (((m.val + 1 : ℕ) : ℝ) * x ^ m.val) x := by
      simpa using (hasDerivAt_pow (m.val + 1) x).sub_const (a ^ (m.val + 1))
    have hd' := (hd.const_mul (c₃ m n / (((m.val : ℝ) + 1) * ((n.val : ℝ) + 1)))).mul_const
      (ν ^ (n.val + 1) - c ^ (n.val + 1))
    have hmne : (m.val : ℝ) + 1 ≠ 0 := by positivity
    have heq : (c₃ m n / (((m.val : ℝ) + 1) * ((n.val : ℝ) + 1))) *
        (((m.val + 1 : ℕ) : ℝ) * x ^ m.val) * (ν ^ (n.val + 1) - c ^ (n.val + 1)) =
        (c₃ m n / ((n.val : ℝ) + 1)) * x ^ m.val * (ν ^ (n.val + 1) - c ^ (n.val + 1)) := by
      push_cast; field_simp [hmne]
    rwa [heq] at hd'
  have hR_dnu : ∀ x ν, HasDerivAt (fun η ↦ R x η) (R_nu x ν) ν := fun x ν ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_
    have hd : HasDerivAt (fun η ↦ η ^ (n.val + 1) - c ^ (n.val + 1))
        (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) ν := by
      simpa using (hasDerivAt_pow (n.val + 1) ν).sub_const (c ^ (n.val + 1))
    have hd' := hd.const_mul
      ((c₃ m n / (((m.val : ℝ) + 1) * ((n.val : ℝ) + 1))) * (x ^ (m.val + 1) - a ^ (m.val + 1)))
    have hnne : (n.val : ℝ) + 1 ≠ 0 := by positivity
    have heq : (c₃ m n / (((m.val : ℝ) + 1) * ((n.val : ℝ) + 1))) *
        (x ^ (m.val + 1) - a ^ (m.val + 1)) * (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) =
        (c₃ m n / ((m.val : ℝ) + 1)) * (x ^ (m.val + 1) - a ^ (m.val + 1)) * ν ^ n.val := by
      push_cast; field_simp [hnne]
    rwa [heq] at hd'
  have hRx_dnu : ∀ x ν, HasDerivAt (fun η ↦ R_x x η) (Q x ν) ν := fun x ν ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_
    have hd : HasDerivAt (fun η ↦ η ^ (n.val + 1) - c ^ (n.val + 1))
        (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) ν := by
      simpa using (hasDerivAt_pow (n.val + 1) ν).sub_const (c ^ (n.val + 1))
    have hd' := hd.const_mul ((c₃ m n / ((n.val : ℝ) + 1)) * x ^ m.val)
    have hnne : (n.val : ℝ) + 1 ≠ 0 := by positivity
    have heq : (c₃ m n / ((n.val : ℝ) + 1)) * x ^ m.val * (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) =
        c₃ m n * x ^ m.val * ν ^ n.val := by push_cast; field_simp [hnne]
    rwa [heq] at hd'
  have hRnu_dx : ∀ x ν, HasDerivAt (fun ξ ↦ R_nu ξ ν) (Q x ν) x := fun x ν ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_
    have hd : HasDerivAt (fun ξ ↦ ξ ^ (m.val + 1) - a ^ (m.val + 1))
        (((m.val + 1 : ℕ) : ℝ) * x ^ m.val) x := by
      simpa using (hasDerivAt_pow (m.val + 1) x).sub_const (a ^ (m.val + 1))
    have hd' := (hd.const_mul (c₃ m n / ((m.val : ℝ) + 1))).mul_const (ν ^ n.val)
    have hmne : (m.val : ℝ) + 1 ≠ 0 := by positivity
    have heq : (c₃ m n / ((m.val : ℝ) + 1)) * (((m.val + 1 : ℕ) : ℝ) * x ^ m.val) * ν ^ n.val =
        c₃ m n * x ^ m.val * ν ^ n.val := by push_cast; field_simp [hmne]
    rwa [heq] at hd'
  let coeff : Fin N → Fin N → ℝ := fun m n ↦
    (if m.val = 0 ∧ n.val = 0 then
      f a c - (∑ k : Fin N₁, (c₁ k / ((k.val : ℝ) + 1)) * a ^ (k.val + 1)) -
        (∑ l : Fin N₂, (c₂ l / ((l.val : ℝ) + 1)) * c ^ (l.val + 1)) +
        ∑ i : Fin N₃, ∑ j : Fin N₃,
          (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * a ^ (i.val + 1) * c ^ (j.val + 1)
    else 0) +
    (if hm : 1 ≤ m.val ∧ m.val - 1 < N₁ ∧ n.val = 0 then
      c₁ ⟨m.val - 1, hm.2.1⟩ / (((m.val - 1 : ℕ) : ℝ) + 1)
    else 0) +
    (if hn : m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₂ then
      c₂ ⟨n.val - 1, hn.2.2⟩ / (((n.val - 1 : ℕ) : ℝ) + 1)
    else 0) +
    (if hmn : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ 1 ≤ n.val ∧ n.val - 1 < N₃ then
      c₃ ⟨m.val - 1, hmn.2.1⟩ ⟨n.val - 1, hmn.2.2.2⟩ /
        ((((m.val - 1 : ℕ) : ℝ) + 1) * (((n.val - 1 : ℕ) : ℝ) + 1))
    else 0) -
    (if hm : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ n.val = 0 then
      ∑ j : Fin N₃, (c₃ ⟨m.val - 1, hm.2.1⟩ j /
        ((((m.val - 1 : ℕ) : ℝ) + 1) * ((j.val : ℝ) + 1))) * c ^ (j.val + 1)
    else 0) -
    (if hn : m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₃ then
      ∑ i : Fin N₃, (c₃ i ⟨n.val - 1, hn.2.2⟩ /
        (((i.val : ℝ) + 1) * (((n.val - 1 : ℕ) : ℝ) + 1))) * a ^ (i.val + 1)
    else 0)
  have hP_eq : ∀ x ν : ℝ,
      (∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * ν ^ n.val) = P₁ x + P₂ ν + R x ν := by
    intro x ν
    let z0 : Fin N := ⟨0, by dsimp [N]; omega⟩
    have hblk0 : (∑ m : Fin N, ∑ n : Fin N,
        (if m.val = 0 ∧ n.val = 0 then
          f a c - (∑ k : Fin N₁, (c₁ k / ((k.val : ℝ) + 1)) * a ^ (k.val + 1)) -
            (∑ l : Fin N₂, (c₂ l / ((l.val : ℝ) + 1)) * c ^ (l.val + 1)) +
            ∑ i : Fin N₃, ∑ j : Fin N₃,
              (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * a ^ (i.val + 1) * c ^ (j.val + 1)
        else 0) * x ^ m.val * ν ^ n.val) =
        f a c - (∑ k : Fin N₁, (c₁ k / ((k.val : ℝ) + 1)) * a ^ (k.val + 1)) -
          (∑ l : Fin N₂, (c₂ l / ((l.val : ℝ) + 1)) * c ^ (l.val + 1)) +
          ∑ i : Fin N₃, ∑ j : Fin N₃,
            (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * a ^ (i.val + 1) * c ^ (j.val +
                1) := by
      rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single z0]
        · simp [z0]
        · intro n _ hn; have : n.val ≠ 0 := fun h ↦ hn (Fin.ext h); simp [this]
        · intro hz; exact False.elim (hz (Finset.mem_univ _))
      · intro m _ hm; have : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [this]
      · intro hz; exact False.elim (hz (Finset.mem_univ _))
    have hblk1 := sum_shift1_at_zero hN1 (fun k ↦ c₁ k / ((k.val : ℝ) + 1)) x ν
    have hblk2 := sum_zero_at_shift1 hN2 (fun l ↦ c₂ l / ((l.val : ℝ) + 1)) x ν
    have hblk3 := sum_shift1_2d hN3
      (fun i j ↦ c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) x ν
    have hblk4 : (∑ m : Fin N, ∑ n : Fin N,
        (if hm : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ n.val = 0 then
          ∑ j : Fin N₃, (c₃ ⟨m.val - 1, hm.2.1⟩ j /
            ((((m.val - 1 : ℕ) : ℝ) + 1) * ((j.val : ℝ) + 1))) * c ^ (j.val + 1)
        else 0) * x ^ m.val * ν ^ n.val) =
        ∑ i : Fin N₃, ∑ j : Fin N₃,
          (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * x ^ (i.val + 1) * c ^ (j.val +
              1) := by
      rw [sum_shift1_at_zero hN3 (fun i ↦ ∑ j : Fin N₃,
        (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * c ^ (j.val + 1)) x ν]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hblk5 : (∑ m : Fin N, ∑ n : Fin N,
        (if hn : m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₃ then
          ∑ i : Fin N₃, (c₃ i ⟨n.val - 1, hn.2.2⟩ /
            (((i.val : ℝ) + 1) * (((n.val - 1 : ℕ) : ℝ) + 1))) * a ^ (i.val + 1)
        else 0) * x ^ m.val * ν ^ n.val) =
        ∑ i : Fin N₃, ∑ j : Fin N₃,
          (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * a ^ (i.val + 1) * ν ^ (j.val +
              1) := by
      rw [sum_zero_at_shift1 hN3 (fun j ↦ ∑ i : Fin N₃,
        (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * a ^ (i.val + 1)) x ν]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    have hexpand : ∀ m n : Fin N, coeff m n * x ^ m.val * ν ^ n.val =
        (if m.val = 0 ∧ n.val = 0 then
          f a c - (∑ k : Fin N₁, (c₁ k / ((k.val : ℝ) + 1)) * a ^ (k.val + 1)) -
            (∑ l : Fin N₂, (c₂ l / ((l.val : ℝ) + 1)) * c ^ (l.val + 1)) +
            ∑ i : Fin N₃, ∑ j : Fin N₃,
              (c₃ i j / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))) * a ^ (i.val + 1) * c ^ (j.val + 1)
        else 0) * x ^ m.val * ν ^ n.val +
        (if hm : 1 ≤ m.val ∧ m.val - 1 < N₁ ∧ n.val = 0 then
          c₁ ⟨m.val - 1, hm.2.1⟩ / (((m.val - 1 : ℕ) : ℝ) + 1)
        else 0) * x ^ m.val * ν ^ n.val +
        (if hn : m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₂ then
          c₂ ⟨n.val - 1, hn.2.2⟩ / (((n.val - 1 : ℕ) : ℝ) + 1)
        else 0) * x ^ m.val * ν ^ n.val +
        (if hmn : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ 1 ≤ n.val ∧ n.val - 1 < N₃ then
          c₃ ⟨m.val - 1, hmn.2.1⟩ ⟨n.val - 1, hmn.2.2.2⟩ /
            ((((m.val - 1 : ℕ) : ℝ) + 1) * (((n.val - 1 : ℕ) : ℝ) + 1))
        else 0) * x ^ m.val * ν ^ n.val -
        (if hm : 1 ≤ m.val ∧ m.val - 1 < N₃ ∧ n.val = 0 then
          ∑ j : Fin N₃, (c₃ ⟨m.val - 1, hm.2.1⟩ j /
            ((((m.val - 1 : ℕ) : ℝ) + 1) * ((j.val : ℝ) + 1))) * c ^ (j.val + 1)
        else 0) * x ^ m.val * ν ^ n.val -
        (if hn : m.val = 0 ∧ 1 ≤ n.val ∧ n.val - 1 < N₃ then
          ∑ i : Fin N₃, (c₃ i ⟨n.val - 1, hn.2.2⟩ /
            (((i.val : ℝ) + 1) * (((n.val - 1 : ℕ) : ℝ) + 1))) * a ^ (i.val + 1)
        else 0) * x ^ m.val * ν ^ n.val := fun m n ↦ by
      dsimp only [coeff]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, hblk0, hblk1, hblk2,
      hblk3, hblk4, hblk5]
    dsimp only [P₁, P₂, R]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  refine ⟨N, coeff, fun x hx ν hν ↦ ?_⟩
  have hP_dx : deriv (fun ξ ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * ξ ^ m.val * ν ^ n.val) x =
      q₁ x + R_x x ν := by
    have heq : (fun ξ ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * ξ ^ m.val * ν ^ n.val) =
        fun ξ ↦ P₁ ξ + P₂ ν + R ξ ν := funext fun ξ ↦ hP_eq ξ ν
    rw [heq]
    exact (((hP1_deriv x).add_const (P₂ ν)).add (hR_dx x ν)).deriv
  have hP_dnu : deriv (fun η ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * η ^ n.val) ν =
      q₂ ν + R_nu x ν := by
    have heq : (fun η ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * η ^ n.val) =
        fun η ↦ P₁ x + P₂ η + R x η := funext fun η ↦ hP_eq x η
    rw [heq]
    simpa using (((hasDerivAt_const ν (P₁ x)).fun_add (hP2_deriv ν)).fun_add (hR_dnu x ν)).deriv
  have hP_dxnu : deriv (fun η ↦ deriv (fun ξ ↦ ∑ m : Fin N, ∑ n : Fin N,
      coeff m n * ξ ^ m.val * η ^ n.val) x) ν = Q x ν := by
    have heq : (fun η ↦ deriv (fun ξ ↦ ∑ m : Fin N, ∑ n : Fin N,
        coeff m n * ξ ^ m.val * η ^ n.val) x) = fun η ↦ q₁ x + R_x x η := funext fun η ↦ by
      have heq1 : (fun ξ ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * ξ ^ m.val * η ^ n.val) =
          fun ξ ↦ P₁ ξ + P₂ η + R ξ η := funext fun ξ ↦ hP_eq ξ η
      rw [heq1]
      exact (((hP1_deriv x).add_const (P₂ η)).add (hR_dx x η)).deriv
    rw [heq]
    exact ((hRx_dnu x ν).const_add (q₁ x)).deriv
  have hP_dnux : deriv (fun ξ ↦ deriv (fun η ↦ ∑ m : Fin N, ∑ n : Fin N,
      coeff m n * ξ ^ m.val * η ^ n.val) ν) x = Q x ν := by
    have heq : (fun ξ ↦ deriv (fun η ↦ ∑ m : Fin N, ∑ n : Fin N,
        coeff m n * ξ ^ m.val * η ^ n.val) ν) = fun ξ ↦ q₂ ν + R_nu ξ ν := funext fun ξ ↦ by
      have heq1 : (fun η ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * ξ ^ m.val * η ^ n.val) =
          fun η ↦ P₁ ξ + P₂ η + R ξ η := funext fun η ↦ hP_eq ξ η
      rw [heq1]
      simpa using
        (((hasDerivAt_const ν (P₁ ξ)).fun_add (hP2_deriv ν)).fun_add (hR_dnu ξ ν)).deriv
    rw [heq]
    exact ((hRnu_dx x ν).const_add (q₂ ν)).deriv
  have hQ_pt : |Q x ν - f_xnu x ν| < ε := by
    have h1 : η ≤ ε := by
      have hK4 : 1 ≤ 4 * Kmax := by
        have : 1 ≤ max 1 L₁ * max 1 L₂ := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (le_max_left _ _)
        dsimp [Kmax]; linarith [le_max_left 1 L₁, le_max_left 1 L₂]
      calc η ≤ (4 * Kmax) * η := le_mul_of_one_le_left hη.le hK4
        _ = ε := by dsimp [η]; field_simp [hKmax.ne']
    exact (hc₃ x hx ν hν).trans_le h1
  have hRx_bd : ∀ ξ ∈ Icc a b, ∀ s ∈ Icc c d, |R_x ξ s - (f_x ξ s - f_x ξ c)| ≤ L₂ * η :=
    fun ξ hξ s hs ↦ by
      let g := fun y ↦ R_x ξ y - (f_x ξ y - f_x ξ c)
      have hdiff : ∀ y ∈ Icc c s, HasDerivWithinAt g (Q ξ y - f_xnu ξ y) (Icc c s) y :=
        fun y hy ↦ by
          have hy_cd : y ∈ Icc c d := ⟨hy.1, hy.2.trans hs.2⟩
          exact (hRx_dnu ξ y).hasDerivWithinAt.sub
            (((hdxnu ξ hξ y hy_cd).mono (Icc_subset_Icc_right hs.2)).sub_const (f_x ξ c))
      have hbd_g' : ∀ y ∈ Icc c s, ‖Q ξ y - f_xnu ξ y‖ ≤ η := fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact (hc₃ ξ hξ y ⟨hy.1, hy.2.trans hs.2⟩).le
      have hmvt := (convex_Icc c s).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd_g'
        (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
      have hg_c : g c = 0 := by simp [g, hRx_at_c]
      rw [hg_c, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs.1), mul_comm η (s - c)] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right (by dsimp [L₂]; linarith [hs.2]) hη.le)
  have hdx_err : |(q₁ x + R_x x ν) - f_x x ν| < ε := by
    have heq : (q₁ x + R_x x ν) - f_x x ν = (q₁ x - f_x x c) + (R_x x ν - (f_x x ν - f_x x c)) :=
      by ring
    rw [heq]
    calc |(q₁ x - f_x x c) + (R_x x ν - (f_x x ν - f_x x c))|
        ≤ |q₁ x - f_x x c| + |R_x x ν - (f_x x ν - f_x x c)| := abs_add_le _ _
      _ < η + L₂ * η := add_lt_add_of_lt_of_le (hc₁ x hx) (hRx_bd x hx ν hν)
      _ = (1 + L₂) * η := by ring
      _ ≤ (4 * Kmax) * η := by
        have h1 : 1 ≤ max 1 L₁ := le_max_left _ _
        have h2 : L₂ ≤ max 1 L₂ := le_max_right _ _
        have h3 : 1 ≤ max 1 L₂ := le_max_left _ _
        have hle : 1 + L₂ ≤ 4 * Kmax := by dsimp [Kmax]; nlinarith
        exact mul_le_mul_of_nonneg_right hle hη.le
      _ = ε := by dsimp [η]; field_simp [hKmax.ne']
  have hP_err : |(P₁ x + P₂ ν + R x ν) - f x ν| < ε := by
    let g₁ : ℝ → ℝ := fun η' ↦ P₂ η' - (f a η' - f a c)
    have hdiff₁ : ∀ η' ∈ Icc c ν, HasDerivWithinAt g₁ (q₂ η' - f_nu a η') (Icc c ν) η' :=
      fun η' hη_mem ↦ by
        have hη_cd : η' ∈ Icc c d := ⟨hη_mem.1, hη_mem.2.trans hν.2⟩
        exact (hP2_deriv η').hasDerivWithinAt.sub
          (((hdnu a (left_mem_Icc.mpr hab.le) η' hη_cd).mono
            (Icc_subset_Icc_right hν.2)).sub_const (f a c))
    have hbd₁ : ∀ η' ∈ Icc c ν, ‖q₂ η' - f_nu a η'‖ ≤ η := fun η' hη_mem ↦ by
      rw [Real.norm_eq_abs]
      exact (hc₂ η' ⟨hη_mem.1, hη_mem.2.trans hν.2⟩).le
    have hmvt₁ := (convex_Icc c ν).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff₁ hbd₁
      (left_mem_Icc.mpr hν.1) (right_mem_Icc.mpr hν.1)
    have hg₁_c : g₁ c = 0 := by simp [g₁, hP2_at_c]
    rw [hg₁_c, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hν.1), mul_comm η (ν - c)] at hmvt₁
    have hga : |(P₁ a + P₂ ν + R a ν) - f a ν| ≤ L₂ * η := by
      have heqa : (P₁ a + P₂ ν + R a ν) - f a ν = g₁ ν := by
        rw [hP1_at_a, hR_at_a]; dsimp [g₁]; ring
      rw [heqa]
      exact hmvt₁.trans (mul_le_mul_of_nonneg_right (by dsimp [L₂]; linarith [hν.2]) hη.le)
    let g₂ : ℝ → ℝ := fun ξ ↦ (P₁ ξ + P₂ ν + R ξ ν) - f ξ ν
    have hdiff₂ : ∀ ξ ∈ Icc a x, HasDerivWithinAt g₂ (q₁ ξ + R_x ξ ν - f_x ξ ν) (Icc a x) ξ :=
      fun ξ hξ_mem ↦ by
        have hξ_ab : ξ ∈ Icc a b := ⟨hξ_mem.1, hξ_mem.2.trans hx.2⟩
        exact (((hP1_deriv ξ).add_const (P₂ ν)).add (hR_dx ξ ν)).hasDerivWithinAt.sub
          ((hdx ξ hξ_ab ν hν).mono (Icc_subset_Icc_right hx.2))
    have hbd₂ : ∀ ξ ∈ Icc a x, ‖q₁ ξ + R_x ξ ν - f_x ξ ν‖ ≤ (1 + L₂) * η := fun ξ hξ_mem ↦ by
      have hξ_ab : ξ ∈ Icc a b := ⟨hξ_mem.1, hξ_mem.2.trans hx.2⟩
      rw [Real.norm_eq_abs]
      have heq : q₁ ξ + R_x ξ ν - f_x ξ ν = (q₁ ξ - f_x ξ c) + (R_x ξ ν - (f_x ξ ν - f_x ξ c)) :=
        by ring
      rw [heq]
      calc |(q₁ ξ - f_x ξ c) + (R_x ξ ν - (f_x ξ ν - f_x ξ c))|
          ≤ |q₁ ξ - f_x ξ c| + |R_x ξ ν - (f_x ξ ν - f_x ξ c)| := abs_add_le _ _
        _ ≤ η + L₂ * η := add_le_add (hc₁ ξ hξ_ab).le (hRx_bd ξ hξ_ab ν hν)
        _ = (1 + L₂) * η := by ring
    have hmvt₂ := (convex_Icc a x).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff₂ hbd₂
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hmvt₂
    have hgx : |g₂ x| ≤ |g₂ x - g₂ a| + |g₂ a| := by
      simpa [sub_add_cancel] using abs_add_le (g₂ x - g₂ a) (g₂ a)
    have hsub : |g₂ x| ≤ L₁ * ((1 + L₂) * η) + L₂ * η :=
      calc |g₂ x| ≤ |g₂ x - g₂ a| + |g₂ a| := hgx
        _ ≤ (1 + L₂) * η * (x - a) + |g₂ a| := add_le_add hmvt₂ le_rfl
        _ ≤ L₁ * ((1 + L₂) * η) + L₂ * η := by
            rw [mul_comm ((1 + L₂) * η) (x - a)]
            exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)) hga
    have hlt : L₁ * ((1 + L₂) * η) + L₂ * η < ε := by
      have hK_lt : L₁ * (1 + L₂) + L₂ < 4 * Kmax := by
        have h1 : 1 ≤ max 1 L₁ := le_max_left _ _
        have h2 : 1 ≤ max 1 L₂ := le_max_left _ _
        have h3 : L₁ ≤ max 1 L₁ := le_max_right _ _
        have h4 : L₂ ≤ max 1 L₂ := le_max_right _ _
        dsimp [Kmax]; nlinarith
      calc L₁ * ((1 + L₂) * η) + L₂ * η
          = (L₁ * (1 + L₂) + L₂) * (ε / (4 * Kmax)) := by dsimp [η]; ring
        _ < (4 * Kmax) * (ε / (4 * Kmax)) :=
          mul_lt_mul_of_pos_right hK_lt (div_pos hε (by positivity))
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hsub.trans_lt hlt
  have hdnu_err : |R_nu x ν - (f_nu x ν - f_nu a ν)| ≤ L₁ * η := by
    by_contra! hgt
    let γ : ℝ := |R_nu x ν - (f_nu x ν - f_nu a ν)| - L₁ * η
    have hγ_pos : 0 < γ := sub_pos.mpr hgt
    obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_rectSet a b c d).uniformContinuousOn_of_continuous hfxnu) (γ / (4 * (L₁ + 1)))
      (div_pos hγ_pos (by positivity))
    have hne_bot : (𝓝[Icc c d \ {ν}] ν).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro r hr
      by_cases hlt : ν < d
      · let η' := min d (ν + r / 2)
        refine ⟨η', ⟨⟨hν.1.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩,
          ne_of_gt (lt_min hlt (by linarith))⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;>
          linarith [le_min hlt.le (by linarith : ν ≤ ν + r / 2), min_le_right d (ν + r / 2)]
      · have heq : ν = d := le_antisymm hν.2 (not_lt.mp hlt)
        let η' := max c (ν - r / 2)
        refine ⟨η', ⟨⟨le_max_left _ _, (max_le hcd.le (by linarith)).trans le_rfl⟩,
          ne_of_lt (max_lt (heq ▸ hcd) (by linarith))⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;>
          linarith [le_max_right c (ν - r / 2), max_le (heq ▸ hcd.le) (by linarith : ν - r / 2 ≤ ν)]
    have hx_slope := (hasDerivWithinAt_iff_tendsto_slope.mp (hdnu x hx ν hν)).eventually
      (Metric.ball_mem_nhds (f_nu x ν) (by linarith : 0 < γ / 4))
    have ha_slope := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hdnu a (left_mem_Icc.mpr hab.le) ν hν)).eventually
      (Metric.ball_mem_nhds (f_nu a ν) (by linarith : 0 < γ / 4))
    have hball : ∀ᶠ η' in 𝓝[Icc c d \ {ν}] ν, dist η' ν < δ_u :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds ν hδu_pos)
    have hmem : ∀ᶠ η' in 𝓝[Icc c d \ {ν}] ν, η' ∈ Icc c d ∧ η' ≠ ν := eventually_mem_nhdsWithin
    obtain ⟨η', ⟨hx', ha'⟩, ⟨hdist', hm', hη'_ne⟩⟩ :=
      ((hx_slope.and ha_slope).and (hball.and hmem)).exists
    simp only [dist_eq_norm, Real.norm_eq_abs, slope_def_field] at hx' ha'
    let dq : ℝ → ℝ := fun ξ ↦ (f ξ η' - f ξ ν) / (η' - ν)
    have hdq_deriv : ∀ ξ ∈ Icc a x,
        HasDerivWithinAt (fun r ↦ R_nu r ν - dq r)
          (Q ξ ν - (f_x ξ η' - f_x ξ ν) / (η' - ν)) (Icc a x) ξ := fun ξ hξ_mem ↦ by
      have hξ_ab : ξ ∈ Icc a b := ⟨hξ_mem.1, hξ_mem.2.trans hx.2⟩
      have hd1 := (hdx ξ hξ_ab η' hm').mono (Icc_subset_Icc_right hx.2)
      have hd2 := (hdx ξ hξ_ab ν hν).mono (Icc_subset_Icc_right hx.2)
      exact (hRnu_dx ξ ν).hasDerivWithinAt.sub ((hd1.sub hd2).div_const (η' - ν))
    have hξ_bound : ∀ ξ ∈ Icc a x,
        ‖Q ξ ν - (f_x ξ η' - f_x ξ ν) / (η' - ν)‖ ≤ η + γ / (4 * (L₁ + 1)) := by
      intro ξ hξ_mem
      have hξ_ab : ξ ∈ Icc a b := ⟨hξ_mem.1, hξ_mem.2.trans hx.2⟩
      have hdiff_sub : |(f_x ξ η' - f_x ξ ν) - f_xnu ξ ν * (η' - ν)| ≤
          (γ / (4 * (L₁ + 1))) * |η' - ν| := by
        rcases lt_trichotomy η' ν with hlt | rfl | hgt'
        · have hsub_mem : Icc η' ν ⊆ Icc c d := fun y hy ↦ ⟨hm'.1.trans hy.1, hy.2.trans hν.2⟩
          have hd_y : ∀ y ∈ Icc η' ν,
              HasDerivWithinAt (fun s ↦ f_x ξ s - f_xnu ξ ν * s)
                (f_xnu ξ y - f_xnu ξ ν) (Icc η' ν) y := fun y hy ↦ by
            have hd1 := (hdxnu ξ hξ_ab y (hsub_mem hy)).mono hsub_mem
            have hd2 : HasDerivWithinAt (fun s ↦ f_xnu ξ ν * s) (f_xnu ξ ν) (Icc η' ν) y := by
              simpa using ((hasDerivAt_id y).const_mul (f_xnu ξ ν)).hasDerivWithinAt
            exact hd1.sub hd2
          have hbd_y : ∀ y ∈ Icc η' ν, ‖f_xnu ξ y - f_xnu ξ ν‖ ≤ γ / (4 * (L₁ + 1)) := fun y hy ↦ by
            have hdist_p : dist (ξ, y) (ξ, ν) < δ_u := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              have hle : dist y ν ≤ dist η' ν := by
                rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2),
                  abs_of_nonpos (sub_nonpos.mpr hlt.le)]
                linarith [hy.1]
              exact hle.trans_lt hdist'
            simpa [Real.dist_eq, Real.norm_eq_abs] using
              (hδu (ξ, y) ⟨hξ_ab, hsub_mem hy⟩ (ξ, ν) ⟨hξ_ab, hν⟩ hdist_p).le
          have hmvt_y := (convex_Icc η' ν).norm_image_sub_le_of_norm_hasDerivWithin_le hd_y hbd_y
            (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ν η'] at hmvt_y
          have heq_f : (f_x ξ ν - f_xnu ξ ν * ν) - (f_x ξ η' - f_xnu ξ ν * η') =
              -((f_x ξ η' - f_x ξ ν) - f_xnu ξ ν * (η' - ν)) := by ring
          rwa [heq_f, abs_neg] at hmvt_y
        · exact False.elim (hη'_ne rfl)
        · have hsub_mem : Icc ν η' ⊆ Icc c d := fun y hy ↦ ⟨hν.1.trans hy.1, hy.2.trans hm'.2⟩
          have hd_y : ∀ y ∈ Icc ν η',
              HasDerivWithinAt (fun s ↦ f_x ξ s - f_xnu ξ ν * s)
                (f_xnu ξ y - f_xnu ξ ν) (Icc ν η') y := fun y hy ↦ by
            have hd1 := (hdxnu ξ hξ_ab y (hsub_mem hy)).mono hsub_mem
            have hd2 : HasDerivWithinAt (fun s ↦ f_xnu ξ ν * s) (f_xnu ξ ν) (Icc ν η') y := by
              simpa using ((hasDerivAt_id y).const_mul (f_xnu ξ ν)).hasDerivWithinAt
            exact hd1.sub hd2
          have hbd_y : ∀ y ∈ Icc ν η', ‖f_xnu ξ y - f_xnu ξ ν‖ ≤ γ / (4 * (L₁ + 1)) := fun y hy ↦ by
            have hdist_p : dist (ξ, y) (ξ, ν) < δ_u := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              have hle : dist y ν ≤ dist η' ν := by
                rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1),
                  abs_of_nonneg (sub_nonneg.mpr hgt'.le)]
                linarith [hy.2]
              exact hle.trans_lt hdist'
            simpa [Real.dist_eq, Real.norm_eq_abs] using
              (hδu (ξ, y) ⟨hξ_ab, hsub_mem hy⟩ (ξ, ν) ⟨hξ_ab, hν⟩ hdist_p).le
          have hmvt_y := (convex_Icc ν η').norm_image_sub_le_of_norm_hasDerivWithin_le hd_y hbd_y
            (left_mem_Icc.mpr hgt'.le) (right_mem_Icc.mpr hgt'.le)
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_y
          have heq_f : (f_x ξ η' - f_xnu ξ ν * η') - (f_x ξ ν - f_xnu ξ ν * ν) =
              (f_x ξ η' - f_x ξ ν) - f_xnu ξ ν * (η' - ν) := by ring
          rwa [heq_f] at hmvt_y
      have hdiv_sub : |(f_x ξ η' - f_x ξ ν) / (η' - ν) - f_xnu ξ ν| ≤ γ / (4 * (L₁ + 1)) := by
        have hne : η' - ν ≠ 0 := sub_ne_zero.mpr hη'_ne
        have heq : (f_x ξ η' - f_x ξ ν) / (η' - ν) - f_xnu ξ ν =
            ((f_x ξ η' - f_x ξ ν) - f_xnu ξ ν * (η' - ν)) / (η' - ν) := by field_simp [hne]
        rw [heq, abs_div]
        exact (div_le_iff₀ (abs_pos.mpr hne)).mpr hdiff_sub
      rw [Real.norm_eq_abs]
      calc |Q ξ ν - (f_x ξ η' - f_x ξ ν) / (η' - ν)|
          ≤ |Q ξ ν - f_xnu ξ ν| + |f_xnu ξ ν - (f_x ξ η' - f_x ξ ν) / (η' - ν)| := by
            simpa [sub_add_sub_cancel] using abs_add_le
              (Q ξ ν - f_xnu ξ ν) (f_xnu ξ ν - (f_x ξ η' - f_x ξ ν) / (η' - ν))
        _ ≤ η + γ / (4 * (L₁ + 1)) := by
            rw [abs_sub_comm (f_xnu ξ ν)]; exact add_le_add (hc₃ ξ hξ_ab ν hν).le hdiv_sub
    have hmvt_dq := (convex_Icc a x).norm_image_sub_le_of_norm_hasDerivWithin_le hdq_deriv hξ_bound
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hmvt_dq
    have hbd_dq : |R_nu x ν - (dq x - dq a)| ≤ L₁ * η + γ / 4 := by
      have heq_a : (R_nu x ν - dq x) - (R_nu a ν - dq a) = R_nu x ν - (dq x - dq a) := by
        rw [hRnu_at_a]; ring
      rw [heq_a] at hmvt_dq
      have hL1ne : L₁ + 1 ≠ 0 := by positivity
      calc |R_nu x ν - (dq x - dq a)|
          ≤ (η + γ / (4 * (L₁ + 1))) * (x - a) := hmvt_dq
        _ ≤ (η + γ / (4 * (L₁ + 1))) * L₁ :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
        _ = L₁ * η + (L₁ / (L₁ + 1)) * (γ / 4) := by field_simp [hL1ne]
        _ ≤ L₁ * η + 1 * (γ / 4) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
            rw [div_le_one (by positivity)]; linarith
        _ = L₁ * η + γ / 4 := by ring
    have hbd_final : |R_nu x ν - (f_nu x ν - f_nu a ν)| ≤ L₁ * η + 3 * γ / 4 := by
      have hid : R_nu x ν - (f_nu x ν - f_nu a ν) =
          (R_nu x ν - (dq x - dq a)) + (dq x - f_nu x ν) + (f_nu a ν - dq a) := by ring
      rw [hid]
      have hx_s : |dq x - f_nu x ν| < γ / 4 := by simpa [dq] using hx'
      have ha_s : |f_nu a ν - dq a| < γ / 4 := by rw [abs_sub_comm]; simpa [dq] using ha'
      calc |(R_nu x ν - (dq x - dq a)) + (dq x - f_nu x ν) + (f_nu a ν - dq a)|
          ≤ |(R_nu x ν - (dq x - dq a)) + (dq x - f_nu x ν)| + |f_nu a ν - dq a| := abs_add_le _ _
        _ ≤ |R_nu x ν - (dq x - dq a)| + |dq x - f_nu x ν| + |f_nu a ν - dq a| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (L₁ * η + γ / 4) + γ / 4 + γ / 4 := by linarith
        _ = L₁ * η + 3 * γ / 4 := by ring
    linarith [show |R_nu x ν - (f_nu x ν - f_nu a ν)| = L₁ * η + γ from by dsimp [γ]; ring]
  have hdnu_err : |(q₂ ν + R_nu x ν) - f_nu x ν| < ε := by
    have heq : (q₂ ν + R_nu x ν) - f_nu x ν =
        (q₂ ν - f_nu a ν) + (R_nu x ν - (f_nu x ν - f_nu a ν)) := by ring
    rw [heq]
    calc |(q₂ ν - f_nu a ν) + (R_nu x ν - (f_nu x ν - f_nu a ν))|
        ≤ |q₂ ν - f_nu a ν| + |R_nu x ν - (f_nu x ν - f_nu a ν)| := abs_add_le _ _
      _ < η + L₁ * η := add_lt_add_of_lt_of_le (hc₂ ν hν) hdnu_err
      _ = (1 + L₁) * η := by ring
      _ ≤ (4 * Kmax) * η := by
        have h1 : 1 ≤ max 1 L₂ := le_max_left _ _
        have h2 : L₁ ≤ max 1 L₁ := le_max_right _ _
        have h3 : 1 ≤ max 1 L₁ := le_max_left _ _
        have hle : 1 + L₁ ≤ 4 * Kmax := by dsimp [Kmax]; nlinarith
        exact mul_le_mul_of_nonneg_right hle hη.le
      _ = ε := by dsimp [η]; field_simp [hKmax.ne']
  simp_rw [hP_eq x ν, hP_dx, hP_dnu, hP_dxnu, hP_dnux]
  exact ⟨hP_err, hdx_err, hdnu_err, hQ_pt, hQ_pt⟩

/-- Bivariate polynomial $C^{0,1}$ approximation on a rectangle `[a, b] × [c, d]`:
given continuous `(f, f_nu)` on `[a, b] × [c, d]` with `HasDerivWithinAt` `∂_ν f = f_nu` along
`Icc c d`, there exists a bivariate polynomial $P$ uniformly $\varepsilon$-close to `(f, f_nu)`
together with $\partial_\nu P$. -/
theorem exists_bivariatePoly_c01_approx {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f f_nu : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hfnu : ContinuousOn (Function.uncurry f_nu) (Icc a b ×ˢ Icc c d))
    (hdnu : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f x η) (f_nu x ν) (Icc c d) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (coeff : Fin N → Fin N → ℝ),
      let P : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * ν ^ n.val
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |P x ν - f x ν| < ε ∧
        |deriv (fun η ↦ P x η) ν - f_nu x ν| < ε := by
  let L₂ := d - c
  have hL2 : 0 < L₂ := sub_pos.mpr hcd
  let Kmax := 1 + L₂
  have hKmax : 0 < Kmax := by dsimp [Kmax]; positivity
  let η : ℝ := ε / (2 * Kmax)
  have hη : 0 < η := div_pos hε (by positivity)
  have hf_line : ContinuousOn (fun x ↦ f x c) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, left_mem_Icc.mpr hcd.le⟩
  obtain ⟨N₁, c₁, hc₁⟩ := univariate_poly_approx hab.le hf_line hη
  obtain ⟨N₂, c₂, hc₂⟩ := subalgebra_bivariatePoly_approx hab.le hcd.le hfnu hη
  let N := max N₁ N₂ + 1
  have hN1 : N₁ < N := by dsimp [N]; omega
  have hN2 : N₂ < N := by dsimp [N]; omega
  let q₁ : ℝ → ℝ := fun x ↦ ∑ m : Fin N₁, c₁ m * x ^ m.val
  let Q : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N₂, ∑ n : Fin N₂, c₂ m n * x ^ m.val * ν ^ n.val
  let R : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N₂, ∑ n : Fin N₂,
    (c₂ m n / ((n.val : ℝ) + 1)) * x ^ m.val * (ν ^ (n.val + 1) - c ^ (n.val + 1))
  have hR_at_c : ∀ x, R x c = 0 := fun x ↦ by simp [R]
  have hR_dnu : ∀ x ν, HasDerivAt (fun η' ↦ R x η') (Q x ν) ν := fun x ν ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_
    have hd : HasDerivAt (fun η' ↦ η' ^ (n.val + 1) - c ^ (n.val + 1))
        (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) ν := by
      simpa using (hasDerivAt_pow (n.val + 1) ν).sub_const (c ^ (n.val + 1))
    have hd' := hd.const_mul ((c₂ m n / ((n.val : ℝ) + 1)) * x ^ m.val)
    have hnne : (n.val : ℝ) + 1 ≠ 0 := by positivity
    have heq : (c₂ m n / ((n.val : ℝ) + 1)) * x ^ m.val * (((n.val + 1 : ℕ) : ℝ) * ν ^ n.val) =
        c₂ m n * x ^ m.val * ν ^ n.val := by push_cast; field_simp [hnne]
    rwa [heq] at hd'
  let coeff : Fin N → Fin N → ℝ := fun m n ↦
    (if hm : m.val < N₁ ∧ n.val = 0 then c₁ ⟨m.val, hm.1⟩ else 0) +
    (if hmn : m.val < N₂ ∧ 1 ≤ n.val ∧ n.val - 1 < N₂ then
      c₂ ⟨m.val, hmn.1⟩ ⟨n.val - 1, hmn.2.2⟩ / (((n.val - 1 : ℕ) : ℝ) + 1)
    else 0) -
    (if hm : m.val < N₂ ∧ n.val = 0 then
      ∑ j : Fin N₂, (c₂ ⟨m.val, hm.1⟩ j / ((j.val : ℝ) + 1)) * c ^ (j.val + 1)
    else 0)
  have hP_eq : ∀ x ν : ℝ,
      (∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * ν ^ n.val) = q₁ x + R x ν := by
    intro x ν
    let z0 : Fin N := ⟨0, by dsimp [N]; omega⟩
    let e₁ : Fin N₁ ↪ Fin N := Fin.castLEEmb hN1.le
    let e₂ : Fin N₂ ↪ Fin N := Fin.castLEEmb hN2.le
    let e₂' : Fin N₂ ↪ Fin N :=
      ⟨fun n ↦ ⟨n.val + 1, by omega⟩, fun u v h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
    have he1_val : ∀ m : Fin N₁, (e₁ m).val = m.val := fun _ ↦ rfl
    have he2_val : ∀ m : Fin N₂, (e₂ m).val = m.val := fun _ ↦ rfl
    have he2'_val : ∀ n : Fin N₂, (e₂' n).val = n.val + 1 := fun _ ↦ rfl
    have hblk0 : (∑ m : Fin N, ∑ n : Fin N,
        (if hm : m.val < N₁ ∧ n.val = 0 then c₁ ⟨m.val, hm.1⟩ else 0) * x ^ m.val * ν ^ n.val) =
        q₁ x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₁))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single z0]
        · have hm : (e₁ m).val < N₁ ∧ z0.val = 0 := ⟨m.isLt, rfl⟩
          rw [dite_eq_left hm]
          simp [he1_val, z0]
        · intro n _ hn
          have hn0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
          have h : ¬ ((e₁ m).val < N₁ ∧ n.val = 0) := fun h' ↦ hn0 h'.2
          rw [dite_eq_right h, zero_mul, zero_mul]
        · intro hz; exact False.elim (hz (Finset.mem_univ _))
      · intro m _ hm
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        by_cases hc : m.val < N₁ ∧ n.val = 0
        · exfalso; apply hm
          exact Finset.mem_map.mpr ⟨⟨m.val, hc.1⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · rw [dite_eq_right hc, zero_mul, zero_mul]
    have hblk1 : (∑ m : Fin N, ∑ n : Fin N,
        (if hmn : m.val < N₂ ∧ 1 ≤ n.val ∧ n.val - 1 < N₂ then
          c₂ ⟨m.val, hmn.1⟩ ⟨n.val - 1, hmn.2.2⟩ / (((n.val - 1 : ℕ) : ℝ) + 1)
        else 0) * x ^ m.val * ν ^ n.val) =
        ∑ m : Fin N₂, ∑ n : Fin N₂,
          (c₂ m n / ((n.val : ℝ) + 1)) * x ^ m.val * ν ^ (n.val + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₂))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₂'))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hmn : (e₂ m).val < N₂ ∧ 1 ≤ (e₂' n).val ∧ (e₂' n).val - 1 < N₂ := by
            rw [he2_val, he2'_val]; exact ⟨m.isLt, Nat.succ_pos _, by simp⟩
          rw [dite_eq_left hmn]
          simp [he2_val, he2'_val]
        · intro n _ hn
          by_cases hc : (e₂ m).val < N₂ ∧ 1 ≤ n.val ∧ n.val - 1 < N₂
          · exfalso; apply hn
            have hn1 : 1 ≤ n.val := hc.2.1
            exact Finset.mem_map.mpr
              ⟨⟨n.val - 1, hc.2.2⟩, Finset.mem_univ _, Fin.ext (by rw [he2'_val]; dsimp; omega)⟩
          · rw [dite_eq_right hc, zero_mul, zero_mul]
      · intro m _ hm
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        by_cases hc : m.val < N₂ ∧ 1 ≤ n.val ∧ n.val - 1 < N₂
        · exfalso; apply hm
          exact Finset.mem_map.mpr ⟨⟨m.val, hc.1⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · rw [dite_eq_right hc, zero_mul, zero_mul]
    have hblk2 : (∑ m : Fin N, ∑ n : Fin N,
        (if hm : m.val < N₂ ∧ n.val = 0 then
          ∑ j : Fin N₂, (c₂ ⟨m.val, hm.1⟩ j / ((j.val : ℝ) + 1)) * c ^ (j.val + 1)
        else 0) * x ^ m.val * ν ^ n.val) =
        ∑ m : Fin N₂, ∑ j : Fin N₂,
          (c₂ m j / ((j.val : ℝ) + 1)) * x ^ m.val * c ^ (j.val + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₂))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single z0]
        · have hm : (e₂ m).val < N₂ ∧ z0.val = 0 := ⟨m.isLt, rfl⟩
          rw [dite_eq_left hm]
          simp only [he2_val, z0, pow_zero, mul_one, Fin.eta, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · intro n _ hn
          have hn0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
          have h : ¬ ((e₂ m).val < N₂ ∧ n.val = 0) := fun h' ↦ hn0 h'.2
          rw [dite_eq_right h, zero_mul, zero_mul]
        · intro hz; exact False.elim (hz (Finset.mem_univ _))
      · intro m _ hm
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        by_cases hc : m.val < N₂ ∧ n.val = 0
        · exfalso; apply hm
          exact Finset.mem_map.mpr ⟨⟨m.val, hc.1⟩, Finset.mem_univ _, by ext; rfl⟩
        · rw [dite_eq_right hc, zero_mul, zero_mul]
    have hexpand : ∀ m n : Fin N, coeff m n * x ^ m.val * ν ^ n.val =
        (if hm : m.val < N₁ ∧ n.val = 0 then c₁ ⟨m.val, hm.1⟩ else 0) * x ^ m.val * ν ^ n.val +
        (if hmn : m.val < N₂ ∧ 1 ≤ n.val ∧ n.val - 1 < N₂ then
          c₂ ⟨m.val, hmn.1⟩ ⟨n.val - 1, hmn.2.2⟩ / (((n.val - 1 : ℕ) : ℝ) + 1)
        else 0) * x ^ m.val * ν ^ n.val -
        (if hm : m.val < N₂ ∧ n.val = 0 then
          ∑ j : Fin N₂, (c₂ ⟨m.val, hm.1⟩ j / ((j.val : ℝ) + 1)) * c ^ (j.val + 1)
        else 0) * x ^ m.val * ν ^ n.val := fun m n ↦ by
      dsimp only [coeff]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, hblk0, hblk1, hblk2]
    dsimp only [R]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨N, coeff, fun x hx ν hν ↦ ?_⟩
  have hP_dnu : deriv (fun η' ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * η' ^ n.val) ν =
      Q x ν := by
    have heq : (fun η' ↦ ∑ m : Fin N, ∑ n : Fin N, coeff m n * x ^ m.val * η' ^ n.val) =
        fun η' ↦ q₁ x + R x η' := funext fun η' ↦ hP_eq x η'
    rw [heq]
    exact ((hR_dnu x ν).const_add (q₁ x)).deriv
  have hR_bd : |R x ν - (f x ν - f x c)| ≤ L₂ * η := by
    let g := fun y ↦ R x y - (f x y - f x c)
    have hdiff : ∀ y ∈ Icc c ν, HasDerivWithinAt g (Q x y - f_nu x y) (Icc c ν) y := fun y hy ↦ by
      have hy_cd : y ∈ Icc c d := ⟨hy.1, hy.2.trans hν.2⟩
      exact (hR_dnu x y).hasDerivWithinAt.sub
        (((hdnu x hx y hy_cd).mono (Icc_subset_Icc_right hν.2)).sub_const (f x c))
    have hbd_g' : ∀ y ∈ Icc c ν, ‖Q x y - f_nu x y‖ ≤ η := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact (hc₂ x hx y ⟨hy.1, hy.2.trans hν.2⟩).le
    have hmvt := (convex_Icc c ν).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd_g'
      (left_mem_Icc.mpr hν.1) (right_mem_Icc.mpr hν.1)
    have hg_c : g c = 0 := by simp [g, hR_at_c]
    rw [hg_c, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hν.1), mul_comm η (ν - c)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_right (by dsimp [L₂]; linarith [hν.2]) hη.le)
  have hP_err : |(q₁ x + R x ν) - f x ν| < ε := by
    have heq : (q₁ x + R x ν) - f x ν = (q₁ x - f x c) + (R x ν - (f x ν - f x c)) := by ring
    rw [heq]
    calc |(q₁ x - f x c) + (R x ν - (f x ν - f x c))|
        ≤ |q₁ x - f x c| + |R x ν - (f x ν - f x c)| := abs_add_le _ _
      _ < η + L₂ * η := add_lt_add_of_lt_of_le (hc₁ x hx) hR_bd
      _ = Kmax * η := by dsimp [Kmax]; ring
      _ < 2 * Kmax * η := by linarith [mul_pos hKmax hη]
      _ = ε := by dsimp [η]; field_simp [hKmax.ne']
  have hdnu_err : |Q x ν - f_nu x ν| < ε := by
    have h1 : η ≤ ε := by
      have hK2 : 1 ≤ 2 * Kmax := by dsimp [Kmax]; linarith
      calc η ≤ (2 * Kmax) * η := le_mul_of_one_le_left hη.le hK2
        _ = ε := by dsimp [η]; field_simp [hKmax.ne']
    exact (hc₂ x hx ν hν).trans_le h1
  dsimp only
  rw [hP_eq x ν, hP_dnu]
  exact ⟨hP_err, hdnu_err⟩

/-- **Rectangular $C^{1,1}$ single-hidden-layer neural network approximation**: for any real
rectangle `[a, b] × [c, d]` (`a < b`, `c < d`), any smooth non-polynomial activation `σ : ℝ → ℝ`,
and any functions `f, f_x, f_nu, f_xnu : ℝ → ℝ → ℝ` with `f_x, f_nu, f_xnu` continuous on
`[a, b] × [c, d]` satisfying $\partial_x f = f_x$, $\partial_\nu f = f_\nu$, and
$\partial_\nu f_x = f_{x\nu}$ within `[a, b] × [c, d]`, there exists a zero-outer-bias
single-hidden-layer neural network on `EuclideanSpace ℝ (Fin 2)` simultaneously approximating $f$,
$\partial_x f$, $\partial_\nu f$, $\partial_\nu \partial_x f$, and $\partial_x \partial_\nu f$
uniformly within any `ε > 0` on `[a, b] × [c, d]`. -/
theorem exists_singleHiddenLayerZeroBias_c11_approx_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {f f_x f_nu f_xnu : ℝ → ℝ → ℝ}
    (hfx : ContinuousOn (Function.uncurry f_x) (Icc a b ×ˢ Icc c d))
    (hfnu : ContinuousOn (Function.uncurry f_nu) (Icc a b ×ˢ Icc c d))
    (hfxnu : ContinuousOn (Function.uncurry f_xnu) (Icc a b ×ˢ Icc c d))
    (hdx : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d, HasDerivWithinAt (fun ξ ↦ f ξ ν) (f_x x ν) (Icc a b) x)
    (hdnu : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f x η) (f_nu x ν) (Icc c d) ν)
    (hdxnu : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f_x x η) (f_xnu x ν) (Icc c d) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ),
      let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
        (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (WithLp.toLp 2 ![x, ν]) - f x ν| < ε ∧
        |deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, ν])) x - f_x x ν| < ε ∧
        |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η])) ν - f_nu x ν| < ε ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, η])) x) ν - f_xnu x ν| < ε ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ h (WithLp.toLp 2 ![ξ, η])) ν) x - f_xnu x ν| < ε := by
  obtain ⟨M, coeff, hP⟩ := exists_bivariatePoly_c11_approx hab hcd hfx hfnu hfxnu hdx hdnu hdxnu
    (ε := ε / 2) (half_pos hε)
  obtain ⟨N, W₁, b₁, w₂, hh_bd⟩ := exists_singleHiddenLayerZeroBias_c11_poly_approx
    (a := a) (b := b) (c := c) (d := d) hσ hσ_np M M coeff (half_pos hε)
  refine ⟨N, W₁, b₁, w₂, fun x hx ν hν ↦ ?_⟩
  have h1 := hh_bd x hx ν hν
  have h2 := hP x hx ν hν
  have htri : ∀ u v w : ℝ, |u - v| < ε / 2 → |v - w| < ε / 2 → |u - w| < ε :=
    fun u v w huv hvw ↦ by
      calc |u - w| ≤ |u - v| + |v - w| := by
            simpa [sub_add_sub_cancel] using abs_add_le (u - v) (v - w)
        _ < ε / 2 + ε / 2 := add_lt_add huv hvw
        _ = ε := add_halves ε
  exact ⟨htri _ _ _ h1.1 h2.1, htri _ _ _ h1.2.1 h2.2.1, htri _ _ _ h1.2.2.1 h2.2.2.1,
    htri _ _ _ h1.2.2.2.1 h2.2.2.2.1, htri _ _ _ h1.2.2.2.2 h2.2.2.2.2⟩

/-- **Rectangular $C^{0,1}$ single-hidden-layer neural network approximation**: for any real
rectangle `[a, b] × [c, d]` (`a < b`, `c < d`), any smooth non-polynomial activation `σ : ℝ → ℝ`,
and any continuous `(f, f_nu)` on `[a, b] × [c, d]` satisfying $\partial_\nu f = f_\nu$ on
`[a, b] × [c, d]`, there exists a zero-outer-bias single-hidden-layer neural network on
`EuclideanSpace ℝ (Fin 2)` simultaneously approximating $f$ and $\partial_\nu f$ uniformly within
any `ε > 0` on `[a, b] × [c, d]`. -/
theorem exists_singleHiddenLayerZeroBias_c01_approx_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {f f_nu : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hfnu : ContinuousOn (Function.uncurry f_nu) (Icc a b ×ˢ Icc c d))
    (hdnu : ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f x η) (f_nu x ν) (Icc c d) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ),
      let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
        (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (WithLp.toLp 2 ![x, ν]) - f x ν| < ε ∧
        |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η])) ν - f_nu x ν| < ε := by
  obtain ⟨M, coeff, hP⟩ := exists_bivariatePoly_c01_approx hab hcd hf hfnu hdnu
    (ε := ε / 2) (half_pos hε)
  obtain ⟨N, W₁, b₁, w₂, hh_bd⟩ := exists_singleHiddenLayerZeroBias_c11_poly_approx
    (a := a) (b := b) (c := c) (d := d) hσ hσ_np M M coeff (half_pos hε)
  refine ⟨N, W₁, b₁, w₂, fun x hx ν hν ↦ ?_⟩
  have h1 := hh_bd x hx ν hν
  have h2 := hP x hx ν hν
  have htri : ∀ u v w : ℝ, |u - v| < ε / 2 → |v - w| < ε / 2 → |u - w| < ε :=
    fun u v w huv hvw ↦ by
      calc |u - w| ≤ |u - v| + |v - w| := by
            simpa [sub_add_sub_cancel] using abs_add_le (u - v) (v - w)
        _ < ε / 2 + ε / 2 := add_lt_add huv hvw
        _ = ε := add_halves ε
  exact ⟨htri _ _ _ h1.1 h2.1, htri _ _ _ h1.2.2.1 h2.2⟩

end DeepOperator
