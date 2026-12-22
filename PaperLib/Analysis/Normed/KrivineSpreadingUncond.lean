module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import PaperLib.Analysis.Normed.KrivineParetoBlock

/-!
# Alternating-Block Unconditionalization for Spreading `ℓ_p`-Equivalent Norms

This module reduces ordered `ℓ_p` (`1 < p < ∞`) block extraction for an arbitrary spreading norm
`μ₀` on `ℕ →₀ ℝ` (not assumed `1`-unconditional) to the `1`-unconditional spreading case proved in
`PaperLib.Analysis.Normed.KrivineParetoBlock`.

Following the alternating-block argument of Brunel–Sucheston and Krivine–Rosenthal–Lemberg, we form
gapped alternating blocks `∑_{r=0}^L (-1)^r e_r`, take an ultrafilter limit `L → ∞` of the
normalized block norm `μL L a = μ₀ (ordAlt L a) / μ₀ (altBlock L)`, verify coordinatewise
sign-flip invariance (hence `1`-unconditionality) via spreading invariance of `μ₀`, extract
`(1 + ε / 2)`-equivalent ordered blocks for the limit norm via
`PaperLib.exists_lp_orderedBlock_of_spreading`, and transfer them back to a single large block
length `L` using a finite `ε`-net on `[-1, 1]^m`.

## Main declarations

- `PaperLib.exists_lp_net_transfer`: uniform `ℓ_p^m` approximation of two homogeneous subadditive
  `ℓ_p^m`-bounded functionals from a finite net of `[-1, 1]^m`.
- `PaperLib.equiv_normalize_of_approx`: stability of `(1 + ε₀)`-equivalence to `ℓ_p^m` under
  small uniform perturbations and renormalization.
- `PaperLib.exists_lp_orderedBlock_of_spreading_raw`: ordered `(1 + ε)`-equivalent `ℓ_p^m` block
  extraction for any `ℓ_p`-equivalent spreading norm on `ℕ →₀ ℝ`.

*:
  - `lem:blt-lp-net-transfer`: `exists_lp_net_transfer`.
  - `lem:blt-equiv-normalize`: `equiv_normalize_of_approx`.
  - `thm:blt-spreading-uncond`: `exists_lp_orderedBlock_of_spreading_raw`.
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib

private def lpNormSeq (p : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)

private def lpNormFin (p : ℝ) {m : ℕ} (b : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, |b j| ^ p) ^ (1 / p)

private lemma lpNormFin_nonneg {p : ℝ} {m : ℕ} (b : Fin m → ℝ) : 0 ≤ lpNormFin p b :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

private lemma lpNormFin_smul {p : ℝ} (hp : 0 < p) {m : ℕ} (c : ℝ) (b : Fin m → ℝ) :
    lpNormFin p (c • b) = |c| * lpNormFin p b := by
  dsimp [lpNormFin]
  have hterm : ∀ j : Fin m, |c * b j| ^ p = |c| ^ p * |b j| ^ p := fun j ↦ by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp only [hterm, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) p)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma lpNormSeq_nonneg {p : ℝ} (a : ℕ →₀ ℝ) : 0 ≤ lpNormSeq p a :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

private lemma lpNormSeq_zero {p : ℝ} (hp : 0 < p) : lpNormSeq p 0 = 0 := by
  simp only [lpNormSeq, Finsupp.support_zero, Finset.sum_empty]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

private lemma lpNormSeq_single {p : ℝ} (hp : 0 < p) (k : ℕ) (c : ℝ) :
    lpNormSeq p (Finsupp.single k c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [lpNormSeq_zero hp]
  · simp only [lpNormSeq, Finsupp.support_single k hc, Finset.sum_singleton,
      Finsupp.single_eq_same]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma lpNormSeq_eq_sum_of_sub {p : ℝ} (hp : 0 < p) (a : ℕ →₀ ℝ)
    {s : Finset ℕ} (hs : a.support ⊆ s) :
    lpNormSeq p a = (∑ k ∈ s, |a k| ^ p) ^ (1 / p) := by
  dsimp [lpNormSeq]
  congr 1
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  rw [Finsupp.notMem_support_iff.1 hk, abs_zero, Real.zero_rpow hp.ne']

private lemma finsupp_finset_sum_apply {ι : Type*}
    (s : Finset ι) (f : ι → ℕ →₀ ℝ) (k : ℕ) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private lemma mapDomain_apply_inj {f : ℕ → ℕ} (hf : Function.Injective f) (x : ℕ →₀ ℝ) (a : ℕ) :
    Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply' Set.univ x (Set.subset_univ _) hf.injOn (Set.mem_univ a)

private lemma tendsto_limUnder_of_Icc {𝒰 : Ultrafilter ℕ} {f : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ n in (𝒰 : Filter ℕ), f n ∈ Set.Icc a b) :
    Tendsto f (𝒰 : Filter ℕ) (𝓝 (limUnder (𝒰 : Filter ℕ) f)) ∧
      limUnder (𝒰 : Filter ℕ) f ∈ Set.Icc a b := by
  have hle : (𝒰.map f : Filter ℝ) ≤ 𝓟 (Set.Icc a b) := by
    rw [le_principal_iff]
    exact hf
  obtain ⟨y, _, hy_le⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) hle
  have htf : Tendsto f (𝒰 : Filter ℕ) (𝓝 y) := hy_le
  have hlim : Tendsto f (𝒰 : Filter ℕ) (𝓝 (limUnder (𝒰 : Filter ℕ) f)) :=
    tendsto_nhds_limUnder ⟨y, htf⟩
  exact ⟨hlim, isClosed_Icc.mem_of_tendsto hlim hf⟩

/-- Uniform approximation of two `ℓ_p^m`-bounded homogeneous subadditive functionals on `Fin m → ℝ`
from agreement within `δ / 2` on a finite net of `[-1, 1]^m`. -/
theorem exists_lp_net_transfer {p B δ : ℝ} {m : ℕ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ F : Finset (Fin m → ℝ), ∀ (ν₁ ν₂ : (Fin m → ℝ) → ℝ),
      (∀ c b, ν₁ (c • b) = |c| * ν₁ b) → (∀ b₁ b₂, ν₁ (b₁ + b₂) ≤ ν₁ b₁ + ν₁ b₂) →
      (∀ b, ν₁ b ≤ B * (∑ j : Fin m, |b j| ^ p) ^ (1 / p)) →
      (∀ c b, ν₂ (c • b) = |c| * ν₂ b) → (∀ b₁ b₂, ν₂ (b₁ + b₂) ≤ ν₂ b₁ + ν₂ b₂) →
      (∀ b, ν₂ b ≤ B * (∑ j : Fin m, |b j| ^ p) ^ (1 / p)) →
      (∀ x ∈ F, |ν₁ x - ν₂ x| ≤ δ / 2) →
      ∀ b : Fin m → ℝ, |ν₁ b - ν₂ b| ≤ δ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let r : ℝ := δ / (4 * B * (m : ℝ))
  have hr : 0 < r := by positivity
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hcomp.totallyBounded r hr
  refine ⟨ht_fin.toFinset, ?_⟩
  intro ν₁ ν₂ h1h h1t h1u h2h h2t h2u hnet b
  change |ν₁ b - ν₂ b| ≤ δ * lpNormFin p b
  have hdiff_le : ∀ (ν : (Fin m → ℝ) → ℝ),
      (∀ c x, ν (c • x) = |c| * ν x) → (∀ x y, ν (x + y) ≤ ν x + ν y) →
      (∀ x, ν x ≤ B * lpNormFin p x) → ∀ x y, |ν x - ν y| ≤ B * lpNormFin p (x - y) := by
    intro ν hh ht hu x y
    have hneg : ∀ z, ν (-z) = ν z := fun z ↦ by
      simpa using hh (-1) z
    have h1 : ν x - ν y ≤ ν (x - y) := by
      have := ht (x - y) y; rw [sub_add_cancel] at this; linarith
    have h2 : ν y - ν x ≤ ν (x - y) := by
      have := ht (y - x) x; rw [sub_add_cancel] at this
      rw [show y - x = -(x - y) by abel, hneg] at this; linarith
    exact (abs_sub_le_iff.2 ⟨h1, h2⟩).trans (hu (x - y))
  set s : ℝ := lpNormFin p b
  have hs_nn : 0 ≤ s := lpNormFin_nonneg b
  by_cases hs0 : s = 0
  · have hb0 : b = 0 := by
      ext j
      have hsum0 : ∑ i : Fin m, |b i| ^ p = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : Fin m, |b i| ^ p :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos _).ne' hs0
      have hle : |b j| ^ p ≤ 0 := by
        rw [← hsum0]
        exact Finset.single_le_sum (f := fun i ↦ |b i| ^ p)
          (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
      by_contra hbj
      linarith [Real.rpow_pos_of_pos (abs_pos.2 hbj) p]
    have h10 : ν₁ 0 = 0 := by simpa using h1h 0 0
    have h20 : ν₂ 0 = 0 := by simpa using h2h 0 0
    rw [hb0, h10, h20, hs0]; simp
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let b' : Fin m → ℝ := s⁻¹ • b
    have hb'_norm : lpNormFin p b' = 1 := by
      rw [lpNormFin_smul hp_pos, abs_of_pos (inv_pos.2 hs_pos), inv_mul_cancel₀ hs_pos.ne']
    have hb'_mem : b' ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1 := by
      intro j _
      have hsum1 : ∑ i : Fin m, |b' i| ^ p = 1 := by
        have h1 : (lpNormFin p b') ^ p = 1 := by rw [hb'_norm, Real.one_rpow]
        dsimp [lpNormFin] at h1
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hjp : |b' j| ^ p ≤ 1 := by
        rw [← hsum1]
        exact Finset.single_le_sum (f := fun i ↦ |b' i| ^ p)
          (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
      have hj1 : |b' j| ≤ 1 := by
        by_contra hgt
        push Not at hgt
        linarith [Real.one_lt_rpow hgt hp_pos]
      exact abs_le.1 hj1
    obtain ⟨x, hx_mem, hx_ball⟩ := Set.mem_iUnion₂.1 (ht_cov hb'_mem)
    have hx_dist : ∀ j : Fin m, |b' j - x j| < r := by
      have := (dist_pi_lt_iff hr).1 (Metric.mem_ball.1 hx_ball)
      intro j; simpa [Real.dist_eq] using this j
    have hlp_bx : lpNormFin p (b' - x) ≤ δ / (4 * B) := by
      have hsum_le : ∑ j : Fin m, |b' j - x j| ^ p ≤ (m : ℝ) * r ^ p := by
        calc ∑ j : Fin m, |b' j - x j| ^ p
            ≤ ∑ _j : Fin m, r ^ p := Finset.sum_le_sum fun j _ ↦
              Real.rpow_le_rpow (abs_nonneg _) (hx_dist j).le hp_pos.le
          _ = (m : ℝ) * r ^ p := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp
      have h1 : lpNormFin p (b' - x) ≤ ((m : ℝ) * r ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          hsum_le (by positivity)
      have h2 : ((m : ℝ) * r ^ p) ^ (1 / p) = (m : ℝ) ^ (1 / p) * r := by
        rw [Real.mul_rpow hm_pos.le (Real.rpow_nonneg hr.le p),
          ← Real.rpow_mul hr.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have h3 : (m : ℝ) ^ (1 / p) ≤ (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc (m : ℝ) ^ (1 / p) ≤ (m : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm1 ((div_le_one hp_pos).2 hp)
          _ = (m : ℝ) := Real.rpow_one _
      have h4 : (m : ℝ) * r = δ / (4 * B) := by
        dsimp [r]; field_simp [hm_pos.ne', hB.ne']
      calc lpNormFin p (b' - x) ≤ (m : ℝ) ^ (1 / p) * r := h1.trans_eq h2
        _ ≤ (m : ℝ) * r := mul_le_mul_of_nonneg_right h3 hr.le
        _ = δ / (4 * B) := h4
    have hd1 : |ν₁ b' - ν₁ x| ≤ δ / 4 :=
      (hdiff_le ν₁ h1h h1t h1u b' x).trans (by
        calc B * lpNormFin p (b' - x) ≤ B * (δ / (4 * B)) :=
              mul_le_mul_of_nonneg_left hlp_bx hB.le
          _ = δ / 4 := by field_simp [hB.ne'])
    have hd2 : |ν₂ b' - ν₂ x| ≤ δ / 4 :=
      (hdiff_le ν₂ h2h h2t h2u b' x).trans (by
        calc B * lpNormFin p (b' - x) ≤ B * (δ / (4 * B)) :=
              mul_le_mul_of_nonneg_left hlp_bx hB.le
          _ = δ / 4 := by field_simp [hB.ne'])
    have hdx : |ν₁ x - ν₂ x| ≤ δ / 2 := hnet x (ht_fin.mem_toFinset.2 hx_mem)
    have hdb' : |ν₁ b' - ν₂ b'| ≤ δ := by
      have heq : ν₁ b' - ν₂ b' = (ν₁ b' - ν₁ x) + (ν₁ x - ν₂ x) + (ν₂ x - ν₂ b') := by ring
      rw [heq]
      have ht1 := abs_add_le ((ν₁ b' - ν₁ x) + (ν₁ x - ν₂ x)) (ν₂ x - ν₂ b')
      have ht2 := abs_add_le (ν₁ b' - ν₁ x) (ν₁ x - ν₂ x)
      rw [abs_sub_comm (ν₂ x) (ν₂ b')] at ht1
      linarith
    have hsc : ν₁ b - ν₂ b = s * (ν₁ b' - ν₂ b') := by
      have hb_eq : b = s • b' := by
        dsimp [b']; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      conv_lhs => rw [hb_eq, h1h, h2h, abs_of_pos hs_pos]
      ring
    rw [hsc, abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left hdb' hs_pos.le).trans_eq (mul_comm s δ)

/-- Transfer `(1 + ε₀)`-equivalence of normalized blocks from `ν₁` to normalized blocks in `ν₂`
when `|ν₁ b - ν₂ b| ≤ δ * ‖b‖_p` for sufficiently small `δ`. -/
theorem equiv_normalize_of_approx {p ε₀ ε δ : ℝ} {m : ℕ}
    (hp : 0 < p) (hε₀ : 0 < ε₀) (hεlt : ε₀ < ε)
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_up : δ ≤ (ε - ε₀) / (2 + ε))
    (hδ_lo : δ ≤ ((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2)
    {ν₁ ν₂ : (Fin m → ℝ) → ℝ}
    (h1_unit : ∀ j : Fin m, ν₁ (Pi.single j 1) = 1)
    (h1_eq : ∀ b : Fin m → ℝ,
      (1 + ε₀)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤ ν₁ b ∧
        ν₁ b ≤ (1 + ε₀) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p))
    (happrox : ∀ b : Fin m → ℝ,
      |ν₁ b - ν₂ b| ≤ δ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p)) :
    (∀ j : Fin m, 0 < ν₂ (Pi.single j 1)) ∧
    ∀ b : Fin m → ℝ,
      (1 + ε)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤
          ν₂ (fun j ↦ b j / ν₂ (Pi.single j 1)) ∧
        ν₂ (fun j ↦ b j / ν₂ (Pi.single j 1)) ≤
          (1 + ε) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  have h1e0 : 0 < 1 + ε₀ := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have hs_bd : ∀ j : Fin m, 1 - δ ≤ ν₂ (Pi.single j 1) ∧ ν₂ (Pi.single j 1) ≤ 1 + δ := by
    intro j
    have hlp1 : lpNormFin p (Pi.single j (1 : ℝ)) = 1 := by
      dsimp [lpNormFin]
      rw [Finset.sum_eq_single j]
      · simp [Real.one_rpow]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi, Real.zero_rpow hp.ne']
      · intro h; exact absurd (Finset.mem_univ j) h
    have h : |ν₁ (Pi.single j 1) - ν₂ (Pi.single j 1)| ≤ δ * lpNormFin p (Pi.single j 1) :=
      happrox (Pi.single j 1)
    rw [h1_unit j, hlp1, mul_one] at h
    have ⟨hlo, hhi⟩ := abs_le.1 h
    exact ⟨by linarith, by linarith⟩
  have hs_pos : ∀ j : Fin m, 0 < ν₂ (Pi.single j 1) := fun j ↦ lt_of_lt_of_le h1mδ (hs_bd j).1
  refine ⟨hs_pos, fun b ↦ ?_⟩
  let b' : Fin m → ℝ := fun j ↦ b j / ν₂ (Pi.single j 1)
  have hlp_lo : (1 + δ)⁻¹ * lpNormFin p b ≤ lpNormFin p b' := by
    have hpt : ∀ j : Fin m, |((1 + δ)⁻¹ • b) j| ^ p ≤ |b' j| ^ p := fun j ↦ by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
      dsimp [b']
      rw [abs_mul, abs_of_pos (inv_pos.2 h1pδ), abs_div, abs_of_pos (hs_pos j), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ h1pδ (hs_pos j)).2 (hs_bd j).2) (abs_nonneg _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j
    have hr : lpNormFin p ((1 + δ)⁻¹ • b) ≤ lpNormFin p b' :=
      Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hsum
        (by positivity : (0 : ℝ) ≤ 1 / p)
    have hsc := lpNormFin_smul hp (1 + δ)⁻¹ b
    rw [abs_of_pos (inv_pos.2 h1pδ)] at hsc
    rwa [hsc] at hr
  have hlp_up : lpNormFin p b' ≤ (1 - δ)⁻¹ * lpNormFin p b := by
    have hpt : ∀ j : Fin m, |b' j| ^ p ≤ |((1 - δ)⁻¹ • b) j| ^ p := fun j ↦ by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
      dsimp [b']
      rw [abs_mul, abs_of_pos (inv_pos.2 h1mδ), abs_div, abs_of_pos (hs_pos j), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (hs_pos j) h1mδ).2 (hs_bd j).1) (abs_nonneg _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j
    have hr : lpNormFin p b' ≤ lpNormFin p ((1 - δ)⁻¹ • b) :=
      Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hsum
        (by positivity : (0 : ℝ) ≤ 1 / p)
    have hsc := lpNormFin_smul hp (1 - δ)⁻¹ b
    rw [abs_of_pos (inv_pos.2 h1mδ)] at hsc
    rwa [hsc] at hr
  have ⟨h1lo, h1up⟩ := h1_eq b'
  have ⟨halo, hahi⟩ := abs_le.1 (happrox b')
  have h2lo : ((1 + ε₀)⁻¹ - δ) * lpNormFin p b' ≤ ν₂ b' := by
    change (1 + ε₀)⁻¹ * lpNormFin p b' ≤ ν₁ b' at h1lo
    change ν₁ b' - ν₂ b' ≤ δ * lpNormFin p b' at hahi
    linarith
  have h2up : ν₂ b' ≤ (1 + ε₀ + δ) * lpNormFin p b' := by
    change ν₁ b' ≤ (1 + ε₀) * lpNormFin p b' at h1up
    change -(δ * lpNormFin p b') ≤ ν₁ b' - ν₂ b' at halo
    linarith
  have hcoeff_lo : (1 + ε)⁻¹ ≤ ((1 + ε₀)⁻¹ - δ) * (1 + δ)⁻¹ := by
    rw [le_mul_inv_iff₀ h1pδ]
    have hinv_le1 : (1 + ε)⁻¹ ≤ 1 := (inv_le_one₀ h1e).2 (by linarith)
    nlinarith
  have hcoeff_up : (1 + ε₀ + δ) * (1 - δ)⁻¹ ≤ 1 + ε := by
    rw [mul_inv_le_iff₀ h1mδ]
    have hmul := (le_div_iff₀ (by linarith : 0 < 2 + ε)).1 hδ_up
    linarith
  have hlo_nn : 0 ≤ (1 + ε₀)⁻¹ - δ := by
    have : 0 < (1 + ε)⁻¹ := inv_pos.2 h1e
    nlinarith
  have hup_nn : 0 ≤ 1 + ε₀ + δ := by positivity
  refine ⟨?_, ?_⟩
  · change (1 + ε)⁻¹ * lpNormFin p b ≤ ν₂ b'
    calc (1 + ε)⁻¹ * lpNormFin p b
        ≤ (((1 + ε₀)⁻¹ - δ) * (1 + δ)⁻¹) * lpNormFin p b :=
          mul_le_mul_of_nonneg_right hcoeff_lo (lpNormFin_nonneg b)
      _ = ((1 + ε₀)⁻¹ - δ) * ((1 + δ)⁻¹ * lpNormFin p b) := by ring
      _ ≤ ((1 + ε₀)⁻¹ - δ) * lpNormFin p b' := mul_le_mul_of_nonneg_left hlp_lo hlo_nn
      _ ≤ ν₂ b' := h2lo
  · change ν₂ b' ≤ (1 + ε) * lpNormFin p b
    calc ν₂ b'
        ≤ (1 + ε₀ + δ) * lpNormFin p b' := h2up
      _ ≤ (1 + ε₀ + δ) * ((1 - δ)⁻¹ * lpNormFin p b) := mul_le_mul_of_nonneg_left hlp_up hup_nn
      _ = ((1 + ε₀ + δ) * (1 - δ)⁻¹) * lpNormFin p b := by ring
      _ ≤ (1 + ε) * lpNormFin p b :=
          mul_le_mul_of_nonneg_right hcoeff_up (lpNormFin_nonneg b)

/-- Alternating block `∑_{r=0}^L (-1)^r e_r`. -/
private def altBlock (L : ℕ) : ℕ →₀ ℝ :=
  ∑ r : Fin (L + 1), ((-1 : ℝ) ^ r.val) • Finsupp.single r.val 1

/-- Gapped ordered alternating-block substitution with slot width `L + 2`. -/
private def ordAlt (L : ℕ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  a.sum fun k c ↦ c • (altBlock L).mapDomain (· + k * (L + 2))

private lemma altBlock_apply (L k : ℕ) :
    altBlock L k = if k < L + 1 then (-1 : ℝ) ^ k else 0 := by
  dsimp [altBlock]
  rw [finsupp_finset_sum_apply]
  by_cases hk : k < L + 1
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (L + 1))]
    · simp
    · intro r _ hr
      have hne : r.val ≠ k := fun h ↦ hr (Fin.ext h)
      simp [Finsupp.single_eq_of_ne' hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : r.val ≠ k := fun h ↦ hk (h ▸ r.isLt)
    simp [Finsupp.single_eq_of_ne' hne]

private lemma ordAlt_apply (L : ℕ) (a : ℕ →₀ ℝ) (n : ℕ) :
    ordAlt L a n =
      if n % (L + 2) < L + 1 then a (n / (L + 2)) * (-1 : ℝ) ^ (n % (L + 2)) else 0 := by
  dsimp [ordAlt, Finsupp.sum]
  rw [finsupp_finset_sum_apply]
  have hterm : ∀ k : ℕ,
      (a k • (altBlock L).mapDomain (· + k * (L + 2))) n =
        if k = n / (L + 2) ∧ n % (L + 2) < L + 1 then
          a k * (-1 : ℝ) ^ (n % (L + 2))
        else 0 := fun k ↦ by
    rw [smul_apply, smul_eq_mul]
    by_cases hkn : k = n / (L + 2) ∧ n % (L + 2) < L + 1
    · simp only [hkn, and_self, ↓reduceIte]
      have hn : n % (L + 2) + n / (L + 2) * (L + 2) = n := by
        linarith [Nat.div_add_mod n (L + 2), mul_comm (L + 2) (n / (L + 2))]
      have hmap : (altBlock L).mapDomain (· + n / (L + 2) * (L + 2)) n =
          altBlock L (n % (L + 2)) := by
        simpa [hn] using
          mapDomain_apply_inj (add_left_injective (n / (L + 2) * (L + 2))) (altBlock L)
            (n % (L + 2))
      rw [hmap, altBlock_apply]
      simp only [hkn.2, ↓reduceIte]
    · simp only [hkn, ↓reduceIte]
      have h0 : (altBlock L).mapDomain (· + k * (L + 2)) n = 0 := by
        by_contra hne
        have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne)
        obtain ⟨r, hr, hrn⟩ := Finset.mem_image.1 hmem
        have hr_lt : r < L + 1 := by
          by_contra hge
          exact Finsupp.mem_support_iff.1 hr (by simp [altBlock_apply, hge])
        have hdiv : n / (L + 2) = k := by
          rw [← hrn]
          have : r + k * (L + 2) = (L + 2) * k + r := by ring
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
        have hmod : n % (L + 2) = r := by
          rw [← hrn]
          have : r + k * (L + 2) = (L + 2) * k + r := by ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hkn ⟨hdiv.symm, hmod ▸ hr_lt⟩
      rw [h0, mul_zero]
  simp_rw [hterm]
  by_cases hmod : n % (L + 2) < L + 1
  · simp only [hmod, ↓reduceIte]
    by_cases hmem : n / (L + 2) ∈ a.support
    · rw [Finset.sum_eq_single (n / (L + 2))]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd hmem h
    · have ha0 : a (n / (L + 2)) = 0 := Finsupp.notMem_support_iff.1 hmem
      rw [ha0, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ n / (L + 2) := fun h ↦ hmem (h ▸ hk)
      simp [hne]
  · simp only [hmod, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp

private lemma ordAlt_zero (L : ℕ) : ordAlt L 0 = 0 := by
  ext n; simp [ordAlt_apply]

private lemma ordAlt_add (L : ℕ) (a b : ℕ →₀ ℝ) :
    ordAlt L (a + b) = ordAlt L a + ordAlt L b := by
  ext n; simp only [ordAlt_apply, add_apply]; split_ifs <;> ring

private lemma ordAlt_smul (L : ℕ) (c : ℝ) (a : ℕ →₀ ℝ) :
    ordAlt L (c • a) = c • ordAlt L a := by
  ext n; simp only [ordAlt_apply, smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma lpNormSeq_altBlock {p : ℝ} (hp : 0 < p) (L : ℕ) :
    lpNormSeq p (altBlock L) = ((L + 1 : ℕ) : ℝ) ^ (1 / p) := by
  have hsub : (altBlock L).support ⊆ Finset.range (L + 1) := fun k hk ↦ by
    rw [Finset.mem_range]
    by_contra hge
    exact Finsupp.mem_support_iff.1 hk (by simp [altBlock_apply, hge])
  rw [lpNormSeq_eq_sum_of_sub hp (altBlock L) hsub]
  congr 1
  have hcongr : ∑ k ∈ Finset.range (L + 1), |altBlock L k| ^ p =
      ∑ _k ∈ Finset.range (L + 1), (1 : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [altBlock_apply]
      simp [Finset.mem_range.1 hk]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma lpNormSeq_ordAlt {p : ℝ} (hp : 0 < p) (L : ℕ) (a : ℕ →₀ ℝ) :
    lpNormSeq p (ordAlt L a) = lpNormSeq p a * ((L + 1 : ℕ) : ℝ) ^ (1 / p) := by
  let S : Finset ℕ := a.support.biUnion fun k ↦ (Finset.range (L + 1)).image (· + k * (L + 2))
  have hsub : (ordAlt L a).support ⊆ S := by
    intro n hn
    rw [Finsupp.mem_support_iff, ordAlt_apply] at hn
    have hmod : n % (L + 2) < L + 1 := by
      by_contra h; exact hn (by simp [h])
    simp only [hmod, ↓reduceIte] at hn
    have ha : n / (L + 2) ∈ a.support :=
      Finsupp.mem_support_iff.2 fun h0 ↦ hn (by simp [h0])
    refine Finset.mem_biUnion.2 ⟨n / (L + 2), ha, Finset.mem_image.2 ⟨n % (L + 2),
      Finset.mem_range.2 hmod, ?_⟩⟩
    linarith [Nat.div_add_mod n (L + 2), mul_comm (L + 2) (n / (L + 2))]
  rw [lpNormSeq_eq_sum_of_sub hp (ordAlt L a) hsub]
  have hdisj : Set.PairwiseDisjoint (a.support : Set ℕ)
      (fun k ↦ (Finset.range (L + 1)).image (· + k * (L + 2))) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.1 h2
    have hlt1 := Finset.mem_range.1 hr₁
    have hlt2 := Finset.mem_range.1 hr₂
    have hd1 : (r₁ + k₁ * (L + 2)) / (L + 2) = k₁ := by
      have : r₁ + k₁ * (L + 2) = (L + 2) * k₁ + r₁ := by ring
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    have hd2 : (r₂ + k₂ * (L + 2)) / (L + 2) = k₂ := by
      have : r₂ + k₂ * (L + 2) = (L + 2) * k₂ + r₂ := by ring
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    exact hne (by rw [← hd1, ← hd2, heq])
  have hsum : ∑ n ∈ S, |ordAlt L a n| ^ p =
      (∑ k ∈ a.support, |a k| ^ p) * ((L + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_biUnion hdisj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    have hinner : ∀ r ∈ Finset.range (L + 1),
        |ordAlt L a (r + k * (L + 2))| ^ p = |a k| ^ p := fun r hr ↦ by
      have hr_lt := Finset.mem_range.1 hr
      have hd : (r + k * (L + 2)) / (L + 2) = k := by
        have : r + k * (L + 2) = (L + 2) * k + r := by ring
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
      have hm : (r + k * (L + 2)) % (L + 2) = r := by
        have : r + k * (L + 2) = (L + 2) * k + r := by ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [ordAlt_apply, hd, hm]
      simp [hr_lt]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [hsum, Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (Nat.cast_nonneg _)]
  rfl

private lemma ordAlt_mapDomain (L : ℕ) (a : ℕ →₀ ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ordAlt L (Finsupp.mapDomain φ a) =
      Finsupp.mapDomain (fun n ↦ φ (n / (L + 2)) * (L + 2) + n % (L + 2)) (ordAlt L a) := by
  let ψ : ℕ → ℕ := fun n ↦ φ (n / (L + 2)) * (L + 2) + n % (L + 2)
  have hψ : StrictMono ψ := fun n₁ n₂ hlt ↦ by
    dsimp only [ψ]
    have hm1 : n₁ % (L + 2) < L + 2 := Nat.mod_lt n₁ (by omega)
    have hm2 : n₂ % (L + 2) < L + 2 := Nat.mod_lt n₂ (by omega)
    have hd1 := Nat.div_add_mod n₁ (L + 2)
    have hd2 := Nat.div_add_mod n₂ (L + 2)
    by_cases hq : n₁ / (L + 2) < n₂ / (L + 2)
    · have hφlt : φ (n₁ / (L + 2)) + 1 ≤ φ (n₂ / (L + 2)) := hφ hq
      have : (φ (n₁ / (L + 2)) + 1) * (L + 2) ≤ φ (n₂ / (L + 2)) * (L + 2) :=
        Nat.mul_le_mul_right (L + 2) hφlt
      have : φ (n₁ / (L + 2)) * (L + 2) + (L + 2) = (φ (n₁ / (L + 2)) + 1) * (L + 2) := by ring
      omega
    · have heq : n₁ / (L + 2) = n₂ / (L + 2) := by
        have hle : n₁ / (L + 2) ≤ n₂ / (L + 2) := Nat.div_le_div_right hlt.le
        omega
      rw [heq] at hd1 ⊢
      omega
  ext n
  by_cases hmem : ∃ m, ψ m = n
  · obtain ⟨m, rfl⟩ := hmem
    rw [mapDomain_apply_inj hψ.injective, ordAlt_apply, ordAlt_apply]
    have hm_lt : m % (L + 2) < L + 2 := Nat.mod_lt m (by omega)
    have hd : ψ m / (L + 2) = φ (m / (L + 2)) := by
      dsimp only [ψ]
      have : φ (m / (L + 2)) * (L + 2) + m % (L + 2) =
          (L + 2) * φ (m / (L + 2)) + m % (L + 2) := by ring
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm_lt]; omega
    have hr : ψ m % (L + 2) = m % (L + 2) := by
      dsimp only [ψ]
      have : φ (m / (L + 2)) * (L + 2) + m % (L + 2) =
          (L + 2) * φ (m / (L + 2)) + m % (L + 2) := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
    rw [hd, hr, mapDomain_apply_inj hφ.injective]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hmem, ordAlt_apply]
    split_ifs with hmod
    · have hnotin : n / (L + 2) ∉ Set.range φ := by
        rintro ⟨k, hk⟩
        refine hmem ⟨k * (L + 2) + n % (L + 2), ?_⟩
        dsimp only [ψ]
        have hm_lt : n % (L + 2) < L + 2 := Nat.mod_lt n (by omega)
        have hd : (k * (L + 2) + n % (L + 2)) / (L + 2) = k := by
          have : k * (L + 2) + n % (L + 2) = (L + 2) * k + n % (L + 2) := by ring
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm_lt]; omega
        have hr : (k * (L + 2) + n % (L + 2)) % (L + 2) = n % (L + 2) := by
          have : k * (L + 2) + n % (L + 2) = (L + 2) * k + n % (L + 2) := by ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
        rw [hd, hr, hk]
        linarith [Nat.div_add_mod n (L + 2), mul_comm (L + 2) (n / (L + 2))]
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin, zero_mul]
    · rfl

/-- Alternating-block `1`-unconditionalization and ordered `(1 + ε)`-equivalent `ℓ_p^m` block
extraction for any `ℓ_p`-equivalent spreading norm `μ₀` on `ℕ →₀ ℝ` (not assumed
`1`-unconditional). -/
theorem exists_lp_orderedBlock_of_spreading_raw
    {p C ε : ℝ} {m : ℕ} (hp : 1 < p) (hC : 1 ≤ C) (hm : 1 ≤ m) (hε : 0 < ε)
    (μ₀ : (ℕ →₀ ℝ) → ℝ)
    (hzero : μ₀ 0 = 0)
    (hsmul : ∀ (c : ℝ) (a : ℕ →₀ ℝ), μ₀ (c • a) = |c| * μ₀ a)
    (htri : ∀ (a b : ℕ →₀ ℝ), μ₀ (a + b) ≤ μ₀ a + μ₀ b)
    (hspread : ∀ (a : ℕ →₀ ℝ) (φ : ℕ → ℕ), StrictMono φ → μ₀ (Finsupp.mapDomain φ a) = μ₀ a)
    (hlow : ∀ (a : ℕ →₀ ℝ), C⁻¹ * (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p) ≤ μ₀ a)
    (hup : ∀ (a : ℕ →₀ ℝ), μ₀ a ≤ (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)) :
    ∃ w : Fin m → ℕ →₀ ℝ,
      (∀ j, (w j).support.Nonempty) ∧
      (∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ (w j₁).support, ∀ v ∈ (w j₂).support, u < v) ∧
      (∀ j, μ₀ (w j) = 1) ∧
      ∀ b : Fin m → ℝ,
        (1 + ε)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤ μ₀ (∑ j : Fin m, b j • w j) ∧
          μ₀ (∑ j : Fin m, b j • w j) ≤ (1 + ε) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := by linarith
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have halt_lo : ∀ L : ℕ, C⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (1 / p) ≤ μ₀ (altBlock L) := fun L ↦ by
    rw [← lpNormSeq_altBlock hp_pos L]; exact hlow (altBlock L)
  have halt_up : ∀ L : ℕ, μ₀ (altBlock L) ≤ ((L + 1 : ℕ) : ℝ) ^ (1 / p) := fun L ↦ by
    rw [← lpNormSeq_altBlock hp_pos L]; exact hup (altBlock L)
  have halt_pos : ∀ L : ℕ, 0 < μ₀ (altBlock L) := fun L ↦
    lt_of_lt_of_le (by positivity) (halt_lo L)
  let μL : ℕ → (ℕ →₀ ℝ) → ℝ := fun L a ↦ μ₀ (ordAlt L a) / μ₀ (altBlock L)
  have hμL_lo : ∀ L a, C⁻¹ * lpNormSeq p a ≤ μL L a := fun L a ↦ by
    dsimp [μL]
    rw [le_div_iff₀ (halt_pos L)]
    calc C⁻¹ * lpNormSeq p a * μ₀ (altBlock L)
        ≤ C⁻¹ * lpNormSeq p a * ((L + 1 : ℕ) : ℝ) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left (halt_up L) (mul_nonneg (inv_nonneg.2 hC_pos.le)
            (lpNormSeq_nonneg a))
      _ = C⁻¹ * lpNormSeq p (ordAlt L a) := by rw [lpNormSeq_ordAlt hp_pos L a]; ring
      _ ≤ μ₀ (ordAlt L a) := hlow (ordAlt L a)
  have hμL_up : ∀ L a, μL L a ≤ C * lpNormSeq p a := fun L a ↦ by
    dsimp [μL]
    rw [div_le_iff₀ (halt_pos L)]
    calc μ₀ (ordAlt L a)
        ≤ lpNormSeq p a * ((L + 1 : ℕ) : ℝ) ^ (1 / p) :=
          (hup (ordAlt L a)).trans_eq (lpNormSeq_ordAlt hp_pos L a)
      _ = C * lpNormSeq p a * (C⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (1 / p)) := by
          field_simp [hC_pos.ne']
      _ ≤ C * lpNormSeq p a * μ₀ (altBlock L) :=
          mul_le_mul_of_nonneg_left (halt_lo L) (mul_nonneg hC_pos.le (lpNormSeq_nonneg a))
  let μ : (ℕ →₀ ℝ) → ℝ := fun a ↦ limUnder (𝒰 : Filter ℕ) (fun L ↦ μL L a)
  have hμ_tendsto : ∀ a, Tendsto (fun L ↦ μL L a) (𝒰 : Filter ℕ) (𝓝 (μ a)) := fun a ↦
    (tendsto_limUnder_of_Icc (Eventually.of_forall fun L ↦ ⟨hμL_lo L a, hμL_up L a⟩)).1
  have hμ_lo : ∀ a, C⁻¹ * lpNormSeq p a ≤ μ a := fun a ↦
    ((tendsto_limUnder_of_Icc (Eventually.of_forall fun L ↦ ⟨hμL_lo L a, hμL_up L a⟩)).2).1
  have hμ_up : ∀ a, μ a ≤ C * lpNormSeq p a := fun a ↦
    ((tendsto_limUnder_of_Icc (Eventually.of_forall fun L ↦ ⟨hμL_lo L a, hμL_up L a⟩)).2).2
  have hμ_zero : μ 0 = 0 := by
    have h0 : (fun L ↦ μL L 0) = fun _ ↦ (0 : ℝ) := funext fun L ↦ by
      simp [μL, ordAlt_zero, hzero]
    dsimp [μ]; rw [h0]
    exact (tendsto_const_nhds (f := (𝒰 : Filter ℕ)) (x := (0 : ℝ))).limUnder_eq
  have hμ_smul : ∀ c a, μ (c • a) = |c| * μ a := fun c a ↦ by
    have hsc : (fun L ↦ μL L (c • a)) = fun L ↦ |c| * μL L a := funext fun L ↦ by
      dsimp [μL]; rw [ordAlt_smul, hsmul, mul_div_assoc]
    dsimp [μ]; rw [hsc]
    exact ((hμ_tendsto a).const_mul |c|).limUnder_eq
  have hμ_tri : ∀ a b, μ (a + b) ≤ μ a + μ b := fun a b ↦
    le_of_tendsto_of_tendsto' (hμ_tendsto (a + b)) ((hμ_tendsto a).add (hμ_tendsto b)) fun L ↦ by
      dsimp [μL]
      rw [ordAlt_add, ← add_div]
      exact div_le_div_of_nonneg_right (htri _ _) (halt_pos L).le
  have hμ_spread : ∀ a φ, StrictMono φ → μ (Finsupp.mapDomain φ a) = μ a := fun a φ hφ ↦ by
    have hL : ∀ L, μL L (Finsupp.mapDomain φ a) = μL L a := fun L ↦ by
      dsimp [μL]
      rw [ordAlt_mapDomain L a hφ]
      have hψ : StrictMono (fun n ↦ φ (n / (L + 2)) * (L + 2) + n % (L + 2)) :=
        fun n₁ n₂ hlt ↦ by
          dsimp only
          have hm1 : n₁ % (L + 2) < L + 2 := Nat.mod_lt n₁ (by omega)
          have hm2 : n₂ % (L + 2) < L + 2 := Nat.mod_lt n₂ (by omega)
          have hd1 := Nat.div_add_mod n₁ (L + 2)
          have hd2 := Nat.div_add_mod n₂ (L + 2)
          by_cases hq : n₁ / (L + 2) < n₂ / (L + 2)
          · have hφlt : φ (n₁ / (L + 2)) + 1 ≤ φ (n₂ / (L + 2)) := hφ hq
            have : (φ (n₁ / (L + 2)) + 1) * (L + 2) ≤ φ (n₂ / (L + 2)) * (L + 2) :=
              Nat.mul_le_mul_right (L + 2) hφlt
            have : φ (n₁ / (L + 2)) * (L + 2) + (L + 2) =
                (φ (n₁ / (L + 2)) + 1) * (L + 2) := by ring
            omega
          · have heq : n₁ / (L + 2) = n₂ / (L + 2) := by
              have hle : n₁ / (L + 2) ≤ n₂ / (L + 2) := Nat.div_le_div_right hlt.le
              omega
            rw [heq] at hd1 ⊢
            omega
      rw [hspread _ _ hψ]
    dsimp [μ]; simp_rw [hL]
  -- Single-coordinate sign-flip invariance of `μ`.
  have hμ_flip : ∀ (a : ℕ →₀ ℝ) (k₀ : ℕ),
      μ (a - (2 * a k₀) • Finsupp.single k₀ 1) = μ a := by
    intro a k₀
    let a' : ℕ →₀ ℝ := a - (2 * a k₀) • Finsupp.single k₀ 1
    have hdiff_L : ∀ L : ℕ, |μL L a' - μL L a| ≤
        2 * C * |a k₀| / ((L + 1 : ℕ) : ℝ) ^ (1 / p) := fun L ↦ by
      let v : ℕ →₀ ℝ := a.sum fun k c ↦ c • (altBlock L).mapDomain (· + k * (L + 1))
      let φ₁ : ℕ → ℕ := fun n ↦ n / (L + 1) * (L + 2) + n % (L + 1)
      let φ₂ : ℕ → ℕ := fun n ↦
        n / (L + 1) * (L + 2) + n % (L + 1) + if n / (L + 1) = k₀ then 1 else 0
      have hφ₁ : StrictMono φ₁ := fun n₁ n₂ hlt ↦ by
        dsimp only [φ₁]
        have hm1 : n₁ % (L + 1) < L + 1 := Nat.mod_lt n₁ (by omega)
        have hm2 : n₂ % (L + 1) < L + 1 := Nat.mod_lt n₂ (by omega)
        have hd1 := Nat.div_add_mod n₁ (L + 1)
        have hd2 := Nat.div_add_mod n₂ (L + 1)
        by_cases hq : n₁ / (L + 1) < n₂ / (L + 1)
        · have : (n₁ / (L + 1) + 1) * (L + 2) ≤ n₂ / (L + 1) * (L + 2) :=
            Nat.mul_le_mul_right (L + 2) hq
          have : n₁ / (L + 1) * (L + 2) + (L + 2) = (n₁ / (L + 1) + 1) * (L + 2) := by ring
          omega
        · have heq : n₁ / (L + 1) = n₂ / (L + 1) := by
            have := Nat.div_le_div_right (c := L + 1) hlt.le; omega
          rw [heq] at hd1 ⊢; omega
      have hφ₂ : StrictMono φ₂ := fun n₁ n₂ hlt ↦ by
        dsimp only [φ₂]
        have hm1 : n₁ % (L + 1) < L + 1 := Nat.mod_lt n₁ (by omega)
        have hm2 : n₂ % (L + 1) < L + 1 := Nat.mod_lt n₂ (by omega)
        have hd1 := Nat.div_add_mod n₁ (L + 1)
        have hd2 := Nat.div_add_mod n₂ (L + 1)
        by_cases hq : n₁ / (L + 1) < n₂ / (L + 1)
        · have : (n₁ / (L + 1) + 1) * (L + 2) ≤ n₂ / (L + 1) * (L + 2) :=
            Nat.mul_le_mul_right (L + 2) hq
          have : n₁ / (L + 1) * (L + 2) + (L + 2) = (n₁ / (L + 1) + 1) * (L + 2) := by ring
          split_ifs <;> omega
        · have heq : n₁ / (L + 1) = n₂ / (L + 1) := by
            have := Nat.div_le_div_right (c := L + 1) hlt.le; omega
          rw [heq] at hd1 ⊢
          split_ifs <;> omega
      have hv_apply : ∀ n : ℕ, v n = a (n / (L + 1)) * (-1 : ℝ) ^ (n % (L + 1)) := fun n ↦ by
        dsimp [v, Finsupp.sum]
        rw [finsupp_finset_sum_apply]
        have hterm : ∀ k : ℕ,
            (a k • (altBlock L).mapDomain (· + k * (L + 1))) n =
              if k = n / (L + 1) then a k * (-1 : ℝ) ^ (n % (L + 1)) else 0 := fun k ↦ by
          rw [smul_apply, smul_eq_mul]
          by_cases hk : k = n / (L + 1)
          · simp only [hk, ↓reduceIte]
            have hn : n % (L + 1) + n / (L + 1) * (L + 1) = n := by
              linarith [Nat.div_add_mod n (L + 1), mul_comm (L + 1) (n / (L + 1))]
            have hmap : (altBlock L).mapDomain (· + n / (L + 1) * (L + 1)) n =
                altBlock L (n % (L + 1)) := by
              simpa [hn] using
                mapDomain_apply_inj (add_left_injective (n / (L + 1) * (L + 1))) (altBlock L)
                  (n % (L + 1))
            rw [hmap, altBlock_apply]
            simp only [Nat.mod_lt n (by omega : 0 < L + 1), ↓reduceIte]
          · simp only [hk, ↓reduceIte]
            have h0 : (altBlock L).mapDomain (· + k * (L + 1)) n = 0 := by
              by_contra hne
              obtain ⟨r, hr, hrn⟩ :=
                Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne))
              have hr_lt : r < L + 1 := by
                by_contra hge
                exact Finsupp.mem_support_iff.1 hr (by simp [altBlock_apply, hge])
              have hdiv : n / (L + 1) = k := by
                rw [← hrn]
                have : r + k * (L + 1) = (L + 1) * k + r := by ring
                rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt]; omega
              exact hk hdiv.symm
            rw [h0, mul_zero]
        simp_rw [hterm]
        by_cases hmem : n / (L + 1) ∈ a.support
        · rw [Finset.sum_eq_single (n / (L + 1))]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.1 hmem, zero_mul]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp [show k ≠ n / (L + 1) from fun h ↦ hmem (h ▸ hk)]
      have hφ1_eq : Finsupp.mapDomain φ₁ v = ordAlt L a := by
        ext n
        by_cases hmod : n % (L + 2) < L + 1
        · let m₀ : ℕ := n / (L + 2) * (L + 1) + n % (L + 2)
          have hm₀ : φ₁ m₀ = n := by
            dsimp only [φ₁, m₀]
            have hd : (n / (L + 2) * (L + 1) + n % (L + 2)) / (L + 1) = n / (L + 2) := by
              have : n / (L + 2) * (L + 1) + n % (L + 2) =
                  (L + 1) * (n / (L + 2)) + n % (L + 2) := by ring
              rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod]; omega
            have hr : (n / (L + 2) * (L + 1) + n % (L + 2)) % (L + 1) = n % (L + 2) := by
              have : n / (L + 2) * (L + 1) + n % (L + 2) =
                  (L + 1) * (n / (L + 2)) + n % (L + 2) := by ring
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
            rw [hd, hr]
            linarith [Nat.div_add_mod n (L + 2), mul_comm (L + 2) (n / (L + 2))]
          rw [← hm₀, mapDomain_apply_inj hφ₁.injective, hv_apply, ordAlt_apply, hm₀]
          simp only [hmod, ↓reduceIte]
          have hd : m₀ / (L + 1) = n / (L + 2) := by
            dsimp only [m₀]
            have : n / (L + 2) * (L + 1) + n % (L + 2) =
                (L + 1) * (n / (L + 2)) + n % (L + 2) := by ring
            rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod]; omega
          have hr : m₀ % (L + 1) = n % (L + 2) := by
            dsimp only [m₀]
            have : n / (L + 2) * (L + 1) + n % (L + 2) =
                (L + 1) * (n / (L + 2)) + n % (L + 2) := by ring
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
          rw [hd, hr]
        · have hnot : n ∉ Set.range φ₁ := by
            rintro ⟨m₀, hm₀⟩
            have hm_lt : m₀ % (L + 1) < L + 1 := Nat.mod_lt m₀ (by omega)
            have hr : φ₁ m₀ % (L + 2) = m₀ % (L + 1) := by
              dsimp only [φ₁]
              have : m₀ / (L + 1) * (L + 2) + m₀ % (L + 1) =
                  (L + 2) * (m₀ / (L + 1)) + m₀ % (L + 1) := by ring
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hm₀] at hr; omega
          rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, ordAlt_apply]
          simp only [hmod, ↓reduceIte]
      have hdiff_vec : ordAlt L a' - Finsupp.mapDomain φ₂ v =
          (-a k₀) • Finsupp.single (k₀ * (L + 2)) 1 -
            (a k₀ * (-1 : ℝ) ^ L) • Finsupp.single (k₀ * (L + 2) + (L + 1)) 1 := by
        ext n
        rw [sub_apply, sub_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul]
        have hr_lt : n % (L + 2) < L + 2 := Nat.mod_lt n (by omega)
        have hdivmod : n / (L + 2) * (L + 2) + n % (L + 2) = n := by
          linarith [Nat.div_add_mod n (L + 2), mul_comm (L + 2) (n / (L + 2))]
        by_cases hkq : n / (L + 2) = k₀
        · by_cases hr0 : n % (L + 2) = 0
          · have hn_eq : n = k₀ * (L + 2) := by rw [← hdivmod, hkq, hr0]; omega
            have hnot2 : n ∉ Set.range φ₂ := by
              rintro ⟨m₀, hm₀⟩
              have hm_lt : m₀ % (L + 1) < L + 1 := Nat.mod_lt m₀ (by omega)
              have hdiv2 : φ₂ m₀ / (L + 2) = m₀ / (L + 1) := by
                dsimp only [φ₂]
                have hrem : m₀ % (L + 1) + (if m₀ / (L + 1) = k₀ then 1 else 0) < L + 2 := by
                  split_ifs <;> omega
                have : m₀ / (L + 1) * (L + 2) + m₀ % (L + 1) +
                    (if m₀ / (L + 1) = k₀ then 1 else 0) =
                    (L + 2) * (m₀ / (L + 1)) +
                      (m₀ % (L + 1) + if m₀ / (L + 1) = k₀ then 1 else 0) := by ring
                rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem]; omega
              have hmod2 : φ₂ m₀ % (L + 2) =
                  m₀ % (L + 1) + if m₀ / (L + 1) = k₀ then 1 else 0 := by
                dsimp only [φ₂]
                have hrem : m₀ % (L + 1) + (if m₀ / (L + 1) = k₀ then 1 else 0) < L + 2 := by
                  split_ifs <;> omega
                have : m₀ / (L + 1) * (L + 2) + m₀ % (L + 1) +
                    (if m₀ / (L + 1) = k₀ then 1 else 0) =
                    (L + 2) * (m₀ / (L + 1)) +
                      (m₀ % (L + 1) + if m₀ / (L + 1) = k₀ then 1 else 0) := by ring
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
              rw [hm₀, hkq] at hdiv2; rw [hm₀, hr0, ← hdiv2] at hmod2; simp at hmod2
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot2, ordAlt_apply, hkq, hr0]
            simp only [Nat.zero_lt_succ L, ↓reduceIte, hn_eq]
            simp [a']
            ring
          · by_cases hrL : n % (L + 2) = L + 1
            · have hn_eq : n = k₀ * (L + 2) + (L + 1) := by rw [← hdivmod, hkq, hrL]
              let m₀ : ℕ := k₀ * (L + 1) + L
              have hm₀_div : m₀ / (L + 1) = k₀ := by
                dsimp only [m₀]
                have : k₀ * (L + 1) + L = (L + 1) * k₀ + L := by ring
                rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
              have hm₀_mod : m₀ % (L + 1) = L := by
                dsimp only [m₀]
                have : k₀ * (L + 1) + L = (L + 1) * k₀ + L := by ring
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hm₀_eq : φ₂ m₀ = n := by
                dsimp only [φ₂]; rw [hm₀_div, hm₀_mod]; simp only [↓reduceIte]; omega
              rw [← hm₀_eq, mapDomain_apply_inj hφ₂.injective, hv_apply, hm₀_div, hm₀_mod,
                ordAlt_apply, hm₀_eq, hrL]
              simp only [lt_self_iff_false, ↓reduceIte, hn_eq]
              simp [Finsupp.single_eq_of_ne' (show k₀ * (L + 2) ≠ k₀ * (L + 2) + (L + 1) by omega)]
            · have hltL : n % (L + 2) < L + 1 := by omega
              have hn_eq : n = k₀ * (L + 2) + n % (L + 2) := by
                rw [← hkq]; exact hdivmod.symm
              let m₀ : ℕ := k₀ * (L + 1) + (n % (L + 2) - 1)
              have hm₀_div : m₀ / (L + 1) = k₀ := by
                dsimp only [m₀]
                have : k₀ * (L + 1) + (n % (L + 2) - 1) =
                    (L + 1) * k₀ + (n % (L + 2) - 1) := by ring
                rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
              have hm₀_mod : m₀ % (L + 1) = n % (L + 2) - 1 := by
                dsimp only [m₀]
                have : k₀ * (L + 1) + (n % (L + 2) - 1) =
                    (L + 1) * k₀ + (n % (L + 2) - 1) := by ring
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hm₀_eq : φ₂ m₀ = n := by
                dsimp only [φ₂]; rw [hm₀_div, hm₀_mod]; simp only [↓reduceIte]; omega
              have hpow : (-1 : ℝ) ^ (n % (L + 2)) = -((-1 : ℝ) ^ (n % (L + 2) - 1)) := by
                have h1 : n % (L + 2) = (n % (L + 2) - 1) + 1 := by omega
                conv_lhs => rw [h1, pow_succ]
                ring
              have hne1 : k₀ * (L + 2) ≠ n := by omega
              have hne2 : k₀ * (L + 2) + (L + 1) ≠ n := by omega
              rw [← hm₀_eq, mapDomain_apply_inj hφ₂.injective, hv_apply, hm₀_div, hm₀_mod,
                ordAlt_apply, hm₀_eq, hkq, Finsupp.single_eq_of_ne' hne1,
                Finsupp.single_eq_of_ne' hne2]
              simp only [hltL, ↓reduceIte, hpow]
              simp [a']; ring
        · have hne1 : k₀ * (L + 2) ≠ n := fun h ↦ by
            have : n / (L + 2) = k₀ := by
              rw [← h, Nat.mul_div_cancel k₀ (by omega)]
            exact hkq this
          have hne2 : k₀ * (L + 2) + (L + 1) ≠ n := fun h ↦ by
            have : n / (L + 2) = k₀ := by
              rw [← h]
              have : k₀ * (L + 2) + (L + 1) = (L + 2) * k₀ + (L + 1) := by ring
              rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
            exact hkq this
          rw [Finsupp.single_eq_of_ne' hne1, Finsupp.single_eq_of_ne' hne2, mul_zero, mul_zero,
            sub_zero]
          by_cases hmod : n % (L + 2) < L + 1
          · let m₀ : ℕ := n / (L + 2) * (L + 1) + n % (L + 2)
            have hm₀_div : m₀ / (L + 1) = n / (L + 2) := by
              dsimp only [m₀]
              have : n / (L + 2) * (L + 1) + n % (L + 2) =
                  (L + 1) * (n / (L + 2)) + n % (L + 2) := by ring
              rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod]; omega
            have hm₀_mod : m₀ % (L + 1) = n % (L + 2) := by
              dsimp only [m₀]
              have : n / (L + 2) * (L + 1) + n % (L + 2) =
                  (L + 1) * (n / (L + 2)) + n % (L + 2) := by ring
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
            have hm₀_eq : φ₂ m₀ = n := by
              dsimp only [φ₂]; rw [hm₀_div, hm₀_mod]; simp only [hkq, ↓reduceIte]; omega
            rw [← hm₀_eq, mapDomain_apply_inj hφ₂.injective, hv_apply, hm₀_div, hm₀_mod,
              ordAlt_apply, hm₀_eq]
            simp only [hmod, ↓reduceIte]
            simp [a', Finsupp.single_eq_of_ne hkq]
          · have hnot2 : n ∉ Set.range φ₂ := by
              rintro ⟨m₀, hm₀⟩
              have hm_lt : m₀ % (L + 1) < L + 1 := Nat.mod_lt m₀ (by omega)
              have hrem : m₀ % (L + 1) + (if m₀ / (L + 1) = k₀ then 1 else 0) < L + 2 := by
                split_ifs <;> omega
              have hdiv2 : φ₂ m₀ / (L + 2) = m₀ / (L + 1) := by
                dsimp only [φ₂]
                have : m₀ / (L + 1) * (L + 2) + m₀ % (L + 1) +
                    (if m₀ / (L + 1) = k₀ then 1 else 0) =
                    (L + 2) * (m₀ / (L + 1)) +
                      (m₀ % (L + 1) + if m₀ / (L + 1) = k₀ then 1 else 0) := by ring
                rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem]; omega
              have hmod2 : φ₂ m₀ % (L + 2) =
                  m₀ % (L + 1) + if m₀ / (L + 1) = k₀ then 1 else 0 := by
                dsimp only [φ₂]
                have : m₀ / (L + 1) * (L + 2) + m₀ % (L + 1) +
                    (if m₀ / (L + 1) = k₀ then 1 else 0) =
                    (L + 2) * (m₀ / (L + 1)) +
                      (m₀ % (L + 1) + if m₀ / (L + 1) = k₀ then 1 else 0) := by ring
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
              rw [hm₀] at hdiv2 hmod2
              have hne : m₀ / (L + 1) ≠ k₀ := fun h ↦ hkq (hdiv2.trans h)
              simp only [hne, ↓reduceIte] at hmod2
              omega
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot2, ordAlt_apply]
            simp only [hmod, ↓reduceIte, sub_self]
      have hμ0_eq : μ₀ (ordAlt L a) = μ₀ (Finsupp.mapDomain φ₂ v) := by
        rw [← hφ1_eq, hspread v φ₁ hφ₁, hspread v φ₂ hφ₂]
      have hμ0_neg : ∀ x, μ₀ (-x) = μ₀ x := fun x ↦ by simpa using hsmul (-1) x
      have hμ0_abs : |μ₀ (ordAlt L a') - μ₀ (ordAlt L a)| ≤ 2 * |a k₀| := by
        rw [hμ0_eq]
        have h1 : μ₀ (ordAlt L a') - μ₀ (Finsupp.mapDomain φ₂ v) ≤
            μ₀ (ordAlt L a' - Finsupp.mapDomain φ₂ v) := by
          have := htri (ordAlt L a' - Finsupp.mapDomain φ₂ v) (Finsupp.mapDomain φ₂ v)
          rw [sub_add_cancel] at this; linarith
        have h2 : μ₀ (Finsupp.mapDomain φ₂ v) - μ₀ (ordAlt L a') ≤
            μ₀ (ordAlt L a' - Finsupp.mapDomain φ₂ v) := by
          have := htri (Finsupp.mapDomain φ₂ v - ordAlt L a') (ordAlt L a')
          rw [sub_add_cancel, show Finsupp.mapDomain φ₂ v - ordAlt L a' =
            -(ordAlt L a' - Finsupp.mapDomain φ₂ v) by abel, hμ0_neg] at this
          linarith
        refine (abs_sub_le_iff.2 ⟨h1, h2⟩).trans ?_
        rw [hdiff_vec, sub_eq_add_neg]
        refine (htri _ _).trans ?_
        rw [hμ0_neg, hsmul, hsmul, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        have hsing1 : μ₀ (Finsupp.single (k₀ * (L + 2)) 1) ≤ 1 := by
          simpa [lpNormSeq, lpNormSeq_single hp_pos] using hup (Finsupp.single (k₀ * (L + 2)) 1)
        have hsing2 : μ₀ (Finsupp.single (k₀ * (L + 2) + (L + 1)) 1) ≤ 1 := by
          simpa [lpNormSeq, lpNormSeq_single hp_pos] using
            hup (Finsupp.single (k₀ * (L + 2) + (L + 1)) 1)
        nlinarith [abs_nonneg (a k₀)]
      dsimp [μL]
      rw [← sub_div, abs_div, abs_of_pos (halt_pos L)]
      calc |μ₀ (ordAlt L a') - μ₀ (ordAlt L a)| / μ₀ (altBlock L)
          ≤ (2 * |a k₀|) / (C⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (1 / p)) :=
            div_le_div₀ (by positivity) hμ0_abs (by positivity) (halt_lo L)
        _ = 2 * C * |a k₀| / ((L + 1 : ℕ) : ℝ) ^ (1 / p) := by
            field_simp [hC_pos.ne']
    have hzero_lim : Tendsto (fun L : ℕ ↦ 2 * C * |a k₀| / ((L + 1 : ℕ) : ℝ) ^ (1 / p))
        (𝒰 : Filter ℕ) (𝓝 0) := by
      have hpow : Tendsto (fun L : ℕ ↦ ((L + 1 : ℕ) : ℝ) ^ (1 / p)) atTop atTop :=
        (tendsto_rpow_atTop (one_div_pos.2 hp_pos)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact ((tendsto_const_nhds.div_atTop hpow).mono_left h𝒰)
    have hle0 : |μ a' - μ a| ≤ 0 :=
      le_of_tendsto_of_tendsto' ((hμ_tendsto a').sub (hμ_tendsto a)).abs hzero_lim hdiff_L
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hle0)
  -- Sign-invariance implies 1-unconditionality by coordinatewise convexity.
  have hμ_mono : ∀ (a b : ℕ →₀ ℝ), (∀ k, |a k| ≤ |b k|) → μ a ≤ μ b := by
    have hstep : ∀ (b : ℕ →₀ ℝ) (k₀ : ℕ) (t : ℝ), |t| ≤ |b k₀| →
        μ (b + (t - b k₀) • Finsupp.single k₀ 1) ≤ μ b := by
      intro b k₀ t ht
      by_cases hb0 : b k₀ = 0
      · have ht0 : t = 0 := by
          rw [hb0, abs_zero] at ht; exact abs_nonpos_iff.1 ht
        simp [hb0, ht0]
      · let lam : ℝ := (1 + t / b k₀) / 2
        have hratio : |t / b k₀| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.2 hb0)]; exact ht
        have ⟨hr_lo, hr_hi⟩ := abs_le.1 hratio
        have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
        have hlam1 : 0 ≤ 1 - lam := by dsimp [lam]; linarith
        let bflip : ℕ →₀ ℝ := b - (2 * b k₀) • Finsupp.single k₀ 1
        have hconv : b + (t - b k₀) • Finsupp.single k₀ 1 =
            lam • b + (1 - lam) • bflip := by
          ext k
          by_cases hk : k = k₀
          · subst hk
            simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
              Finsupp.single_eq_same, bflip, lam]
            field_simp [hb0]; ring
          · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
              Finsupp.single_eq_of_ne hk, bflip]
            ring
        rw [hconv]
        calc μ (lam • b + (1 - lam) • bflip)
            ≤ μ (lam • b) + μ ((1 - lam) • bflip) := hμ_tri _ _
          _ = lam * μ b + (1 - lam) * μ bflip := by
              rw [hμ_smul, hμ_smul, abs_of_nonneg hlam0, abs_of_nonneg hlam1]
          _ = lam * μ b + (1 - lam) * μ b := by rw [hμ_flip b k₀]
          _ = μ b := by ring
    intro a b hab
    suffices hgen : ∀ (S : Finset ℕ) (a b : ℕ →₀ ℝ),
        (∀ k, |a k| ≤ |b k|) → (∀ k ∉ S, a k = b k) → μ a ≤ μ b from
      hgen (a.support ∪ b.support) a b hab fun k hk ↦ by
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hk
        rw [hk.1, hk.2]
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro a b _ heq
      have : a = b := Finsupp.ext fun k ↦ heq k (Finset.notMem_empty k)
      rw [this]
    | insert k₀ S hk₀ ih =>
      intro a b hab heq
      let b' : ℕ →₀ ℝ := b + (a k₀ - b k₀) • Finsupp.single k₀ 1
      have h1 : μ a ≤ μ b' := ih a b'
        (fun k ↦ by
          by_cases hk : k = k₀
          · subst hk; simp [b']
          · simp [b', Finsupp.single_eq_of_ne hk, hab k])
        (fun k hk ↦ by
          by_cases hkk : k = k₀
          · subst hkk; simp [b']
          · simp [b', Finsupp.single_eq_of_ne hkk,
              heq k (by simp [Finset.mem_insert, hkk, hk])])
      exact h1.trans (hstep b k₀ (a k₀) (hab k₀))
  -- Apply the Truncated-Pareto Ordered Block Theorem to `μ` with `ε₀ := ε / 2`.
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  obtain ⟨w, _, hw_ord, hw_norm, hw_eq⟩ :=
    PaperLib.exists_lp_orderedBlock_of_spreading hp hC hm hε₀ μ
      hμ_zero hμ_smul hμ_tri hμ_mono hμ_spread hμ_lo hμ_up
  -- Transfer from `μ` back to some `μL L` on a finite net, giving ordered blocks in `μ₀`.
  let δ : ℝ := min (1 / 2) (min ((ε - ε₀) / (2 + ε)) (((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < (ε - ε₀) / (2 + ε) := div_pos (by dsimp [ε₀]; linarith) (by linarith)
    have h2 : 0 < ((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2 := by
      have : (1 + ε)⁻¹ < (1 + ε₀)⁻¹ :=
        (inv_lt_inv₀ (by linarith) (by linarith)).2 (by dsimp [ε₀]; linarith)
      linarith
    positivity
  let Sw : ℝ := ∑ j : Fin m, (lpNormSeq p (w j) + 1)
  have hSw_pos : 0 < Sw := by
    have j0 : Fin m := ⟨0, hm⟩
    exact lt_of_lt_of_le (by linarith [lpNormSeq_nonneg (p := p) (w j0)])
      (Finset.single_le_sum (f := fun j : Fin m ↦ lpNormSeq p (w j) + 1)
        (fun j _ ↦ by linarith [lpNormSeq_nonneg (p := p) (w j)]) (Finset.mem_univ j0))
  let Bw : ℝ := C * Sw * (m : ℝ)
  have hBw_pos : 0 < Bw := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    positivity
  have hcomb_up : ∀ (ν : (ℕ →₀ ℝ) → ℝ),
      (∀ c a, ν (c • a) = |c| * ν a) → (∀ a b, ν (a + b) ≤ ν a + ν b) →
      (∀ a, ν a ≤ C * lpNormSeq p a) →
      ∀ b : Fin m → ℝ, ν (∑ j : Fin m, b j • w j) ≤ Bw * lpNormFin p b := by
    intro ν hvh hvt hvu b
    have htri_sum : ∀ (s : Finset (Fin m)),
        ν (∑ j ∈ s, b j • w j) ≤ ∑ j ∈ s, ν (b j • w j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ν 0 = 0 := by simpa using hvh 0 0
        simp [h0]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        exact (hvt _ _).trans (add_le_add le_rfl ih)
    refine (htri_sum Finset.univ).trans ?_
    have hterm : ∀ j : Fin m, ν (b j • w j) ≤ C * Sw * lpNormFin p b := fun j ↦ by
      rw [hvh]
      have hbj : |b j| ≤ lpNormFin p b := by
        have h1 : |b j| ^ p ≤ ∑ i : Fin m, |b i| ^ p :=
          Finset.single_le_sum (f := fun i ↦ |b i| ^ p)
            (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
        calc |b j| = (|b j| ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ lpNormFin p b := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h1
              (by positivity)
      have hwj : ν (w j) ≤ C * Sw :=
        (hvu (w j)).trans (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans
            (Finset.single_le_sum (f := fun i : Fin m ↦ lpNormSeq p (w i) + 1)
              (fun i _ ↦ by linarith [lpNormSeq_nonneg (p := p) (w i)]) (Finset.mem_univ j)))
          hC_pos.le)
      calc |b j| * ν (w j)
          ≤ lpNormFin p b * (C * Sw) :=
            mul_le_mul hbj hwj (by
              have h0 : ν 0 = 0 := by simpa using hvh 0 0
              have := hvt (w j) (-(w j))
              have hneg : ν (-(w j)) = ν (w j) := by simpa using hvh (-1) (w j)
              rw [add_neg_cancel, h0, hneg] at this; linarith) (lpNormFin_nonneg b)
        _ = C * Sw * lpNormFin p b := by ring
    calc ∑ j : Fin m, ν (b j • w j)
        ≤ ∑ _j : Fin m, C * Sw * lpNormFin p b :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = Bw * lpNormFin p b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [Bw]; ring
  obtain ⟨F, hF⟩ := exists_lp_net_transfer hp.le hm hBw_pos hδ_pos
  have hev_L : ∀ᶠ L in (𝒰 : Filter ℕ),
      ∀ x ∈ F, |μ (∑ j : Fin m, x j • w j) - μL L (∑ j : Fin m, x j • w j)| ≤ δ / 2 := by
    rw [Filter.eventually_all_finset]
    intro x _
    exact (Metric.tendsto_nhds.1 (hμ_tendsto (∑ j : Fin m, x j • w j)) (δ / 2)
      (half_pos hδ_pos)).mono fun L hL ↦ by
        rw [abs_sub_comm]; exact (Real.dist_eq _ _ ▸ hL).le
  obtain ⟨L, hL⟩ := 𝒰.nonempty_of_mem hev_L
  have hμL_smul : ∀ c a, μL L (c • a) = |c| * μL L a := fun c a ↦ by
    dsimp [μL]; rw [ordAlt_smul, hsmul, mul_div_assoc]
  have hμL_tri : ∀ a b, μL L (a + b) ≤ μL L a + μL L b := fun a b ↦ by
    dsimp [μL]; rw [ordAlt_add, ← add_div]
    exact div_le_div_of_nonneg_right (htri _ _) (halt_pos L).le
  have happrox_L : ∀ b : Fin m → ℝ,
      |μ (∑ j : Fin m, b j • w j) - μL L (∑ j : Fin m, b j • w j)| ≤
        δ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
    refine hF (fun b ↦ μ (∑ j, b j • w j)) (fun b ↦ μL L (∑ j, b j • w j))
      (fun c b ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hμ_smul])
      (fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact hμ_tri _ _)
      (hcomb_up μ hμ_smul hμ_tri hμ_up)
      (fun c b ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hμL_smul])
      (fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact hμL_tri _ _)
      (hcomb_up (μL L) hμL_smul hμL_tri (hμL_up L))
      hL
  have hsingle_eq : ∀ j : Fin m,
      ∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i = w j := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1_unit : ∀ j : Fin m,
      μ (∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i) = 1 := fun j ↦ by
    rw [hsingle_eq j, hw_norm j]
  obtain ⟨hs_pos, hnorm_eq⟩ := equiv_normalize_of_approx hp_pos hε₀ (by dsimp [ε₀]; linarith)
    hδ_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) h1_unit hw_eq happrox_L
  let u : Fin m → ℕ →₀ ℝ := fun j ↦ (μ₀ (ordAlt L (w j)))⁻¹ • ordAlt L (w j)
  have hu_pos : ∀ j : Fin m, 0 < μ₀ (ordAlt L (w j)) := fun j ↦ by
    have h := hs_pos j
    rw [hsingle_eq j] at h
    dsimp [μL] at h
    exact (div_pos_iff_of_pos_right (halt_pos L)).1 h
  have hu_norm : ∀ j : Fin m, μ₀ (u j) = 1 := fun j ↦ by
    dsimp [u]; rw [hsmul, abs_of_pos (inv_pos.2 (hu_pos j)), inv_mul_cancel₀ (hu_pos j).ne']
  have hu_ne : ∀ j : Fin m, (u j).support.Nonempty := fun j ↦ by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    have h1 := hu_norm j; rw [hempty, hzero] at h1; norm_num at h1
  have hu_ord : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ →
      ∀ a ∈ (u j₁).support, ∀ b ∈ (u j₂).support, a < b := by
    intro j₁ j₂ hj a ha b hb
    rw [Finsupp.mem_support_iff] at ha hb
    dsimp [u] at ha hb
    rw [smul_apply, smul_eq_mul, ordAlt_apply] at ha hb
    have ha_mod : a % (L + 2) < L + 1 := by by_contra h; exact ha (by simp [h])
    have hb_mod : b % (L + 2) < L + 1 := by by_contra h; exact hb (by simp [h])
    simp only [ha_mod, ↓reduceIte] at ha
    simp only [hb_mod, ↓reduceIte] at hb
    have ha_mem : a / (L + 2) ∈ (w j₁).support :=
      Finsupp.mem_support_iff.2 fun h0 ↦ ha (by simp [h0])
    have hb_mem : b / (L + 2) ∈ (w j₂).support :=
      Finsupp.mem_support_iff.2 fun h0 ↦ hb (by simp [h0])
    have hq_lt : a / (L + 2) < b / (L + 2) := hw_ord hj _ ha_mem _ hb_mem
    have hda := Nat.div_add_mod a (L + 2)
    have hdb := Nat.div_add_mod b (L + 2)
    have : (L + 2) * (a / (L + 2) + 1) ≤ (L + 2) * (b / (L + 2)) :=
      Nat.mul_le_mul_left (L + 2) hq_lt
    have : (L + 2) * (a / (L + 2)) + (L + 2) = (L + 2) * (a / (L + 2) + 1) := by ring
    omega
  refine ⟨u, hu_ne, hu_ord, hu_norm, fun b ↦ ?_⟩
  have hsum_eq : μ₀ (∑ j : Fin m, b j • u j) =
      μL L (∑ j : Fin m,
        (b j / μL L (∑ i : Fin m,
          (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i)) • w j) := by
    have hvec : ∑ j : Fin m, b j • u j =
        (μ₀ (altBlock L))⁻¹ •
          ordAlt L (∑ j : Fin m,
            (b j / μL L (∑ i : Fin m,
              (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i)) • w j) := by
      have hord_sum : ∀ (s : Finset (Fin m)) (f : Fin m → ℕ →₀ ℝ),
          ordAlt L (∑ j ∈ s, f j) = ∑ j ∈ s, ordAlt L (f j) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [ordAlt_zero]
        | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ordAlt_add, ih]
      rw [hord_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsingle_eq j, ordAlt_smul, smul_smul]
      dsimp [u, μL]
      rw [smul_smul]
      congr 1
      field_simp [(halt_pos L).ne', (hu_pos j).ne']
    rw [hvec, hsmul, abs_of_pos (inv_pos.2 (halt_pos L)), inv_mul_eq_div]
  rw [hsum_eq]
  exact hnorm_eq b

end PaperLib

end
