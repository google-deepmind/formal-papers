/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NewtonPolygon.HoffmannSlope

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Hoffmann's Product Theorem for Newton Polygons of Formal Power Series

Let $K$ be a ring equipped with an additive valuation $v : K \to \mathbb{R} \cup \{\infty\}$
satisfying $v(x) = \infty \implies x = 0$. For nonzero formal power series
$f, g \in K\llbracket X \rrbracket$ with supremum active slopes $S = S(f) \le S(g)$, Hoffmann's
product theorem describes the slope-length function $(fg)^*$ on all slopes in
$\overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty, \infty\}$:

1. $(f g)^*(t) = f^*(t) + g^*(t)$ for all $t < S$;
2. if $f^*(t) + g^*(t) \neq 0$ for infinitely many $t < S$, then $(f g)^*(t) = 0$ for all $t \ge S$;
3. if $f^*(t) + g^*(t) \neq 0$ for only finitely many $t < S$ and $(S < \infty \land f^*(S) \neq 0)
   \implies g^*(S) = 0$, then $(f g)^*(S) = \infty$ and $(f g)^*(t) = 0$ for all $t > S$.

## Main results

* `PowerSeries.hoffmannSlopeWidth_mul_of_lt`: part (i) of Hoffmann's product theorem.
* `PowerSeries.hoffmannSlopeWidth_mul_ge_of_infinite`: part (ii) of Hoffmann's product theorem.
* `PowerSeries.hoffmannSlopeWidth_mul_of_finite`: part (iii) of Hoffmann's product theorem.
* `PowerSeries.hoffmannSlopeWidth_mul_X_pow`: invariance of slope widths under `X ^ m`.
* `PowerSeries.hoffmannSlopeWidth_mul_of_finite_sharp`: sharpness of the `g*(S) = 0` condition.

## References

* D. W. Hoffmann, *The Newton polygon of a product of power series*, Manuscripta Math. 85 (1994),
  109–118, Theorem 1.
* Rishu Garg, Jitender Singh, *Some factorization results for formal power series*,
  arXiv:2501.05375 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter LinearGrowth Set TauCeti
open scoped PowerSeries

namespace PowerSeries

section HoffmannTheorem

variable {K : Type*} [Ring K] {f g : K⟦X⟧} {v : AddValuation K (WithTop ℝ)}

private theorem eq_zero_iff_eq_top (hv : ∀ x : K, v x = ⊤ → x = 0) {x : K} :
    v x = ⊤ ↔ x = 0 :=
  ⟨hv x, fun hx ↦ hx ▸ v.map_zero⟩

private theorem setOf_coeff_ne_zero_eq (hv : ∀ x : K, v x = ⊤ → x = 0) (h : K⟦X⟧) :
    {n : ℕ | coeff n h ≠ 0} = {n : ℕ | v (coeff n h) ≠ ⊤} := by
  ext n
  simp [eq_zero_iff_eq_top hv]

private theorem mul_ne_zero_of_ne_zero (hv : ∀ x : K, v x = ⊤ → x = 0) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  have htop : v x + v y = ⊤ := by
    rw [← v.map_mul, hxy, v.map_zero]
  rcases WithTop.add_eq_top.mp htop with h | h
  · exact hx (hv x h)
  · exact hy (hv y h)

private theorem series_mul_ne_zero (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  intro hfg
  let i := f.order.toNat
  let j := g.order.toNat
  have hi : coeff i f ≠ 0 := coeff_order hf
  have hj : coeff j g ≠ 0 := coeff_order hg
  have hsum : coeff (i + j) (f * g) = coeff i f * coeff j g := by
    rw [coeff_mul, Finset.sum_eq_single (i, j)]
    · rintro ⟨p, q⟩ hpq hne
      have hpq' : p + q = i + j := Finset.mem_antidiagonal.mp hpq
      rcases lt_or_gt_of_ne (fun hp : p = i ↦ hne (Prod.ext hp (by omega))) with hp | hp
      · have hpf : coeff p f = 0 :=
          coeff_of_lt_order p ((ENat.natCast_lt_natCast.mpr hp).trans_le
            (ENat.natCast_toNat_le_self f.order))
        simp [hpf]
      · have hq : q < j := by omega
        have hqg : coeff q g = 0 :=
          coeff_of_lt_order q ((ENat.natCast_lt_natCast.mpr hq).trans_le
            (ENat.natCast_toNat_le_self g.order))
        simp [hqg]
    · intro hmem
      exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim
  have hc0 : coeff (i + j) (f * g) = 0 := by simp [hfg]
  rw [hc0] at hsum
  exact mul_ne_zero_of_ne_zero hv hi hj hsum.symm

private theorem isAdmissible_mul
    (ha : IsAdmissible (fun n ↦ v (coeff n f)))
    (hb : IsAdmissible (fun n ↦ v (coeff n g))) :
    IsAdmissible (fun n ↦ v (coeff n (f * g))) := by
  obtain ⟨c, σ, hc⟩ := isAdmissible_iff.mp ha
  obtain ⟨d, τ, hd⟩ := isAdmissible_iff.mp hb
  let m := min σ τ
  have hcf : IsSupportingLine (fun n ↦ v (coeff n f)) m c := by
    rw [isSupportingLine_iff_forall]
    intro n
    exact le_trans (WithTop.coe_le_coe.mpr (by
      gcongr
      exact min_le_left σ τ)) (hc n)
  have hdg : IsSupportingLine (fun n ↦ v (coeff n g)) m d := by
    rw [isSupportingLine_iff_forall]
    intro n
    exact le_trans (WithTop.coe_le_coe.mpr (by
      gcongr
      exact min_le_right σ τ)) (hd n)
  exact (hcf.minkowskiSum hdg).isAdmissible.mono (minkowskiSum_le_addValuation_coeff_mul v)

private theorem addValuation_coeff_mul_eq_add_of_strict {p₀ q₀ : ℕ}
    (hp₀ : v (coeff p₀ f) ≠ ⊤) (hq₀ : v (coeff q₀ g) ≠ ⊤)
    (hdom : ∀ p q, p + q = p₀ + q₀ → p ≠ p₀ →
      v (coeff p₀ f) + v (coeff q₀ g) < v (coeff p f) + v (coeff q g)) :
    v (coeff (p₀ + q₀) (f * g)) = v (coeff p₀ f) + v (coeff q₀ g) := by
  have hmem : (p₀, q₀) ∈ Finset.antidiagonal (p₀ + q₀) := Finset.mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, ← v.map_mul]
  refine AddValuation.map_add_eq_of_lt_left v ?_
  rw [v.map_mul]
  refine AddValuation.map_lt_sum v (WithTop.add_ne_top.mpr ⟨hp₀, hq₀⟩) fun x hx ↦ ?_
  obtain ⟨hxne, hxmem⟩ := Finset.mem_erase.mp hx
  have hpq := Finset.mem_antidiagonal.mp hxmem
  have hp : x.1 ≠ p₀ := fun h ↦ hxne (Prod.ext h (by omega))
  simpa only [v.map_mul] using hdom x.1 x.2 hpq hp

private theorem not_isAdmissible_mul_of_not_isAdmissible_of_isAdmissible
    (hv : ∀ x : K, v x = ⊤ → x = 0) (hg0 : g ≠ 0)
    (hna : ¬ IsAdmissible (fun n ↦ v (coeff n f)))
    (hb : IsAdmissible (fun n ↦ v (coeff n g))) :
    ¬ IsAdmissible (fun n ↦ v (coeff n (f * g))) := by
  intro hfg
  obtain ⟨d, τ, hd⟩ := isAdmissible_iff.mp hb
  obtain ⟨c₀, σ₀, hc₀⟩ := isAdmissible_iff.mp hfg
  let m := g.order.toNat
  have hm_ne_zero : coeff m g ≠ 0 := coeff_order hg0
  have hm_ne_top : v (coeff m g) ≠ ⊤ := fun ht ↦ hm_ne_zero (hv _ ht)
  let σ : ℝ := min σ₀ τ - 1 - |(v (coeff m g)).untop₀ - (d + τ * m)|
  have hστ : σ < τ := by
    have h0 : 0 ≤ |(v (coeff m g)).untop₀ - (d + τ * m)| := abs_nonneg _
    have h1 : min σ₀ τ ≤ τ := min_le_right _ _
    linarith
  have hσσ₀ : σ < σ₀ := by
    have h0 : 0 ≤ |(v (coeff m g)).untop₀ - (d + τ * m)| := abs_nonneg _
    have h1 : min σ₀ τ ≤ σ₀ := min_le_left _ _
    linarith
  have hgap_τ : (v (coeff m g)).untop₀ - (d + τ * m) < τ - σ := by
    have h1 : min σ₀ τ ≤ τ := min_le_right _ _
    have h2 : (v (coeff m g)).untop₀ - (d + τ * m) ≤
        |(v (coeff m g)).untop₀ - (d + τ * m)| := le_abs_self _
    linarith
  have hg_gt : ∀ q : ℕ, m < q →
      v (coeff m g) + ((σ * q : ℝ) : WithTop ℝ) <
        v (coeff q g) + ((σ * m : ℝ) : WithTop ℝ) := by
    intro q hmq
    by_cases hqt : v (coeff q g) = ⊤
    · rw [hqt, WithTop.top_add]
      exact WithTop.lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hm_ne_top, WithTop.coe_ne_top⟩)
    · rw [← WithTop.coe_untop₀_of_ne_top hm_ne_top, ← WithTop.coe_untop₀_of_ne_top hqt,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      have hqd := hd q
      rw [← WithTop.coe_untop₀_of_ne_top hqt, WithTop.coe_le_coe] at hqd
      have hqm1 : (1 : ℝ) ≤ (q : ℝ) - m := by
        have : m + 1 ≤ q := hmq
        have : (m : ℝ) + 1 ≤ q := by exact_mod_cast this
        linarith
      have hmul : τ - σ ≤ (τ - σ) * ((q : ℝ) - m) := by
        nlinarith [sub_pos.mpr hστ]
      linarith
  let M : ℝ := c₀ - (v (coeff m g)).untop₀ + σ * m
  have hN : ∃ N : ℕ, v (coeff N f) < ((M + σ * N : ℝ) : WithTop ℝ) := by
    by_contra h
    push Not at h
    exact hna (isAdmissible_iff.mpr ⟨M, σ, h⟩)
  obtain ⟨N, hN⟩ := hN
  let w : ℕ → WithTop ℝ := fun p ↦ (v (coeff p f)).map (· - σ * p)
  have hwN : w N < (M : WithTop ℝ) := by
    have hNt : v (coeff N f) ≠ ⊤ := ne_top_of_lt hN
    dsimp [w]
    rw [← WithTop.coe_untop₀_of_ne_top hNt, WithTop.map_coe, WithTop.coe_lt_coe]
    rw [← WithTop.coe_untop₀_of_ne_top hNt, WithTop.coe_lt_coe] at hN
    linarith
  obtain ⟨p', _, hp'⟩ := Finset.exists_min_image (Finset.range (N + 1)) w
    Finset.nonempty_range_add_one
  let S_min := (Finset.range (N + 1)).filter (fun p ↦ w p = w p')
  have hS_ne : S_min.Nonempty := ⟨p', Finset.mem_filter.mpr ⟨‹_›, rfl⟩⟩
  let p₀ := S_min.min' hS_ne
  have hp₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_min hS_ne)
  have hp₀_le : p₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₀_mem.1)
  have hp₀_w : w p₀ < (M : WithTop ℝ) :=
    (hp₀_mem.2 ▸ hp' N (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans_lt hwN
  have hp₀_ne_top : v (coeff p₀ f) ≠ ⊤ := by
    intro ht
    simp [w, ht] at hp₀_w
  have hp₀_strict : ∀ p < p₀, w p₀ < w p := by
    intro p hpp₀
    have hp_range : p ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle : w p₀ ≤ w p := hp₀_mem.2 ▸ hp' p hp_range
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hpS : p ∈ S_min := Finset.mem_filter.mpr ⟨hp_range, heq.symm.trans hp₀_mem.2⟩
    have := Finset.min'_le S_min p hpS
    omega
  have hmul_val : v (coeff (p₀ + m) (f * g)) = v (coeff p₀ f) + v (coeff m g) := by
    refine addValuation_coeff_mul_eq_add_of_strict hp₀_ne_top hm_ne_top fun p q hpq hp ↦ ?_
    rcases lt_or_gt_of_ne hp with hp | hp
    · have hqm : m < q := by omega
      have hwp := hp₀_strict p hp
      have hqg := hg_gt q hqm
      by_cases hpt : v (coeff p f) = ⊤
      · simp [hpt, hp₀_ne_top, hm_ne_top, lt_top_iff_ne_top]
      · by_cases hqt : v (coeff q g) = ⊤
        · simp [hqt, hp₀_ne_top, hm_ne_top, lt_top_iff_ne_top]
        · dsimp [w] at hwp
          rw [← WithTop.coe_untop₀_of_ne_top hp₀_ne_top, ← WithTop.coe_untop₀_of_ne_top hpt,
            WithTop.map_coe, WithTop.map_coe, WithTop.coe_lt_coe] at hwp
          rw [← WithTop.coe_untop₀_of_ne_top hm_ne_top, ← WithTop.coe_untop₀_of_ne_top hqt,
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hqg
          rw [← WithTop.coe_untop₀_of_ne_top hp₀_ne_top, ← WithTop.coe_untop₀_of_ne_top hm_ne_top,
            ← WithTop.coe_untop₀_of_ne_top hpt, ← WithTop.coe_untop₀_of_ne_top hqt,
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
          have hcast : (p : ℝ) + q = p₀ + m := by exact_mod_cast hpq
          have hσ_cast : σ * p + σ * q = σ * p₀ + σ * m := by
            linear_combination σ * hcast
          linarith
    · have hqm : q < m := by omega
      have hqg0 : coeff q g = 0 :=
        coeff_of_lt_order q ((ENat.natCast_lt_natCast.mpr hqm).trans_le
          (ENat.natCast_toNat_le_self g.order))
      rw [hqg0, v.map_zero, WithTop.add_top]
      exact WithTop.lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hp₀_ne_top, hm_ne_top⟩)
  have hlower := hc₀ (p₀ + m)
  rw [hmul_val, ← WithTop.coe_untop₀_of_ne_top hp₀_ne_top,
    ← WithTop.coe_untop₀_of_ne_top hm_ne_top, ← WithTop.coe_add, WithTop.coe_le_coe] at hlower
  dsimp [w] at hp₀_w
  rw [← WithTop.coe_untop₀_of_ne_top hp₀_ne_top, WithTop.map_coe, WithTop.coe_lt_coe] at hp₀_w
  have hcast : (↑(p₀ + m) : ℝ) = p₀ + m := by push_cast; ring
  rw [hcast] at hlower
  nlinarith [show (0 : ℝ) ≤ (p₀ + m : ℝ) by positivity]

/-- **Hoffmann's Product Theorem, part (i).** For nonzero power series `f, g` with
`S(f) ≤ S(g)`, `(f * g)*(t) = f*(t) + g*(t)` for every slope `t < S(f)`. -/
theorem hoffmannSlopeWidth_mul_of_lt (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hS : f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v)
    {t : EReal} (ht : t < f.hoffmannMaxSlope v) :
    (f * g).hoffmannSlopeWidth v t =
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t := by
  have hbot_f : ⊥ < f.hoffmannMaxSlope v := lt_of_le_of_lt bot_le ht
  have hbot_g : ⊥ < g.hoffmannMaxSlope v := lt_of_lt_of_le hbot_f hS
  have ha : IsAdmissible (fun n ↦ v (coeff n f)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp hbot_f).2
  have hb : IsAdmissible (fun n ↦ v (coeff n g)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp hbot_g).2
  have hab : IsAdmissible (fun n ↦ v (coeff n (f * g))) := isAdmissible_mul ha hb
  have hfg0 : f * g ≠ 0 := series_mul_ne_zero hv hf0 hg0
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · rw [hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible hab,
      hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible ha,
      hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible hb, add_zero]
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · exact (not_lt_of_ge (le_top : f.hoffmannMaxSlope v ≤ ⊤) ht).elim
  · rw [← EReal.coe_toReal ht_top ht_bot] at ht ⊢
    obtain ⟨l, u, hface_f⟩ := exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope hv hf0 ht
    obtain ⟨l', u', hface_g⟩ :=
      exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope hv hg0 (lt_of_lt_of_le ht hS)
    have hface_fg := isFiniteFace_newtonPolygon_mul v hface_f hface_g
    rw [hoffmannSlopeWidth_coe_eq_of_isFiniteFace hfg0 hab hface_fg,
      hoffmannSlopeWidth_coe_eq_of_isFiniteFace hf0 ha hface_f,
      hoffmannSlopeWidth_coe_eq_of_isFiniteFace hg0 hb hface_g,
      ← Nat.cast_add]
    congr 1
    have := hface_f.left_le_right
    have := hface_g.left_le_right
    omega

/-- **Hoffmann's Product Theorem, part (ii).** If `f*(t) + g*(t) ≠ 0` for infinitely many
slopes `t < S(f)` (where `S(f) ≤ S(g)` and `f, g ≠ 0`), then `(f * g)*(t) = 0` for all
`t ≥ S(f)`. -/
theorem hoffmannSlopeWidth_mul_ge_of_infinite (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hS : f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v)
    (hinf : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Infinite)
    {t : EReal} (ht : f.hoffmannMaxSlope v ≤ t) :
    (f * g).hoffmannSlopeWidth v t = 0 := by
  have hne : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Nonempty := hinf.nonempty
  obtain ⟨t₀, ht₀, _⟩ := hne
  have hbot_f : ⊥ < f.hoffmannMaxSlope v := lt_of_le_of_lt bot_le ht₀
  have hbot_g : ⊥ < g.hoffmannMaxSlope v := lt_of_lt_of_le hbot_f hS
  have ha : IsAdmissible (fun n ↦ v (coeff n f)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp hbot_f).2
  have hb : IsAdmissible (fun n ↦ v (coeff n g)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp hbot_g).2
  have hab : IsAdmissible (fun n ↦ v (coeff n (f * g))) := isAdmissible_mul ha hb
  have hfg0 : f * g ≠ 0 := series_mul_ne_zero hv hf0 hg0
  have hreal_inf : {r : ℝ | (r : EReal) < f.hoffmannMaxSlope v ∧
      (f * g).hoffmannSlopeWidth v r ≠ 0}.Infinite := by
    have hsub : {t : EReal | t < f.hoffmannMaxSlope v ∧
        f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0} ⊆
        insert (⊥ : EReal) ((fun r : ℝ ↦ (r : EReal)) ''
          {r : ℝ | (r : EReal) < f.hoffmannMaxSlope v ∧
            (f * g).hoffmannSlopeWidth v r ≠ 0}) := by
      intro s hs
      rcases eq_or_ne s ⊥ with rfl | hs_bot
      · exact Set.mem_insert _ _
      rcases eq_or_ne s ⊤ with rfl | hs_top
      · exact (not_lt_of_ge (le_top : f.hoffmannMaxSlope v ≤ ⊤) hs.1).elim
      · refine Set.mem_insert_of_mem _ ⟨s.toReal, ?_, EReal.coe_toReal hs_top hs_bot⟩
        have hcoe : (s.toReal : EReal) = s := EReal.coe_toReal hs_top hs_bot
        simp only [Set.mem_ofPred_eq, hcoe]
        refine ⟨hs.1, ?_⟩
        rw [hoffmannSlopeWidth_mul_of_lt hv hf0 hg0 hS hs.1]
        exact hs.2
    intro hfin
    exact hinf ((hfin.image _).insert ⊥ |>.subset hsub)
  have hfg_edges_inf : (finiteEdges ((f * g).newtonPolygon v)).Infinite := by
    intro hfin_edges
    have hsub_img : {r : ℝ | (r : EReal) < f.hoffmannMaxSlope v ∧
        (f * g).hoffmannSlopeWidth v r ≠ 0} ⊆
        unitSlope ((f * g).newtonPolygon v) '' finiteEdges ((f * g).newtonPolygon v) := by
      intro r hr
      obtain ⟨i, hi, hir⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hfg0 hab r).mp hr.2
      exact ⟨i, hi, hir⟩
    exact hreal_inf ((hfin_edges.image _).subset hsub_img)
  have hfg_supp_inf : {n : ℕ | coeff n (f * g) ≠ 0}.Infinite := by
    intro hfin_supp
    have hfin_a : {n : ℕ | v (coeff n (f * g)) ≠ ⊤}.Finite := by
      rwa [← setOf_coeff_ne_zero_eq hv (f * g)]
    obtain ⟨M, hM⟩ := hfin_a.bddAbove
    have hfin_np : (finiteEdges ((f * g).newtonPolygon v)).Finite := by
      refine (Set.finite_Iic M).subset fun i hi ↦ ?_
      have hif := (mem_finiteEdges.mp hi).1
      rw [newtonPolygon_def, lowerConvexEnvelope_ne_top_iff hab] at hif
      obtain ⟨_, _, k, hik, _, hk⟩ := hif
      exact Set.mem_Iic.mpr (hik.trans (hM hk))
    exact hfg_edges_inf hfin_np
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · exact absurd (hbot_f.trans_le ht) (lt_irrefl _)
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · exact hoffmannSlopeWidth_top_eq_zero_of_infinite hfg_supp_inf
  · rw [← EReal.coe_toReal ht_top ht_bot] at ht ⊢
    set r := t.toReal
    by_contra hne0
    obtain ⟨j, hj, hjr⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hfg0 hab r).mp hne0
    have hcv := isConvexSeq_newtonPolygon (f * g) v
    have h_ge_r : ∀ i ∈ finiteEdges ((f * g).newtonPolygon v), j ≤ i →
        r ≤ unitSlope ((f * g).newtonPolygon v) i :=
      fun i hi hji ↦ hjr ▸ hcv.monotoneOn hj hi hji
    have hsub_lt : {s : ℝ | (s : EReal) < f.hoffmannMaxSlope v ∧
        (f * g).hoffmannSlopeWidth v s ≠ 0} ⊆
        unitSlope ((f * g).newtonPolygon v) '' (finiteEdges ((f * g).newtonPolygon v) ∩
          Set.Iio j) := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hfg0 hab s).mp hs.2
      refine ⟨i, ⟨hi, ?_⟩, rfl⟩
      by_contra hji
      have hle := h_ge_r i hi (not_lt.mp hji)
      have hsr : ((unitSlope ((f * g).newtonPolygon v) i : ℝ) : EReal) < (r : EReal) :=
        hs.1.trans_le ht
      exact (EReal.coe_lt_coe_iff.mp hsr).not_ge hle
    exact hreal_inf (((Set.finite_Iio j).subset Set.inter_subset_right).image _ |>.subset
      hsub_lt)

private theorem finite_support_of_maxSlope_eq_top_of_finite_lt
    (hv : ∀ x : K, v x = ⊤ → x = 0) {h : K⟦X⟧} (hh0 : h ≠ 0)
    (ha : IsAdmissible (fun n ↦ v (coeff n h)))
    (hS : h.hoffmannMaxSlope v = ⊤)
    (hfin : {r : ℝ | h.hoffmannSlopeWidth v r ≠ 0}.Finite) :
    {n : ℕ | coeff n h ≠ 0}.Finite := by
  by_contra hinf
  have hinf' : {n : ℕ | coeff n h ≠ 0}.Infinite := hinf
  have himg : (unitSlope (h.newtonPolygon v) '' finiteEdges (h.newtonPolygon v)).Finite := by
    refine hfin.subset ?_
    rintro r ⟨i, hi, rfl⟩
    exact (hoffmannSlopeWidth_coe_ne_zero_iff hh0 ha _).mpr ⟨i, hi, rfl⟩
  have hne : (unitSlope (h.newtonPolygon v) '' finiteEdges (h.newtonPolygon v)).Nonempty := by
    obtain ⟨i, hi⟩ := (infinite_finiteEdges_of_infinite_support hv ha hinf').nonempty
    exact ⟨_, i, hi, rfl⟩
  obtain ⟨rmax, _, hrmax⟩ := himg.toFinset.exists_max_image id (himg.toFinset_nonempty.mpr hne)
  rw [hoffmannMaxSlope_eq_iSup_unitSlope hh0 ha hinf'] at hS
  have hle : (⨆ i : finiteEdges (h.newtonPolygon v),
      (unitSlope (h.newtonPolygon v) i : EReal)) ≤ (rmax : EReal) :=
    iSup_le fun i ↦ EReal.coe_le_coe_iff.mpr
      (hrmax _ (himg.mem_toFinset.mpr ⟨i.val, i.property, rfl⟩))
  rw [hS] at hle
  exact absurd hle (not_le_of_gt (EReal.coe_lt_top rmax))

private theorem infinite_supportingFace_at_maxSlope
    (hv : ∀ x : K, v x = ⊤ → x = 0) {s₀ : ℝ} (hf0 : f ≠ 0)
    (hS : f.hoffmannMaxSlope v = s₀)
    (hfin : {t : EReal | t < (s₀ : EReal) ∧ f.hoffmannSlopeWidth v t ≠ 0}.Finite) :
    IsAdmissible (fun n ↦ v (coeff n f)) ∧
      {n : ℕ | coeff n f ≠ 0}.Infinite ∧
      ∃ c : ℝ, IsSupportingLine (f.newtonPolygon v) s₀ c ∧
        (supportingFace (f.newtonPolygon v) s₀ c).Infinite := by
  have ha : IsAdmissible (fun n ↦ v (coeff n f)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp (hS ▸ EReal.bot_lt_coe s₀)).2
  have hinf : {n : ℕ | coeff n f ≠ 0}.Infinite := by
    intro hf
    rw [hoffmannMaxSlope_eq_top_of_finite_support hf0 hf] at hS
    exact EReal.coe_ne_top s₀ hS.symm
  have hsup : ⨆ i : finiteEdges (f.newtonPolygon v),
      (unitSlope (f.newtonPolygon v) i : EReal) = s₀ := by
    rw [← hoffmannMaxSlope_eq_iSup_unitSlope hf0 ha hinf, hS]
  have hle_s₀ : ∀ i ∈ finiteEdges (f.newtonPolygon v),
      unitSlope (f.newtonPolygon v) i ≤ s₀ := fun i hi ↦
    EReal.coe_le_coe_iff.mp (hsup ▸ le_iSup (fun j : finiteEdges (f.newtonPolygon v) ↦
      (unitSlope (f.newtonPolygon v) j : EReal)) ⟨i, hi⟩)
  have hex_eq : ∃ i₀ ∈ finiteEdges (f.newtonPolygon v),
      unitSlope (f.newtonPolygon v) i₀ = s₀ := by
    by_contra hlt
    push Not at hlt
    have hlt' : ∀ i ∈ finiteEdges (f.newtonPolygon v),
        unitSlope (f.newtonPolygon v) i < s₀ := fun i hi ↦
      lt_of_le_of_ne (hle_s₀ i hi) (hlt i hi)
    have hfin_vals : (unitSlope (f.newtonPolygon v) ''
        finiteEdges (f.newtonPolygon v)).Finite := by
      have himg : (fun r : ℝ ↦ (r : EReal)) ''
          (unitSlope (f.newtonPolygon v) '' finiteEdges (f.newtonPolygon v)) ⊆
          {t : EReal | t < (s₀ : EReal) ∧ f.hoffmannSlopeWidth v t ≠ 0} := by
        rintro _ ⟨r, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨EReal.coe_lt_coe_iff.mpr (hlt' i hi),
          (hoffmannSlopeWidth_coe_ne_zero_iff hf0 ha _).mpr ⟨i, hi, rfl⟩⟩
      exact (hfin.subset himg).of_finite_image (fun _ _ _ _ h ↦ EReal.coe_injective h)
    obtain ⟨i_ne, hi_ne⟩ := (infinite_finiteEdges_of_infinite_support hv ha hinf).nonempty
    obtain ⟨rmax, hrmax_mem, hrmax⟩ :=
      hfin_vals.toFinset.exists_max_image id (hfin_vals.toFinset_nonempty.mpr ⟨_, i_ne, hi_ne, rfl⟩)
    obtain ⟨i₁, hi₁, rfl⟩ := hfin_vals.mem_toFinset.mp hrmax_mem
    have hlt_s₀ := hlt' i₁ hi₁
    have hsup_le : ⨆ i : finiteEdges (f.newtonPolygon v),
        (unitSlope (f.newtonPolygon v) i : EReal) ≤ (unitSlope (f.newtonPolygon v) i₁ : EReal) :=
      iSup_le fun j ↦ EReal.coe_le_coe_iff.mpr
        (hrmax _ (hfin_vals.mem_toFinset.mpr ⟨j.val, j.property, rfl⟩))
    rw [hsup] at hsup_le
    exact (EReal.coe_lt_coe_iff.mpr hlt_s₀).not_ge hsup_le
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := hex_eq
  have hcv := isConvexSeq_newtonPolygon f v
  have hinf_a : {n : ℕ | v (coeff n f) ≠ ⊤}.Infinite := by
    rwa [← setOf_coeff_ne_zero_eq hv f]
  have hinf_np : {n : ℕ | f.newtonPolygon v n ≠ ⊤}.Infinite :=
    hinf_a.mono fun n hn ↦ ne_top_of_le_ne_top hn (newtonPolygon_le ha n)
  obtain ⟨d, hd⟩ := InfiniteSlopeData.exists_heights_eq_iff.mpr ⟨hcv, hinf_np⟩
  have hi₀_dom : d.start ≤ i₀ := by
    have := (mem_finiteEdges.mp hi₀).1
    rwa [← hd, d.heights_ne_top_iff] at this
  have hdom_ge : ∀ n : ℕ, i₀ ≤ n → f.newtonPolygon v n ≠ ⊤ := fun n hn ↦ by
    rw [← hd, d.heights_ne_top_iff]
    exact hi₀_dom.trans hn
  have hslope_ge : ∀ i : ℕ, i₀ ≤ i → unitSlope (f.newtonPolygon v) i = s₀ := by
    intro i hi
    have hie : i ∈ finiteEdges (f.newtonPolygon v) :=
      mem_finiteEdges.mpr ⟨hdom_ge i hi, hdom_ge (i + 1) (hi.trans (Nat.le_succ i))⟩
    exact le_antisymm (hle_s₀ i hie) (hi₀_eq ▸ hcv.monotoneOn hi₀ hie hi)
  set c := (f.newtonPolygon v i₀).untop₀ - s₀ * i₀
  have hc : IsSupportingLine (f.newtonPolygon v) s₀ c := by
    refine (hcv.isSupportingLine_iff_unitSlope (mem_finiteEdges.mp hi₀).1 s₀).mpr
      ⟨fun j hj hjf ↦ ?_, fun _ ↦ (hslope_ge i₀ le_rfl).ge⟩
    exact (hcv.monotoneOn (mem_finiteEdges.mpr ⟨hjf, hj ▸ (mem_finiteEdges.mp hi₀).1⟩)
      hi₀ (by omega)).trans_eq hi₀_eq
  have hsub : Set.Ici i₀ ⊆ supportingFace (f.newtonPolygon v) s₀ c := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.mp hn)
    induction m with
    | zero =>
      rw [Nat.add_zero, mem_supportingFace,
        ← WithTop.coe_untop₀_of_ne_top (hdom_ge i₀ le_rfl), WithTop.coe_eq_coe]
      dsimp [c]; ring
    | succ m ih =>
      have ihm := mem_supportingFace.mp (ih (Set.mem_Ici.mpr (Nat.le_add_right i₀ m)))
      have hne1 := hdom_ge (i₀ + m) (Nat.le_add_right i₀ m)
      have hne2 := hdom_ge (i₀ + (m + 1)) (Nat.le_add_right i₀ (m + 1))
      have hus := hslope_ge (i₀ + m) (Nat.le_add_right i₀ m)
      rw [unitSlope_def, show i₀ + m + 1 = i₀ + (m + 1) by ring] at hus
      rw [ihm, WithTop.untop₀_coe] at hus
      rw [mem_supportingFace, ← WithTop.coe_untop₀_of_ne_top hne2, WithTop.coe_eq_coe]
      push_cast at hus ⊢
      linarith
  exact ⟨ha, hinf, c, hc, (Set.Ici_infinite i₀).mono hsub⟩

private theorem singleton_face_gap (hv : ∀ x : K, v x = ⊤ → x = 0) {s₀ : ℝ}
    (hg0 : g ≠ 0) (hs₀_lt : (s₀ : EReal) < g.hoffmannMaxSlope v)
    (hw0 : g.hoffmannSlopeWidth v s₀ = 0) :
    ∃ (l' : ℕ) (d δ β : ℝ), 0 < δ ∧ 0 < β ∧
      v (coeff l' g) = ((d + s₀ * l' : ℝ) : WithTop ℝ) ∧
      (∀ q < l', ((d + δ + s₀ * q : ℝ) : WithTop ℝ) ≤ v (coeff q g)) ∧
      (∀ q, l' < q → ((d + δ / 2 + s₀ * q + β * (q - l') : ℝ) : WithTop ℝ) ≤
        v (coeff q g)) := by
  have hb : IsAdmissible (fun q ↦ v (coeff q g)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp ((EReal.bot_lt_coe s₀).trans hs₀_lt)).2
  obtain ⟨l', u', hface⟩ := exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope hv hg0 hs₀_lt
  have hu'l' : u' = l' := by
    have hwidth : ((u' - l' : ℕ) : ℕ∞) = 0 :=
      (hoffmannSlopeWidth_coe_eq_of_isFiniteFace hg0 hb hface).symm.trans hw0
    have hsub : u' - l' = 0 := by exact_mod_cast hwidth
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub) hface.left_le_right
  subst u'
  obtain ⟨d, hd_np, hdF⟩ := hface.exists_intercept
  have hd_b : IsSupportingLine (fun q ↦ v (coeff q g)) s₀ d :=
    isSupportingLine_iff_forall.mpr fun q ↦
      (isSupportingLine_iff_forall.mp hd_np q).trans (newtonPolygon_le hb q)
  have hl'_np : IsLeast (supportingFace (g.newtonPolygon v) s₀ d) l' := by
    rw [hdF, Set.Icc_self]
    exact isLeast_singleton
  have hl'_b : IsLeast (supportingFace (fun q ↦ v (coeff q g)) s₀ d) l' := by
    have hLCE := isLowerConvexEnvelope_newtonPolygon hb
    exact (hLCE.isLeast_supportingFace_iff hd_b).mp hl'_np
  have hbl' : v (coeff l' g) = ((d + s₀ * l' : ℝ) : WithTop ℝ) :=
    mem_supportingFace.mp hl'_b.1
  have hstrict : ∀ q ≠ l', ((d + s₀ * q : ℝ) : WithTop ℝ) < v (coeff q g) := by
    intro q hql'
    refine (isSupportingLine_iff_forall.mp hd_b q).lt_of_ne fun heq ↦ hql' ?_
    have hqF : q ∈ supportingFace (g.newtonPolygon v) s₀ d := by
      have hLCE := isLowerConvexEnvelope_newtonPolygon hb
      exact hLCE.supportingFace_subset hd_b (mem_supportingFace.mpr heq.symm)
    rw [hdF, Set.Icc_self, Set.mem_singleton_iff] at hqF
    exact hqF
  have htail : ∃ τ d₁ : ℝ, s₀ < τ ∧
      ∀ q : ℕ, ((d₁ + τ * q : ℝ) : WithTop ℝ) ≤ v (coeff q g) := by
    by_cases hfin : {q : ℕ | coeff q g ≠ 0}.Finite
    · have hfin_b : {q : ℕ | v (coeff q g) ≠ ⊤}.Finite := by
        rwa [← setOf_coeff_ne_zero_eq hv g]
      obtain ⟨d₁, hd₁⟩ := supportingValue_ne_bot_iff.mp
        (supportingValue_ne_bot_of_finite hfin_b (s₀ + 1))
      exact ⟨s₀ + 1, d₁, by linarith, hd₁⟩
    · have hinf : {q : ℕ | coeff q g ≠ 0}.Infinite := hfin
      rw [hoffmannMaxSlope_eq_linearGrowthInf hv hg0 hb hinf] at hs₀_lt
      obtain ⟨τ, hs₀τ, hτ_lt⟩ := EReal.exists_between_coe_real hs₀_lt
      obtain ⟨d₁, hd₁⟩ := exists_affine_le_of_lt_linearGrowthInf hτ_lt
      exact ⟨τ, d₁, EReal.coe_lt_coe_iff.mp hs₀τ, hd₁⟩
  obtain ⟨τ, d₁, hs₀τ, hd₁⟩ := htail
  let Q : ℕ := l' + 1 + Nat.ceil ((d + 1 - d₁) / ((τ - s₀) / 2))
  have hQ_bound : ∀ q : ℕ, Q ≤ q →
      ((d + 1 + s₀ * q + ((τ - s₀) / 2) * (q - l') : ℝ) : WithTop ℝ) ≤ v (coeff q g) := by
    intro q hQq
    refine le_trans ?_ (hd₁ q)
    rw [WithTop.coe_le_coe]
    have hhalf_pos : 0 < (τ - s₀) / 2 := by linarith
    have h1 : (d + 1 - d₁) / ((τ - s₀) / 2) ≤ Q := by
      have hceil : (d + 1 - d₁) / ((τ - s₀) / 2) ≤
          Nat.ceil ((d + 1 - d₁) / ((τ - s₀) / 2)) := Nat.le_ceil _
      have hQ' : (Nat.ceil ((d + 1 - d₁) / ((τ - s₀) / 2)) : ℝ) ≤ Q := by
        exact_mod_cast (by omega : Nat.ceil ((d + 1 - d₁) / ((τ - s₀) / 2)) ≤ Q)
      exact hceil.trans hQ'
    have hq_ge : (Q : ℝ) ≤ q := by exact_mod_cast hQq
    have h2 : d + 1 - d₁ ≤ ((τ - s₀) / 2) * q := by
      rw [div_le_iff₀ hhalf_pos, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hq_ge hhalf_pos.le)
    have h3 : ((τ - s₀) / 2) * ((q : ℝ) - l') ≤ ((τ - s₀) / 2) * q := by
      have : (0 : ℝ) ≤ l' := Nat.cast_nonneg l'
      nlinarith
    linarith
  let S_lt := (Finset.range Q).filter (fun q ↦ q ≠ l' ∧ v (coeff q g) ≠ ⊤)
  let gapFn : ℕ → ℝ := fun q ↦ (v (coeff q g)).untop₀ - (d + s₀ * q)
  let δ : ℝ := if hne : S_lt.Nonempty then min 1 (S_lt.inf' hne gapFn) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun q hq ↦ ?_)
      obtain ⟨_, hql', hqt⟩ := Finset.mem_filter.mp hq
      have hs := hstrict q hql'
      rw [← WithTop.coe_untop₀_of_ne_top hqt, WithTop.coe_lt_coe] at hs
      dsimp [gapFn]; linarith
    · exact zero_lt_one
  have hδ_all : ∀ q ≠ l', ((d + δ + s₀ * q : ℝ) : WithTop ℝ) ≤ v (coeff q g) := by
    intro q hql'
    by_cases hQq : Q ≤ q
    · refine le_trans ?_ (hQ_bound q hQq)
      rw [WithTop.coe_le_coe]
      have hδ1 : δ ≤ 1 := by
        dsimp [δ]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      have hql'pos : (0 : ℝ) ≤ (q : ℝ) - l' := by
        have : (l' : ℝ) ≤ q := by exact_mod_cast (by omega : l' ≤ q)
        linarith
      have : 0 ≤ ((τ - s₀) / 2) * ((q : ℝ) - l') :=
        mul_nonneg (by linarith) hql'pos
      linarith
    · by_cases hqt : v (coeff q g) = ⊤
      · simp [hqt]
      have hmem : q ∈ S_lt := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_of_not_le hQq), hql', hqt⟩
      have hne : S_lt.Nonempty := ⟨q, hmem⟩
      have hinf_le : S_lt.inf' hne gapFn ≤ gapFn q := Finset.inf'_le gapFn hmem
      have hδ_le_gap : δ ≤ gapFn q := by
        dsimp [δ]
        rw [dite_eq_left hne]
        exact (min_le_right _ _).trans hinf_le
      rw [← WithTop.coe_untop₀_of_ne_top hqt, WithTop.coe_le_coe]
      dsimp [gapFn] at hδ_le_gap
      linarith
  let β : ℝ := min ((τ - s₀) / 2) (δ / (2 * Q + 2))
  have hβ_pos : 0 < β :=
    lt_min (by linarith) (div_pos hδ_pos (by positivity))
  refine ⟨l', d, δ, β, hδ_pos, hβ_pos, hbl', fun q hq ↦ hδ_all q (Nat.ne_of_lt hq),
    fun q hq ↦ ?_⟩
  by_cases hQq : Q ≤ q
  · refine le_trans ?_ (hQ_bound q hQq)
    rw [WithTop.coe_le_coe]
    have hδ1 : δ ≤ 1 := by
      dsimp [δ]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hql'pos : (0 : ℝ) ≤ (q : ℝ) - l' := by
      have : (l' : ℝ) ≤ q := by exact_mod_cast hq.le
      linarith
    have hβ1 : β ≤ (τ - s₀) / 2 := min_le_left _ _
    have hmul : β * ((q : ℝ) - l') ≤ ((τ - s₀) / 2) * ((q : ℝ) - l') :=
      mul_le_mul_of_nonneg_right hβ1 hql'pos
    linarith
  · refine le_trans ?_ (hδ_all q (Nat.ne_of_gt hq))
    rw [WithTop.coe_le_coe]
    have hq_lt : (q : ℝ) < Q := by exact_mod_cast Nat.lt_of_not_le hQq
    have hql'pos : (0 : ℝ) ≤ (q : ℝ) - l' := by
      have : (l' : ℝ) ≤ q := by exact_mod_cast hq.le
      linarith
    have hql'_le_Q : (q : ℝ) - l' ≤ Q := by
      have : (0 : ℝ) ≤ l' := Nat.cast_nonneg l'
      linarith
    have hβ2 : β ≤ δ / (2 * Q + 2) := min_le_right _ _
    have hβ_mul : β * ((q : ℝ) - l') ≤ δ / (2 * Q + 2) * Q := by
      calc β * ((q : ℝ) - l') ≤ (δ / (2 * Q + 2)) * ((q : ℝ) - l') :=
            mul_le_mul_of_nonneg_right hβ2 hql'pos
        _ ≤ (δ / (2 * Q + 2)) * Q :=
            mul_le_mul_of_nonneg_left hql'_le_Q (div_pos hδ_pos (by positivity)).le
    have hQ_div : δ / (2 * Q + 2) * Q ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hδ_pos]
    linarith

private theorem exists_gt_addVal_mul_lt {s₀ c d δ β ε : ℝ} {l' : ℕ}
    (hδ : 0 < δ) (hβ : 0 < β) (hε : 0 < ε)
    (ha_line : ∀ p : ℕ, ((c + s₀ * p : ℝ) : WithTop ℝ) ≤ v (coeff p f))
    (hlg : linearGrowthInf (fun p ↦ (v (coeff p f)).toEReal) ≤ (s₀ : EReal))
    (hb_eq : v (coeff l' g) = ((d + s₀ * l' : ℝ) : WithTop ℝ))
    (hb_lt : ∀ q < l', ((d + δ + s₀ * q : ℝ) : WithTop ℝ) ≤ v (coeff q g))
    (hb_gt : ∀ q, l' < q → ((d + δ / 2 + s₀ * q + β * (q - l') : ℝ) : WithTop ℝ) ≤
      v (coeff q g))
    (K : ℕ) :
    ∃ n > K, v (coeff n (f * g)) < ((c + d + (s₀ + ε) * n : ℝ) : WithTop ℝ) := by
  let α : ℝ := min β (min (ε / 2) (δ / (2 * l' + 2)))
  have hα_pos : 0 < α := lt_min hβ (lt_min (by linarith) (div_pos hδ (by positivity)))
  have hα_le_β : α ≤ β := min_le_left _ _
  have hα_le_ε : α ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_l' : α * l' ≤ δ / 2 := by
    have h1 : α ≤ δ / (2 * l' + 2) := (min_le_right _ _).trans (min_le_right _ _)
    calc α * l' ≤ (δ / (2 * l' + 2)) * l' :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg l')
      _ ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hδ, show (0 : ℝ) ≤ l' by positivity]
  let r : ℕ → WithTop ℝ := fun p ↦ (v (coeff p f)).map (· - (c + s₀ * p))
  let z : ℕ → WithTop ℝ := fun p ↦ (v (coeff p f)).map (· - (c + (s₀ + α) * p))
  have hr_nonneg : ∀ p : ℕ, 0 ≤ r p := by
    intro p
    by_cases hpt : v (coeff p f) = ⊤
    · simp [r, hpt]
    have hline := ha_line p
    dsimp [r]
    rw [← WithTop.coe_untop₀_of_ne_top hpt, WithTop.coe_le_coe] at hline
    rw [← WithTop.coe_zero, ← WithTop.coe_untop₀_of_ne_top hpt, WithTop.map_coe,
      WithTop.coe_le_coe]
    linarith
  let M_K : ℝ := -1 + Finset.inf' (Finset.range (K + 1)) Finset.nonempty_range_add_one
    (fun p ↦ (z p).untopD 0)
  have hM_lt : ∀ p ≤ K, (M_K : WithTop ℝ) < z p := by
    intro p hpK
    have hmem : p ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpK)
    have hinf : Finset.inf' (Finset.range (K + 1)) Finset.nonempty_range_add_one
        (fun q ↦ (z q).untopD 0) ≤ (z p).untopD 0 := Finset.inf'_le _ hmem
    by_cases hzp : z p = ⊤
    · simp [hzp, WithTop.coe_lt_top]
    · rw [← WithTop.coe_untop₀_of_ne_top hzp, WithTop.coe_lt_coe]
      have hun : (z p).untopD 0 = (z p).untop₀ := by
        rw [← WithTop.coe_untop₀_of_ne_top hzp, WithTop.untopD_coe, WithTop.untop₀_coe]
      linarith
  let M₀ : ℝ := min (-1) M_K
  have hN : ∃ N : ℕ, v (coeff N f) < ((c + M₀ + (s₀ + α) * N : ℝ) : WithTop ℝ) := by
    by_contra h
    push Not at h
    have hlin : ∀ n : ℕ, (((c + M₀) + (s₀ + α) * n : ℝ) : WithTop ℝ) ≤ v (coeff n f) :=
      fun n ↦ by simpa [add_assoc] using h n
    have hle := (le_linearGrowthInf_of_affine_le hlin).trans hlg
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  obtain ⟨N, hN⟩ := hN
  have hzN : z N < (M₀ : WithTop ℝ) := by
    have hNt : v (coeff N f) ≠ ⊤ := ne_top_of_lt hN
    dsimp [z]
    rw [← WithTop.coe_untop₀_of_ne_top hNt, WithTop.map_coe, WithTop.coe_lt_coe]
    rw [← WithTop.coe_untop₀_of_ne_top hNt, WithTop.coe_lt_coe] at hN
    linarith
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (Finset.range (N + 1)) z
    Finset.nonempty_range_add_one
  have hi₀_N : z i₀ ≤ z N := hi₀_min N (Finset.mem_range.mpr (Nat.lt_succ_self N))
  have hi₀_lt_M : z i₀ < (M₀ : WithTop ℝ) := hi₀_N.trans_lt hzN
  have hi₀_K : K < i₀ := by
    by_contra hle
    have h1 := hi₀_lt_M.trans_le (WithTop.coe_le_coe.mpr (min_le_right (-1) M_K))
    exact (hM_lt i₀ (not_lt.mp hle)).not_ge h1.le
  have hi₀_neg : z i₀ < 0 := hi₀_lt_M.trans_le (WithTop.coe_le_coe.mpr
    ((min_le_left (-1) M_K).trans (by norm_num)))
  have hstep : ∀ k : ℕ, ∀ i : ℕ, K < i → (∀ p ≤ i, z i ≤ z p) → z i < 0 →
      (r i).untop₀ < ((k + 1 : ℕ) : ℝ) * (δ / 2) →
      ∃ p₀ > K, v (coeff p₀ f) ≠ ⊤ ∧ (r p₀).untop₀ < α * p₀ ∧
        (∀ p < p₀, z p₀ ≤ z p) ∧
        (∀ s : ℕ, 1 ≤ s → s ≤ l' →
          ((r p₀).untop₀ : WithTop ℝ) < r (p₀ + s) + (δ : WithTop ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro i hiK hmin hzi hri_lt
      have hit : v (coeff i f) ≠ ⊤ := by
        intro ht
        simp [z, ht] at hzi
      have hri_lt' : (r i).untop₀ < δ / 2 := by simpa using hri_lt
      have hri_α : (r i).untop₀ < α * i := by
        dsimp [r, z] at hzi ⊢
        rw [← WithTop.coe_zero, ← WithTop.coe_untop₀_of_ne_top hit, WithTop.map_coe,
          WithTop.coe_lt_coe] at hzi
        rw [← WithTop.coe_untop₀_of_ne_top hit, WithTop.map_coe, WithTop.untop₀_coe]
        linarith
      refine ⟨i, hiK, hit, hri_α, fun p hp ↦ hmin p hp.le, fun s hs1 hsl' ↦ ?_⟩
      have hr0 := hr_nonneg (i + s)
      by_cases hst : v (coeff (i + s) f) = ⊤
      · simp [r, hst]
      · dsimp [r] at hr0 hri_lt' ⊢
        rw [← WithTop.coe_zero, ← WithTop.coe_untop₀_of_ne_top hst, WithTop.map_coe,
          WithTop.coe_le_coe] at hr0
        rw [← WithTop.coe_untop₀_of_ne_top hit, WithTop.map_coe, WithTop.untop₀_coe] at hri_lt'
        rw [← WithTop.coe_untop₀_of_ne_top hit, ← WithTop.coe_untop₀_of_ne_top hst,
          WithTop.map_coe, WithTop.map_coe, WithTop.untop₀_coe, ← WithTop.coe_add,
          WithTop.coe_lt_coe]
        linarith
    | succ k ih =>
      intro i hiK hmin hzi hri_lt
      have hit : v (coeff i f) ≠ ⊤ := by
        intro ht
        simp [z, ht] at hzi
      by_cases hwin : ∀ s : ℕ, 1 ≤ s → s ≤ l' →
          ((r i).untop₀ : WithTop ℝ) < r (i + s) + (δ : WithTop ℝ)
      · have hri_α : (r i).untop₀ < α * i := by
          dsimp [r, z] at hzi ⊢
          rw [← WithTop.coe_zero, ← WithTop.coe_untop₀_of_ne_top hit, WithTop.map_coe,
            WithTop.coe_lt_coe] at hzi
          rw [← WithTop.coe_untop₀_of_ne_top hit, WithTop.map_coe, WithTop.untop₀_coe]
          linarith
        exact ⟨i, hiK, hit, hri_α, fun p hp ↦ hmin p hp.le, hwin⟩
      · push Not at hwin
        obtain ⟨s, hs1, hsl', hdrop⟩ := hwin
        have hst : v (coeff (i + s) f) ≠ ⊤ := by
          intro htop
          simp [r, htop] at hdrop
        obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := Finset.exists_min_image (Finset.range (i + l' + 1)) z
          Finset.nonempty_range_add_one
        have his_mem : i + s ∈ Finset.range (i + l' + 1) :=
          Finset.mem_range.mpr (by omega)
        have hm₁_zis : z m₁ ≤ z (i + s) := hm₁_min (i + s) his_mem
        have hz_i_t : z i ≠ ⊤ := ne_top_of_lt hzi
        have hzis_lt : z (i + s) + (δ : WithTop ℝ) ≤ ((z i).untop₀ : WithTop ℝ) := by
          dsimp [r, z] at hdrop ⊢
          rw [← WithTop.coe_untop₀_of_ne_top hit, ← WithTop.coe_untop₀_of_ne_top hst,
            WithTop.map_coe, WithTop.map_coe, WithTop.untop₀_coe, ← WithTop.coe_add,
            WithTop.coe_le_coe] at hdrop
          rw [← WithTop.coe_untop₀_of_ne_top hit, ← WithTop.coe_untop₀_of_ne_top hst,
            WithTop.map_coe, WithTop.map_coe, WithTop.untop₀_coe, ← WithTop.coe_add,
            WithTop.coe_le_coe]
          have hcast_is : ((i + s : ℕ) : ℝ) = i + s := by push_cast; ring
          rw [hcast_is] at hdrop ⊢
          have hs_pos : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          nlinarith
        have hzm₁_lt_zi : z m₁ < z i := by
          have hm₁_sum : z m₁ + (δ : WithTop ℝ) ≤ ((z i).untop₀ : WithTop ℝ) :=
            (add_le_add hm₁_zis le_rfl).trans hzis_lt
          have hzi_sum : ((z i).untop₀ : WithTop ℝ) < z i + (δ : WithTop ℝ) := by
            conv_rhs => rw [← WithTop.coe_untop₀_of_ne_top hz_i_t]
            rw [← WithTop.coe_add, WithTop.coe_lt_coe]
            linarith
          have htot := hm₁_sum.trans_lt hzi_sum
          by_cases hm₁zt : z m₁ = ⊤
          · simp [hm₁zt] at htot
          · rw [← WithTop.coe_untop₀_of_ne_top hm₁zt, ← WithTop.coe_untop₀_of_ne_top hz_i_t]
              at htot ⊢
            rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at htot
            rw [WithTop.coe_lt_coe]
            linarith
        have hm₁_le : m₁ ≤ i + l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁_mem)
        have hm₁_K : K < m₁ := by
          by_contra hm₁_le_i
          have hm₁_gt : i < m₁ := by
            by_contra hmi
            exact hzm₁_lt_zi.not_ge (hmin m₁ (not_lt.mp hmi))
          omega
        have hm₁_min_le : ∀ p ≤ m₁, z m₁ ≤ z p := fun p hpm₁ ↦
          hm₁_min p (Finset.mem_range.mpr (by omega))
        have hzm₁_neg : z m₁ < 0 := hzm₁_lt_zi.trans hzi
        have hm₁t : v (coeff m₁ f) ≠ ⊤ := by
          intro ht
          simp [z, ht] at hzm₁_neg
        have hr_m₁ : (r m₁).untop₀ < ((k + 1 : ℕ) : ℝ) * (δ / 2) := by
          have hm₁_val : z m₁ + (δ : WithTop ℝ) ≤ ((z i).untop₀ : WithTop ℝ) :=
            (add_le_add hm₁_zis le_rfl).trans hzis_lt
          dsimp [r, z] at hm₁_val hri_lt ⊢
          rw [← WithTop.coe_untop₀_of_ne_top hm₁t, ← WithTop.coe_untop₀_of_ne_top hit,
            WithTop.map_coe, WithTop.map_coe, WithTop.untop₀_coe, ← WithTop.coe_add,
            WithTop.coe_le_coe] at hm₁_val
          rw [← WithTop.coe_untop₀_of_ne_top hit, WithTop.map_coe, WithTop.untop₀_coe]
            at hri_lt
          rw [← WithTop.coe_untop₀_of_ne_top hm₁t, WithTop.map_coe, WithTop.untop₀_coe]
          have hm₁_cast : (m₁ : ℝ) ≤ (i : ℝ) + l' := by exact_mod_cast hm₁_le
          have hsucc : (((k + 1 + 1 : ℕ) : ℝ) * (δ / 2)) =
              ((k + 1 : ℕ) : ℝ) * (δ / 2) + δ / 2 := by
            push_cast; ring
          rw [hsucc] at hri_lt
          nlinarith
        exact ih m₁ hm₁_K hm₁_min_le hzm₁_neg hr_m₁
  have hi₀_min_le : ∀ p ≤ i₀, z i₀ ≤ z p := fun p hp ↦ by
    have hi₀_le_N : i₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    exact hi₀_min p (Finset.mem_range.mpr (by omega))
  have hi₀_t : v (coeff i₀ f) ≠ ⊤ := by
    intro ht; simp [z, ht] at hi₀_neg
  let k₀ : ℕ := Nat.ceil ((r i₀).untop₀ / (δ / 2))
  have hk₀_lt : (r i₀).untop₀ < ((k₀ + 1 : ℕ) : ℝ) * (δ / 2) := by
    have hceil : (r i₀).untop₀ / (δ / 2) ≤ k₀ := Nat.le_ceil _
    have hlt : (r i₀).untop₀ / (δ / 2) < (k₀ + 1 : ℕ) := by
      push_cast; linarith
    rwa [div_lt_iff₀ (by linarith)] at hlt
  obtain ⟨p₀, hp₀K, hp₀t, hp₀r, hp₀_min, hp₀_win⟩ :=
    hstep k₀ i₀ hi₀_K hi₀_min_le hi₀_neg hk₀_lt
  have hbl't : v (coeff l' g) ≠ ⊤ := by rw [hb_eq]; exact WithTop.coe_ne_top
  have hmul_val : v (coeff (p₀ + l') (f * g)) = v (coeff p₀ f) + v (coeff l' g) := by
    refine addValuation_coeff_mul_eq_add_of_strict hp₀t hbl't fun p q hpq hp ↦ ?_
    by_cases hpt : v (coeff p f) = ⊤
    · simp [hpt, hp₀t, hbl't, lt_top_iff_ne_top]
    by_cases hqt : v (coeff q g) = ⊤
    · simp [hqt, hp₀t, hbl't, lt_top_iff_ne_top]
    rw [← WithTop.coe_untop₀_of_ne_top hp₀t, ← WithTop.coe_untop₀_of_ne_top hbl't,
      ← WithTop.coe_untop₀_of_ne_top hpt, ← WithTop.coe_untop₀_of_ne_top hqt,
      ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
    have hb_l'_real : (v (coeff l' g)).untop₀ = d + s₀ * l' := by
      rw [hb_eq, WithTop.untop₀_coe]
    rcases lt_or_gt_of_ne hp with hp | hp
    · have hql' : l' < q := by omega
      have hzp := hp₀_min p hp
      have hqg := hb_gt q hql'
      rw [← WithTop.coe_untop₀_of_ne_top hqt, WithTop.coe_le_coe] at hqg
      dsimp [z] at hzp
      rw [← WithTop.coe_untop₀_of_ne_top hp₀t, ← WithTop.coe_untop₀_of_ne_top hpt,
        WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe] at hzp
      have hcast : (p : ℝ) + q = p₀ + l' := by exact_mod_cast hpq
      have hsub : (p₀ : ℝ) - p = q - l' := by linarith
      have hpos : (0 : ℝ) < q - l' := by
        have : (l' : ℝ) < q := by exact_mod_cast hql'
        linarith
      have hβα : α * ((q : ℝ) - l') ≤ β * ((q : ℝ) - l') :=
        mul_le_mul_of_nonneg_right hα_le_β hpos.le
      have hα_split : α * ((q : ℝ) - l') = α * p₀ - α * p := by
        linear_combination -α * hsub
      have hβ_split : β * ((q : ℝ) - l') = β * q - β * l' := by ring
      have hs₀_cast : s₀ * p + s₀ * q = s₀ * p₀ + s₀ * l' := by
        linear_combination s₀ * hcast
      linarith
    · have hql' : q < l' := by omega
      have hs1 : 1 ≤ p - p₀ := by omega
      have hsl' : p - p₀ ≤ l' := by omega
      have hps : p = p₀ + (p - p₀) := by omega
      have hwin := hp₀_win (p - p₀) hs1 hsl'
      rw [← hps] at hwin
      have hqg := hb_lt q hql'
      rw [← WithTop.coe_untop₀_of_ne_top hqt, WithTop.coe_le_coe] at hqg
      dsimp [r] at hwin
      rw [← WithTop.coe_untop₀_of_ne_top hp₀t, ← WithTop.coe_untop₀_of_ne_top hpt,
        WithTop.map_coe, WithTop.map_coe, WithTop.untop₀_coe, ← WithTop.coe_add,
        WithTop.coe_lt_coe] at hwin
      have hcast : (p : ℝ) + q = p₀ + l' := by exact_mod_cast hpq
      have hs₀_cast : s₀ * p + s₀ * q = s₀ * p₀ + s₀ * l' := by
        linear_combination s₀ * hcast
      linarith
  refine ⟨p₀ + l', by omega, ?_⟩
  rw [hmul_val, hb_eq, ← WithTop.coe_untop₀_of_ne_top hp₀t, ← WithTop.coe_add,
    WithTop.coe_lt_coe]
  dsimp [r] at hp₀r
  rw [← WithTop.coe_untop₀_of_ne_top hp₀t, WithTop.map_coe, WithTop.untop₀_coe] at hp₀r
  have hpos_n : (0 : ℝ) < (p₀ + l' : ℕ) := by
    have : 0 < p₀ + l' := by omega
    exact_mod_cast this
  have hcast : ((p₀ + l' : ℕ) : ℝ) = p₀ + l' := by push_cast; ring
  rw [hcast] at hpos_n ⊢
  have h2 : α * p₀ ≤ (ε / 2) * (p₀ + l') := by
    have h2a : α * p₀ ≤ (ε / 2) * p₀ := mul_le_mul_of_nonneg_right hα_le_ε (Nat.cast_nonneg p₀)
    have h2b : (0 : ℝ) ≤ (ε / 2) * l' := mul_nonneg (by linarith) (Nat.cast_nonneg l')
    linarith
  have h3 : (ε / 2) * (p₀ + l') < ε * (p₀ + l') := by nlinarith
  linarith

/-- **Hoffmann's Product Theorem, part (iii).** Suppose `f, g ≠ 0`, `S(f) ≤ S(g)`,
`f*(t) + g*(t) ≠ 0` holds for only finitely many `t < S(f)`, and whenever `S(f) < ⊤` and
`f*(S(f)) ≠ 0` we have `g*(S(f)) = 0`. Then `(f * g)*(S(f)) = ⊤` and `(f * g)*(t) = 0` for all
`t > S(f)`. -/
theorem hoffmannSlopeWidth_mul_of_finite (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hS : f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v)
    (hfin : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Finite)
    (hguard : f.hoffmannMaxSlope v < ⊤ →
      f.hoffmannSlopeWidth v (f.hoffmannMaxSlope v) ≠ 0 →
      g.hoffmannSlopeWidth v (f.hoffmannMaxSlope v) = 0) :
    (f * g).hoffmannSlopeWidth v (f.hoffmannMaxSlope v) = ⊤ ∧
      ∀ t : EReal, f.hoffmannMaxSlope v < t → (f * g).hoffmannSlopeWidth v t = 0 := by
  have hfg0 : f * g ≠ 0 := series_mul_ne_zero hv hf0 hg0
  rcases eq_or_ne (f.hoffmannMaxSlope v) ⊥ with hbot | hnbot
  · rw [hbot]
    have hna : ¬ IsAdmissible (fun n ↦ v (coeff n f)) := by
      intro ha
      exact ((bot_lt_hoffmannMaxSlope_iff hv).mpr ⟨hf0, ha⟩).ne' hbot
    have hf_bot : f.hoffmannSlopeWidth v ⊥ = ⊤ :=
      hoffmannSlopeWidth_bot_eq_top_of_not_isAdmissible hf0 hna
    have hg_bot : g.hoffmannSlopeWidth v ⊥ = 0 :=
      hbot ▸ hguard (hbot ▸ bot_lt_top) (hbot ▸ hf_bot ▸ ENat.top_ne_zero)
    have hb : IsAdmissible (fun n ↦ v (coeff n g)) := by
      by_contra hnb
      rw [hoffmannSlopeWidth_bot_eq_top_of_not_isAdmissible hg0 hnb] at hg_bot
      exact ENat.top_ne_zero hg_bot
    have hna_fg := not_isAdmissible_mul_of_not_isAdmissible_of_isAdmissible hv hg0 hna hb
    refine ⟨hoffmannSlopeWidth_bot_eq_top_of_not_isAdmissible hfg0 hna_fg, fun t ht ↦ ?_⟩
    rcases eq_or_ne t ⊥ with rfl | ht_bot
    · exact (lt_irrefl _ ht).elim
    rcases eq_or_ne t ⊤ with rfl | ht_top
    · have hinf_fg : {n : ℕ | coeff n (f * g) ≠ 0}.Infinite := by
        intro hfin_fg
        have hfin_v : {n : ℕ | v (coeff n (f * g)) ≠ ⊤}.Finite := by
          rwa [← setOf_coeff_ne_zero_eq hv (f * g)]
        exact hna_fg (isAdmissible_iff_exists_supportingValue_ne_bot.mpr
          ⟨0, supportingValue_ne_bot_of_finite hfin_v 0⟩)
      exact hoffmannSlopeWidth_top_eq_zero_of_infinite hinf_fg
    · rw [← EReal.coe_toReal ht_top ht_bot]
      exact hoffmannSlopeWidth_coe_eq_zero_of_not_isAdmissible hna_fg _
  rcases eq_or_ne (f.hoffmannMaxSlope v) ⊤ with htop | hntop
  · rw [htop]
    have ha : IsAdmissible (fun n ↦ v (coeff n f)) :=
      ((bot_lt_hoffmannMaxSlope_iff hv).mp (bot_lt_iff_ne_bot.mpr hnbot)).2
    have hSg : g.hoffmannMaxSlope v = ⊤ := top_le_iff.mp (htop ▸ hS)
    have hb : IsAdmissible (fun n ↦ v (coeff n g)) :=
      ((bot_lt_hoffmannMaxSlope_iff hv).mp (hSg ▸ bot_lt_top)).2
    have hfin_f_real : {r : ℝ | f.hoffmannSlopeWidth v r ≠ 0}.Finite := by
      have himg : (fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | f.hoffmannSlopeWidth v r ≠ 0} ⊆
          {t : EReal | t < ⊤ ∧ f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0} := by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨EReal.coe_lt_top r, by simp [Set.mem_ofPred_eq.mp hr]⟩
      exact ((htop ▸ hfin).subset himg).of_finite_image (fun _ _ _ _ h ↦ EReal.coe_injective h)
    have hfin_g_real : {r : ℝ | g.hoffmannSlopeWidth v r ≠ 0}.Finite := by
      have himg : (fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | g.hoffmannSlopeWidth v r ≠ 0} ⊆
          {t : EReal | t < ⊤ ∧ f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0} := by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨EReal.coe_lt_top r, by simp [Set.mem_ofPred_eq.mp hr]⟩
      exact ((htop ▸ hfin).subset himg).of_finite_image (fun _ _ _ _ h ↦ EReal.coe_injective h)
    have hfin_f := finite_support_of_maxSlope_eq_top_of_finite_lt hv hf0 ha htop hfin_f_real
    have hfin_g := finite_support_of_maxSlope_eq_top_of_finite_lt hv hg0 hb hSg hfin_g_real
    obtain ⟨Mf, hMf⟩ := hfin_f.bddAbove
    obtain ⟨Mg, hMg⟩ := hfin_g.bddAbove
    have hfin_fg : {n : ℕ | coeff n (f * g) ≠ 0}.Finite := by
      refine (Set.finite_Iic (Mf + Mg)).subset fun n hn ↦ Set.mem_Iic.mpr ?_
      by_contra hgt
      have hlt : Mf + Mg < n := lt_of_not_ge hgt
      apply hn
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hpq := Finset.mem_antidiagonal.mp hx
      by_cases hpf : Mf < x.1
      · have : coeff x.1 f = 0 := by
          by_contra hne
          exact hpf.not_ge (hMf hne)
        simp [this]
      · have hqg : Mg < x.2 := by omega
        have : coeff x.2 g = 0 := by
          by_contra hne
          exact hqg.not_ge (hMg hne)
        simp [this]
    exact ⟨hoffmannSlopeWidth_top_eq_top_of_finite hfg0 hfin_fg,
      fun t ht ↦ absurd ht (not_lt_of_ge le_top)⟩
  · have hs₀_eq : ((f.hoffmannMaxSlope v).toReal : EReal) = f.hoffmannMaxSlope v :=
      EReal.coe_toReal hntop hnbot
    set s₀ : ℝ := (f.hoffmannMaxSlope v).toReal
    rw [← hs₀_eq]
    have hfin_f : {t : EReal | t < (s₀ : EReal) ∧ f.hoffmannSlopeWidth v t ≠ 0}.Finite := by
      refine hfin.subset fun t ht ↦ ?_
      rw [← hs₀_eq]
      exact ⟨ht.1, by simp [ht.2]⟩
    obtain ⟨ha, hinf_f, c, hc_np, hinf_face_f⟩ :=
      infinite_supportingFace_at_maxSlope hv hf0 hs₀_eq.symm hfin_f
    have hfw_s₀ : f.hoffmannSlopeWidth v s₀ = ⊤ :=
      hoffmannSlopeWidth_coe_eq_top_of_infinite hf0 ha hc_np hinf_face_f
    have hgw_s₀ : g.hoffmannSlopeWidth v s₀ = 0 :=
      hs₀_eq.symm ▸ hguard (hs₀_eq ▸ EReal.coe_lt_top s₀) (hs₀_eq ▸ hfw_s₀ ▸ ENat.top_ne_zero)
    have hs₀_lt_Sg : (s₀ : EReal) < g.hoffmannMaxSlope v := by
      have hle : (s₀ : EReal) ≤ g.hoffmannMaxSlope v := hs₀_eq.symm ▸ hS
      refine lt_of_le_of_ne hle fun hSg_eq ↦ ?_
      have hfin_g : {t : EReal | t < (s₀ : EReal) ∧ g.hoffmannSlopeWidth v t ≠ 0}.Finite := by
        refine hfin.subset fun t ht ↦ ?_
        rw [← hs₀_eq]
        exact ⟨ht.1, by simp [ht.2]⟩
      obtain ⟨hb, _, d', hd'_np, hinf_face_g⟩ :=
        infinite_supportingFace_at_maxSlope hv hg0 hSg_eq.symm hfin_g
      rw [hoffmannSlopeWidth_coe_eq_top_of_infinite hg0 hb hd'_np hinf_face_g] at hgw_s₀
      exact ENat.top_ne_zero hgw_s₀
    obtain ⟨l', d, δ, β, hδ, hβ, hb_eq, hb_lt, hb_gt⟩ :=
      singleton_face_gap hv hg0 hs₀_lt_Sg hgw_s₀
    have ha_line : ∀ p : ℕ, ((c + s₀ * p : ℝ) : WithTop ℝ) ≤ v (coeff p f) :=
      fun p ↦ (isSupportingLine_iff_forall.mp hc_np p).trans (newtonPolygon_le ha p)
    have hlg_f : linearGrowthInf (fun p ↦ (v (coeff p f)).toEReal) ≤ (s₀ : EReal) := by
      rw [← hoffmannMaxSlope_eq_linearGrowthInf hv hf0 ha hinf_f, ← hs₀_eq]
    have hfg_supp_inf : {n : ℕ | coeff n (f * g) ≠ 0}.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro K
      obtain ⟨n, hnK, hn_lt⟩ := exists_gt_addVal_mul_lt hδ hβ zero_lt_one ha_line hlg_f
        hb_eq hb_lt hb_gt K
      refine ⟨n, fun h0 ↦ ?_, hnK⟩
      rw [h0, v.map_zero] at hn_lt
      exact not_lt_of_ge le_top hn_lt
    have hbot_g : ⊥ < g.hoffmannMaxSlope v := (EReal.bot_lt_coe s₀).trans hs₀_lt_Sg
    have hb : IsAdmissible (fun n ↦ v (coeff n g)) := ((bot_lt_hoffmannMaxSlope_iff hv).mp hbot_g).2
    have hab : IsAdmissible (fun n ↦ v (coeff n (f * g))) := isAdmissible_mul ha hb
    have hlg_fg : (f * g).hoffmannMaxSlope v = s₀ := by
      rw [hoffmannMaxSlope_eq_linearGrowthInf hv hfg0 hab hfg_supp_inf]
      refine le_antisymm ?_ ?_
      · rw [← not_lt]
        intro hlt
        obtain ⟨ε_val, hs_lt, hlt_lg⟩ := EReal.exists_between_coe_real hlt
        have hε_pos : 0 < (ε_val - s₀) / 2 := by
          have := EReal.coe_lt_coe_iff.mp hs_lt; linarith
        obtain ⟨d_fg, hd_fg⟩ := exists_affine_le_of_lt_linearGrowthInf hlt_lg
        obtain ⟨n, _, hn_lt⟩ := exists_gt_addVal_mul_lt hδ hβ hε_pos ha_line hlg_f
          hb_eq hb_lt hb_gt (Nat.ceil (max 0 ((c + d - d_fg) / ((ε_val - s₀) / 2))) + 1)
        have h_low := hd_fg n
        have hn_big : ((c + d - d_fg) / ((ε_val - s₀) / 2)) < n := by
          have h1 : (c + d - d_fg) / ((ε_val - s₀) / 2) ≤
              Nat.ceil (max 0 ((c + d - d_fg) / ((ε_val - s₀) / 2))) :=
            (le_max_right _ _).trans (Nat.le_ceil _)
          have h2 : (Nat.ceil (max 0 ((c + d - d_fg) / ((ε_val - s₀) / 2))) : ℝ) + 1 ≤ n := by
            exact_mod_cast (by omega :
              Nat.ceil (max 0 ((c + d - d_fg) / ((ε_val - s₀) / 2))) + 1 ≤ n)
          linarith
        have hlt_val := hn_lt.trans_le' h_low
        rw [WithTop.coe_lt_coe] at hlt_val
        have hmul : c + d - d_fg < ((ε_val - s₀) / 2) * n := by
          rwa [div_lt_iff₀ hε_pos, mul_comm] at hn_big
        have heq_slope : ε_val - (s₀ + (ε_val - s₀) / 2) = (ε_val - s₀) / 2 := by ring
        nlinarith
      · exact le_linearGrowthInf_of_affine_le (c := c + d) (σ := s₀) fun n ↦ by
          have h1 := minkowskiSum_le_addValuation_coeff_mul v (f := f) (g := g) n
          have hmin : ((c + d + s₀ * n : ℝ) : WithTop ℝ) ≤
              minkowskiSum (fun p ↦ v (coeff p f)) (fun q ↦ v (coeff q g)) n := by
            rw [le_minkowskiSum_iff]
            intro p q hpq
            have hp := ha_line p
            have hq : ((d + s₀ * q : ℝ) : WithTop ℝ) ≤ v (coeff q g) := by
              rcases lt_trichotomy q l' with hql' | rfl | hql'
              · refine le_trans ?_ (hb_lt q hql')
                rw [WithTop.coe_le_coe]; linarith
              · exact hb_eq.ge
              · refine le_trans ?_ (hb_gt q hql')
                rw [WithTop.coe_le_coe]
                have : (0 : ℝ) ≤ (q : ℝ) - l' := by
                  have : (l' : ℝ) ≤ q := by exact_mod_cast hql'.le
                  linarith
                have : 0 ≤ β * ((q : ℝ) - l') := mul_nonneg hβ.le this
                linarith
            have hsum := add_le_add hp hq
            rw [← WithTop.coe_add] at hsum
            have hcast : (p : ℝ) + q = n := by exact_mod_cast hpq
            have halg : c + d + s₀ * n = (c + s₀ * p) + (d + s₀ * q) := by
              linear_combination -s₀ * hcast
            rwa [halg]
          exact hmin.trans h1
    have hfin_fg_lt : {t : EReal | t < (s₀ : EReal) ∧
        (f * g).hoffmannSlopeWidth v t ≠ 0}.Finite := by
      have hsub : {t : EReal | t < (s₀ : EReal) ∧
          (f * g).hoffmannSlopeWidth v t ≠ 0} ⊆
          {t : EReal | t < f.hoffmannMaxSlope v ∧
            f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0} := by
        intro t ht
        have hts : t < f.hoffmannMaxSlope v := hs₀_eq ▸ ht.1
        refine ⟨hts, ?_⟩
        rw [← hoffmannSlopeWidth_mul_of_lt hv hf0 hg0 hS hts]
        exact ht.2
      exact hfin.subset hsub
    obtain ⟨_, _, cfg, hcfg_np, hinf_fg_face⟩ :=
      infinite_supportingFace_at_maxSlope hv hfg0 hlg_fg hfin_fg_lt
    refine ⟨hoffmannSlopeWidth_coe_eq_top_of_infinite hfg0 hab hcfg_np hinf_fg_face,
      fun t ht ↦ ?_⟩
    rcases eq_or_ne t ⊥ with rfl | ht_bot
    · exact absurd ((bot_le : ⊥ ≤ (s₀ : EReal)).trans_lt ht) (lt_irrefl _)
    rcases eq_or_ne t ⊤ with rfl | ht_top
    · exact hoffmannSlopeWidth_top_eq_zero_of_infinite hfg_supp_inf
    · rw [← EReal.coe_toReal ht_top ht_bot] at ht ⊢
      by_contra hne0
      have hw : (f * g).hoffmannSlopeWidth v t.toReal ≠ 0 := hne0
      have hle : (t.toReal : EReal) ≤ (f * g).hoffmannMaxSlope v :=
        hoffmannMaxSlope_def (f * g) v ▸ le_sSup hw
      rw [hlg_fg] at hle
      exact hle.not_gt ht

private theorem hoffmannSlopeWidth_monomial_coe_eq_zero
    {h : K⟦X⟧} (hh0 : h ≠ 0) {m : ℕ} (hsupp : ∀ n : ℕ, coeff n h ≠ 0 → n = m) (r : ℝ) :
    h.hoffmannSlopeWidth v r = 0 := by
  have hfin_a : {n : ℕ | v (coeff n h) ≠ ⊤}.Finite := by
    refine (Set.finite_singleton m).subset fun n hn ↦ ?_
    exact Set.mem_singleton_iff.mpr (hsupp n fun h0 ↦ hn (by rw [h0, v.map_zero]))
  have ha : IsAdmissible (fun n ↦ v (coeff n h)) :=
    isAdmissible_iff_exists_supportingValue_ne_bot.mpr
      ⟨0, supportingValue_ne_bot_of_finite hfin_a 0⟩
  by_contra hne0
  obtain ⟨i, hi, _⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hh0 ha r).mp hne0
  obtain ⟨hi0, hi1⟩ := mem_finiteEdges.mp hi
  rw [newtonPolygon_def, lowerConvexEnvelope_ne_top_iff ha] at hi0 hi1
  obtain ⟨k₀, hk₀_le, _, _, hk₀_ne, _⟩ := hi0
  obtain ⟨_, _, j₁, hj₁_ge, _, hj₁_ne⟩ := hi1
  have hk₀_eq : k₀ = m := hsupp k₀ fun h0 ↦ hk₀_ne (by rw [h0, v.map_zero])
  have hj₁_eq : j₁ = m := hsupp j₁ fun h0 ↦ hj₁_ne (by rw [h0, v.map_zero])
  omega

/-- Multiplying a nonzero power series `g` by `X ^ m` preserves every slope width below
`S(g)`. -/
theorem hoffmannSlopeWidth_mul_X_pow [Nontrivial K] (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hg0 : g ≠ 0) (m : ℕ) {t : EReal} (ht : t < g.hoffmannMaxSlope v) :
    (g * X ^ m).hoffmannSlopeWidth v t = g.hoffmannSlopeWidth v t := by
  have hXm0 : (X ^ m : K⟦X⟧) ≠ 0 := fun h ↦ by
    have := congrArg (coeff m) h
    simp [coeff_X_pow] at this
  have hsupp : ∀ n : ℕ, coeff n (X ^ m : K⟦X⟧) ≠ 0 → n = m := fun n hn ↦ by
    by_contra hnm
    exact hn (by simp [coeff_X_pow, hnm])
  have hfin_supp : {n : ℕ | coeff n (X ^ m : K⟦X⟧) ≠ 0}.Finite :=
    (Set.finite_singleton m).subset fun n hn ↦ Set.mem_singleton_iff.mpr (hsupp n hn)
  have hXm_max : (X ^ m : K⟦X⟧).hoffmannMaxSlope v = ⊤ :=
    hoffmannMaxSlope_eq_top_of_finite_support hXm0 hfin_supp
  rw [hoffmannSlopeWidth_mul_of_lt hv hg0 hXm0 (hXm_max ▸ le_top) ht]
  have ha_Xm : IsAdmissible (fun n ↦ v (coeff n (X ^ m : K⟦X⟧))) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp (hXm_max ▸ bot_lt_top)).2
  have hw0 : (X ^ m : K⟦X⟧).hoffmannSlopeWidth v t = 0 := by
    rcases eq_or_ne t ⊥ with rfl | ht_bot
    · exact hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible ha_Xm
    rcases eq_or_ne t ⊤ with rfl | ht_top
    · exact (not_lt_of_ge (le_top : g.hoffmannMaxSlope v ≤ ⊤) ht).elim
    · rw [← EReal.coe_toReal ht_top ht_bot]
      exact hoffmannSlopeWidth_monomial_coe_eq_zero hXm0 hsupp _
  rw [hw0, add_zero]

/-- Sharpness of part (iii) (`hoffmannSlopeWidth_mul_of_finite`): over any integral domain `K`
equipped with its trivial additive valuation `v`, the series `f = ∑ X^n` and `g = 1 - X` satisfy
`S(f) = 0 ≤ ⊤ = S(g)` with finitely many active slopes below `0`, yet `f*(0) = ⊤` and
`g*(0) = 1 ≠ 0` yield `(f * g)*(0) = 0 ≠ ⊤`. -/
theorem hoffmannSlopeWidth_mul_of_finite_sharp [IsDomain K] :
    ∃ (v : AddValuation K (WithTop ℝ)) (f g : K⟦X⟧),
      (∀ x : K, v x = ⊤ → x = 0) ∧ f ≠ 0 ∧ g ≠ 0 ∧
      f.hoffmannMaxSlope v = 0 ∧ g.hoffmannMaxSlope v = ⊤ ∧
      {t : EReal | t < f.hoffmannMaxSlope v ∧
        f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Finite ∧
      f.hoffmannSlopeWidth v 0 = ⊤ ∧ g.hoffmannSlopeWidth v 0 = 1 ∧
      (f * g).hoffmannSlopeWidth v 0 = 0 := by
  classical
  let vFun : K → WithTop ℝ := fun x ↦ if x = 0 then ⊤ else 0
  let v : AddValuation K (WithTop ℝ) :=
    AddValuation.of vFun (by simp [vFun]) (by simp [vFun])
      (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp [vFun, hx, hy]; split_ifs <;> simp)
      (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [vFun, hx, hy])
  have hv : ∀ x : K, v x = ⊤ → x = 0 := fun x hx ↦ by
    rw [AddValuation.of_apply] at hx
    dsimp [vFun] at hx
    split_ifs at hx with h
    · exact h
    · exact (WithTop.zero_ne_top hx).elim
  have hv0 : ∀ x : K, x ≠ 0 → v x = 0 := fun x hx ↦ by
    rw [AddValuation.of_apply]
    dsimp [vFun]
    rw [ite_eq_right hx]
  let f : K⟦X⟧ := PowerSeries.mk (fun _ ↦ (1 : K))
  let g : K⟦X⟧ := 1 - X
  have hf0 : f ≠ 0 := fun h ↦ by
    have := congrArg (coeff 0) h
    simp [f] at this
  have hg0 : g ≠ 0 := fun h ↦ by
    have := congrArg (coeff 0) h
    simp [g] at this
  have hfg : f * g = 1 := by
    ext n
    cases n with
    | zero => simp [f, g, mul_sub]
    | succ n => simp [f, g, mul_sub, coeff_succ_mul_X]
  have ha_f : IsAdmissible (fun n ↦ v (coeff n f)) :=
    isAdmissible_iff.mpr ⟨0, 0, fun n ↦ by simp [f, hv0 1 one_ne_zero]⟩
  have hnp_f : f.newtonPolygon v = fun _ ↦ (0 : WithTop ℝ) := by
    ext n
    refine le_antisymm ?_ ?_
    · exact (newtonPolygon_le ha_f n).trans_eq (by simp [f, hv0 1 one_ne_zero])
    · simpa using le_newtonPolygon (isConvexSeq_affine 0 0)
        (fun m ↦ by simp [f, hv0 1 one_ne_zero]) n
  have hc_f : IsSupportingLine (f.newtonPolygon v) 0 0 := by
    rw [isSupportingLine_iff_forall]
    intro n
    simp [hnp_f]
  have hface_f_inf : (supportingFace (f.newtonPolygon v) 0 0).Infinite := by
    have huniv : supportingFace (f.newtonPolygon v) 0 0 = Set.univ := by
      ext n
      simp [mem_supportingFace, hnp_f]
    rw [huniv]
    exact Set.infinite_univ
  have hfw0 : f.hoffmannSlopeWidth v 0 = ⊤ :=
    EReal.coe_zero ▸ hoffmannSlopeWidth_coe_eq_top_of_infinite hf0 ha_f hc_f hface_f_inf
  have hf_supp_inf : {n : ℕ | coeff n f ≠ 0}.Infinite := by
    have huniv : {n : ℕ | coeff n f ≠ 0} = Set.univ := by
      ext n
      simp [f]
    rw [huniv]
    exact Set.infinite_univ
  have hf_max : f.hoffmannMaxSlope v = 0 := by
    refine le_antisymm ?_ ?_
    · rw [hoffmannMaxSlope_def]
      refine sSup_le fun s hs ↦ ?_
      rcases eq_or_ne s ⊥ with rfl | hs_bot
      · exact bot_le
      rcases eq_or_ne s ⊤ with rfl | hs_top
      · exact (hs (hoffmannSlopeWidth_top_eq_zero_of_infinite hf_supp_inf)).elim
      · rw [← EReal.coe_toReal hs_top hs_bot] at hs ⊢
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        by_contra hpos
        push Not at hpos
        obtain ⟨i, hi, hir⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hf0 ha_f _).mp hs
        have hslope0 : unitSlope (f.newtonPolygon v) i = 0 := by
          rw [unitSlope_def, hnp_f]
          simp
        linarith
    · exact EReal.coe_zero ▸ hoffmannMaxSlope_def f v ▸
        le_sSup (show f.hoffmannSlopeWidth v (0 : ℝ) ≠ 0 by
          rw [EReal.coe_zero, hfw0]; exact ENat.top_ne_zero)
  have hg_supp : ∀ n : ℕ, coeff n g ≠ 0 → n = 0 ∨ n = 1 := fun n hn ↦ by
    by_contra h01
    push Not at h01
    exact hn (by simp [g, coeff_one, coeff_X, h01.1, h01.2])
  have hg_fin : {n : ℕ | coeff n g ≠ 0}.Finite :=
    ((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun n hn ↦ by
      rcases hg_supp n hn with rfl | rfl <;> simp
  have hg_max : g.hoffmannMaxSlope v = ⊤ :=
    hoffmannMaxSlope_eq_top_of_finite_support hg0 hg_fin
  have ha_g : IsAdmissible (fun n ↦ v (coeff n g)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp (hg_max ▸ bot_lt_top)).2
  have hnp_g_ge0 : ∀ n : ℕ, (0 : WithTop ℝ) ≤ g.newtonPolygon v n := fun n ↦ by
    simpa using le_newtonPolygon (isConvexSeq_affine 0 0) (fun m ↦ by
      by_cases hm : coeff m g = 0
      · simp [hm]
      · simp [hv0 _ hm]) n
  have hnp_g0 : g.newtonPolygon v 0 = 0 :=
    le_antisymm ((newtonPolygon_le ha_g 0).trans_eq (by simp [g, hv0 1 one_ne_zero]))
      (hnp_g_ge0 0)
  have hnp_g1 : g.newtonPolygon v 1 = 0 :=
    le_antisymm ((newtonPolygon_le ha_g 1).trans_eq (by simp [g, hv0])) (hnp_g_ge0 1)
  have hnp_g_gt : ∀ n : ℕ, 1 < n → g.newtonPolygon v n = ⊤ := fun n hn ↦ by
    by_contra hnt
    change g.newtonPolygon v n ≠ ⊤ at hnt
    rw [newtonPolygon_def, lowerConvexEnvelope_ne_top_iff ha_g] at hnt
    obtain ⟨_, _, k, hnk, _, hk⟩ := hnt
    rcases hg_supp k fun h0 ↦ hk (by rw [h0, v.map_zero]) with rfl | rfl <;> omega
  have hface_g : IsFiniteFace (g.newtonPolygon v) 0 0 1 := by
    rw [isFiniteFace_iff]
    refine ⟨by omega, 0, ?_, ?_⟩
    · rw [isSupportingLine_iff_forall]
      intro n
      simpa using hnp_g_ge0 n
    · ext n
      simp only [mem_supportingFace, zero_mul, add_zero, Set.mem_Icc]
      constructor
      · intro hn
        rcases lt_or_ge 1 n with h1n | hn1
        · simp [hnp_g_gt n h1n] at hn
        · exact ⟨Nat.zero_le n, hn1⟩
      · rintro ⟨_, hn1⟩
        rcases n with _ | _ | n
        · simp [hnp_g0]
        · simp [hnp_g1]
        · omega
  have hgw0 : g.hoffmannSlopeWidth v 0 = 1 :=
    EReal.coe_zero ▸
      (hoffmannSlopeWidth_coe_eq_of_isFiniteFace hg0 ha_g hface_g).trans (by norm_num)
  have hfin_lt : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Finite := by
    have hemp : {t : EReal | t < f.hoffmannMaxSlope v ∧
        f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      intro ht
      rw [hf_max] at ht
      rcases eq_or_ne t ⊥ with rfl | ht_bot
      · rw [hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible ha_f,
          hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible ha_g, add_zero]
      rcases eq_or_ne t ⊤ with rfl | ht_top
      · exact (lt_irrefl _ (ht.trans_le le_top)).elim
      · rw [← EReal.coe_toReal ht_top ht_bot] at ht ⊢
        have ht_neg : t.toReal < 0 := by simpa using ht
        have hw_f : f.hoffmannSlopeWidth v t.toReal = 0 := by
          by_contra hne
          obtain ⟨i, _, hir⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hf0 ha_f _).mp hne
          have hslope0 : unitSlope (f.newtonPolygon v) i = 0 := by
            rw [unitSlope_def, hnp_f]; simp
          linarith
        have hw_g : g.hoffmannSlopeWidth v t.toReal = 0 := by
          by_contra hne
          obtain ⟨i, hi, hir⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hg0 ha_g _).mp hne
          obtain ⟨hi0, hi1⟩ := mem_finiteEdges.mp hi
          have hi_lt : i < 1 := by
            by_contra hge
            exact hi1 (hnp_g_gt (i + 1) (by omega))
          have hi0_eq : i = 0 := by omega
          subst hi0_eq
          have hslope0 : unitSlope (g.newtonPolygon v) 0 = 0 := by
            rw [unitSlope_def, hnp_g0, hnp_g1]; simp
          linarith
        rw [hw_f, hw_g, add_zero]
    rw [hemp]
    exact Set.finite_empty
  have h1_supp : ∀ n : ℕ, coeff n (1 : K⟦X⟧) ≠ 0 → n = 0 := fun n hn ↦ by
    by_contra hn0
    exact hn (by simp [coeff_one, hn0])
  have hfg0 : (f * g).hoffmannSlopeWidth v 0 = 0 := by
    rw [hfg, ← EReal.coe_zero]
    exact hoffmannSlopeWidth_monomial_coe_eq_zero one_ne_zero h1_supp 0
  exact ⟨v, f, g, hv, hf0, hg0, hf_max, hg_max, hfin_lt, hfw0, hgw0, hfg0⟩

end HoffmannTheorem

end PowerSeries
