module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.BanachUniversality.Hoeffding
import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidon
import PaperLib.Analysis.CompactAbelianProjection.Weissler
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
import PaperLib.NumberTheory.SmoothNumbers.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.NumberTheory.SmoothNumbers.Rankin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial

/-!
# Smooth-Shell Kahane–Salem–Zygmund Lower Bound for the Full-Interval Dirichlet Sidon Constant

This module proves under standard Lean axioms the lower-bound half of the
Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip full-interval Dirichlet Sidon asymptotic, expressed as the
eventual upper bound on the normalized logarithmic ratio: for every $\varepsilon > 0$, eventually as
$x \to \infty$,

$$\frac{\log\bigl(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})\bigr)}
       {\sqrt{\log x \log\log x}}
  \le \frac{1}{\sqrt{2}} + \varepsilon.$$

The proof combines three steps:
1. **Inductive Buchstab smooth-number lower bound**: lower-bounding $|\mathcal{S}(X, z)|$ on
   $1 \le X \le z^{1 + (1 - \eta)(k - 1)}$ via Buchstab's greatest-prime-factor decomposition and
   Mertens' prime-reciprocal estimate.
2. **Kahane–Salem–Zygmund homogeneous subset Sidon lower bound**: univariate Cauchy net
   discretization on $\mathbb{T}^n$ over circles of radius $8$ together with finite Hoeffding sign
   selection on subsets $S \subseteq \Lambda_1(m, n)$.
3. **Smooth-shell pigeonholing and asymptotic assembly**: pigeonholing $\mathcal{S}(x, z) \setminus
   \{1\}$ at $z = \exp(\frac{1}{\sqrt{2}}\sqrt{\log x \log\log x})$ across $\Omega$-shells
   $1 \le m \le \lfloor 2 \log x \rfloor$ and embedding the heaviest shell into $\mathbb{T}^r$ for
   $r = \pi(\lfloor z \rfloor)$.

## Main declarations

- `SteinhausMultiplicative.dirichlet_sidon_lower_eventually`: for every $\varepsilon > 0$,
  eventually $\log(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})) /
  \sqrt{\log x \log\log x} \le 1 / \sqrt{2} + \varepsilon$.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Polynomial Real

namespace SteinhausMultiplicative

/-! ### 1. Buchstab Inductive Smooth-Number Lower Bound -/

private def buchstabExp (η : ℝ) (k : ℕ) : ℝ :=
  1 + (1 - η) * ((k : ℝ) - 1)

private lemma primes_Ioc_eq_sdiff (a b : ℕ) :
    (Finset.Ioc a b).filter Nat.Prime = Nat.primesLE b \ Nat.primesLE a := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨ha, hb⟩, hp⟩ ↦ ⟨⟨hb, hp⟩, fun ⟨hpa, _⟩ ↦ by omega⟩,
    fun ⟨⟨hb, hp⟩, hna⟩ ↦ ⟨⟨by by_contra h; exact hna ⟨by omega, hp⟩, hb⟩, hp⟩⟩

private lemma sum_primes_Ioc_inv_eq_sub {w z : ℝ} (hwz : w ≤ z) :
    (∑ p ∈ (Finset.Ioc ⌊w⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum z - EulerProduct.mertensSecondSum w := by
  have hfl : ⌊w⌋₊ ≤ ⌊z⌋₊ := Nat.floor_mono hwz
  have hsub : Nat.primesLE ⌊w⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hfl, hp.2⟩
  rw [primes_Ioc_eq_sdiff, EulerProduct.mertensSecondSum_eq,
    EulerProduct.mertensSecondSum_eq, Finset.sum_sdiff_eq_sub hsub]

private lemma buchstab_smooth_lower {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∀ k : ℕ, 1 ≤ k → ∀ z : ℝ, 0 < z → 120 * (k : ℝ) / η ≤ Real.log z →
      ∀ X : ℝ, 1 ≤ X → X ≤ z ^ buchstabExp η k →
        (1 / 2 : ℝ) * (η / 2) ^ (k - 1) * (X / (k.factorial : ℝ)) ≤
          ((Nat.smoothUpToReal X z).card : ℝ) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    intro z _ _ X hX1 hXz
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, Nat.factorial_one, Nat.cast_one, div_one,
      mul_one] at hXz ⊢
    have hu1 : buchstabExp η 1 = 1 := by simp [buchstabExp]
    rw [hu1, Real.rpow_one] at hXz
    have hsub : Finset.Icc 1 ⌊X⌋₊ ⊆ Nat.smoothUpToReal X z := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      rw [Nat.mem_smoothUpToReal]
      refine ⟨hn, fun p hp ↦ ?_⟩
      have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
      exact (Nat.cast_le.mpr hpn).trans (hnX.trans hXz)
    have hcard : ⌊X⌋₊ ≤ (Nat.smoothUpToReal X z).card := by
      simpa using Finset.card_le_card hsub
    have hfl_ge : (1 / 2 : ℝ) * X ≤ (⌊X⌋₊ : ℝ) := by
      by_cases hX2 : X < 2
      · have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1)
        have h1R : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h1
        linarith
      · push Not at hX2
        have hlt : X - 1 < (⌊X⌋₊ : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one X)
        linarith
    exact hfl_ge.trans (by exact_mod_cast hcard)
  | succ m ih =>
    intro z hz_pos hlogz X hX1 hXz
    let k := m + 1
    have hk1 : 1 ≤ k := Nat.succ_pos m
    have hlogz_pos : 0 < Real.log z :=
      lt_of_lt_of_le (div_pos (by positivity) hη0) hlogz
    have hz1 : 1 < z := by
      by_contra hz
      push Not at hz
      linarith [Real.log_nonpos hz_pos.le hz]
    have huk_ge1 : 1 ≤ buchstabExp η k := by
      dsimp [buchstabExp]
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
    by_cases hX_small : X ≤ z ^ buchstabExp η k
    · have hlogz_k : 120 * (k : ℝ) / η ≤ Real.log z := by
        refine le_trans ?_ hlogz
        gcongr
        exact_mod_cast Nat.le_succ k
      have hprev := ih hk1 z hz_pos hlogz_k X hX1 hX_small
      refine le_trans ?_ hprev
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : k - 1 = m := by omega
      rw [hsub1, hsub0, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_le : η / 2 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hrew : (1 / 2 : ℝ) * ((η / 2) ^ m * (η / 2)) *
            (X / (((k : ℝ) + 1) * (k.factorial : ℝ))) =
          ((1 / 2 : ℝ) * (η / 2) ^ m * (X / (k.factorial : ℝ))) *
            (η / 2 / ((k : ℝ) + 1)) := by
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1_ne, hkf_ne]
      rw [hrew]
      calc ((1 / 2 : ℝ) * (η / 2) ^ m * (X / (k.factorial : ℝ))) *
              (η / 2 / ((k : ℝ) + 1))
          ≤ ((1 / 2 : ℝ) * (η / 2) ^ m * (X / (k.factorial : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hfac_le (by positivity)
        _ = _ := mul_one _
    · push Not at hX_small
      let uk := buchstabExp η k
      let uk1 := buchstabExp η (k + 1)
      have huk1_eq : uk1 = uk + 1 - η := by
        dsimp [uk, uk1, buchstabExp]; push_cast; ring
      have huk_pos : 0 < uk + 1 := by linarith
      let α : ℝ := uk1 / (uk + 1)
      have hα_pos : 0 < α := by
        dsimp [α]; rw [huk1_eq]; exact div_pos (by linarith) huk_pos
      have hα_lt1 : α < 1 := by
        dsimp [α]; rw [huk1_eq, div_lt_one huk_pos]; linarith
      have hα_gt : (k : ℝ) / ((k : ℝ) + 1) < α := by
        dsimp [α]
        rw [div_lt_div_iff₀ (by positivity) huk_pos]
        dsimp [uk, uk1, buchstabExp]
        push_cast
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      let w : ℝ := z ^ α
      have hw_pos : 0 < w := Real.rpow_pos_of_pos hz_pos α
      have hlogw : Real.log w = α * Real.log z := Real.log_rpow hz_pos α
      have hlogw_ge : 120 * (k : ℝ) / η ≤ Real.log w := by
        rw [hlogw]
        have hstep : (k : ℝ) / ((k : ℝ) + 1) * (120 * ((k + 1 : ℕ) : ℝ) / η) =
            120 * (k : ℝ) / η := by
          push_cast; field_simp [hη0.ne']
        calc 120 * (k : ℝ) / η
            = (k : ℝ) / ((k : ℝ) + 1) * (120 * ((k + 1 : ℕ) : ℝ) / η) := hstep.symm
          _ ≤ α * Real.log z :=
              mul_le_mul hα_gt.le hlogz (by positivity) hα_pos.le
      have hlogw_480 : 480 ≤ Real.log w := by
        have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hdiv : 480 ≤ 120 * (k : ℝ) / η := by
          rw [le_div_iff₀ hη0]; nlinarith
        exact hdiv.trans hlogw_ge
      have hw2 : 2 ≤ w := by
        calc (2 : ℝ) = 1 + 1 := by norm_num
          _ ≤ Real.exp 1 := Real.add_one_le_exp 1
          _ ≤ Real.exp (Real.log w) := Real.exp_le_exp.mpr (by linarith)
          _ = w := Real.exp_log hw_pos
      have hwz : w ≤ z :=
        (Real.rpow_le_rpow_of_exponent_le hz1.le hα_lt1.le).trans_eq (Real.rpow_one z)
      have hz2 : 2 ≤ z := hw2.trans hwz
      have hbuch := Nat.card_smoothUpToReal_eq_add_sum_Ioc X (by linarith : 1 ≤ w) hwz
      let P_ioc := (Finset.Ioc ⌊w⌋₊ ⌊z⌋₊).filter Nat.Prime
      have hsum_le : ∑ p ∈ P_ioc, ((Nat.smoothUpToReal (X / p) p).card : ℝ) ≤
          ((Nat.smoothUpToReal X z).card : ℝ) := by
        have hcast : ((Nat.smoothUpToReal X z).card : ℝ) =
            ((Nat.smoothUpToReal X w).card : ℝ) +
              ∑ p ∈ P_ioc, ((Nat.smoothUpToReal (X / p) p).card : ℝ) := by
          exact_mod_cast hbuch
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.smoothUpToReal X w).card]
      have hterm_ge : ∀ p ∈ P_ioc,
          (1 / 2 : ℝ) * (η / 2) ^ m * ((X / (p : ℝ)) / (k.factorial : ℝ)) ≤
            ((Nat.smoothUpToReal (X / p) p).card : ℝ) := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hwp : w < (p : ℝ) :=
          (Nat.lt_floor_add_one w).trans_le (by exact_mod_cast hp.1.1)
        have hpz : (p : ℝ) ≤ z :=
          (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hz_pos.le)
        have hp_pos : (0 : ℝ) < p := hw_pos.trans hwp
        have hlogp : 120 * (k : ℝ) / η ≤ Real.log (p : ℝ) :=
          hlogw_ge.trans (Real.log_le_log hw_pos hwp.le)
        have hXp1 : 1 ≤ X / (p : ℝ) := by
          rw [one_le_div hp_pos]
          calc (p : ℝ) ≤ z := hpz
            _ = z ^ (1 : ℝ) := (Real.rpow_one z).symm
            _ ≤ z ^ uk := Real.rpow_le_rpow_of_exponent_le hz1.le huk_ge1
            _ ≤ X := hX_small.le
        have hXpu : X / (p : ℝ) ≤ (p : ℝ) ^ uk := by
          rw [div_le_iff₀ hp_pos]
          calc X ≤ z ^ uk1 := hXz
            _ = z ^ (α * (uk + 1)) := by
                congr 1; dsimp [α]; exact (div_mul_cancel₀ uk1 huk_pos.ne').symm
            _ = w ^ (uk + 1) := Real.rpow_mul hz_pos.le α (uk + 1)
            _ ≤ (p : ℝ) ^ (uk + 1) := Real.rpow_le_rpow hw_pos.le hwp.le huk_pos.le
            _ = (p : ℝ) ^ uk * (p : ℝ) := by
                rw [Real.rpow_add hp_pos, Real.rpow_one]
        simpa [k] using ih hk1 (p : ℝ) hp_pos hlogp (X / (p : ℝ)) hXp1 hXpu
      have hmertens : η / (2 * ((k : ℝ) + 1)) ≤ ∑ p ∈ P_ioc, (1 / (p : ℝ)) := by
        rw [sum_primes_Ioc_inv_eq_sub hwz]
        have hmz := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz2
        have hmw := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hw2
        have hmz_lo := (abs_le.mp hmz).1
        have hmw_hi := (abs_le.mp hmw).2
        have hloglog : Real.log (Real.log z) - Real.log (Real.log w) = -Real.log α := by
          rw [hlogw, Real.log_mul hα_pos.ne' hlogz_pos.ne']
          ring
        have hneg_log_α : 1 - α ≤ -Real.log α := by
          linarith [Real.log_le_sub_one_of_pos hα_pos]
        have h1_sub_α : η / ((k : ℝ) + 1) ≤ 1 - α := by
          have h_eq : 1 - α = η / (uk + 1) := by
            dsimp [α]; rw [huk1_eq]; field_simp [huk_pos.ne']; ring
          rw [h_eq]
          refine div_le_div_of_nonneg_left hη0.le huk_pos ?_
          dsimp [uk, buchstabExp]
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          dsimp [k]; push_cast; nlinarith
        have hlogw_mul : 120 * (k : ℝ) ≤ Real.log w * η := (div_le_iff₀ hη0).mp hlogw_ge
        have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
          linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]
        have herr_z : 15 / Real.log z ≤ η / (4 * ((k : ℝ) + 1)) := by
          rw [div_le_div_iff₀ hlogz_pos (by positivity)]
          have hlw_lz : Real.log w ≤ Real.log z := Real.log_le_log hw_pos hwz
          nlinarith
        have herr_w : 15 / Real.log w ≤ η / (4 * ((k : ℝ) + 1)) := by
          have hlogw_pos : 0 < Real.log w := by linarith
          rw [div_le_div_iff₀ hlogw_pos (by positivity)]
          nlinarith
        have hfrac :
            η / ((k : ℝ) + 1) - η / (4 * ((k : ℝ) + 1)) - η / (4 * ((k : ℝ) + 1)) =
              η / (2 * ((k : ℝ) + 1)) := by
          have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1_ne]; ring
        linarith
      have hsum_ge :
          (1 / 2 : ℝ) * (η / 2) ^ (m + 1) * (X / ((k + 1).factorial : ℝ)) ≤
            ∑ p ∈ P_ioc, ((Nat.smoothUpToReal (X / p) p).card : ℝ) := by
        have hrew : (1 / 2 : ℝ) * (η / 2) ^ (m + 1) * (X / ((k + 1).factorial : ℝ)) =
            ((1 / 2 : ℝ) * (η / 2) ^ m * (X / (k.factorial : ℝ))) *
              (η / (2 * ((k : ℝ) + 1))) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp [hk1_ne, hkf_ne]
        calc (1 / 2 : ℝ) * (η / 2) ^ (m + 1) * (X / ((k + 1).factorial : ℝ))
            = ((1 / 2 : ℝ) * (η / 2) ^ m * (X / (k.factorial : ℝ))) *
                (η / (2 * ((k : ℝ) + 1))) := hrew
          _ ≤ ((1 / 2 : ℝ) * (η / 2) ^ m * (X / (k.factorial : ℝ))) *
                (∑ p ∈ P_ioc, (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hmertens (by positivity)
          _ = ∑ p ∈ P_ioc,
                (1 / 2 : ℝ) * (η / 2) ^ m * ((X / (p : ℝ)) / (k.factorial : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
          _ ≤ ∑ p ∈ P_ioc, ((Nat.smoothUpToReal (X / p) p).card : ℝ) :=
              Finset.sum_le_sum hterm_ge
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub1]
      exact hsum_ge.trans hsum_le

/-! ### 2. Kahane–Salem–Zygmund Sidon Lower Bound for Homogeneous Subsets -/

private lemma integrable_of_cont_circle {E : Type*} [NormedAddCommGroup E] {f : Circle → E}
    (hf : Continuous f) : Integrable f (TauCeti.haarProb Circle) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe_zpow_circle (k : ℤ) :
    Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k :=
    funext fun z ↦ (Circle.coe_zpow z k).symm
  rw [h]; exact continuous_subtypeVal.comp (continuous_zpow k)

private lemma sum_toNat_eq_of_mem_sphere {m n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ torusAnalyticL1Sphere m n) : ∑ j : Fin n, (α j).toNat = m := by
  have hαS := mem_torusAnalyticL1Sphere.mp hα
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← hαS.2]
  exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hαS.1 j)

private def gridPt (L : ℕ) (q : Fin L) : Circle :=
  Circle.exp (-Real.pi + 2 * Real.pi * (q : ℝ) / (L : ℝ))

private lemma norm_circle_exp_sub_le (x y : ℝ) :
    ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ ≤ |x - y| := by
  have harg : (y : ℂ) * Complex.I + Complex.I * ((x - y : ℝ) : ℂ) = (x : ℂ) * Complex.I := by
    push_cast; ring
  have heq : (Circle.exp x : ℂ) - (Circle.exp y : ℂ) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [Circle.coe_exp, Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add, harg]
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma exists_gridPt_norm_sub_le {m : ℕ} (hm : 1 ≤ m) (z : Circle) :
    ∃ q : Fin (64 * m), ‖(gridPt (64 * m) q : ℂ) - (z : ℂ)‖ ≤ 1 / (8 * (m : ℝ)) := by
  let L : ℕ := 64 * m
  have hL_pos : 0 < L := by omega
  have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  let t : ℝ := Complex.arg (z : ℂ)
  have ht_lo : -Real.pi < t := Complex.neg_pi_lt_arg (z : ℂ)
  have ht_hi : t ≤ Real.pi := Complex.arg_le_pi (z : ℂ)
  have hz_eq : Circle.exp t = z := Circle.exp_arg z
  let u : ℝ := (L : ℝ) / (2 * Real.pi) * (t + Real.pi)
  have hu_nn : 0 ≤ u := by
    have hpi := Real.pi_pos
    have hsum : 0 ≤ t + Real.pi := by linarith
    positivity
  have hu_le : u ≤ (L : ℝ) := by
    have hsum : (t + Real.pi) / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc u = (L : ℝ) * ((t + Real.pi) / (2 * Real.pi)) := by ring
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum hL_R.le
      _ = (L : ℝ) := mul_one _
  let k : ℕ := ⌊u⌋₊
  have hk_le : k ≤ L := Nat.floor_le_of_le hu_le
  by_cases hk : k < L
  · refine ⟨⟨k, hk⟩, ?_⟩
    rw [gridPt, ← hz_eq]
    refine (norm_circle_exp_sub_le _ _).trans ?_
    have ht_u : t = 2 * Real.pi / (L : ℝ) * u - Real.pi := by
      dsimp [u]; field_simp [Real.pi_pos.ne', hL_R.ne']; ring
    have hdiff : (-Real.pi + 2 * Real.pi * ((⟨k, hk⟩ : Fin L) : ℝ) / (L : ℝ)) - t =
        -(2 * Real.pi / (L : ℝ) * (u - (k : ℝ))) := by
      dsimp only; rw [ht_u]; ring
    have hk_floor : (k : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk_floor))]
    calc (2 * Real.pi / (L : ℝ)) * (u - (k : ℝ))
        ≤ (2 * Real.pi / (L : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Real.pi / (64 * (m : ℝ)) := by dsimp [L]; push_cast; ring
      _ ≤ 2 * 4 / (64 * (m : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (8 * (m : ℝ)) := by ring
  · have hk_eq : k = L := by omega
    have hL_le_u : (L : ℝ) ≤ u := by
      have h := Nat.floor_le hu_nn
      change (k : ℝ) ≤ u at h
      rwa [hk_eq] at h
    have hu_eq : u = (L : ℝ) := le_antisymm hu_le hL_le_u
    have ht_pi : t = Real.pi := by
      dsimp [u] at hu_eq
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)] at hu_eq
      have hL_ne : (L : ℝ) ≠ 0 := hL_R.ne'
      nlinarith [Real.pi_pos]
    refine ⟨⟨0, hL_pos⟩, ?_⟩
    have hpt_eq : gridPt L ⟨0, hL_pos⟩ = z := by
      have hexp_eq : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
        rw [← Circle.exp_add_two_pi (-Real.pi)]
        congr 1; ring
      rw [gridPt, Fin.val_mk, Nat.cast_zero, mul_zero, zero_div, add_zero, ← hz_eq,
        ht_pi, hexp_eq]
    rw [hpt_eq, sub_self, norm_zero]
    positivity

private lemma geom_eighth_sum_le (m : ℕ) :
    ∑ k ∈ Finset.range m, ((8 : ℝ)⁻¹) ^ (k + 1) ≤ (7 : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [Finset.sum_range_succ']
    have hpow : ∑ k ∈ Finset.range r, ((8 : ℝ)⁻¹) ^ (k + 1 + 1) =
        (8 : ℝ)⁻¹ * ∑ k ∈ Finset.range r, ((8 : ℝ)⁻¹) ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpow]
    linarith

private lemma one_add_inv_pow_le_three {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hadd : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  calc (1 + 1 / (m : ℝ)) ^ m
      ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hadd m
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp 1 := by congr 1; exact mul_one_div_cancel hm_pos.ne'
    _ ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le

private lemma norm_evalTorusPoly_subset_le_two_mul_grid {m n : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin n → ℤ)} (hS : S ⊆ torusAnalyticL1Sphere m n) (c : (Fin n → ℤ) → ℂ)
    {G : ℝ} (hgrid : ∀ Q : Fin n → Fin (64 * m),
      ‖PontryaginDual.evalTorusPoly S c
        (fun j ↦ (gridPt (64 * m) (Q j) : ℂ))‖ ≤ G) :
    ∀ z : Fin n → Circle,
      ‖PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ))‖ ≤ 2 * G := by
  let P : (Fin n → ℂ) → ℂ := PontryaginDual.evalTorusPoly S c
  let f : C(Fin n → Circle, ℂ) :=
    { toFun := fun z ↦ P (fun j ↦ (z j : ℂ))
      continuous_toFun := by
        dsimp [P]; simp_rw [PontryaginDual.evalTorusPoly_def]
        exact continuous_finsetSum S fun α _ ↦ continuous_const.mul
          (continuous_finsetProd Finset.univ fun j _ ↦
            (continuous_subtypeVal.comp (continuous_apply j)).pow _) }
  obtain ⟨z₀, _, hz₀_max⟩ := isCompact_univ.exists_isMaxOn
    (⟨fun _ ↦ 1, Set.mem_univ _⟩ : (Set.univ : Set (Fin n → Circle)).Nonempty)
    f.continuous.norm.continuousOn
  let M : ℝ := ‖f z₀‖
  have htorus : ∀ z : Fin n → Circle, ‖P (fun j ↦ (z j : ℂ))‖ ≤ M :=
    fun z ↦ hz₀_max (Set.mem_univ z)
  have hQ_ex : ∀ j : Fin n, ∃ q : Fin (64 * m),
      ‖(gridPt (64 * m) q : ℂ) - (z₀ j : ℂ)‖ ≤ 1 / (8 * (m : ℝ)) :=
    fun j ↦ exists_gridPt_norm_sub_le hm (z₀ j)
  let Q : Fin n → Fin (64 * m) := fun j ↦ (hQ_ex j).choose
  have hδ_le : ∀ j : Fin n, ‖(gridPt (64 * m) (Q j) : ℂ) - (z₀ j : ℂ)‖ ≤ 1 / (8 * (m : ℝ)) :=
    fun j ↦ (hQ_ex j).choose_spec
  let a : Fin n → ℂ := fun j ↦ (z₀ j : ℂ)
  let δ : Fin n → ℂ := fun j ↦ (gridPt (64 * m) (Q j) : ℂ) - (z₀ j : ℂ)
  let Qpoly : ℂ[X] := ∑ α ∈ S, Polynomial.C (c α) *
    ∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (δ j) * Polynomial.X) ^ (α j).toNat
  have hQdeg : Qpoly.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    calc ∑ j : Fin n, ((Polynomial.C (a j) + Polynomial.C (δ j) * Polynomial.X) ^
            (α j).toNat).natDegree
        ≤ ∑ j : Fin n, (α j).toNat * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_pow_le_of_le (α j).toNat ?_
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            (by rw [Polynomial.natDegree_C]; exact zero_le_one)
            ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      _ = m := by simp_rw [mul_one]; exact sum_toNat_eq_of_mem_sphere (hS hα)
  have hQeval : ∀ ζ : ℂ, Qpoly.eval ζ = P (fun j ↦ a j + ζ * δ j) := fun ζ ↦ by
    dsimp [Qpoly, P]
    rw [Polynomial.eval_finsetSum, PontryaginDual.evalTorusPoly_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm (δ j) ζ]
  have hQ0 : Qpoly.eval 0 = f z₀ := by
    dsimp [f]; rw [hQeval 0]; simp [P, a]
  have hQ1 : Qpoly.eval 1 = P (fun j ↦ (gridPt (64 * m) (Q j) : ℂ)) := by
    rw [hQeval 1]; congr 1; funext j; dsimp [a, δ]; ring
  have hQ8 : ∀ t : Circle, ‖Qpoly.eval (8 * (t : ℂ))‖ ≤ 3 * M := fun t ↦ by
    rw [hQeval]
    let r : ℝ := 1 + 1 / (m : ℝ)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let u : Fin n → ℂ := fun j ↦ (a j + (8 * (t : ℂ)) * δ j) / (r : ℂ)
    have hu : ∀ j : Fin n, ‖u j‖ ≤ 1 := fun j ↦ by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_le_one hr_pos]
      have htn : ‖(t : ℂ)‖ = 1 := Circle.norm_coe t
      calc ‖a j + (8 * (t : ℂ)) * δ j‖
          ≤ ‖a j‖ + ‖(8 * (t : ℂ)) * δ j‖ := norm_add_le _ _
        _ = 1 + 8 * ‖δ j‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, htn, mul_one]
            simp [a]
        _ ≤ 1 + 8 * (1 / (8 * (m : ℝ))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hδ_le j) (by norm_num)) 1
        _ = r := by dsimp [r]; field_simp [hm_pos.ne']
    have hPu : P (fun j ↦ a j + (8 * (t : ℂ)) * δ j) = (r : ℂ) ^ m * P u := by
      dsimp [P]
      rw [PontryaginDual.evalTorusPoly_def, PontryaginDual.evalTorusPoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hprod : ∏ j : Fin n, (a j + (8 * (t : ℂ)) * δ j) ^ (α j).toNat =
          (r : ℂ) ^ m * ∏ j : Fin n, u j ^ (α j).toNat := by
        have hj_eq : ∀ j : Fin n, a j + (8 * (t : ℂ)) * δ j = (r : ℂ) * u j := fun j ↦ by
          dsimp [u]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')).symm
        simp_rw [hj_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          sum_toNat_eq_of_mem_sphere (hS hα)]
      rw [hprod]; ring
    rw [hPu, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul (one_add_inv_pow_le_three hm)
      (PontryaginDual.norm_evalTorusPoly_le_of_ball S c htorus hu)
      (norm_nonneg _) (by positivity)
  have hQ_sum : Qpoly =
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (Qpoly.coeff k) * Polynomial.X ^ k :=
    Qpoly.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQdeg)
  have hQ_eval_sum : ∀ z : ℂ,
      Qpoly.eval z = ∑ r ∈ Finset.range (m + 1), Qpoly.coeff r * z ^ r := fun z ↦ by
    conv_lhs => rw [hQ_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hcoeff_bd : ∀ k ∈ Finset.range (m + 1), ‖Qpoly.coeff k‖ * (8 : ℝ) ^ k ≤ 3 * M := by
    intro k hk
    have hcoeff_int : Qpoly.coeff k * (8 : ℂ) ^ k =
        ∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))
          ∂TauCeti.haarProb Circle := by
      have hexpand : ∀ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ)) =
          ∑ r ∈ Finset.range (m + 1),
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ)) := fun t ↦ by
        rw [hQ_eval_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_pow, ← zpow_natCast (t : ℂ) r]
        have htz : (t : ℂ) ^ (-(k : ℤ)) * (t : ℂ) ^ (r : ℤ) = (t : ℂ) ^ ((r : ℤ) - (k : ℤ)) := by
          rw [← zpow_add₀ (Circle.coe_ne_zero t), add_comm, sub_eq_add_neg]
        calc (t : ℂ) ^ (-(k : ℤ)) * (Qpoly.coeff r * ((8 : ℂ) ^ r * (t : ℂ) ^ (r : ℤ)))
            = (Qpoly.coeff r * (8 : ℂ) ^ r) * ((t : ℂ) ^ (-(k : ℤ)) * (t : ℂ) ^ (r : ℤ)) := by
              ring
          _ = _ := by rw [htz]
      have hrew : (∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))
            ∂TauCeti.haarProb Circle) =
          ∫ t : Circle, ∑ r ∈ Finset.range (m + 1),
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
              ∂TauCeti.haarProb Circle :=
        integral_congr_ae (Filter.Eventually.of_forall hexpand)
      have hint_sum :
          (∫ t : Circle, ∑ r ∈ Finset.range (m + 1),
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
              ∂TauCeti.haarProb Circle) =
          ∑ r ∈ Finset.range (m + 1), ∫ t : Circle,
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
              ∂TauCeti.haarProb Circle :=
        integral_finsetSum (Finset.range (m + 1)) fun r _ ↦ integrable_of_cont_circle
          (continuous_const.mul (continuous_coe_zpow_circle _))
      rw [hrew, hint_sum]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          (∫ t : Circle, (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
            ∂TauCeti.haarProb Circle) =
          if r = k then Qpoly.coeff r * (8 : ℂ) ^ r else 0 := fun r _ ↦ by
        have hiff : ((r : ℤ) - (k : ℤ) = 0) ↔ r = k := by
          rw [sub_eq_zero]; exact ⟨Int.ofNat.inj, congrArg Nat.cast⟩
        simp only [integral_const_mul, Circle.integral_zpow_haarProb, hiff]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hnorm_lhs : ‖Qpoly.coeff k‖ * (8 : ℝ) ^ k = ‖Qpoly.coeff k * (8 : ℂ) ^ k‖ := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have hint_norm : Integrable
        (fun t : Circle ↦ ‖(t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))‖)
        (TauCeti.haarProb Circle) :=
      integrable_of_cont_circle
        (((continuous_coe_zpow_circle (-(k : ℤ))).mul
          ((Qpoly.continuous.comp (continuous_const.mul continuous_subtypeVal)))).norm)
    calc ‖Qpoly.coeff k‖ * (8 : ℝ) ^ k
        = ‖∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))
            ∂TauCeti.haarProb Circle‖ := by rw [hnorm_lhs, hcoeff_int]
      _ ≤ ∫ t : Circle, ‖(t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))‖
            ∂TauCeti.haarProb Circle := norm_integral_le_integral_norm _
      _ ≤ ∫ _t : Circle, 3 * M ∂TauCeti.haarProb Circle := by
          refine integral_mono hint_norm (integrable_const _) fun t ↦ ?_
          rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
          exact hQ8 t
      _ = 3 * M := by simp
  have hdiff_bd : ‖Qpoly.eval 1 - Qpoly.eval 0‖ ≤ (3 / 7 : ℝ) * M := by
    have he1 : Qpoly.eval 1 = ∑ k ∈ Finset.range (m + 1), Qpoly.coeff k := by
      rw [hQ_eval_sum]; simp
    have he0 : Qpoly.eval 0 = Qpoly.coeff 0 := (Qpoly.coeff_zero_eq_eval_zero).symm
    rw [he1, he0, Finset.sum_range_succ', add_sub_cancel_right]
    calc ‖∑ k ∈ Finset.range m, Qpoly.coeff (k + 1)‖
        ≤ ∑ k ∈ Finset.range m, ‖Qpoly.coeff (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range m, (3 * M) * ((8 : ℝ)⁻¹) ^ (k + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hbd := hcoeff_bd (k + 1) (Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hk; omega))
          calc ‖Qpoly.coeff (k + 1)‖
              = (‖Qpoly.coeff (k + 1)‖ * (8 : ℝ) ^ (k + 1)) * ((8 : ℝ)⁻¹) ^ (k + 1) := by
                rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
            _ ≤ (3 * M) * ((8 : ℝ)⁻¹) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = (3 * M) * ∑ k ∈ Finset.range m, ((8 : ℝ)⁻¹) ^ (k + 1) := by rw [← Finset.mul_sum]
      _ ≤ (3 * M) * (7 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (geom_eighth_sum_le m) (by positivity)
      _ = (3 / 7 : ℝ) * M := by ring
  have hM_le : M ≤ G + (3 / 7 : ℝ) * M := by
    calc M = ‖Qpoly.eval 0‖ := by rw [hQ0]
      _ = ‖Qpoly.eval 1 - (Qpoly.eval 1 - Qpoly.eval 0)‖ := by ring_nf
      _ ≤ ‖Qpoly.eval 1‖ + ‖Qpoly.eval 1 - Qpoly.eval 0‖ := norm_sub_le _ _
      _ ≤ G + (3 / 7 : ℝ) * M := add_le_add (by rw [hQ1]; exact hgrid Q) hdiff_bd
  have hM_2G : M ≤ 2 * G := by
    have hG_nn : 0 ≤ G := le_trans (norm_nonneg _) (hgrid Q)
    linarith
  exact fun z ↦ (htorus z).trans hM_2G

private lemma le_sidonConstant_subset_sphere {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Finset (Fin n → ℤ)} (hS : S ⊆ torusAnalyticL1Sphere m n) (hS_ne : S.Nonempty) :
    √(S.card : ℝ) / (4 * √640 * √((n : ℝ) * (m : ℝ))) ≤
      PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum S) := by
  classical
  let K : ℕ := S.card
  have hK_pos : 0 < K := Finset.card_pos.mpr hS_ne
  have hK_R_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hn_R_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_R_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let αEnum : Fin K ≃ ↥S := Fintype.equivOfCardEq (by simp [K])
  let R : ℕ := 2 * (64 * m) ^ n
  let gridIdx : Fin R ≃ (Fin n → Fin (64 * m)) × Fin 2 :=
    Fintype.equivOfCardEq (by simp [R]; ring)
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let h : Fin R → Fin K → Bool → ℝ := fun r k b ↦
    let q := gridIdx r
    let monom : ℂ := ∏ j : Fin n, (gridPt (64 * m) (q.1 j) : ℂ) ^ ((αEnum k).val j)
    signVal b * (if q.2 = 0 then monom.re else monom.im)
  have hzero : ∀ r k, ∑ b : Bool, h r k b = 0 := fun r k ↦ by
    rw [Fintype.sum_bool]; dsimp [h, signVal]; ring
  have hbound : ∀ r k b, |h r k b| ≤ 1 := fun r k b ↦ by
    dsimp [h]
    let q := gridIdx r
    let monom : ℂ := ∏ j : Fin n, (gridPt (64 * m) (q.1 j) : ℂ) ^ ((αEnum k).val j)
    have hmon_norm : ‖monom‖ = 1 := by
      dsimp [monom]; rw [norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow]
    have hsign : |signVal b| = 1 := by cases b <;> simp [signVal]
    rw [abs_mul, hsign, one_mul]
    split_ifs
    · exact (Complex.abs_re_le_norm monom).trans_eq hmon_norm
    · exact (Complex.abs_im_le_norm monom).trans_eq hmon_norm
  obtain ⟨ω, hω⟩ := NormedSpace.JohnsonSzankowski.hoeffding_exists
    (ι := Bool) (by decide) K R h (fun _ ↦ 1) (fun _ ↦ zero_le_one) hzero hbound
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hω
  let B : ℝ := √(2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  let c : (Fin n → ℤ) → ℂ := fun α ↦
    if hα : α ∈ S then ((signVal (ω (αEnum.symm ⟨α, hα⟩)) : ℝ) : ℂ) else 0
  have hc_norm : ∀ α ∈ S, ‖c α‖ = 1 := fun α hα ↦ by
    dsimp [c]; rw [dite_eq_left_of_eq_true (eq_true hα), Complex.norm_real]
    cases ω (αEnum.symm ⟨α, hα⟩) <;> simp [signVal]
  have hc_val : ∀ k : Fin K, c (αEnum k).val = ((signVal (ω k) : ℝ) : ℂ) := fun k ↦ by
    dsimp [c]
    split_ifs with hmem
    · simp only [αEnum.symm_apply_apply]
    · exact absurd (αEnum k).property hmem
  have hS_nn : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j :=
    fun α hα ↦ (mem_torusAnalyticL1Sphere.mp (hS hα)).1
  have hgrid : ∀ Q : Fin n → Fin (64 * m),
      ‖PontryaginDual.evalTorusPoly S c (fun j ↦ (gridPt (64 * m) (Q j) : ℂ))‖ ≤ 2 * B :=
    fun Q ↦ by
    let z : Fin n → Circle := fun j ↦ gridPt (64 * m) (Q j)
    have heval : PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ)) =
        ∑ k : Fin K, ((signVal (ω k) : ℝ) : ℂ) *
          ∏ j : Fin n, (z j : ℂ) ^ ((αEnum k).val j) := by
      rw [PontryaginDual.evalTorusPoly_circle S hS_nn c z,
        ← Finset.sum_coe_sort S (fun α ↦ c α * ∏ j : Fin n, (z j : ℂ) ^ (α j)),
        ← Equiv.sum_comp αEnum]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (hc_val k)
    have hre : |(PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ))).re| ≤ B := by
      have hre_eq : (PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ))).re =
          ∑ k : Fin K, h (gridIdx.symm (Q, 0)) k (ω k) := by
        rw [heval, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [h]; rw [Equiv.apply_symm_apply]; simp [z]
      rw [hre_eq]; exact hω (gridIdx.symm (Q, 0))
    have him : |(PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ))).im| ≤ B := by
      have him_eq : (PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ))).im =
          ∑ k : Fin K, h (gridIdx.symm (Q, 1)) k (ω k) := by
        rw [heval, Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [h]; rw [Equiv.apply_symm_apply]
        have h10 : ((1 : Fin 2) = 0) = False := by decide
        simp [z, h10]
      rw [him_eq]; exact hω (gridIdx.symm (Q, 1))
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have htorus : ∀ z : Fin n → Circle,
      ‖PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ))‖ ≤ 4 * B := fun z ↦
    (norm_evalTorusPoly_subset_le_two_mul_grid hm hS c hgrid z).trans (by linarith)
  let χOf : (Fin n → ℤ) → PontryaginDual (Fin n → Circle) :=
    fun α ↦ PaperLib.PontryaginDual.piChar fun j ↦ PontryaginDual.zpowHom (α j)
  let pFun : C(Fin n → Circle, ℂ) := ∑ α ∈ S, c α • PontryaginDual.toContinuousMap (χOf α)
  have hp_mem :
      pFun ∈ PaperLib.PontryaginDual.trigPolySubmodule (PontryaginDual.torusSpectrum S) :=
    Submodule.sum_mem _ fun α hα ↦
      Submodule.smul_mem _ _ (PaperLib.PontryaginDual.toContinuousMap_mem_trigPolySubmodule
        (PontryaginDual.mem_torusSpectrum_iff.mpr ⟨α, hα, rfl⟩))
  let p : PaperLib.PontryaginDual.trigPolySubmodule (PontryaginDual.torusSpectrum S) :=
    ⟨pFun, hp_mem⟩
  have hp_norm : ‖p‖ ≤ 4 * B := by
    change ‖pFun‖ ≤ 4 * B
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦ ?_
    have hpz : pFun z = PontryaginDual.evalTorusPoly S c (fun j ↦ (z j : ℂ)) := by
      dsimp [pFun]
      rw [FunLike.coe_sum, Finset.sum_apply,
        PontryaginDual.evalTorusPoly_circle S hS_nn c z]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [smul_apply, PontryaginDual.toContinuousMap_apply, χOf,
        PaperLib.PontryaginDual.piChar_apply, PontryaginDual.zpowHom_apply, smul_eq_mul]
      congr 1
      change Circle.coeHom (∏ j : Fin n, z j ^ α j) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ Circle.coe_zpow (z j) (α j)
    rw [hpz]; exact htorus z
  have hcoeff_sum :
      ∑ γ ∈ PontryaginDual.torusSpectrum S,
        ‖PontryaginDual.fourierCoeff (p : C(Fin n → Circle, ℂ)) γ‖ = (K : ℝ) := by
    change ∑ γ ∈ PontryaginDual.torusSpectrum S, ‖PontryaginDual.fourierCoeff pFun γ‖ = (K : ℝ)
    rw [PontryaginDual.torusSpectrum_def, Finset.sum_map]
    have hcoeff : ∀ α ∈ S, PontryaginDual.fourierCoeff pFun (χOf α) = c α := fun α hα ↦ by
      rw [← PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply]
      change PaperLib.PontryaginDual.pontryaginFourierCoeffCLM (χOf α)
        (∑ β ∈ S, c β • PontryaginDual.toContinuousMap (χOf β)) = c α
      rw [map_sum]
      have hterm : ∑ β ∈ S, PaperLib.PontryaginDual.pontryaginFourierCoeffCLM (χOf α)
            (c β • PontryaginDual.toContinuousMap (χOf β)) =
          ∑ β ∈ S, if β = α then c β else 0 := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_smul, PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply,
          PontryaginDual.fourierCoeff_toContinuousMap, smul_eq_mul]
        simp only [χOf, PontryaginDual.piChar_zpowHom_injective.eq_iff, @eq_comm _ α β]
        split_ifs <;> simp
      rw [hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hα h)]
    calc ∑ α ∈ S, ‖PontryaginDual.fourierCoeff pFun (χOf α)‖
        = ∑ α ∈ S, ‖c α‖ := Finset.sum_congr rfl fun α hα ↦ by rw [hcoeff α hα]
      _ = ∑ _α ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun α hα ↦ hc_norm α hα
      _ = (K : ℝ) := by simp [K]
  have hK_le_sid :
      (K : ℝ) ≤ PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum S) * (4 * B) :=
    calc (K : ℝ)
        = ∑ γ ∈ PontryaginDual.torusSpectrum S,
            ‖PontryaginDual.fourierCoeff (p : C(Fin n → Circle, ℂ)) γ‖ := hcoeff_sum.symm
      _ ≤ PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum S) * ‖p‖ :=
          PontryaginDual.sum_norm_fourierCoeff_le_sidonConstant_mul_norm p
      _ ≤ PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum S) * (4 * B) :=
          mul_le_mul_of_nonneg_left hp_norm (PontryaginDual.sidonConstant_nonneg _)
  have hlog_bd : Real.log (2 * (R : ℝ) + 1) ≤ 320 * (n : ℝ) * (m : ℝ) := by
    have hpow_ge1 : (1 : ℝ) ≤ (64 * (m : ℝ)) ^ n :=
      one_le_pow₀ (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
    have h5n : (5 : ℝ) ≤ (5 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hn
    have h2R1 : 2 * (R : ℝ) + 1 ≤ (320 * (m : ℝ)) ^ n := by
      have hR_cast : (R : ℝ) = 2 * (64 * (m : ℝ)) ^ n := by dsimp [R]; push_cast; ring
      calc 2 * (R : ℝ) + 1
          = 4 * (64 * (m : ℝ)) ^ n + 1 := by rw [hR_cast]; ring
        _ ≤ 5 * (64 * (m : ℝ)) ^ n := by linarith
        _ ≤ (5 : ℝ) ^ n * (64 * (m : ℝ)) ^ n :=
            mul_le_mul_of_nonneg_right h5n (by positivity)
        _ = (320 * (m : ℝ)) ^ n := by rw [← mul_pow, ← mul_assoc]; norm_num
    have hlog1 : Real.log (2 * (R : ℝ) + 1) ≤ Real.log ((320 * (m : ℝ)) ^ n) :=
      Real.log_le_log (by positivity) h2R1
    have hlog2 : Real.log (320 * (m : ℝ)) ≤ 320 * (m : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc Real.log (2 * (R : ℝ) + 1)
        ≤ (n : ℝ) * Real.log (320 * (m : ℝ)) := by rwa [Real.log_pow] at hlog1
      _ ≤ (n : ℝ) * (320 * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 320 * (n : ℝ) * (m : ℝ) := by ring
  have hB_bd : B ≤ √640 * √(K : ℝ) * √((n : ℝ) * (m : ℝ)) := by
    have harg : 2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1) ≤
        640 * ((K : ℝ) * ((n : ℝ) * (m : ℝ))) := by
      calc 2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1)
          ≤ 2 * (K : ℝ) * (320 * (n : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = 640 * ((K : ℝ) * ((n : ℝ) * (m : ℝ))) := by ring
    calc B = √(2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1)) := rfl
      _ ≤ √(640 * ((K : ℝ) * ((n : ℝ) * (m : ℝ)))) := Real.sqrt_le_sqrt harg
      _ = √640 * √((K : ℝ) * ((n : ℝ) * (m : ℝ))) := Real.sqrt_mul (by norm_num) _
      _ = √640 * (√(K : ℝ) * √((n : ℝ) * (m : ℝ))) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg K)]
      _ = √640 * √(K : ℝ) * √((n : ℝ) * (m : ℝ)) := by ring
  have hK_le_sid' : (K : ℝ) ≤ PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum S) *
      (4 * √640 * √(K : ℝ) * √((n : ℝ) * (m : ℝ))) :=
    hK_le_sid.trans (mul_le_mul_of_nonneg_left (by linarith)
      (PontryaginDual.sidonConstant_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  have hmul : √(K : ℝ) * √(K : ℝ) ≤
      √(K : ℝ) * (PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum S) *
        (4 * √640 * √((n : ℝ) * (m : ℝ)))) := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
    linarith
  exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.mpr hK_R_pos)

/-! ### 3. Asymptotic Upper Bound on $\log(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}})$ -/

private lemma two_pow_cardFactors_le :
    ∀ n : ℕ, 1 ≤ n → 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  intro n
  refine Nat.strongRecOn n fun m ih hm1 ↦ ?_
  by_cases hm2 : m = 1
  · subst hm2; simp
  · obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hm2
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this; omega
    have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
    have hcf : ArithmeticFunction.cardFactors (p * q) = 1 + ArithmeticFunction.cardFactors q := by
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
        ArithmeticFunction.cardFactors_apply_prime hp]
    rw [hcf, pow_add, pow_one]
    exact Nat.mul_le_mul hp.two_le (ih q hq_lt hq_pos)

private lemma cardFactors_le_two_mul_log {x : ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    ArithmeticFunction.cardFactors n ≤ ⌊2 * Real.log x⌋₊ := by
  have h2pow := two_pow_cardFactors_le n hn1
  have hpowR : ((2 : ℝ) ^ ArithmeticFunction.cardFactors n) ≤ x :=
    (by exact_mod_cast h2pow : ((2 : ℝ) ^ ArithmeticFunction.cardFactors n) ≤ (n : ℝ)).trans hnx
  have hlog : (ArithmeticFunction.cardFactors n : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine Nat.le_floor ?_
  have hcf_nn : (0 : ℝ) ≤ ArithmeticFunction.cardFactors n := Nat.cast_nonneg _
  nlinarith

private lemma factorial_le_pow (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  exact_mod_cast Nat.factorial_le_pow k

private lemma tendsto_log_div_log_log :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (Real.log x)) atTop atTop := by
  have hlog := Real.tendsto_log_atTop
  have hllog := hlog.comp hlog
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
  have h_inv : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
    simpa [Function.comp_def, pow_one, one_mul, add_zero] using h
  have h_nhdsGT :
      Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h_inv, ?_⟩
    filter_upwards [hllog.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with x hll hl
    exact div_pos hll hl
  refine h_nhdsGT.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with x _
  simp [inv_div]

private lemma tendsto_L_atTop :
    Tendsto (fun x : ℝ ↦ √(Real.log x * Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (Filter.Tendsto.atTop_mul_atTop₀ Real.tendsto_log_atTop
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

private lemma tendsto_S_atTop :
    Tendsto (fun x : ℝ ↦ √(Real.log x / Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_div_log_log

private lemma tendsto_log_log_div_L :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / √(Real.log x * Real.log (Real.log x)))
      atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop
  have hllog := hlog.comp hlog
  refine (tendsto_inv_atTop_zero.comp tendsto_S_atTop).congr' ?_
  filter_upwards [hllog.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with x hll hl
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div hl.le, inv_div, Real.sqrt_mul hl.le]
  have hsq_ll : √(Real.log (Real.log x)) ≠ 0 := (Real.sqrt_pos.mpr hll).ne'
  have hsq_l : √(Real.log x) ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  field_simp [hsq_ll, hsq_l]
  exact Real.sq_sqrt hll.le

private lemma smooth_exp_factorial_lb {η S llx L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hS_pos : 0 < S) (hllx_pos : 0 < llx) (hL_eq : L = S * llx)
    (hC_bound : (2 / η) * |Real.log (8 / η)| ≤ llx)
    (hlog_S : Real.log S ≤ llx / 2)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_upper : (k : ℝ) ≤ √2 * S / (1 - 2 * η)) :
    Real.exp (-((1 + η) / (√2 * (1 - 2 * η)) * L)) ≤
      (η / 2) ^ (k - 1) / (k.factorial : ℝ) := by
  have h1m2η : 0 < 1 - 2 * η := by linarith
  have hk_R_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsq2_lt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk_le_2sq2S : (k : ℝ) ≤ 2 * √2 * S := by
    refine hk_upper.trans ?_
    rw [div_le_iff₀ h1m2η]
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * η := by linarith
    have hsq_nn : 0 ≤ √2 * S := by positivity
    nlinarith
  have h1 : (η / (2 * (k : ℝ))) ^ k ≤ (η / 2) ^ (k - 1) / (k.factorial : ℝ) := by
    have hη2_le1 : η / 2 ≤ 1 := by linarith
    have hpow_k : (η / 2) ^ k ≤ (η / 2) ^ (k - 1) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk1
      rw [hj, Nat.add_sub_cancel, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hη2_le1
    calc (η / (2 * (k : ℝ))) ^ k
        = (η / 2) ^ k / (k : ℝ) ^ k := by rw [div_mul_eq_div_div, div_pow]
      _ ≤ (η / 2) ^ (k - 1) / (k.factorial : ℝ) :=
          div_le_div₀ (by positivity) hpow_k
            (Nat.cast_pos.mpr (Nat.factorial_pos k)) (factorial_le_pow k)
  refine le_trans ?_ h1
  have hbase_pos : 0 < η / (2 * (k : ℝ)) := by positivity
  rw [← Real.rpow_natCast (η / (2 * (k : ℝ))) k, Real.rpow_def_of_pos hbase_pos]
  apply Real.exp_le_exp.mpr
  have hlog_inv : Real.log (η / (2 * (k : ℝ))) = -Real.log (2 * (k : ℝ) / η) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_inv]
  have h2k_le : 2 * (k : ℝ) / η ≤ (8 / η) * S := by
    calc 2 * (k : ℝ) / η
        ≤ 2 * (2 * √2 * S) / η := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk_le_2sq2S zero_le_two) hη0.le
      _ ≤ (8 * S) / η := div_le_div_of_nonneg_right (by nlinarith [hsq2_lt2.le]) hη0.le
      _ = (8 / η) * S := by ring
  have hlog_2k : Real.log (2 * (k : ℝ) / η) ≤ (1 + η) * llx / 2 := by
    have hlog_le1 : Real.log (2 * (k : ℝ) / η) ≤ Real.log ((8 / η) * S) :=
      Real.log_le_log (by positivity) h2k_le
    have hlog_prod : Real.log ((8 / η) * S) = Real.log (8 / η) + Real.log S :=
      Real.log_mul (by positivity) hS_pos.ne'
    have habs_le : Real.log (8 / η) ≤ η * llx / 2 := by
      have h := mul_le_mul_of_nonneg_left hC_bound (by positivity : 0 ≤ η / 2)
      have hcancel : (η / 2) * (2 / η) = 1 := by field_simp [hη0.ne']
      rw [← mul_assoc, hcancel, one_mul] at h
      exact (le_abs_self _).trans (by linarith)
    linarith
  have hlog_2k_nn : 0 ≤ (1 + η) * llx / 2 := by positivity
  have hmul_k : (k : ℝ) * Real.log (2 * (k : ℝ) / η) ≤
      ((1 + η) / (√2 * (1 - 2 * η))) * L := by
    calc (k : ℝ) * Real.log (2 * (k : ℝ) / η)
        ≤ (√2 * S / (1 - 2 * η)) * ((1 + η) * llx / 2) := by
          by_cases hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) / η)
          · exact mul_le_mul hk_upper hlog_2k hlog_nn (by positivity)
          · push Not at hlog_nn
            exact (mul_nonpos_of_nonneg_of_nonpos hk_R_pos.le hlog_nn.le).trans
              (mul_nonneg (by positivity) hlog_2k_nn)
      _ = ((1 + η) / (√2 * (1 - 2 * η))) * (S * llx) := by
          have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          have hne1 : 1 - 2 * η ≠ 0 := h1m2η.ne'
          have hne2 : √2 ≠ 0 := by positivity
          field_simp [hne1, hne2]
          rw [hsq2]
      _ = ((1 + η) / (√2 * (1 - 2 * η))) * L := by rw [hL_eq]
  linarith

private lemma sidon_lower_from_smooth_card {x z L A_exp : ℝ}
    (hx1 : 1 ≤ x) (hlx_ge16 : 16 ≤ Real.log x) (hz2 : 2 ≤ z)
    (hprod_ge4 : 4 ≤ x * Real.exp (-A_exp * L))
    (hsmooth_lb : (1 / 2 : ℝ) * x * Real.exp (-A_exp * L) ≤ ((Nat.smoothUpToReal x z).card : ℝ)) :
    √((x * Real.exp (-A_exp * L)) / (8 * Real.log x)) / (128 * √(z * (2 * Real.log x))) ≤
      dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) := by
  have hx_pos : 0 < x := by linarith
  have hz_pos : 0 < z := by linarith
  have hlx_pos : 0 < Real.log x := by linarith
  let M_max : ℕ := ⌊2 * Real.log x⌋₊
  have hM_max_ge1 : 1 ≤ M_max := Nat.le_floor (by norm_num; linarith)
  have hM_max_pos : (0 : ℝ) < M_max := Nat.cast_pos.mpr hM_max_ge1
  have hM_max_le : (M_max : ℝ) ≤ 2 * Real.log x := Nat.floor_le (by positivity)
  let J_all : Finset ℕ := (Nat.smoothUpToReal x z).erase 1
  have h1_mem : 1 ∈ Nat.smoothUpToReal x z := by
    rw [Nat.mem_smoothUpToReal_iff_prime_dvd]
    exact ⟨le_rfl, by simpa using hx1, fun p hp hdvd ↦ absurd (Nat.dvd_one.mp hdvd) hp.ne_one⟩
  have hJ_all_card : (J_all.card : ℝ) = ((Nat.smoothUpToReal x z).card : ℝ) - 1 := by
    have hc : J_all.card + 1 = (Nat.smoothUpToReal x z).card := Finset.card_erase_add_one h1_mem
    have hcR : (J_all.card : ℝ) + 1 = ((Nat.smoothUpToReal x z).card : ℝ) := by exact_mod_cast hc
    linarith
  have hJ_all_lb : (1 / 4 : ℝ) * x * Real.exp (-A_exp * L) ≤ (J_all.card : ℝ) := by
    linarith [hsmooth_lb, hprod_ge4, hJ_all_card]
  let shellSmooth (m : ℕ) : Finset ℕ := J_all.filter fun n ↦ ArithmeticFunction.cardFactors n = m
  have hpart : J_all = (Finset.Icc 1 M_max).biUnion shellSmooth := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_Icc, shellSmooth, Finset.mem_filter]
    refine ⟨fun hn ↦ ?_, fun ⟨_, _, hn, _⟩ ↦ hn⟩
    have hn_ne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    have hn_sm := Nat.mem_smoothUpToReal_iff_prime_dvd.mp (Finset.mem_erase.mp hn).2
    have hcf_pos : 1 ≤ ArithmeticFunction.cardFactors n := by
      by_contra h0
      have hz0 : ArithmeticFunction.cardFactors n = 0 := by omega
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hz0 with rfl | rfl <;>
        omega
    exact ⟨ArithmeticFunction.cardFactors n,
      ⟨hcf_pos, cardFactors_le_two_mul_log hn_sm.1 hn_sm.2.1⟩, hn, rfl⟩
  have hsum_shells : (J_all.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M_max, ((shellSmooth m).card : ℝ) := by
    exact_mod_cast (show J_all.card ≤ ∑ m ∈ Finset.Icc 1 M_max, (shellSmooth m).card by
      rw [hpart]; exact Finset.card_biUnion_le)
  obtain ⟨m₀, hm₀_mem, hm₀_ge⟩ : ∃ m₀ ∈ Finset.Icc 1 M_max,
      (J_all.card : ℝ) / (M_max : ℝ) ≤ ((shellSmooth m₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ m ∈ Finset.Icc 1 M_max, ((shellSmooth m).card : ℝ) <
        ∑ _m ∈ Finset.Icc 1 M_max, (J_all.card : ℝ) / (M_max : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM_max_ge1⟩⟩ hall
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_div_cancel₀ _ hM_max_pos.ne'] at hlt
    linarith
  obtain ⟨hm₀_1, hm₀_le⟩ := Finset.mem_Icc.mp hm₀_mem
  let J_m := shellSmooth m₀
  have hJm_card_lb : (x * Real.exp (-A_exp * L)) / (8 * Real.log x) ≤ (J_m.card : ℝ) := by
    calc (x * Real.exp (-A_exp * L)) / (8 * Real.log x)
        = ((1 / 4 : ℝ) * x * Real.exp (-A_exp * L)) / (2 * Real.log x) := by ring
      _ ≤ (J_all.card : ℝ) / (M_max : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _) hJ_all_lb hM_max_pos hM_max_le
      _ ≤ (J_m.card : ℝ) := hm₀_ge
  have hJm_ne : J_m.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hJm_card_lb))
  have hJm_sub_Icc : J_m ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦
    Finset.mem_Icc.mpr
      (Nat.mem_smoothUpToReal.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hn).1).2).1
  let r : ℕ := Nat.primeCounting ⌊z⌋₊
  have hr1 : 1 ≤ r :=
    nthPrime_le_iff_lt_primeCounting.mp (by rw [nthPrime_zero]; exact Nat.le_floor hz2)
  have hr_le_z : (r : ℝ) ≤ z := by
    have hsub : Nat.primesLE ⌊z⌋₊ ⊆ Finset.Icc 1 ⌊z⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
    have hnat : r ≤ ⌊z⌋₊ := by
      dsimp [r]
      rw [← Nat.primesLE_card_eq_primeCounting]
      simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hz_pos.le)
  have hJm_supp : ∀ n ∈ J_m, ∀ j ≥ r, primeExpFinsupp n j = 0 := by
    intro n hn j hj
    have hsm := Nat.mem_smoothUpToReal.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hn).1).2
    rw [primeExpFinsupp_apply, Int.ofNat_eq_zero]
    by_contra hfac
    have hp_mem : nthPrime j ∈ n.primeFactors :=
      Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hfac
    have hp_fl : nthPrime j ≤ ⌊z⌋₊ := Nat.le_floor (hsm.2 (nthPrime j) hp_mem)
    exact absurd (nthPrime_le_iff_lt_primeCounting.mp hp_fl) (not_lt.mpr hj)
  have hJm_inj : Set.InjOn (truncExpVec r) (J_m : Set ℕ) := by
    intro a ha b hb heq
    refine (primeExpFinsupp_eq_iff (Finset.mem_Icc.mp (hJm_sub_Icc ha)).1
      (Finset.mem_Icc.mp (hJm_sub_Icc hb)).1).mp ?_
    ext j
    by_cases hj : j < r
    · simpa only [truncExpVec_apply] using congrFun heq ⟨j, hj⟩
    · rw [hJm_supp a ha j (not_lt.mp hj), hJm_supp b hb j (not_lt.mp hj)]
  let S_m : Finset (Fin r → ℤ) := J_m.image (truncExpVec r)
  have hSm_card : S_m.card = J_m.card := Finset.card_image_of_injOn hJm_inj
  have hSm_sub : S_m ⊆ torusAnalyticL1Sphere m₀ r := by
    intro α hα
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hα
    rw [mem_torusAnalyticL1Sphere_iff_natAbs]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [truncExpVec_apply]; exact primeExpFinsupp_nonneg n j.val
    simp only [truncExpVec_apply]
    rw [← (Finset.mem_filter.mp hn).2, ← sum_primeExpFinsupp_eq_cardFactors n]
    have hmap : (∑ j : Fin r, (primeExpFinsupp n j.val).natAbs) =
        ∑ j ∈ Finset.univ.map Fin.valEmbedding, (primeExpFinsupp n j).natAbs :=
      (Finset.sum_map Finset.univ Fin.valEmbedding fun j ↦ (primeExpFinsupp n j).natAbs).symm
    rw [hmap]
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)
    · have hj_lt : j < r := by
        by_contra hge
        exact Finsupp.mem_support_iff.mp hj (hJm_supp n hn j (not_lt.mp hge))
      exact Finset.mem_map.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩
    · rw [Finsupp.notMem_support_iff.mp hj, Int.natAbs_zero]
  have hsid_jm : √(J_m.card : ℝ) / (4 * √640 * √((r : ℝ) * (m₀ : ℝ))) ≤
      dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) := by
    have hmono := dirichletSidonConstant_mono hJm_sub_Icc
    rw [dirichletSidonConstant_eq_torus_sidonConstant hJm_supp] at hmono
    rw [← hSm_card]
    exact (le_sidonConstant_subset_sphere hm₀_1 hr1 hSm_sub (hJm_ne.image _)).trans hmono
  have hrm_le : (r : ℝ) * (m₀ : ℝ) ≤ z * (2 * Real.log x) :=
    mul_le_mul hr_le_z ((Nat.cast_le.mpr hm₀_le).trans hM_max_le)
      (Nat.cast_nonneg _) hz_pos.le
  have h4_640 : 4 * √640 ≤ 128 := by
    have : √640 ≤ (32 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hden_le : 4 * √640 * √((r : ℝ) * (m₀ : ℝ)) ≤ 128 * √(z * (2 * Real.log x)) :=
    mul_le_mul h4_640 (Real.sqrt_le_sqrt hrm_le) (Real.sqrt_nonneg _) (by norm_num)
  exact (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hJm_card_lb)
    (by positivity) hden_le).trans hsid_jm

private lemma log_div_sidon_le_of_lb {x L A_exp Sid : ℝ}
    (hx_pos : 0 < x) (hlx_pos : 0 < Real.log x) (hL_pos : 0 < L) (hSid_pos : 0 < Sid)
    (hsid_lb : √((x * Real.exp (-A_exp * L)) / (8 * Real.log x)) /
        (128 * √(Real.exp (L / √2) * (2 * Real.log x))) ≤ Sid) :
    Real.log (√x / Sid) / L ≤
      8 / L + Real.log (Real.log x) / L + (A_exp / 2 + 1 / (2 * √2)) := by
  set lx := Real.log x
  set z := Real.exp (L / √2)
  have hz_pos : 0 < z := Real.exp_pos _
  have hquot_le : √x / Sid ≤
      512 * lx * Real.exp ((A_exp / 2 + 1 / (2 * √2)) * L) := by
    have hlhs_pos : 0 < √((x * Real.exp (-A_exp * L)) / (8 * lx)) / (128 * √(z * (2 * lx))) :=
      by positivity
    have hdiv_le : √x / Sid ≤
        √x / (√((x * Real.exp (-A_exp * L)) / (8 * lx)) / (128 * √(z * (2 * lx)))) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hlhs_pos hsid_lb
    refine hdiv_le.trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hx_pos.le, Real.sqrt_mul hz_pos.le]
    have hsq_exp1 : √(Real.exp (-A_exp * L)) = Real.exp (-A_exp * L / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    have hsq_z : √z = Real.exp (L / (2 * √2)) := by
      dsimp [z]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hsq_8lx : √(8 * lx) * √(2 * lx) = 4 * lx := by
      have : (8 * lx) * (2 * lx) = (4 * lx) ^ 2 := by ring
      rw [← Real.sqrt_mul (by positivity), this, Real.sqrt_sq (by positivity)]
    rw [hsq_exp1, hsq_z]
    have hsx_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hexp_ne : Real.exp (-A_exp * L / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    have hnum : √x * (128 * (Real.exp (L / (2 * √2)) * √(2 * lx))) * √(8 * lx) =
        √x * (512 * lx * Real.exp (L / (2 * √2))) := by
      calc √x * (128 * (Real.exp (L / (2 * √2)) * √(2 * lx))) * √(8 * lx)
          = √x * (128 * Real.exp (L / (2 * √2)) * (√(8 * lx) * √(2 * lx))) := by ring
        _ = √x * (512 * lx * Real.exp (L / (2 * √2))) := by rw [hsq_8lx]; ring
    rw [hnum, mul_div_mul_left _ _ hsx_ne, div_eq_iff hexp_ne]
    calc 512 * lx * Real.exp (L / (2 * √2))
        = 512 * lx * (Real.exp ((A_exp / 2 + 1 / (2 * √2)) * L) *
            Real.exp (-A_exp * L / 2)) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
      _ = 512 * lx * Real.exp ((A_exp / 2 + 1 / (2 * √2)) * L) *
            Real.exp (-A_exp * L / 2) := by ring
  have hlog_quot : Real.log (√x / Sid) ≤
      Real.log 512 + Real.log lx + (A_exp / 2 + 1 / (2 * √2)) * L := by
    have hq_pos : 0 < √x / Sid := div_pos (Real.sqrt_pos.mpr hx_pos) hSid_pos
    calc Real.log (√x / Sid)
        ≤ Real.log (512 * lx * Real.exp ((A_exp / 2 + 1 / (2 * √2)) * L)) :=
          Real.log_le_log hq_pos hquot_le
      _ = Real.log (512 * lx) + Real.log (Real.exp ((A_exp / 2 + 1 / (2 * √2)) * L)) :=
          Real.log_mul (by positivity) (Real.exp_pos _).ne'
      _ = Real.log 512 + Real.log lx + (A_exp / 2 + 1 / (2 * √2)) * L := by
          rw [Real.log_mul (by norm_num) hlx_pos.ne', Real.log_exp]
  have hlog512_le : Real.log 512 ≤ 8 := by
    have : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [this, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  calc Real.log (√x / Sid) / L
      ≤ (8 + Real.log lx + (A_exp / 2 + 1 / (2 * √2)) * L) / L :=
        div_le_div_of_nonneg_right (by linarith) hL_pos.le
    _ = 8 / L + Real.log lx / L + (A_exp / 2 + 1 / (2 * √2)) := by
        field_simp [hL_pos.ne']

private lemma dirichlet_sidon_lower_core {ε x lx llx L S : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hx_ge1 : 1 ≤ x) (hlx_eq : lx = Real.log x) (hllx_eq : llx = Real.log lx)
    (hlx_ge16 : 16 ≤ lx) (hllx_ge16 : 16 ≤ llx)
    (hL_ge64 : 64 ≤ L) (hL_ge_eps : 256 / ε ≤ L)
    (hS_ge8 : 8 ≤ S) (hS_ge_eps : 32 / ε ≤ S)
    (hll_eta_eps : 4800 / ε ≤ llx)
    (hll_abs : (16 / ε) * |Real.log (64 / ε)| + 32 ≤ llx)
    (hL_eq : L = S * llx) (hSL_eq : S * L = lx)
    (hlog_S : Real.log S ≤ llx / 2)
    (hll_div : llx / L < ε / 32) :
    Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) / L ≤ 1 / √2 + ε := by
  have hx_pos : 0 < x := by linarith
  have hlx_pos : 0 < lx := by linarith
  have hllx_pos : 0 < llx := by linarith
  have hL_pos : 0 < L := by linarith
  have hS_pos : 0 < S := by linarith
  have hsq2_lt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_ge1 : 1 ≤ √2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  have hη0 : 0 < ε / 8 := by positivity
  have hη1 : ε / 8 ≤ 1 / 4 := by linarith
  have h1m2η : 0 < 1 - 2 * (ε / 8) := by linarith
  have h1mη : 0 < 1 - ε / 8 := by linarith
  have hz_pos : 0 < Real.exp (L / √2) := Real.exp_pos _
  have hz_ge2 : 2 ≤ Real.exp (L / √2) := by
    have hL2 : 1 ≤ L / √2 := by rw [one_le_div (by positivity)]; linarith
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
      _ ≤ Real.exp (L / √2) := Real.exp_le_exp.mpr hL2
  obtain ⟨k, hk1, hk_gt, hk_upper⟩ : ∃ k : ℕ, 1 ≤ k ∧
      √2 * S / (1 - ε / 8) + 1 < (k : ℝ) ∧ (k : ℝ) ≤ √2 * S / (1 - 2 * (ε / 8)) := by
    refine ⟨⌊√2 * S / (1 - ε / 8)⌋₊ + 2, by omega, ?_, ?_⟩
    · push_cast; linarith [Nat.lt_floor_add_one (√2 * S / (1 - ε / 8))]
    · have hk_le : ((⌊√2 * S / (1 - ε / 8)⌋₊ + 2 : ℕ) : ℝ) ≤ √2 * S / (1 - ε / 8) + 2 := by
        push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ √2 * S / (1 - ε / 8))]
      have h1 : (2 : ℝ) ≤ √2 * S * (ε / 8) / ((1 - ε / 8) * (1 - 2 * (ε / 8))) := by
        have hSη : 4 ≤ S * (ε / 8) := by
          have := (div_le_iff₀ hε).mp hS_ge_eps; linarith
        rw [le_div_iff₀ (mul_pos h1mη h1m2η)]
        have hprod : (1 - ε / 8) * (1 - 2 * (ε / 8)) ≤ 1 := by nlinarith
        nlinarith
      have hdiff : √2 * S / (1 - 2 * (ε / 8)) - √2 * S / (1 - ε / 8) =
          √2 * S * (ε / 8) / ((1 - ε / 8) * (1 - 2 * (ε / 8))) := by
        rw [div_sub_div _ _ h1m2η.ne' h1mη.ne', mul_comm (1 - 2 * (ε / 8)) (1 - ε / 8)]
        congr 1; ring
      linarith
  have hk_le_2sq2S : (k : ℝ) ≤ 2 * √2 * S := by
    refine hk_upper.trans ?_
    rw [div_le_iff₀ h1m2η]
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * (ε / 8) := by linarith
    have hsq_nn : 0 ≤ √2 * S := by positivity
    nlinarith
  have hlogz_ge_k : 120 * (k : ℝ) / (ε / 8) ≤ Real.log (Real.exp (L / √2)) := by
    rw [Real.log_exp, hL_eq]
    have hstep1 : 120 * (k : ℝ) / (ε / 8) ≤ 120 * (2 * √2 * S) / (ε / 8) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_2sq2S (by norm_num)) hη0.le
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ hη0 (by positivity)]
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hll_mul : 600 ≤ llx * (ε / 8) := by
      have := (div_le_iff₀ hε).mp hll_eta_eps; linarith
    have hlhs : 120 * (2 * √2 * S) * √2 = 480 * S := by
      calc 120 * (2 * √2 * S) * √2 = 240 * (√2 * √2) * S := by ring
        _ = 480 * S := by rw [hsq2]; ring
    rw [hlhs]; nlinarith
  have hXz : x ≤ (Real.exp (L / √2)) ^ buchstabExp (ε / 8) k := by
    have huk_gt : √2 * S < buchstabExp (ε / 8) k := by
      dsimp [buchstabExp]
      have hkm1 : √2 * S / (1 - ε / 8) < (k : ℝ) - 1 := by linarith
      have hmul := mul_lt_mul_of_pos_left hkm1 h1mη
      rw [mul_div_cancel₀ _ h1mη.ne'] at hmul; linarith
    calc x = Real.exp lx := by rw [hlx_eq]; exact (Real.exp_log hx_pos).symm
      _ = Real.exp ((L / √2) * (√2 * S)) := by
          congr 1; have hs2 : √2 ≠ 0 := by positivity
          calc lx = S * L := hSL_eq.symm
            _ = (L / √2) * (√2 * S) := by field_simp [hs2]
      _ ≤ Real.exp ((L / √2) * buchstabExp (ε / 8) k) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huk_gt.le (by positivity))
      _ = (Real.exp (L / √2)) ^ buchstabExp (ε / 8) k := by
          rw [Real.rpow_def_of_pos hz_pos, Real.log_exp]
  have hsmooth_card :=
    buchstab_smooth_lower hη0 hη1 k hk1 (Real.exp (L / √2)) hz_pos hlogz_ge_k x hx_ge1 hXz
  have hC_bound : (2 / (ε / 8)) * |Real.log (8 / (ε / 8))| ≤ llx := by
    have h2η : 2 / (ε / 8) = 16 / ε := by ring
    have h8η : 8 / (ε / 8) = 64 / ε := by ring
    rw [h2η, h8η]; linarith
  have hpow_fac :=
    smooth_exp_factorial_lb hη0 hη1 hS_pos hllx_pos hL_eq hC_bound hlog_S hk1 hk_upper
  obtain ⟨A_exp, hA_eq, hA_le3⟩ : ∃ A_exp : ℝ,
      A_exp = (1 + ε / 8) / (√2 * (1 - 2 * (ε / 8))) ∧ A_exp ≤ 3 := by
    refine ⟨(1 + ε / 8) / (√2 * (1 - 2 * (ε / 8))), rfl, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 + ε / 8 ≤ (5 / 4 : ℝ) := by linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (ε / 8) := by linarith
    calc 1 + ε / 8 ≤ 5 / 4 := h1
      _ ≤ 3 * (1 * (1 / 2)) := by norm_num
      _ ≤ 3 * (√2 * (1 - 2 * (ε / 8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq2_ge1 h2 (by norm_num) (by positivity))
            (by norm_num)
  rw [← hA_eq] at hpow_fac
  have hsmooth_lb : (1 / 2 : ℝ) * x * Real.exp (-A_exp * L) ≤
      ((Nat.smoothUpToReal x (Real.exp (L / √2))).card : ℝ) := by
    have hrew : (1 / 2 : ℝ) * ((ε / 8) / 2) ^ (k - 1) * (x / (k.factorial : ℝ)) =
        (1 / 2 : ℝ) * x * (((ε / 8) / 2) ^ (k - 1) / (k.factorial : ℝ)) := by ring
    rw [hrew] at hsmooth_card
    have hexp_eq : Real.exp (-A_exp * L) = Real.exp (-(A_exp * L)) := by
      congr 1; ring
    rw [hexp_eq]
    exact (mul_le_mul_of_nonneg_left hpow_fac (mul_nonneg (by norm_num) hx_pos.le)).trans
      hsmooth_card
  have hprod_ge4 : 4 ≤ x * Real.exp (-A_exp * L) := by
    have h4L_le_lx : 4 * L ≤ lx := by
      calc 4 * L ≤ S * L := mul_le_mul_of_nonneg_right (by linarith [hS_ge8]) hL_pos.le
        _ = lx := hSL_eq
    have hx_ge_exp4L : Real.exp (4 * L) ≤ x := by
      rw [hlx_eq] at h4L_le_lx
      exact (Real.exp_le_exp.mpr h4L_le_lx).trans_eq (Real.exp_log hx_pos)
    have h1L : (4 : ℝ) ≤ Real.exp (1 * L) :=
      (by linarith [hL_ge64] : (4 : ℝ) ≤ 1 + 1 * L).trans
        (by linarith [Real.add_one_le_exp (1 * L)])
    have hsub_ge : 1 * L ≤ (4 - A_exp) * L :=
      mul_le_mul_of_nonneg_right (by linarith [hA_le3]) hL_pos.le
    calc (4 : ℝ) ≤ Real.exp (1 * L) := h1L
      _ ≤ Real.exp ((4 - A_exp) * L) := Real.exp_le_exp.mpr hsub_ge
      _ = Real.exp (4 * L) * Real.exp (-A_exp * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ x * Real.exp (-A_exp * L) :=
          mul_le_mul_of_nonneg_right hx_ge_exp4L (Real.exp_pos _).le
  have hlx_ge16' : 16 ≤ Real.log x := hlx_eq ▸ hlx_ge16
  have hsid_lb := sidon_lower_from_smooth_card hx_ge1 hlx_ge16' hz_ge2 hprod_ge4 hsmooth_lb
  have hIcc_ne : (Finset.Icc 1 ⌊x⌋₊).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩⟩
  have hSid_pos : 0 < dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) := zero_lt_one.trans_le
    (dirichletSidonConstant_bounds_of_nonempty (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) hIcc_ne).1
  have hdiv_L := log_div_sidon_le_of_lb hx_pos (hlx_eq ▸ hlx_pos) hL_pos hSid_pos hsid_lb
  rw [← hlx_eq, ← hllx_eq] at hdiv_L
  have h8_div_L : 8 / L ≤ ε / 32 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num)]
    have hmul := (div_le_iff₀ hε).mp hL_ge_eps
    linarith
  have hcoef_le : A_exp / 2 + 1 / (2 * √2) ≤ 1 / √2 + ε / 2 := by
    have hden_pos : 0 < 2 * √2 * (1 - 2 * (ε / 8)) := by positivity
    have hrew1 : (1 + ε / 8) / (√2 * (1 - 2 * (ε / 8))) / 2 =
        (1 + ε / 8) / (2 * √2 * (1 - 2 * (ε / 8))) := by
      rw [div_div, mul_comm (√2 * (1 - 2 * (ε / 8))) 2, ← mul_assoc]
    have hrew2 : 1 / (2 * √2) - 1 / √2 = -(1 / (2 * √2)) := by
      have h : 1 / √2 = 2 / (2 * √2) := by
        simpa only [mul_one] using (mul_div_mul_left 1 √2 (two_ne_zero (α := ℝ))).symm
      rw [h]; ring
    have hrew3 : -(1 / (2 * √2)) = (-(1 - 2 * (ε / 8))) / (2 * √2 * (1 - 2 * (ε / 8))) := by
      rw [neg_div]
      exact congrArg Neg.neg ((div_eq_div_iff (by positivity) hden_pos.ne').mpr (by ring))
    have hdiff : A_exp / 2 + 1 / (2 * √2) - 1 / √2 =
        3 * (ε / 8) / (2 * √2 * (1 - 2 * (ε / 8))) := by
      rw [hA_eq, add_sub_assoc, hrew1, hrew2, hrew3, ← add_div]
      congr 1; ring
    have hden_ge1 : 1 ≤ 2 * √2 * (1 - 2 * (ε / 8)) := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * (ε / 8) := by linarith
      calc (1 : ℝ) = 2 * 1 * (1 / 2) := by norm_num
        _ ≤ 2 * √2 * (1 - 2 * (ε / 8)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq2_ge1 zero_le_two) h12
              (by norm_num) (by positivity)
    have hbound_3η : 3 * (ε / 8) / (2 * √2 * (1 - 2 * (ε / 8))) ≤ 3 * (ε / 8) :=
      div_le_self (by positivity) hden_ge1
    linarith [hdiff, hbound_3η]
  linarith [hdiv_L, h8_div_L, hll_div, hcoef_le]

private lemma dirichlet_sidon_lower_pointwise {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hx : Real.exp (Real.exp 16) ≤ x)
    (hll_ge : max 16 (max (4800 / ε) ((16 / ε) * |Real.log (64 / ε)| + 32)) ≤
      Real.log (Real.log x))
    (hS_ge : max (32 / ε) 8 ≤ √(Real.log x / Real.log (Real.log x)))
    (hL_ge : max 64 (256 / ε) ≤ √(Real.log x * Real.log (Real.log x)))
    (hll_div : Real.log (Real.log x) / √(Real.log x * Real.log (Real.log x)) < ε / 32) :
    Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) /
      √(Real.log x * Real.log (Real.log x)) ≤ 1 / √2 + ε := by
  have hlx_ge16 : 16 ≤ Real.log x := by
    have : Real.exp 16 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at h
    linarith [Real.add_one_le_exp (16 : ℝ)]
  have hlx_pos : 0 < Real.log x := by linarith
  have hllx_ge16 : 16 ≤ Real.log (Real.log x) := le_trans (le_max_left _ _) hll_ge
  have hllx_pos : 0 < Real.log (Real.log x) := by linarith
  have hx_ge1 : 1 ≤ x := by
    have hexp4 : (4 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have hexp_exp : Real.exp 16 ≤ Real.exp (Real.exp 16) := by
      linarith [Real.add_one_le_exp (Real.exp 16)]
    linarith
  have hL_eq : √(Real.log x * Real.log (Real.log x)) =
      √(Real.log x / Real.log (Real.log x)) * Real.log (Real.log x) := by
    rw [Real.sqrt_div hlx_pos.le, Real.sqrt_mul hlx_pos.le]
    have hs : √(Real.log (Real.log x)) ≠ 0 := (Real.sqrt_pos.mpr hllx_pos).ne'
    field_simp [hs]
    exact Real.sq_sqrt hllx_pos.le
  have hSL_eq : √(Real.log x / Real.log (Real.log x)) *
      √(Real.log x * Real.log (Real.log x)) = Real.log x := by
    rw [Real.sqrt_div hlx_pos.le, Real.sqrt_mul hlx_pos.le]
    have hs : √(Real.log (Real.log x)) ≠ 0 := (Real.sqrt_pos.mpr hllx_pos).ne'
    field_simp [hs]
    exact Real.sq_sqrt hlx_pos.le
  have hlog_S : Real.log √(Real.log x / Real.log (Real.log x)) ≤
      Real.log (Real.log x) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos hlx_pos hllx_pos),
      Real.log_div hlx_pos.ne' hllx_pos.ne']
    linarith [Real.log_pos (by linarith : 1 < Real.log (Real.log x))]
  exact dirichlet_sidon_lower_core hε hε8 hx_ge1 rfl rfl hlx_ge16 hllx_ge16
    (le_trans (le_max_left _ _) hL_ge) (le_trans (le_max_right _ _) hL_ge)
    (le_trans (le_max_right _ _) hS_ge) (le_trans (le_max_left _ _) hS_ge)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hll_ge))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hll_ge))
    hL_eq hSL_eq hlog_S hll_div

/-- **Smooth-shell Kahane–Salem–Zygmund asymptotic upper bound** on the normalized full-interval
Dirichlet Sidon ratio: for every $\varepsilon > 0$, eventually for large $x$,
$$\frac{\log\bigl(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})\bigr)}
       {\sqrt{\log x \log\log x}}
  \le \frac{1}{\sqrt{2}} + \varepsilon.$$ -/
theorem dirichlet_sidon_lower_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) /
        √(Real.log x * Real.log (Real.log x)) ≤ 1 / √2 + ε := by
  set ε₀ : ℝ := min ε (1 / 8)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le8 : ε₀ ≤ 1 / 8 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hllog_atTop : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 16)),
    hllog_atTop.eventually_ge_atTop
      (max 16 (max (4800 / ε₀) ((16 / ε₀) * |Real.log (64 / ε₀)| + 32))),
    tendsto_S_atTop.eventually_ge_atTop (max (32 / ε₀) 8),
    tendsto_L_atTop.eventually_ge_atTop (max 64 (256 / ε₀)),
    tendsto_log_log_div_L.eventually (eventually_lt_nhds (by positivity : 0 < ε₀ / 32))]
    with x hx hll hS hL hdiv
  exact (dirichlet_sidon_lower_pointwise hε₀_pos hε₀_le8 hx hll hS hL hdiv).trans (by linarith)

end SteinhausMultiplicative

end
