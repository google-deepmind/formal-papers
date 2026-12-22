module

public import PaperLib.Algebra.Order.StrassenCatalytic
public import Mathlib.LinearAlgebra.LinearPMap

import TauCeti.LinearAlgebra.LinearPMap.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Rational Hahn–Banach Extension, Multiplicative Extreme Points, and Strassen's Spectral Theorem

This module proves Strassen's asymptotic spectrum duality theorem
(`Order.strassen_asymptotic_spectrum_theorem`) unconditionally under standard Lean axioms for every
Strassen-preordered commutative semiring `(S, ≤)`:
1. A `ℚ`-linear Hahn–Banach extension theorem (`Order.exists_ratLinear_extension_le`) for
   subadditive, positively `ℚ`-homogeneous real functionals via `LinearPMap` and Zorn's lemma.
2. The Strassen order-unit gauge (`Order.strassenGauge`) on `Order.StrassenAlgebra S` and state
   realization (`Order.exists_state_apply_eq_strassenGauge`).
3. Multiplicativity of every extreme point of `Order.stateSpace (1 : StrassenAlgebra S)`
   (`Order.extremePoints_stateSpace_multiplicative`) and extraction of points of
   `Order.AsymptoticSpectrum S` (`Order.asymptoticSpectrumOfStateSpace`).
4. Full duality (`Order.nonempty_asymptoticSpectrum`,
   `Order.exists_asymptoticSpectrum_eq_asymptoticSemiringRank`,
   `Order.exists_asymptoticSpectrum_eq_asymptoticSemiringSubrank`,
   `Order.strassen_asymptotic_spectrum_theorem`).

## Main declarations

- `Order.exists_ratLinear_extension_le`: `ℚ`-linear Hahn–Banach dominated extension theorem.
- `Order.strassenGauge`: infimum rational upper bound relative to `1` in `Order.StrassenAlgebra S`.
- `Order.rat_smul_one_le_iff`: characterization `q₁ • 1 ≤ q₂ • 1 ↔ q₁ ≤ q₂` in
  `StrassenAlgebra S`.
- `Order.exists_state_apply_eq_strassenGauge`: existence of a normalized state achieving
  `strassenGauge`.
- `Order.multiplicativeStateSpace`: multiplicative elements in `Order.stateSpace 1`.
- `Order.extremePoints_stateSpace_multiplicative`: every extreme point of `Order.stateSpace 1`
  is multiplicative.
- `Order.strassen_asymptotic_spectrum_theorem`: Strassen's asymptotic spectrum theorem for
  `R̃` and `Q̃`.

## References

* Yeow Meng Chee, Quoc Tung Le, Hoang Ta, *On the Asymptotic Nonnegative Rank of Matrices and
  its Applications in Information Theory*, arXiv:2308.07187 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Order

/-! ### 1. Rational Hahn–Banach Extension Theorem -/

section RatHahnBanach

private lemma ratLinear_step {E : Type*} [AddCommGroup E] [Module ℚ E]
    (p : E → ℝ) (hp_add : ∀ x y : E, p (x + y) ≤ p x + p y)
    (hp_smul : ∀ (c : ℚ) (x : E), 0 < c → p (c • x) = (c : ℝ) * p x)
    (m : E →ₛₗ.[Rat.castHom ℝ] ℝ) (hm : ∀ x : m.domain, m x ≤ p (x : E))
    (hdom : m.domain ≠ ⊤) :
    ∃ m' : E →ₛₗ.[Rat.castHom ℝ] ℝ, m < m' ∧ ∀ x : m'.domain, m' x ≤ p (x : E) := by
  have hy_ex : ∃ y : E, y ∉ m.domain := by
    by_contra! hall
    exact hdom (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨y, hy⟩ := hy_ex
  let Sn : Set ℝ := Set.range fun x : m.domain ↦ m x - p ((x : E) - y)
  let Sp : Set ℝ := Set.range fun x : m.domain ↦ p ((x : E) + y) - m x
  have hSn_ne : Sn.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hSp_ne : Sp.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hsep : ∀ a ∈ Sn, ∀ b ∈ Sp, a ≤ b := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    have h1 : m (x₁ + x₂) ≤ p ((x₁ : E) + x₂) := hm (x₁ + x₂)
    have h2 : p ((x₁ : E) + x₂) ≤ p ((x₁ : E) - y) + p ((x₂ : E) + y) := by
      have heq : (x₁ : E) + x₂ = ((x₁ : E) - y) + ((x₂ : E) + y) := by abel
      rw [heq]
      exact hp_add _ _
    have h3 : m (x₁ + x₂) = m x₁ + m x₂ := m.map_add x₁ x₂
    linarith
  obtain ⟨r, hle_r, hr_le⟩ := exists_between_of_forall_le hSn_ne hSp_ne hsep
  let m' : E →ₛₗ.[Rat.castHom ℝ] ℝ := m.supSpanSingleton y r hy
  refine ⟨m', lt_iff_le_not_ge.2 ⟨m.left_le_sup _ _, fun H ↦ ?_⟩, ?_⟩
  · have Hdom := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      singleton_subset_iff] at Hdom
    exact hy Hdom.2
  · intro z
    obtain ⟨s, c, hz_eq, hm'_eq⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton m r hy z
    have hm'_real : m' z = m s + (c : ℝ) * r := by
      change m.supSpanSingleton y r hy z = m s + ((Rat.castHom ℝ) c) • r at hm'_eq
      simpa [smul_eq_mul] using hm'_eq
    rw [hm'_real, hz_eq]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · let k : ℚ := -c
      have hk_pos : 0 < k := neg_pos.mpr hc
      have hk_ne : k ≠ 0 := hk_pos.ne'
      have hsr : m (k⁻¹ • s) - p (k⁻¹ • (s : E) - y) ≤ r := by
        simpa [Submodule.coe_smul] using hle_r ⟨k⁻¹ • s, rfl⟩
      have hm_smul : m (k⁻¹ • s) = (k⁻¹ : ℝ) * m s := by
        rw [m.map_smulₛₗ]
        change ((Rat.castHom ℝ) k⁻¹) * m s = (k⁻¹ : ℝ) * m s
        simp
      have hp_smul' : (k : ℝ) * p (k⁻¹ • (s : E) - y) = p ((s : E) + c • y) := by
        rw [← hp_smul k _ hk_pos]
        congr 1
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
        change (s : E) - (-c) • y = (s : E) + c • y
        rw [neg_smul, sub_neg_eq_add]
      have hmul : (k : ℝ) * (m (k⁻¹ • s) - p (k⁻¹ • (s : E) - y)) ≤ (k : ℝ) * r :=
        mul_le_mul_of_nonneg_left hsr (Rat.cast_nonneg.mpr hk_pos.le)
      have hk_cast : (k : ℝ) = -(c : ℝ) := by dsimp [k]; push_cast; rfl
      have hms : (k : ℝ) * m (k⁻¹ • s) = m s := by
        rw [hm_smul]
        have hk0 : (k : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hk_ne
        field_simp
      rw [mul_sub, hms, hp_smul', hk_cast] at hmul
      change m s + (c : ℝ) * r ≤ p ((s : E) + c • y)
      linarith
    · simp only [Rat.cast_zero, zero_mul, add_zero, zero_smul]
      exact hm s
    · have hrs : r ≤ p (c⁻¹ • (s : E) + y) - m (c⁻¹ • s) := by
        simpa [Submodule.coe_smul] using hr_le ⟨c⁻¹ • s, rfl⟩
      have hc_ne : c ≠ 0 := hc.ne'
      have hm_smul : m (c⁻¹ • s) = (c⁻¹ : ℝ) * m s := by
        rw [m.map_smulₛₗ]
        change ((Rat.castHom ℝ) c⁻¹) * m s = (c⁻¹ : ℝ) * m s
        simp
      have hp_smul' : (c : ℝ) * p (c⁻¹ • (s : E) + y) = p ((s : E) + c • y) := by
        rw [← hp_smul c _ hc]
        congr 1
        simp only [smul_add, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      have hmul : (c : ℝ) * r ≤ (c : ℝ) * (p (c⁻¹ • (s : E) + y) - m (c⁻¹ • s)) :=
        mul_le_mul_of_nonneg_left hrs (Rat.cast_nonneg.mpr hc.le)
      have hms : (c : ℝ) * m (c⁻¹ • s) = m s := by
        rw [hm_smul]
        have hc0 : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
        field_simp
      rw [mul_sub, hp_smul', hms] at hmul
      change m s + (c : ℝ) * r ≤ p ((s : E) + c • y)
      linarith

/-- Rational Hahn–Banach theorem: any `ℚ`-linear functional defined on a subspace of a `ℚ`-vector
space `E` and dominated there by a subadditive, positively `ℚ`-homogeneous real function `p`
extends to a global `ℚ`-linear functional `g : E →ₛₗ[Rat.castHom ℝ] ℝ` dominated by `p`
everywhere on `E`. -/
theorem exists_ratLinear_extension_le {E : Type*} [AddCommGroup E] [Module ℚ E]
    (f : E →ₛₗ.[Rat.castHom ℝ] ℝ) (p : E → ℝ)
    (hp_add : ∀ x y : E, p (x + y) ≤ p x + p y)
    (hp_smul : ∀ (c : ℚ) (x : E), 0 < c → p (c • x) = (c : ℝ) * p x)
    (hf : ∀ x : f.domain, f x ≤ p (x : E)) :
    ∃ g : E →ₛₗ[Rat.castHom ℝ] ℝ, (∀ x : f.domain, g x = f x) ∧ ∀ x : E, g x ≤ p x := by
  let S : Set (E →ₛₗ.[Rat.castHom ℝ] ℝ) := { g | ∀ x : g.domain, g x ≤ p (x : E) }
  have hSc : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨h, hhc, rfl⟩, hxh⟩
    have hle : h ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup hcd hhc
    have heq : h ⟨x, hxh⟩ = LinearPMap.sSup c hcd ⟨x, hx⟩ := hle.2 rfl
    rw [← heq]
    exact hcs hhc ⟨x, hxh⟩
  obtain ⟨m, hfm, hm_mem, hm_max⟩ := zorn_le_nonempty₀ S hSc f hf
  have hm_dom : m.domain = ⊤ := by
    by_contra hne
    obtain ⟨m', hmm', hm'⟩ := ratLinear_step p hp_add hp_smul m hm_mem hne
    exact hmm'.not_ge (hm_max hm' hmm'.le)
  rcases m with ⟨m_dom, m_fun⟩
  dsimp only at hm_dom
  subst hm_dom
  let inc : E →ₗ[ℚ] (⊤ : Submodule ℚ E) := LinearMap.id.codRestrict ⊤ fun _ ↦ trivial
  refine ⟨m_fun.comp inc, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hfm.2 rfl).symm
  · exact hm_mem ⟨x, trivial⟩

end RatHahnBanach

/-! ### 2. Strassen Gauge and State Realization on `StrassenAlgebra S` -/

section StrassenGauge

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- The Strassen gauge `ρ(x) = inf { q ∈ ℚ | x ≤ q • 1 }` on `StrassenAlgebra S`. -/
@[expose] noncomputable def strassenGauge (x : StrassenAlgebra S) : ℝ :=
  sInf ((Rat.cast : ℚ → ℝ) '' { q : ℚ | x ≤ q • (1 : StrassenAlgebra S) })

lemma strassenGauge_def (x : StrassenAlgebra S) :
    strassenGauge x = sInf ((Rat.cast : ℚ → ℝ) '' { q : ℚ | x ≤ q • (1 : StrassenAlgebra S) }) :=
  rfl

variable [IsStrassenPreorder S]

/-- For rationals `q₁, q₂ : ℚ`, `q₁ • 1 ≤ q₂ • 1` holds in `StrassenAlgebra S` iff `q₁ ≤ q₂`. -/
theorem rat_smul_one_le_iff {q₁ q₂ : ℚ} :
    q₁ • (1 : StrassenAlgebra S) ≤ q₂ • (1 : StrassenAlgebra S) ↔ q₁ ≤ q₂ := by
  constructor
  · intro h
    by_contra! hlt
    have hpos : 0 < q₁ - q₂ := sub_pos.mpr hlt
    have hcone : (q₂ - q₁) • (1 : StrassenAlgebra S) ∈ strassenCone S := by
      rw [StrassenAlgebra.le_iff_sub_mem] at h
      simpa [sub_smul] using h
    have hneg1 : -(1 : StrassenAlgebra S) ∈ strassenCone S := by
      have hsc := strassenCone_rat_smul_mem (S := S) (inv_pos.mpr hpos).le hcone
      have heq : (q₁ - q₂)⁻¹ • ((q₂ - q₁) • (1 : StrassenAlgebra S)) =
          -(1 : StrassenAlgebra S) := by
        rw [smul_smul]
        have hne : q₁ - q₂ ≠ 0 := hpos.ne'
        have hmul : (q₁ - q₂)⁻¹ * (q₂ - q₁) = -1 := by field_simp; ring
        rw [hmul, neg_smul, one_smul]
      rwa [heq] at hsc
    exact neg_one_not_mem_strassenCone hneg1
  · intro hle
    rw [StrassenAlgebra.le_iff_sub_mem, ← sub_smul]
    exact strassenCone_rat_smul_mem (sub_nonneg.mpr hle) (strassenCone S).one_mem

private lemma strassenGauge_set_nonempty (x : StrassenAlgebra S) :
    ((Rat.cast : ℚ → ℝ) '' { q : ℚ | x ≤ q • (1 : StrassenAlgebra S) }).Nonempty := by
  obtain ⟨n, -, hn⟩ := (strassenAlgebra_isOrderUnit_one (S := S)).2 x
  refine ⟨(n : ℝ), ⟨(n : ℚ), ?_, rfl⟩⟩
  change x ≤ (n : ℚ) • (1 : StrassenAlgebra S)
  rwa [Nat.cast_smul_eq_nsmul ℚ n (1 : StrassenAlgebra S)]

private lemma strassenGauge_set_bddBelow (x : StrassenAlgebra S) :
    BddBelow ((Rat.cast : ℚ → ℝ) '' { q : ℚ | x ≤ q • (1 : StrassenAlgebra S) }) := by
  obtain ⟨m, hm, -⟩ := (strassenAlgebra_isOrderUnit_one (S := S)).2 x
  refine ⟨-(m : ℝ), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hm_rat : (-(m : ℚ)) • (1 : StrassenAlgebra S) ≤ q • (1 : StrassenAlgebra S) := by
    refine le_trans ?_ hq
    rwa [neg_smul, Nat.cast_smul_eq_nsmul ℚ m (1 : StrassenAlgebra S)]
  have hle_q : -(m : ℚ) ≤ q := rat_smul_one_le_iff.mp hm_rat
  have hle_r : ((-(m : ℚ) : ℚ) : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hle_q
  push_cast at hle_r
  exact hle_r

/-- Every rational upper bound `x ≤ q • 1` bounds `strassenGauge x` above. -/
theorem strassenGauge_le_of_mem {x : StrassenAlgebra S} {q : ℚ}
    (hq : x ≤ q • (1 : StrassenAlgebra S)) : strassenGauge x ≤ (q : ℝ) := by
  rw [strassenGauge_def]
  exact csInf_le (strassenGauge_set_bddBelow x) ⟨q, hq, rfl⟩

/-- Monotonicity of `strassenGauge`. -/
theorem strassenGauge_mono {x y : StrassenAlgebra S} (hxy : x ≤ y) :
    strassenGauge x ≤ strassenGauge y := by
  rw [strassenGauge_def]
  refine le_csInf (strassenGauge_set_nonempty y) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact strassenGauge_le_of_mem (hxy.trans hq)

/-- If `x ≤ 0`, then `strassenGauge x ≤ 0`. -/
theorem strassenGauge_nonpos_of_le_zero {x : StrassenAlgebra S} (hx : x ≤ 0) :
    strassenGauge x ≤ 0 := by
  have h0 : x ≤ (0 : ℚ) • (1 : StrassenAlgebra S) := by simpa using hx
  simpa using strassenGauge_le_of_mem h0

/-- Evaluation of `strassenGauge` on rational multiples of `1`. -/
@[simp]
theorem strassenGauge_rat_smul_one (q : ℚ) :
    strassenGauge (q • (1 : StrassenAlgebra S)) = (q : ℝ) := by
  refine le_antisymm (strassenGauge_le_of_mem le_rfl) ?_
  rw [strassenGauge_def]
  refine le_csInf (strassenGauge_set_nonempty _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact Rat.cast_le.mpr (rat_smul_one_le_iff.mp hr)

/-- Subadditivity of `strassenGauge`. -/
theorem strassenGauge_add_le (x y : StrassenAlgebra S) :
    strassenGauge (x + y) ≤ strassenGauge x + strassenGauge y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt1 : strassenGauge x < strassenGauge x + ε / 2 := by linarith
  have hlt2 : strassenGauge y < strassenGauge y + ε / 2 := by linarith
  rw [strassenGauge_def] at hlt1 hlt2
  obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hq₁_lt⟩ := (csInf_lt_iff (strassenGauge_set_bddBelow x)
    (strassenGauge_set_nonempty x)).mp hlt1
  obtain ⟨_, ⟨q₂, hq₂, rfl⟩, hq₂_lt⟩ := (csInf_lt_iff (strassenGauge_set_bddBelow y)
    (strassenGauge_set_nonempty y)).mp hlt2
  rw [← strassenGauge_def] at hq₁_lt hq₂_lt
  have hsum : x + y ≤ (q₁ + q₂) • (1 : StrassenAlgebra S) := by
    rw [add_smul]
    exact add_le_add hq₁ hq₂
  have hle : strassenGauge (x + y) ≤ ((q₁ + q₂ : ℚ) : ℝ) := strassenGauge_le_of_mem hsum
  push_cast at hle
  linarith

/-- Positive `ℚ`-homogeneity of `strassenGauge`. -/
theorem strassenGauge_smul {c : ℚ} (hc : 0 < c) (x : StrassenAlgebra S) :
    strassenGauge (c • x) = (c : ℝ) * strassenGauge x := by
  have hc_pos : (0 : ℝ) < c := Rat.cast_pos.mpr hc
  have hle1 : strassenGauge (c • x) ≤ (c : ℝ) * strassenGauge x := by
    rw [← div_le_iff₀' hc_pos]
    rw [strassenGauge_def]
    refine le_csInf (strassenGauge_set_nonempty x) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [div_le_iff₀' hc_pos]
    have hcx : c • x ≤ (c * q) • (1 : StrassenAlgebra S) := by
      change x ≤ q • (1 : StrassenAlgebra S) at hq
      rw [StrassenAlgebra.le_iff_sub_mem] at hq ⊢
      have heq : (c * q) • (1 : StrassenAlgebra S) - c • x = c • (q • 1 - x) := by
        rw [mul_smul, smul_sub]
      rw [heq]
      exact strassenCone_rat_smul_mem hc.le hq
    have hg := strassenGauge_le_of_mem hcx
    push_cast at hg
    exact hg
  have hle2 : (c : ℝ) * strassenGauge x ≤ strassenGauge (c • x) := by
    rw [strassenGauge_def]
    refine le_csInf (strassenGauge_set_nonempty (c • x)) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hxr : x ≤ (c⁻¹ * r) • (1 : StrassenAlgebra S) := by
      change c • x ≤ r • (1 : StrassenAlgebra S) at hr
      rw [StrassenAlgebra.le_iff_sub_mem] at hr ⊢
      have heq : (c⁻¹ * r) • (1 : StrassenAlgebra S) - x = c⁻¹ • (r • 1 - c • x) := by
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [heq]
      exact strassenCone_rat_smul_mem (inv_pos.mpr hc).le hr
    have hg := strassenGauge_le_of_mem hxr
    push_cast at hg
    calc
      (c : ℝ) * strassenGauge x ≤ (c : ℝ) * ((c : ℝ)⁻¹ * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hg hc_pos.le
      _ = (r : ℝ) := by field_simp [hc_pos.ne']
  exact le_antisymm hle1 hle2

@[simp]
theorem strassenGauge_zero : strassenGauge (0 : StrassenAlgebra S) = 0 := by
  simpa using strassenGauge_rat_smul_one (S := S) 0

/-- For every `z : StrassenAlgebra S`, there exists a normalized state `s ∈ stateSpace 1`
achieving `s z = strassenGauge z`, and every `t ∈ stateSpace 1` satisfies `t z ≤ strassenGauge z`.
-/
theorem exists_state_apply_eq_strassenGauge (z : StrassenAlgebra S) :
    (∃ s ∈ stateSpace (1 : StrassenAlgebra S), s z = strassenGauge z) ∧
      ∀ t ∈ stateSpace (1 : StrassenAlgebra S), t z ≤ strassenGauge z := by
  constructor
  · have hstep : ∃ g : StrassenAlgebra S →ₛₗ[Rat.castHom ℝ] ℝ,
        g z = strassenGauge z ∧ ∀ x, g x ≤ strassenGauge x := by
      by_cases hz : z = 0
      · subst hz
        obtain ⟨g, -, hg⟩ := exists_ratLinear_extension_le
          (⊥ : StrassenAlgebra S →ₛₗ.[Rat.castHom ℝ] ℝ)
          strassenGauge strassenGauge_add_le (fun c x hc ↦ strassenGauge_smul hc x)
          (fun x ↦ by
            have hx0 : (x : StrassenAlgebra S) = 0 := x.property
            have hxeq : x = 0 := Subtype.ext hx0
            rw [hxeq, (⊥ : StrassenAlgebra S →ₛₗ.[Rat.castHom ℝ] ℝ).map_zero,
              ZeroMemClass.coe_zero, strassenGauge_zero])
        exact ⟨g, by simp, hg⟩
      · let f : StrassenAlgebra S →ₛₗ.[Rat.castHom ℝ] ℝ :=
          LinearPMap.mkSpanSingleton z (strassenGauge z) hz
        have hf_le : ∀ x : f.domain, f x ≤ strassenGauge (x : StrassenAlgebra S) := by
          rintro ⟨x, hx⟩
          rw [LinearPMap.domain_mkSpanSingleton] at hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          have hfx : f ⟨c • z, hx⟩ = (c : ℝ) * strassenGauge z := by
            have h1 : f ⟨c • z, hx⟩ = f (c • ⟨z, Submodule.mem_span_singleton_self z⟩) := rfl
            rw [h1, f.map_smulₛₗ]
            have hself : f ⟨z, Submodule.mem_span_singleton_self z⟩ = strassenGauge z :=
              LinearPMap.mkSpanSingleton_apply ℚ ℝ hz (strassenGauge z)
            rw [hself]
            change ((Rat.castHom ℝ) c) * strassenGauge z = (c : ℝ) * strassenGauge z
            simp
          dsimp only
          rw [hfx]
          rcases lt_trichotomy c 0 with hc | rfl | hc
          · let k : ℚ := -c
            have hk : 0 < k := neg_pos.mpr hc
            have h0 : (0 : ℝ) ≤ strassenGauge (k • z) + strassenGauge (c • z) := by
              have hsum : k • z + c • z = 0 := by
                dsimp [k]; rw [← add_smul, neg_add_cancel, zero_smul]
              have hle := strassenGauge_add_le (k • z) (c • z)
              rwa [hsum, strassenGauge_zero] at hle
            rw [strassenGauge_smul hk z] at h0
            have hk_cast : (k : ℝ) = -(c : ℝ) := by dsimp [k]; push_cast; rfl
            rw [hk_cast, neg_mul] at h0
            linarith
          · simp
          · rw [strassenGauge_smul hc z]
        obtain ⟨g, hgf, hg⟩ := exists_ratLinear_extension_le f strassenGauge strassenGauge_add_le
          (fun c x hc ↦ strassenGauge_smul hc x) hf_le
        refine ⟨g, ?_, hg⟩
        have hgz : g z = f ⟨z, Submodule.mem_span_singleton_self z⟩ :=
          hgf ⟨z, by
            rw [LinearPMap.domain_mkSpanSingleton]
            exact Submodule.mem_span_singleton_self z⟩
        rw [hgz]
        exact LinearPMap.mkSpanSingleton_apply ℚ ℝ hz (strassenGauge z)
    obtain ⟨g, hgz, hg⟩ := hstep
    refine ⟨g, (mem_stateSpace_iff_add_mono_unit).mpr ⟨fun x y ↦ g.map_add x y, ?_, ?_⟩, hgz⟩
    · intro x y hxy
      have hsub : x - y ≤ 0 := by
        rw [StrassenAlgebra.le_iff_sub_mem] at hxy ⊢
        simpa using hxy
      have hle : g x - g y ≤ strassenGauge (x - y) := by
        calc
          g x - g y = g (x - y) := (g.map_sub x y).symm
          _ ≤ strassenGauge (x - y) := hg (x - y)
      linarith [strassenGauge_nonpos_of_le_zero hsub]
    · have hsg1 : strassenGauge (1 : StrassenAlgebra S) = 1 := by
        have := strassenGauge_rat_smul_one (S := S) 1
        simpa using this
      have hsg_neg1 : strassenGauge (-1 : StrassenAlgebra S) = -1 := by
        have := strassenGauge_rat_smul_one (S := S) (-1)
        simpa [neg_smul] using this
      have h1 : g 1 ≤ 1 := hsg1 ▸ hg 1
      have h2 : g (-1) ≤ -1 := hsg_neg1 ▸ hg (-1)
      have hneg : g (-1) = -g 1 := g.map_neg 1
      linarith
  · intro t ht
    rw [strassenGauge_def]
    refine le_csInf (strassenGauge_set_nonempty z) ?_
    rintro _ ⟨q, hq, rfl⟩
    change z ≤ q • (1 : StrassenAlgebra S) at hq
    rw [mem_stateSpace_iff] at ht
    obtain ⟨s, hs1, rfl⟩ := ht
    have hq_pos : 0 < q.den := q.den_pos
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr hq_pos
    have hle_nsmul : q.den • z ≤ (q.den : ℚ) • (q • (1 : StrassenAlgebra S)) := by
      rw [StrassenAlgebra.le_iff_sub_mem] at hq ⊢
      have heq : (q.den : ℚ) • (q • (1 : StrassenAlgebra S)) - q.den • z =
          (q.den : ℚ) • (q • 1 - z) := by
        rw [smul_sub, Nat.cast_smul_eq_nsmul ℚ q.den z]
      rw [heq]
      exact strassenCone_rat_smul_mem (Nat.cast_nonneg q.den) hq
    have hnum_eq :
        (q.den : ℚ) • (q • (1 : StrassenAlgebra S)) = q.num • (1 : StrassenAlgebra S) := by
      rw [smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul ℚ]
    rw [hnum_eq] at hle_nsmul
    have hmono' : s (q.den • z) ≤ s (q.num • (1 : StrassenAlgebra S)) := s.monotone' hle_nsmul
    rw [map_nsmul, map_zsmul, hs1, nsmul_eq_mul, zsmul_eq_mul, mul_one] at hmono'
    rw [q.cast_def]
    exact (le_div_iff₀ hden_pos).mpr (by linarith)

end StrassenGauge

/-! ### 3. Multiplicative Extreme Points and Spectral Duality -/

section ExtremeMultiplicative

/-- Subset of `Order.stateSpace (1 : StrassenAlgebra S)` consisting of multiplicative states. -/
@[expose] def multiplicativeStateSpace (S : Type*) [CommSemiring S] [Preorder S] :
    Set (StrassenAlgebra S → ℝ) :=
  { f ∈ stateSpace (1 : StrassenAlgebra S) |
      ∀ x y : StrassenAlgebra S, f (x * y) = f x * f y }

variable {S : Type*} [CommSemiring S] [Preorder S]

lemma multiplicativeStateSpace_def :
    multiplicativeStateSpace S =
      { f ∈ stateSpace (1 : StrassenAlgebra S) |
          ∀ x y : StrassenAlgebra S, f (x * y) = f x * f y } :=
  rfl

/-- `multiplicativeStateSpace S` is closed in `StrassenAlgebra S → ℝ`. -/
theorem isClosed_multiplicativeStateSpace : IsClosed (multiplicativeStateSpace S) := by
  have heq : multiplicativeStateSpace S =
      stateSpace (1 : StrassenAlgebra S) ∩
        ⋂ p : StrassenAlgebra S × StrassenAlgebra S,
          { f : StrassenAlgebra S → ℝ | f (p.1 * p.2) = f p.1 * f p.2 } := by
    ext f
    simp [multiplicativeStateSpace_def]
  rw [heq]
  exact (isClosed_stateSpace (1 : StrassenAlgebra S)).inter
    (isClosed_iInter fun p ↦ isClosed_eq (continuous_apply (p.1 * p.2))
      ((continuous_apply p.1).mul (continuous_apply p.2)))

/-- `multiplicativeStateSpace S` is compact when `S` carries a Strassen preorder. -/
theorem isCompact_multiplicativeStateSpace [IsStrassenPreorder S] :
    IsCompact (multiplicativeStateSpace S) :=
  (isCompact_stateSpace (strassenAlgebra_isOrderUnit_one (S := S))).of_isClosed_subset
    isClosed_multiplicativeStateSpace fun _ h ↦ h.1

private lemma state_rat_smul {f : StrassenAlgebra S → ℝ}
    (hf : f ∈ stateSpace (1 : StrassenAlgebra S)) (q : ℚ) (x : StrassenAlgebra S) :
    f (q • x) = (q : ℝ) * f x := by
  rw [mem_stateSpace_iff] at hf
  obtain ⟨s, -, rfl⟩ := hf
  have hq_pos : 0 < q.den := q.den_pos
  have hden : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
  have hsmul : q.den • (q • x) = q.num • x := by
    rw [← Nat.cast_smul_eq_nsmul ℚ q.den, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul ℚ]
  have hmap := congrArg s hsmul
  rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hmap
  rw [q.cast_def]
  field_simp
  linarith

private lemma extremePoint_mul_of_unit_interval [IsStrassenPreorder S]
    {e : StrassenAlgebra S → ℝ}
    (he : e ∈ (stateSpace (1 : StrassenAlgebra S)).extremePoints ℝ)
    {y : StrassenAlgebra S} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (x : StrassenAlgebra S) :
    e (y * x) = e y * e x := by
  have heK : e ∈ stateSpace (1 : StrassenAlgebra S) := extremePoints_subset he
  have he_add := (mem_stateSpace_iff_add_mono_unit.mp heK).1
  have he_mono := (mem_stateSpace_iff_add_mono_unit.mp heK).2.1
  have he_one := (mem_stateSpace_iff_add_mono_unit.mp heK).2.2
  have he_zero : e 0 = 0 := by
    have h := he_add 0 0
    rw [add_zero] at h
    linarith
  have he_neg : ∀ z : StrassenAlgebra S, e (-z) = -e z := fun z ↦ by
    have h := he_add z (-z)
    rw [add_neg_cancel, he_zero] at h
    linarith
  have hy_cone : y ∈ strassenCone S := StrassenAlgebra.nonneg_iff_mem.mp hy0
  have h1y_cone : 1 - y ∈ strassenCone S := StrassenAlgebra.le_iff_sub_mem.mp hy1
  have hmul_mono : ∀ {a b : StrassenAlgebra S}, a ≤ b → y * a ≤ y * b := fun {a b} hab ↦ by
    rw [StrassenAlgebra.le_iff_sub_mem] at hab ⊢
    rw [← mul_sub]
    exact (strassenCone S).mul_mem hy_cone hab
  have hmul1_mono : ∀ {a b : StrassenAlgebra S}, a ≤ b → (1 - y) * a ≤ (1 - y) * b :=
    fun {a b} hab ↦ by
      rw [StrassenAlgebra.le_iff_sub_mem] at hab ⊢
      rw [← mul_sub]
      exact (strassenCone S).mul_mem h1y_cone hab
  have hey0 : 0 ≤ e y := by simpa [he_zero] using he_mono hy0
  have hey1 : e y ≤ 1 := by simpa [he_one] using he_mono hy1
  have h1y_val : e (1 - y) = 1 - e y := by
    have h := he_add y (1 - y)
    rw [add_sub_cancel, he_one] at h
    linarith
  rcases eq_or_lt_of_le hey0 with hzero | hpos
  · obtain ⟨n, hlo, hhi⟩ := (strassenAlgebra_isOrderUnit_one (S := S)).2 x
    have hlo' : -(n • y) ≤ y * x := by
      have := hmul_mono hlo
      rwa [mul_neg, mul_smul_comm, mul_one] at this
    have hhi' : y * x ≤ n • y := by
      have := hmul_mono hhi
      rwa [mul_smul_comm, mul_one] at this
    have hnsmul : ∀ k : ℕ, e (k • y) = (k : ℝ) * e y := fun k ↦ by
      have := state_rat_smul heK (k : ℚ) y
      simpa [Nat.cast_smul_eq_nsmul] using this
    have h1 : e (-(n • y)) ≤ e (y * x) := he_mono hlo'
    have h2 : e (y * x) ≤ e (n • y) := he_mono hhi'
    rw [he_neg, hnsmul, ← hzero, mul_zero, neg_zero] at h1
    rw [hnsmul, ← hzero, mul_zero] at h2
    rw [← hzero, zero_mul]
    exact le_antisymm h2 h1
  · rcases eq_or_lt_of_le hey1 with hone | hlt1
    · obtain ⟨n, hlo, hhi⟩ := (strassenAlgebra_isOrderUnit_one (S := S)).2 x
      have hlo' : -(n • (1 - y)) ≤ (1 - y) * x := by
        have := hmul1_mono hlo
        rwa [mul_neg, mul_smul_comm, mul_one] at this
      have hhi' : (1 - y) * x ≤ n • (1 - y) := by
        have := hmul1_mono hhi
        rwa [mul_smul_comm, mul_one] at this
      have hnsmul1 : ∀ k : ℕ, e (k • (1 - y)) = (k : ℝ) * e (1 - y) := fun k ↦ by
        have := state_rat_smul heK (k : ℚ) (1 - y)
        simpa [Nat.cast_smul_eq_nsmul] using this
      have h1 : e (-(n • (1 - y))) ≤ e ((1 - y) * x) := he_mono hlo'
      have h2 : e ((1 - y) * x) ≤ e (n • (1 - y)) := he_mono hhi'
      have he1y : e (1 - y) = 0 := by linarith
      rw [he_neg, hnsmul1, he1y, mul_zero, neg_zero] at h1
      rw [hnsmul1, he1y, mul_zero] at h2
      have hzero_prod : e ((1 - y) * x) = 0 := le_antisymm h2 h1
      have hsum : e ((1 - y) * x) + e (y * x) = e x := by
        rw [← he_add, ← add_mul, sub_add_cancel, one_mul]
      rw [hone, one_mul]
      linarith
    · let θ : ℝ := e y
      let g₁ : StrassenAlgebra S → ℝ := fun a ↦ (1 - θ)⁻¹ * e ((1 - y) * a)
      let g₂ : StrassenAlgebra S → ℝ := fun a ↦ θ⁻¹ * e (y * a)
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hlt1
      have hg₁_mem : g₁ ∈ stateSpace (1 : StrassenAlgebra S) := by
        rw [mem_stateSpace_iff_add_mono_unit]
        refine ⟨fun a b ↦ ?_, fun a b hab ↦ ?_, ?_⟩
        · dsimp [g₁]; rw [mul_add, he_add]; ring
        · dsimp [g₁]
          exact mul_le_mul_of_nonneg_left (he_mono (hmul1_mono hab)) (inv_pos.mpr h1θ_pos).le
        · dsimp [g₁]; rw [mul_one, h1y_val]; exact inv_mul_cancel₀ h1θ_pos.ne'
      have hg₂_mem : g₂ ∈ stateSpace (1 : StrassenAlgebra S) := by
        rw [mem_stateSpace_iff_add_mono_unit]
        refine ⟨fun a b ↦ ?_, fun a b hab ↦ ?_, ?_⟩
        · dsimp [g₂]; rw [mul_add, he_add]; ring
        · dsimp [g₂]
          exact mul_le_mul_of_nonneg_left (he_mono (hmul_mono hab)) (inv_pos.mpr hpos).le
        · dsimp [g₂]; rw [mul_one]; exact inv_mul_cancel₀ hpos.ne'
      have hseg : e ∈ openSegment ℝ g₁ g₂ := by
        rw [openSegment_eq_image]
        refine ⟨θ, ⟨hpos, hlt1⟩, ?_⟩
        ext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₁, g₂]
        have h1 : (1 - θ) * ((1 - θ)⁻¹ * e ((1 - y) * a)) = e ((1 - y) * a) := by
          rw [← mul_assoc, mul_inv_cancel₀ h1θ_pos.ne', one_mul]
        have h2 : θ * (θ⁻¹ * e (y * a)) = e (y * a) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        rw [h1, h2, ← he_add, ← add_mul, sub_add_cancel, one_mul]
      have h_eq := (mem_extremePoints.mp he).2 g₁ hg₁_mem g₂ hg₂_mem hseg
      have hg₂_eq : g₂ x = e x := congrFun h_eq.2 x
      dsimp [g₂] at hg₂_eq
      have hθ0 : θ ≠ 0 := hpos.ne'
      calc
        e (y * x) = θ * (θ⁻¹ * e (y * x)) := by field_simp
        _ = e y * e x := by rw [hg₂_eq]

/-- Every extreme point of `Order.stateSpace (1 : StrassenAlgebra S)` is multiplicative on
`Order.StrassenAlgebra S`. -/
theorem extremePoints_stateSpace_multiplicative [IsStrassenPreorder S] :
    (stateSpace (1 : StrassenAlgebra S)).extremePoints ℝ ⊆ multiplicativeStateSpace S := by
  intro e he
  have heK : e ∈ stateSpace (1 : StrassenAlgebra S) := extremePoints_subset he
  have he_add := (mem_stateSpace_iff_add_mono_unit.mp heK).1
  have he_one := (mem_stateSpace_iff_add_mono_unit.mp heK).2.2
  have hnonneg_mul : ∀ {y : StrassenAlgebra S}, 0 ≤ y → ∀ x : StrassenAlgebra S,
      e (y * x) = e y * e x := by
    intro y hy x
    obtain ⟨n, -, hn⟩ := (strassenAlgebra_isOrderUnit_one (S := S)).2 y
    let m : ℕ := max n 1
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
    have hm_bound : y ≤ m • (1 : StrassenAlgebra S) := by
      refine hn.trans ?_
      rw [StrassenAlgebra.le_iff_sub_mem, ← Nat.cast_smul_eq_nsmul ℚ n,
        ← Nat.cast_smul_eq_nsmul ℚ m, ← sub_smul]
      exact strassenCone_rat_smul_mem (sub_nonneg.mpr (Nat.cast_le.mpr (le_max_left n 1)))
        (strassenCone S).one_mem
    let y₀ : StrassenAlgebra S := (m : ℚ)⁻¹ • y
    have hm_rat_pos : (0 : ℚ) < m := Nat.cast_pos.mpr hm_pos
    have hy₀_0 : 0 ≤ y₀ := by
      rw [StrassenAlgebra.nonneg_iff_mem] at hy ⊢
      exact strassenCone_rat_smul_mem (inv_pos.mpr hm_rat_pos).le hy
    have hy₀_1 : y₀ ≤ 1 := by
      rw [StrassenAlgebra.le_iff_sub_mem] at hm_bound ⊢
      have heq : 1 - y₀ = (m : ℚ)⁻¹ • ((m : ℕ) • (1 : StrassenAlgebra S) - y) := by
        dsimp [y₀]
        rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ m, smul_smul, inv_mul_cancel₀ hm_rat_pos.ne',
          one_smul]
      rw [heq]
      exact strassenCone_rat_smul_mem (inv_pos.mpr hm_rat_pos).le hm_bound
    have hmul0 := extremePoint_mul_of_unit_interval he hy₀_0 hy₀_1 x
    have hy_eq : y = (m : ℚ) • y₀ := by
      dsimp [y₀]
      rw [smul_smul, mul_inv_cancel₀ hm_rat_pos.ne', one_smul]
    rw [hy_eq, smul_mul_assoc, state_rat_smul heK, state_rat_smul heK, hmul0]
    ring
  refine ⟨heK, fun y x ↦ ?_⟩
  obtain ⟨n, hn, -⟩ := (strassenAlgebra_isOrderUnit_one (S := S)).2 y
  have hy_pos : 0 ≤ y + n • (1 : StrassenAlgebra S) := by
    rw [StrassenAlgebra.le_iff_sub_mem] at hn
    rw [StrassenAlgebra.nonneg_iff_mem]
    simpa [sub_neg_eq_add] using hn
  have hmul1 := hnonneg_mul hy_pos x
  have hn_mul : e ((n • (1 : StrassenAlgebra S)) * x) = (n : ℝ) * e x := by
    have : (n • (1 : StrassenAlgebra S)) * x = (n : ℚ) • x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ n, smul_mul_assoc, one_mul]
    rw [this, state_rat_smul heK]
    push_cast; rfl
  have hn_val : e (n • (1 : StrassenAlgebra S)) = (n : ℝ) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ n, state_rat_smul heK, he_one, mul_one]
    push_cast; rfl
  have hsplit : (y + n • (1 : StrassenAlgebra S)) * x =
      y * x + (n • (1 : StrassenAlgebra S)) * x := by
    rw [add_mul]
  rw [hsplit, he_add, he_add, hn_mul, hn_val] at hmul1
  linarith

/-- Monotonicity of `StrassenAlgebra.ofSemiring S : S →+* StrassenAlgebra S`. -/
theorem ofSemiring_mono {a b : S} (hab : a ≤ b) :
    StrassenAlgebra.ofSemiring S a ≤ StrassenAlgebra.ofSemiring S b := by
  rw [StrassenAlgebra.le_iff_sub_mem, mem_strassenCone_iff]
  refine ⟨1, Algebra.GrothendieckAddGroup.ofRingHom b -
    Algebra.GrothendieckAddGroup.ofRingHom a, sub_mem_grothendieckCone hab, Nat.one_pos, ?_⟩
  simp [map_sub, StrassenAlgebra.ofSemiring_apply, TensorProduct.tmul_sub]

/-- Extract a spectral point `Order.AsymptoticSpectrum S` from any multiplicative state
`f ∈ multiplicativeStateSpace S`. -/
noncomputable def asymptoticSpectrumOfStateSpace [IsStrassenPreorder S]
    {f : StrassenAlgebra S → ℝ} (hf : f ∈ multiplicativeStateSpace S) :
    AsymptoticSpectrum S :=
  have hadd := (mem_stateSpace_iff_add_mono_unit.mp hf.1).1
  have hmono := (mem_stateSpace_iff_add_mono_unit.mp hf.1).2.1
  have hone := (mem_stateSpace_iff_add_mono_unit.mp hf.1).2.2
  have hmul := hf.2
  have hzero : f 0 = 0 := by have h := hadd 0 0; rw [add_zero] at h; linarith
  have hnonneg : ∀ a : S, 0 ≤ f (StrassenAlgebra.ofSemiring S a) := fun a ↦ by
    have hfa : f 0 ≤ f (StrassenAlgebra.ofSemiring S a) :=
      hmono (by simpa [map_zero] using ofSemiring_mono (IsStrassenPreorder.zero_le a))
    linarith
  { toRingHom :=
      { toFun := fun a ↦ ⟨f (StrassenAlgebra.ofSemiring S a), hnonneg a⟩
        map_zero' := NNReal.eq (by
          change f (StrassenAlgebra.ofSemiring S 0) = 0; rw [map_zero, hzero])
        map_one' := NNReal.eq (by
          change f (StrassenAlgebra.ofSemiring S 1) = 1; rw [map_one, hone])
        map_add' := fun a b ↦ NNReal.eq (by
          change f (StrassenAlgebra.ofSemiring S (a + b)) =
            f (StrassenAlgebra.ofSemiring S a) + f (StrassenAlgebra.ofSemiring S b)
          rw [map_add, hadd])
        map_mul' := fun a b ↦ NNReal.eq (by
          change f (StrassenAlgebra.ofSemiring S (a * b)) =
            f (StrassenAlgebra.ofSemiring S a) * f (StrassenAlgebra.ofSemiring S b)
          rw [map_mul, hmul]) }
    monotone' := fun a b hab ↦ NNReal.coe_le_coe.mp (hmono (ofSemiring_mono hab)) }

@[simp]
theorem asymptoticSpectrumOfStateSpace_apply [IsStrassenPreorder S]
    {f : StrassenAlgebra S → ℝ} (hf : f ∈ multiplicativeStateSpace S) (a : S) :
    ((asymptoticSpectrumOfStateSpace hf a : NNReal) : ℝ) =
      f (StrassenAlgebra.ofSemiring S a) := by
  unfold asymptoticSpectrumOfStateSpace
  rfl

private lemma exists_extremePoint_isMaxOn_stateSpace [IsStrassenPreorder S]
    (z : StrassenAlgebra S) :
    ∃ e ∈ (stateSpace (1 : StrassenAlgebra S)).extremePoints ℝ, e z = strassenGauge z := by
  let K := stateSpace (1 : StrassenAlgebra S)
  let M := strassenGauge z
  let F : Set (StrassenAlgebra S → ℝ) := { s ∈ K | s z = M }
  have hF_ne : F.Nonempty := by
    obtain ⟨s, hsK, hsz⟩ := (exists_state_apply_eq_strassenGauge z).1
    exact ⟨s, hsK, hsz⟩
  have hK_cpt : IsCompact K := isCompact_stateSpace (strassenAlgebra_isOrderUnit_one (S := S))
  have hF_closed : IsClosed { s : StrassenAlgebra S → ℝ | s z = M } :=
    isClosed_eq (continuous_apply z) continuous_const
  have hF_cpt : IsCompact F := hK_cpt.inter_right hF_closed
  have hKF_ext : IsExtreme ℝ K F := by
    refine ⟨fun _ hs ↦ hs.1, fun x hx y hy w hwF hwseg ↦ ?_⟩
    rw [openSegment_eq_image] at hwseg
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hweq⟩ := hwseg
    have hwx : w z = (1 - θ) * x z + θ * y z := by
      have := congrFun hweq z
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hx_le : x z ≤ M := (exists_state_apply_eq_strassenGauge z).2 x hx
    have hy_le : y z ≤ M := (exists_state_apply_eq_strassenGauge z).2 y hy
    have hM : w z = M := hwF.2
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hxz : x z = M := by
      by_contra hne
      have hlt : x z < M := lt_of_le_of_ne hx_le hne
      have h1 : (1 - θ) * x z < (1 - θ) * M := mul_lt_mul_of_pos_left hlt h1θ
      have h2 : θ * y z ≤ θ * M := mul_le_mul_of_nonneg_left hy_le hθ0.le
      linarith
    exact ⟨hx, hxz⟩
  obtain ⟨e, heF⟩ := hF_cpt.extremePoints_nonempty hF_ne
  exact ⟨e, hKF_ext.extremePoints_subset_extremePoints heF, (extremePoints_subset heF).2⟩

private lemma exists_extremePoint_isMinOn_stateSpace [IsStrassenPreorder S]
    (z : StrassenAlgebra S) :
    ∃ e ∈ (stateSpace (1 : StrassenAlgebra S)).extremePoints ℝ, e z = -strassenGauge (-z) := by
  let K := stateSpace (1 : StrassenAlgebra S)
  let M := -strassenGauge (-z)
  let F : Set (StrassenAlgebra S → ℝ) := { s ∈ K | s z = M }
  have hneg_state : ∀ {s : StrassenAlgebra S → ℝ}, s ∈ K → s (-z) = -s z := fun {s} hs ↦ by
    have hadd := (mem_stateSpace_iff_add_mono_unit.mp hs).1
    have h0 : s 0 = 0 := by have h := hadd 0 0; rw [add_zero] at h; linarith
    have h1 := hadd z (-z)
    rw [add_neg_cancel, h0] at h1
    linarith
  have hF_ne : F.Nonempty := by
    obtain ⟨s, hsK, hsz⟩ := (exists_state_apply_eq_strassenGauge (-z)).1
    refine ⟨s, hsK, ?_⟩
    have hn := hneg_state hsK
    dsimp [M]; linarith
  have hmin_bound : ∀ t ∈ K, M ≤ t z := fun t ht ↦ by
    have hle := (exists_state_apply_eq_strassenGauge (-z)).2 t ht
    have hn := hneg_state ht
    dsimp [M]; linarith
  have hK_cpt : IsCompact K := isCompact_stateSpace (strassenAlgebra_isOrderUnit_one (S := S))
  have hF_closed : IsClosed { s : StrassenAlgebra S → ℝ | s z = M } :=
    isClosed_eq (continuous_apply z) continuous_const
  have hF_cpt : IsCompact F := hK_cpt.inter_right hF_closed
  have hKF_ext : IsExtreme ℝ K F := by
    refine ⟨fun _ hs ↦ hs.1, fun x hx y hy w hwF hwseg ↦ ?_⟩
    rw [openSegment_eq_image] at hwseg
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hweq⟩ := hwseg
    have hwx : w z = (1 - θ) * x z + θ * y z := by
      have := congrFun hweq z
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hx_ge : M ≤ x z := hmin_bound x hx
    have hy_ge : M ≤ y z := hmin_bound y hy
    have hM : w z = M := hwF.2
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hxz : x z = M := by
      by_contra hne
      have hlt : M < x z := lt_of_le_of_ne hx_ge (Ne.symm hne)
      have h1 : (1 - θ) * M < (1 - θ) * x z := mul_lt_mul_of_pos_left hlt h1θ
      have h2 : θ * M ≤ θ * y z := mul_le_mul_of_nonneg_left hy_ge hθ0.le
      linarith
    exact ⟨hx, hxz⟩
  obtain ⟨e, heF⟩ := hF_cpt.extremePoints_nonempty hF_ne
  exact ⟨e, hKF_ext.extremePoints_subset_extremePoints heF, (extremePoints_subset heF).2⟩

/-- Every Strassen-preordered commutative semiring has a nonempty asymptotic spectrum. -/
theorem nonempty_asymptoticSpectrum [IsStrassenPreorder S] : Nonempty (AsymptoticSpectrum S) := by
  obtain ⟨s, hsK, -⟩ := (exists_state_apply_eq_strassenGauge (1 : StrassenAlgebra S)).1
  obtain ⟨e, he⟩ := extremePoints_stateSpace_nonempty (strassenAlgebra_isOrderUnit_one (S := S))
    ⟨s, hsK⟩
  exact ⟨asymptoticSpectrumOfStateSpace (extremePoints_stateSpace_multiplicative he)⟩

/-- Realization of asymptotic rank in `Order.AsymptoticSpectrum S`: for any `a : S` with `1 ≤ a`,
there exists `φ ∈ X(S, ≤)` with `φ a = R̃(a)`. -/
theorem exists_asymptoticSpectrum_eq_asymptoticSemiringRank [IsStrassenPreorder S] {a : S}
    (ha : 1 ≤ a) :
    ∃ φ : AsymptoticSpectrum S, (φ a : ℝ) = asymptoticSemiringRank a := by
  obtain ⟨e, he, he_eq⟩ := exists_extremePoint_isMaxOn_stateSpace (StrassenAlgebra.ofSemiring S a)
  let φ : AsymptoticSpectrum S :=
    asymptoticSpectrumOfStateSpace (extremePoints_stateSpace_multiplicative he)
  refine ⟨φ, le_antisymm (coe_asymptoticSpectrum_le_asymptoticSemiringRank φ a) ?_⟩
  rw [asymptoticSpectrumOfStateSpace_apply, he_eq, strassenGauge_def]
  refine le_csInf (strassenGauge_set_nonempty _) ?_
  rintro _ ⟨r, hr, rfl⟩
  change StrassenAlgebra.ofSemiring S a ≤ r • (1 : StrassenAlgebra S) at hr
  have h1_le_r : (1 : ℚ) ≤ r := by
    refine (rat_smul_one_le_iff (S := S)).mp ?_
    have h1a : (1 : ℚ) • (1 : StrassenAlgebra S) ≤ StrassenAlgebra.ofSemiring S a := by
      simpa [one_smul, map_one] using ofSemiring_mono ha
    exact h1a.trans hr
  have hr_nn : 0 ≤ r := le_trans zero_le_one h1_le_r
  have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nn
  let p : ℕ := r.num.toNat
  have hp_int : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum_nn
  have hp_rat : (p : ℚ) = r.num := by exact_mod_cast hp_int
  have hden_pos : 0 < r.den := r.den_pos
  have hcat : r.den • StrassenAlgebra.ofSemiring S a ≤ p • (1 : StrassenAlgebra S) := by
    rw [StrassenAlgebra.le_iff_sub_mem] at hr ⊢
    have hmul : (r.den : ℚ) • (r • (1 : StrassenAlgebra S) - StrassenAlgebra.ofSemiring S a) =
        p • (1 : StrassenAlgebra S) - r.den • StrassenAlgebra.ofSemiring S a := by
      rw [smul_sub, smul_smul, Rat.den_mul_eq_num, ← hp_rat, Nat.cast_smul_eq_nsmul,
        Nat.cast_smul_eq_nsmul]
    rw [← hmul]
    exact strassenCone_rat_smul_mem (Nat.cast_nonneg r.den) hr
  have hbound := asymptoticSemiringRank_le_of_catalytic ha hden_pos hcat
  have hpr : (p : ℝ) / r.den = (r : ℝ) := by
    rw [r.cast_def]
    congr 1
    exact_mod_cast hp_int
  linarith

/-- Realization of asymptotic subrank in `Order.AsymptoticSpectrum S`: for any `a : S` with
`1 ≤ a` and `∃ k₀, 2 ≤ a ^ k₀`, there exists `φ ∈ X(S, ≤)` with `φ a = Q̃(a)`. -/
theorem exists_asymptoticSpectrum_eq_asymptoticSemiringSubrank [IsStrassenPreorder S] {a : S}
    (ha : 1 ≤ a) (h2 : ∃ k₀ : ℕ, (2 : S) ≤ a ^ k₀) :
    ∃ φ : AsymptoticSpectrum S, (φ a : ℝ) = asymptoticSemiringSubrank a := by
  obtain ⟨e, he, he_eq⟩ := exists_extremePoint_isMinOn_stateSpace (StrassenAlgebra.ofSemiring S a)
  let φ : AsymptoticSpectrum S :=
    asymptoticSpectrumOfStateSpace (extremePoints_stateSpace_multiplicative he)
  refine ⟨φ, le_antisymm ?_ (asymptoticSemiringSubrank_le_coe_asymptoticSpectrum φ a)⟩
  have h1_le_phi : (1 : ℝ) ≤ (φ a : ℝ) := by
    have hmono := φ.toRealHom_mono ha
    simpa [AsymptoticSpectrum.toRealHom_apply, map_one] using hmono
  rcases eq_or_lt_of_le h1_le_phi with h1 | h1
  · rw [← h1]
    exact one_le_asymptoticSemiringSubrank ha
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (max_lt h1 hr)
    have h1_lt_q1 : (1 : ℚ) < q₁ := by
      have : (1 : ℝ) < (q₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq₁_lo
      exact_mod_cast this
    have hr_lt_q1 : r < (q₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₁_lo
    have hden_pos : 0 < q₁.den := q₁.den_pos
    have hnum_gt : (q₁.den : ℤ) < q₁.num := by
      have hden_q : (0 : ℚ) < q₁.den := Nat.cast_pos.mpr hden_pos
      have hlt : (q₁.den : ℚ) < q₁.num := by
        calc
          (q₁.den : ℚ) = 1 * q₁.den := (one_mul _).symm
          _ < q₁ * q₁.den := mul_lt_mul_of_pos_right h1_lt_q1 hden_q
          _ = q₁.num := by rw [mul_comm, Rat.den_mul_eq_num]
      exact_mod_cast hlt
    let p : ℕ := q₁.num.toNat
    have hp_int : (p : ℤ) = q₁.num := Int.toNat_of_nonneg (by omega)
    have hqp : q₁.den < p := by omega
    have hgauge_lt : strassenGauge (-(StrassenAlgebra.ofSemiring S a)) < ((-q₁ : ℚ) : ℝ) := by
      rw [asymptoticSpectrumOfStateSpace_apply, he_eq] at hq₁_hi
      push_cast
      linarith
    rw [strassenGauge_def] at hgauge_lt
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ := (csInf_lt_iff
      (strassenGauge_set_bddBelow (-(StrassenAlgebra.ofSemiring S a)))
      (strassenGauge_set_nonempty (-(StrassenAlgebra.ofSemiring S a)))).mp hgauge_lt
    change -(StrassenAlgebra.ofSemiring S a) ≤ r₀ • (1 : StrassenAlgebra S) at hr₀
    have hr₀_q : r₀ < -q₁ := by exact_mod_cast hr₀_lt
    have hq1_le_a : q₁ • (1 : StrassenAlgebra S) ≤ StrassenAlgebra.ofSemiring S a := by
      have hr₀_neg : (-r₀) • (1 : StrassenAlgebra S) ≤ StrassenAlgebra.ofSemiring S a := by
        rw [StrassenAlgebra.le_iff_sub_mem] at hr₀ ⊢
        simpa [neg_smul, sub_neg_eq_add, add_comm] using hr₀
      exact ((rat_smul_one_le_iff (S := S)).mpr (by linarith)).trans hr₀_neg
    have hcat : p • (1 : StrassenAlgebra S) ≤ q₁.den • StrassenAlgebra.ofSemiring S a := by
      rw [StrassenAlgebra.le_iff_sub_mem] at hq1_le_a ⊢
      have hp_rat : (p : ℚ) = q₁.num := by exact_mod_cast hp_int
      have hmul : (q₁.den : ℚ) • (StrassenAlgebra.ofSemiring S a - q₁ • (1 : StrassenAlgebra S)) =
          q₁.den • StrassenAlgebra.ofSemiring S a - p • (1 : StrassenAlgebra S) := by
        rw [smul_sub, smul_smul, Rat.den_mul_eq_num, ← hp_rat, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul]
      rw [← hmul]
      exact strassenCone_rat_smul_mem (Nat.cast_nonneg q₁.den) hq1_le_a
    have hbound := le_asymptoticSemiringSubrank_of_catalytic h2 hden_pos hqp hcat
    have hpr : (p : ℝ) / q₁.den = (q₁ : ℝ) := by
      rw [q₁.cast_def]
      congr 1
      exact_mod_cast hp_int
    linarith

/-- Strassen's asymptotic spectrum theorem: for any Strassen-preordered commutative semiring
`(S, ≤)` and any `a : S` satisfying `1 ≤ a` and `∃ k₀, 2 ≤ a ^ k₀`, the asymptotic rank
`R̃(a)` is the maximum of `φ a` over `φ ∈ X(S, ≤)` and the asymptotic subrank `Q̃(a)` is the
minimum of `φ a` over `φ ∈ X(S, ≤)`. -/
theorem strassen_asymptotic_spectrum_theorem [IsStrassenPreorder S] {a : S}
    (ha : 1 ≤ a) (h2 : ∃ k₀ : ℕ, (2 : S) ≤ a ^ k₀) :
    IsGreatest (Set.range fun φ : AsymptoticSpectrum S ↦ (φ a : ℝ)) (asymptoticSemiringRank a) ∧
      IsLeast (Set.range fun φ : AsymptoticSpectrum S ↦ (φ a : ℝ))
        (asymptoticSemiringSubrank a) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := exists_asymptoticSpectrum_eq_asymptoticSemiringRank ha
    exact ⟨φ, hφ⟩
  · rintro _ ⟨φ, rfl⟩
    exact coe_asymptoticSpectrum_le_asymptoticSemiringRank φ a
  · obtain ⟨φ, hφ⟩ := exists_asymptoticSpectrum_eq_asymptoticSemiringSubrank ha h2
    exact ⟨φ, hφ⟩
  · rintro _ ⟨φ, rfl⟩
    exact asymptoticSemiringSubrank_le_coe_asymptoticSpectrum φ a

end ExtremeMultiplicative

end Order
