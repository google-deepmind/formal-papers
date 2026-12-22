module

public import PaperLib.NumberTheory.FunctionField.FourierAnalysis
public import PaperLib.NumberTheory.FunctionField.StickelbergerSwan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.FunctionField.HayesMoebius
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Möbius Exponential Sums over Finite Fields (Porritt / Bienvenu–Lê Theorem)

This module defines the discrete Fourier transform `Polynomial.moebiusFourier` of the polynomial
Möbius function `μ : F[X] → ℤ` over the monic degree-`n` stratum
`TauCeti.Polynomial.monicsOfDegree F n` (together with its `F[X]`-periodic descent
`Polynomial.moebiusFourierTorus` to the function-field torus `LaurentSeries.InfTorus F`), proves
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
explicit $L^\infty$ exponential-sum bound
`‖moebiusFourier F n ξ‖ ≤ 24 ^ n * |F| ^ ((3 / 4) * n)` for all finite fields `F`, degrees
`n ≥ 2`, and frequencies `ξ ∈ LaurentSeries F` via Dirichlet approximation in `LaurentSeries F`,
Hayes character expansion, the top-coefficient shift saving, and the unconditional Weil–Rhin
Riemann Hypothesis for Hayes $L$-functions (`PaperLib.NumberTheory.FunctionField.HayesWeilRH`),
derives the Porritt (2018) / Bienvenu–Lê (2019) uniform bound
`Polynomial.porritt_bienvenuLe_moebius_exp_sum` and its `ZMod p`, torus, and `n ≠ 1`
specializations, and proves low-degree evaluations (`n = 0` for all finite fields and `n = 2` at
`ξ = 0` in odd characteristic via Stickelberger–Swan) alongside the sharp degree-`1`
counterexample refuting the bound when `2 ≤ n` is dropped.

## Main declarations

* `Polynomial.moebiusFourier`, `Polynomial.moebiusFourier_def`,
  `Polynomial.moebiusFourier_add_polyToLaurentInf`, `Polynomial.moebiusFourierTorus`,
  `Polynomial.moebiusFourierTorus_mk`, `Polynomial.moebiusFourier_zero_degree`,
  `Polynomial.norm_moebiusFourier_zero_degree`, `Polynomial.moebiusFourier_one_zero`,
  `Polynomial.norm_moebiusFourier_one_zero`: Möbius Fourier transform, torus descent, and exact
  low-degree evaluations under standard Lean axioms.
* `Polynomial.norm_moebiusFourier_le_pow_three_fourths`: explicit quantitative bound
  `‖moebiusFourier F n ξ‖ ≤ 24 ^ n * |F| ^ ((3 / 4) * n)` for `2 ≤ n`.
* `Polynomial.porritt_bienvenuLe_moebius_exp_sum`: Porritt (2018, Theorem 1) / Bienvenu–Lê (2019,
  Theorem 1.2) bound `‖moebiusFourier F n ξ‖ ≤ |F|^((3/4 + ε) n)` for `0 < ε < 1/4`, `q₀ ≤ |F|`,
  `2 ≤ n`, and all `ξ ∈ LaurentSeries F`.
* `Polynomial.norm_moebiusFourier_le_zmod`, `Polynomial.norm_moebiusFourier_torus_le`,
  `Polynomial.exists_moebiusFourier_bound_of_ne_one`: prime-field, torus, and `n ≠ 1`
  specializations.
* `Polynomial.norm_moebiusFourier_zero_le`, `Polynomial.moebiusFourier_two_zero_eq_zero`,
  `Polynomial.norm_moebiusFourier_two_zero_le`,
  `Polynomial.not_porritt_bienvenuLe_at_degree_one`: low-degree evaluations (`n = 0`, `n = 2`) and
  degree-`1` hypothesis-sharpness counterexample.

## References

* S. Porritt, *A note on exponential-möbius sums over $\mathbb{F}_q[t]$*,
  Finite Fields Appl. 51 (2018), 298–305, Theorem 1.
* P.-Y. Bienvenu and T. H. Lê, *Linear and quadratic uniformity of the Möbius function over
  $\mathbb{F}_q[t]$*, Mathematika 65(3) (2019), 505–529, Theorem 1.2.
* Lior Bary-Soroker, Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
  coefficients*, arXiv:2404.13559 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open PaperLib.Polynomial
open TauCeti.Polynomial (monicsOfDegree mem_monicsOfDegree card_monicsOfDegree)

/-! ### 1. Möbius Fourier Transform and Low-Degree Evaluations -/

section MoebiusFourier

variable (F : Type*) [Field F] [Finite F]

/-- Discrete Fourier transform of the polynomial Möbius function over monic degree-`n` polynomials
in `F[X]`, evaluated at `ξ ∈ LaurentSeries F`:
`μ̂_{F, n}(ξ) = ∑ G ∈ monicsOfDegree F n, μ(G) * e_F(ξ * G)`. -/
noncomputable def moebiusFourier (n : ℕ) (ξ : LaurentSeries F) : ℂ :=
  monicFourier n (fun f : F[X] ↦ (UniqueFactorizationMonoid.moebius f : ℂ)) ξ

/-- Definitional unfolding of `moebiusFourier`. -/
theorem moebiusFourier_def (n : ℕ) (ξ : LaurentSeries F) :
    moebiusFourier F n ξ =
      monicFourier n (fun f : F[X] ↦ (UniqueFactorizationMonoid.moebius f : ℂ)) ξ := by
  unfold moebiusFourier; rfl

/-- `F[X]`-periodicity of `moebiusFourier` in the frequency argument `ξ`. -/
@[simp, grind =]
theorem moebiusFourier_add_polyToLaurentInf (n : ℕ) (ξ : LaurentSeries F) (P : F[X]) :
    moebiusFourier F n (ξ + LaurentSeries.polyToLaurentInf F P) = moebiusFourier F n ξ := by
  rw [moebiusFourier_def, moebiusFourier_def, monicFourier_add_polyToLaurentInf]

/-- Descent of `moebiusFourier` to the function-field torus `LaurentSeries.InfTorus F`. -/
noncomputable def moebiusFourierTorus (n : ℕ) (x : LaurentSeries.InfTorus F) : ℂ :=
  Quotient.liftOn' x (moebiusFourier F n) fun ξ₁ ξ₂ hrel ↦ by
    have hmem : ξ₁ - ξ₂ ∈ LaurentSeries.polySubmodule F :=
      (Submodule.quotientRel_def _).mp hrel
    obtain ⟨P, hP⟩ := (LaurentSeries.mem_polySubmodule _).mp hmem
    have hξ₁ : ξ₁ = ξ₂ + LaurentSeries.polyToLaurentInf F P := by
      rw [hP]; abel
    rw [hξ₁, moebiusFourier_add_polyToLaurentInf]

/-- Evaluation of `moebiusFourierTorus` on a quotient class `Submodule.Quotient.mk ξ`. -/
@[simp, grind =]
theorem moebiusFourierTorus_mk (n : ℕ) (ξ : LaurentSeries F) :
    moebiusFourierTorus F n (Submodule.Quotient.mk ξ) = moebiusFourier F n ξ := by
  unfold moebiusFourierTorus; rfl

/-- At degree `n = 0`, `monicsOfDegree F 0 = {1}` and
`moebiusFourier F 0 ξ = LaurentSeries.ffAddChar F ξ`. -/
theorem moebiusFourier_zero_degree (ξ : LaurentSeries F) :
    moebiusFourier F 0 ξ = LaurentSeries.ffAddChar F ξ := by
  have hset : monicsOfDegree F 0 = {1} := by
    ext g
    rw [mem_monicsOfDegree, Finset.mem_singleton]
    exact ⟨fun ⟨hgm, hdeg⟩ ↦ eq_one_of_monic_natDegree_zero hgm hdeg,
      fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
  rw [moebiusFourier_def, monicFourier_eq_sum_toLaurentInf, hset, Finset.sum_singleton,
    UniqueFactorizationMonoid.moebius_one, Int.cast_one, one_mul, map_one, map_one, mul_one]

/-- At degree `n = 0`, `‖moebiusFourier F 0 ξ‖ = 1` for every `ξ ∈ LaurentSeries F`. -/
@[simp, grind =]
theorem norm_moebiusFourier_zero_degree (ξ : LaurentSeries F) :
    ‖moebiusFourier F 0 ξ‖ = 1 := by
  rw [moebiusFourier_zero_degree, LaurentSeries.norm_ffAddChar]

/-- At degree `n = 1` and frequency `ξ = 0`, every monic linear polynomial `X + c` is irreducible
with `μ(X + c) = -1`, so `moebiusFourier F 1 0 = -(Nat.card F : ℂ)`. -/
theorem moebiusFourier_one_zero :
    moebiusFourier F 1 0 = -(Nat.card F : ℂ) := by
  rw [moebiusFourier_def, monicFourier_zero_point]
  have hterm : ∀ G ∈ monicsOfDegree F 1,
      (UniqueFactorizationMonoid.moebius G : ℂ) = -1 := fun G hG ↦ by
    obtain ⟨_, hdeg⟩ := mem_monicsOfDegree.mp hG
    have hirr : Irreducible G := Polynomial.irreducible_of_degree_eq_one
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr hdeg)
    rw [hirr.moebius_eq, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicsOfDegree, pow_one,
    nsmul_eq_mul, mul_neg, mul_one]

/-- At degree `n = 1` and frequency `ξ = 0`, `‖moebiusFourier F 1 0‖ = (Nat.card F : ℝ)`. -/
theorem norm_moebiusFourier_one_zero :
    ‖moebiusFourier F 1 0‖ = (Nat.card F : ℝ) := by
  rw [moebiusFourier_one_zero, norm_neg, Complex.norm_natCast]

end MoebiusFourier

/-! ### 2. Divisor Decomposition, Hayes Expansion, and Porritt / Bienvenu–Lê Theorem -/

section PorrittBound

universe u

private theorem monic_eq_of_dvd_of_dvd {F : Type*} [Field F] {a b : F[X]}
    (ha : a.Monic) (hb : b.Monic) (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  obtain ⟨u, hu⟩ := hab
  have hb_ne : b ≠ 0 := hb.ne_zero
  have ha_ne : a ≠ 0 := ha.ne_zero
  have hdeg_le1 : a.natDegree ≤ b.natDegree := natDegree_le_of_dvd ⟨u, hu⟩ hb_ne
  have hdeg_le2 : b.natDegree ≤ a.natDegree := natDegree_le_of_dvd hba ha_ne
  have hu_ne : u ≠ 0 := fun h0 ↦ hb_ne (by rw [hu, h0, mul_zero])
  have hu_deg : u.natDegree = 0 := by
    have hmul : b.natDegree = a.natDegree + u.natDegree := by
      rw [hu, natDegree_mul ha_ne hu_ne]
    omega
  have hlc : u.leadingCoeff = 1 := by
    have h1 := congrArg leadingCoeff hu
    rw [hb.leadingCoeff, leadingCoeff_mul, ha.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hu_eq : u = 1 := by
    rw [eq_C_of_natDegree_eq_zero hu_deg]
    have hc0 : u.coeff 0 = 1 := by rw [← hu_deg]; exact hlc
    rw [hc0, C_1]
  rw [hu, hu_eq, mul_one]

private theorem monicsOfDegree_eq_monicPolysOfNatDegree (F : Type*) [Field F] [Finite F] (n : ℕ) :
    monicsOfDegree F n = monicPolysOfNatDegree F n :=
  Finset.ext fun _ ↦ by rw [mem_monicsOfDegree, mem_monicPolysOfNatDegree]

private theorem moebiusFourier_eq_sum_monicDivisors {F : Type*} [Field F] [Finite F]
    {r : F[X]} (hr : r.Monic) (n : ℕ) (ξ : LaurentSeries F)
    [DecidablePred (fun g : F[X] ↦ IsCoprime g r)] :
    moebiusFourier F n ξ =
      ∑ d ∈ (monicDivisors r).filter (fun d ↦ d.natDegree ≤ n),
        (UniqueFactorizationMonoid.moebius d : ℂ) *
          ∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
            (UniqueFactorizationMonoid.moebius g : ℂ) *
              LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (d * g)) := by
  classical
  rw [moebiusFourier_def, monicFourier_def]
  set S : Finset F[X] := (monicsOfDegree F n).filter Squarefree
  have hLHS :
      ∑ f ∈ monicsOfDegree F n,
        (UniqueFactorizationMonoid.moebius f : ℂ) *
          LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F f) =
      ∑ f ∈ S,
        (UniqueFactorizationMonoid.moebius f : ℂ) *
          LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F f) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f hf hnotS ↦ ?_
    have hnsf : ¬ Squarefree f := fun hsf ↦ hnotS (Finset.mem_filter.mpr ⟨hf, hsf⟩)
    rw [(moebius_eq_zero_iff_not_squarefree f).mpr hnsf, Int.cast_zero, zero_mul]
  let T₀ : Finset (Σ _ : F[X], F[X]) :=
    ((monicDivisors r).filter (fun d ↦ d.natDegree ≤ n)).sigma fun d ↦
      (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r)
  set T : Finset (Σ _ : F[X], F[X]) := T₀.filter fun x ↦ Squarefree x.1 ∧ Squarefree x.2
  have hRHS :
      ∑ d ∈ (monicDivisors r).filter (fun d ↦ d.natDegree ≤ n),
        (UniqueFactorizationMonoid.moebius d : ℂ) *
          ∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
            (UniqueFactorizationMonoid.moebius g : ℂ) *
              LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (d * g)) =
      ∑ x ∈ T,
        (UniqueFactorizationMonoid.moebius x.1 : ℂ) *
          ((UniqueFactorizationMonoid.moebius x.2 : ℂ) *
            LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (x.1 * x.2))) := by
    have hsig :
        ∑ d ∈ (monicDivisors r).filter (fun d ↦ d.natDegree ≤ n),
          (UniqueFactorizationMonoid.moebius d : ℂ) *
            ∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
              (UniqueFactorizationMonoid.moebius g : ℂ) *
                LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (d * g)) =
        ∑ x ∈ T₀,
          (UniqueFactorizationMonoid.moebius x.1 : ℂ) *
            ((UniqueFactorizationMonoid.moebius x.2 : ℂ) *
              LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (x.1 * x.2))) := by
      simp_rw [Finset.mul_sum]
      simp only [T₀, Finset.sum_sigma']
    rw [hsig]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnotT ↦ ?_
    have hnot : ¬ (Squarefree x.1 ∧ Squarefree x.2) := fun h ↦
      hnotT (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [(moebius_eq_zero_iff_not_squarefree x.1).mpr h1, Int.cast_zero, zero_mul]
    · rw [(moebius_eq_zero_iff_not_squarefree x.2).mpr h2, Int.cast_zero, zero_mul, mul_zero]
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_bij (s := T) (t := S) (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_ ?_
  · intro ⟨d, g⟩ hx
    simp only [T, T₀, Finset.mem_filter, Finset.mem_sigma, mem_monicDivisors_of_ne_zero hr.ne_zero,
      mem_monicsOfDegree] at hx
    obtain ⟨⟨⟨⟨hdm, hd_dvd⟩, hd_le⟩, ⟨hgm, hg_deg⟩, hgr⟩, hd_sf, hg_sf⟩ := hx
    have hcop_dg : IsCoprime d g := by
      obtain ⟨r', hr'⟩ := hd_dvd
      exact (hr' ▸ hgr).of_mul_right_left.symm
    have hmu_mul : UniqueFactorizationMonoid.moebius (d * g) =
        UniqueFactorizationMonoid.moebius d * UniqueFactorizationMonoid.moebius g :=
      IsRelPrime.moebius_mul hcop_dg.isRelPrime
    have hmu_ne0 : UniqueFactorizationMonoid.moebius (d * g) ≠ 0 := by
      rw [hmu_mul]
      refine mul_ne_zero ?_ ?_
      · exact fun h0 ↦ (moebius_eq_zero_iff_not_squarefree d).mp h0 hd_sf
      · exact fun h0 ↦ (moebius_eq_zero_iff_not_squarefree g).mp h0 hg_sf
    have hsf_mul : Squarefree (d * g) := by
      by_contra hnsf
      exact hmu_ne0 ((moebius_eq_zero_iff_not_squarefree (d * g)).mpr hnsf)
    simp only [S, Finset.mem_filter, mem_monicsOfDegree]
    exact ⟨⟨hdm.mul hgm, by rw [natDegree_mul hdm.ne_zero hgm.ne_zero, hg_deg]; omega⟩, hsf_mul⟩
  · intro ⟨d₁, g₁⟩ hx₁ ⟨d₂, g₂⟩ hx₂ heq
    simp only [T, T₀, Finset.mem_filter, Finset.mem_sigma, mem_monicDivisors_of_ne_zero hr.ne_zero,
      mem_monicsOfDegree] at hx₁ hx₂
    obtain ⟨⟨⟨⟨hd₁m, hd₁_dvd⟩, _⟩, ⟨_, _⟩, hg₁r⟩, _, _⟩ := hx₁
    obtain ⟨⟨⟨⟨hd₂m, hd₂_dvd⟩, _⟩, ⟨_, _⟩, hg₂r⟩, _, _⟩ := hx₂
    have hd₁_cop_g₂ : IsCoprime d₁ g₂ := by
      obtain ⟨r', hr'⟩ := hd₁_dvd
      exact (hr' ▸ hg₂r).of_mul_right_left.symm
    have hd₂_cop_g₁ : IsCoprime d₂ g₁ := by
      obtain ⟨r', hr'⟩ := hd₂_dvd
      exact (hr' ▸ hg₁r).of_mul_right_left.symm
    have hd₁_dvd_d₂ : d₁ ∣ d₂ :=
      hd₁_cop_g₂.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d₁ g₁)
    have hd₂_dvd_d₁ : d₂ ∣ d₁ :=
      hd₂_cop_g₁.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right d₂ g₂)
    have hd_eq : d₁ = d₂ := monic_eq_of_dvd_of_dvd hd₁m hd₂m hd₁_dvd_d₂ hd₂_dvd_d₁
    subst hd_eq
    have hg_eq : g₁ = g₂ := mul_left_cancel₀ hd₁m.ne_zero heq
    subst hg_eq
    rfl
  · intro f hf
    simp only [S, Finset.mem_filter, mem_monicsOfDegree] at hf
    obtain ⟨⟨hfm, hf_deg⟩, hf_sf⟩ := hf
    set d₀ : F[X] := EuclideanDomain.gcd f r
    have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ hr.ne_zero (by
      have h1 : d₀ ∣ r := EuclideanDomain.gcd_dvd_right f r
      rw [h0, zero_dvd_iff] at h1
      exact h1)
    set c : F := d₀.leadingCoeff⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hd₀_ne)
    set d : F[X] := C c * d₀
    have hd_monic : d.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd₀_ne)]
    have hd_assoc : Associated d₀ d :=
      ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)).unit, by simp [d, mul_comm]⟩
    have hd_dvd_f : d ∣ f := hd_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left f r)
    have hd_dvd_r : d ∣ r := hd_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right f r)
    obtain ⟨g, hfg⟩ := hd_dvd_f
    have hg_monic : g.Monic := by
      have hlc := congrArg leadingCoeff hfg
      rw [hfm.leadingCoeff, leadingCoeff_mul, hd_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hd_le : d.natDegree ≤ n := by
      rw [← hf_deg]
      exact natDegree_le_of_dvd ⟨g, hfg⟩ hfm.ne_zero
    have hg_deg : g.natDegree = n - d.natDegree := by
      have hmul : n = d.natDegree + g.natDegree := by
        rw [← hf_deg, hfg, natDegree_mul hd_monic.ne_zero hg_monic.ne_zero]
      omega
    have hd_sf : Squarefree d := (hfg ▸ hf_sf).of_mul_left
    have hg_sf : Squarefree g := (hfg ▸ hf_sf).of_mul_right
    have hgr : IsCoprime g r := by
      by_contra hncop
      set e : F[X] := EuclideanDomain.gcd g r
      have he_ne : e ≠ 0 := fun h0 ↦ hr.ne_zero (by
        have h1 : e ∣ r := EuclideanDomain.gcd_dvd_right g r
        rw [h0, zero_dvd_iff] at h1
        exact h1)
      have he_nu : ¬ IsUnit e := fun hu ↦ by
        obtain ⟨u, hu_eq⟩ := hu
        have hbez : e = g * EuclideanDomain.gcdA g r + r * EuclideanDomain.gcdB g r :=
          EuclideanDomain.gcd_eq_gcd_ab g r
        apply hncop
        refine ⟨(u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA g r,
          (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB g r, ?_⟩
        have h1 : ((u⁻¹ : F[X]ˣ) : F[X]) * e = 1 := by
          rw [← hu_eq]; exact_mod_cast u.inv_mul
        linear_combination h1 - ((u⁻¹ : F[X]ˣ) : F[X]) * hbez
      obtain ⟨P, hP_irr, hP_dvd_e⟩ := WfDvdMonoid.exists_irreducible_factor he_nu he_ne
      have hP_dvd_g : P ∣ g := dvd_trans hP_dvd_e (EuclideanDomain.gcd_dvd_left g r)
      have hP_dvd_r : P ∣ r := dvd_trans hP_dvd_e (EuclideanDomain.gcd_dvd_right g r)
      by_cases hP_dvd_d : P ∣ d
      · have hsq : P * P ∣ f := by
          rw [hfg]
          exact mul_dvd_mul hP_dvd_d hP_dvd_g
        exact hP_irr.not_isUnit (hf_sf P hsq)
      · obtain ⟨r', hr'⟩ := hd_dvd_r
        have hP_dvd_r' : P ∣ r' := (hP_irr.prime.dvd_or_dvd (hr' ▸ hP_dvd_r)).resolve_left hP_dvd_d
        have hdP_dvd_f : d * P ∣ f := hfg ▸ mul_dvd_mul_left d hP_dvd_g
        have hdP_dvd_r : d * P ∣ r := hr' ▸ mul_dvd_mul_left d hP_dvd_r'
        have hdP_dvd_d₀ : d * P ∣ d₀ := EuclideanDomain.dvd_gcd hdP_dvd_f hdP_dvd_r
        have hdP_dvd_d : d * P ∣ d := hd_assoc.dvd_iff_dvd_right.mp hdP_dvd_d₀
        obtain ⟨q, hq⟩ := hdP_dvd_d
        have hP_unit : IsUnit P := isUnit_iff_dvd_one.mpr ⟨q, by
          apply mul_left_cancel₀ hd_monic.ne_zero
          linear_combination hq⟩
        exact hP_irr.not_isUnit hP_unit
    refine ⟨⟨d, g⟩, ?_, hfg.symm⟩
    simp only [T, T₀, Finset.mem_filter, Finset.mem_sigma, mem_monicDivisors_of_ne_zero hr.ne_zero,
      mem_monicsOfDegree]
    exact ⟨⟨⟨⟨hd_monic, hd_dvd_r⟩, hd_le⟩, ⟨hg_monic, hg_deg⟩, hgr⟩, hd_sf, hg_sf⟩
  · intro ⟨d, g⟩ hx
    simp only [T, T₀, Finset.mem_filter, Finset.mem_sigma, mem_monicDivisors_of_ne_zero hr.ne_zero,
      mem_monicsOfDegree] at hx
    obtain ⟨⟨⟨⟨_, hd_dvd⟩, _⟩, _, hgr⟩, _, _⟩ := hx
    have hcop_dg : IsCoprime d g := by
      obtain ⟨r', hr'⟩ := hd_dvd
      exact (hr' ▸ hgr).of_mul_right_left.symm
    rw [IsRelPrime.moebius_mul hcop_dg.isRelPrime, Int.cast_mul, mul_assoc]

private theorem resInf_mul_polyToLaurentInf_of_monic {F : Type*} [Field F]
    (γ : LaurentSeries F) {m : ℕ} {g : F[X]} (hg : g.Monic) (hdeg : g.natDegree = m) :
    LaurentSeries.resInf (γ * LaurentSeries.polyToLaurentInf F g) =
      γ.coeff ((m : ℤ) + 1) +
        ∑ j ∈ Finset.range m, nextToLeadingCoeff g (j + 1) * γ.coeff ((m : ℤ) - j) := by
  have hg_sum : g = ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (g.coeff i) := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' g (m + 1) (by omega)
  have hpoly : LaurentSeries.polyToLaurentInf F g =
      ∑ i ∈ Finset.range (m + 1), HahnSeries.single (-(i : ℤ)) (g.coeff i) := by
    conv_lhs => rw [hg_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact LaurentSeries.polyToLaurentInf_monomial F i (g.coeff i)
  rw [hpoly, Finset.mul_sum, LaurentSeries.resInf_sum]
  have hterm : ∀ i : ℕ,
      LaurentSeries.resInf (γ * HahnSeries.single (-(i : ℤ)) (g.coeff i)) =
        g.coeff i * γ.coeff ((i : ℤ) + 1) := fun i ↦ by
    rw [LaurentSeries.resInf_def, HahnSeries.coeff_mul_single, mul_comm]
    congr 2
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_succ, add_comm]
  have hlc : g.coeff m = 1 := by rw [← hdeg]; exact hg.leadingCoeff
  rw [hlc, one_mul]
  congr 1
  rw [← Finset.sum_range_reflect (fun i ↦ g.coeff i * γ.coeff ((i : ℤ) + 1)) m]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < m := Finset.mem_range.mp hj
  have hidx1 : m - 1 - j = g.natDegree - (j + 1) := by omega
  have hidx2 : ((m - 1 - j : ℕ) : ℤ) + 1 = (m : ℤ) - (j : ℤ) := by omega
  rw [hidx2, nextToLeadingCoeff_of_le_natDegree (by omega), ← hidx1]

private noncomputable def modAddChar {F : Type*} [Field F] [Finite F]
    {r : F[X]} (hr : r.Monic) (a d : F[X]) (x : F[X] ⧸ Ideal.span {r}) : ℂ :=
  Quotient.liftOn' x
    (fun g : F[X] ↦ LaurentSeries.ffAddChar F
      (LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
        LaurentSeries.polyToLaurentInf F (d * g)))
    (fun g₁ g₂ hrel ↦ by
      have hmem : g₁ - g₂ ∈ Ideal.span {r} := (Submodule.quotientRel_def _).mp hrel
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hg₁ : g₁ = g₂ + r * q := by linear_combination hq
      have hpr_ne : LaurentSeries.polyToLaurentInf F r ≠ 0 := by
        rw [LaurentSeries.polyToLaurentInf_eq_toLaurentInf]
        exact fun h ↦ hr.ne_zero (by
          have h0 : algebraMap F[X] (RatFunc F) r = 0 :=
            RatFunc.toLaurentInf_injective F (h.trans (map_zero _).symm)
          exact (IsFractionRing.injective F[X] (RatFunc F)) (h0.trans (map_zero _).symm))
      have hstep :
          LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
            LaurentSeries.polyToLaurentInf F (d * g₁) =
          LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
            LaurentSeries.polyToLaurentInf F (d * g₂) +
            LaurentSeries.polyToLaurentInf F (a * d * q) := by
        rw [hg₁, mul_add, map_add, mul_add]
        congr 1
        rw [map_mul, map_mul, map_mul, map_mul]
        calc LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
              (LaurentSeries.polyToLaurentInf F d *
                (LaurentSeries.polyToLaurentInf F r * LaurentSeries.polyToLaurentInf F q))
            = LaurentSeries.polyToLaurentInf F a * LaurentSeries.polyToLaurentInf F d *
                LaurentSeries.polyToLaurentInf F q *
                ((LaurentSeries.polyToLaurentInf F r)⁻¹ * LaurentSeries.polyToLaurentInf F r) := by
              ring
          _ = LaurentSeries.polyToLaurentInf F a * LaurentSeries.polyToLaurentInf F d *
                LaurentSeries.polyToLaurentInf F q := by
              rw [inv_mul_cancel₀ hpr_ne, mul_one]
      rw [hstep, LaurentSeries.ffAddChar_add_polyToLaurentInf])

private theorem modAddChar_mk {F : Type*} [Field F] [Finite F]
    {r : F[X]} (hr : r.Monic) (a d g : F[X]) :
    modAddChar hr a d (Ideal.Quotient.mk (Ideal.span {r}) g) =
      LaurentSeries.ffAddChar F
        (LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
          LaurentSeries.polyToLaurentInf F (d * g)) := rfl

private theorem norm_modAddChar {F : Type*} [Field F] [Finite F]
    {r : F[X]} (hr : r.Monic) (a d : F[X]) (x : F[X] ⧸ Ideal.span {r}) :
    ‖modAddChar hr a d x‖ = 1 := by
  induction x using Submodule.Quotient.induction_on with | _ g =>
  exact LaurentSeries.norm_ffAddChar _

private theorem sum_monicPolys_coprime_eq_hayesFourier {F : Type*} [Field F] [Finite F]
    {ℓ m : ℕ} {r : F[X]} (hr : r.Monic) [Fintype (MonicModHayes F ℓ r)ˣ]
    [DecidablePred (fun g : F[X] ↦ IsCoprime g r)]
    (Φ : (MonicModHayes F ℓ r)ˣ → ℂ) (w : F[X] → ℂ)
    (hw : ∀ g ∈ (monicsOfDegree F m).filter (fun g ↦ IsCoprime g r),
      ∀ (hg : g.Monic) (hcop : IsCoprime g r),
        w g = Φ ((isUnit_hayesQuotMk_iff ℓ hr.ne_zero ⟨g, hg⟩).mpr hcop).unit) :
    ∑ g ∈ (monicsOfDegree F m).filter (fun g ↦ IsCoprime g r),
        (UniqueFactorizationMonoid.moebius g : ℂ) * w g =
      ((Nat.card F ^ ℓ * polyTotient r : ℂ))⁻¹ *
        ∑ χ ∈ hayesCharactersFinset F ℓ r,
          hayesUnitFourier Φ χ *
            ∑ g ∈ monicsOfDegree F m,
              (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g := by
  classical
  have hrew :
      ∑ g ∈ (monicsOfDegree F m).filter (fun g ↦ IsCoprime g r),
        (UniqueFactorizationMonoid.moebius g : ℂ) * w g =
      ∑ g ∈ (monicsOfDegree F m).filter (fun g ↦ IsCoprime g r),
        ((Nat.card F ^ ℓ * polyTotient r : ℂ))⁻¹ *
          ∑ χ ∈ hayesCharactersFinset F ℓ r,
            hayesUnitFourier Φ χ * ((UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    obtain ⟨hgm_mem, hcop⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgm, _⟩ := mem_monicsOfDegree.mp hgm_mem
    set u : (MonicModHayes F ℓ r)ˣ :=
      ((isUnit_hayesQuotMk_iff ℓ hr.ne_zero ⟨g, hgm⟩).mpr hcop).unit
    rw [hw g hg hgm hcop, hayesUnitFourier_inversion hr.ne_zero Φ u, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hval : (u : MonicModHayes F ℓ r) = hayesQuotMk ℓ r ⟨g, hgm⟩ := rfl
    rw [hval, ← HayesCharacter.evalPoly_of_monic χ hgm]
    ring
  rw [hrew, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot ↦ ?_
  have hncop : ¬ IsCoprime g r := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hg, hc⟩)
  rw [HayesCharacter.evalPoly_of_not_isCoprime χ hr.ne_zero hncop, mul_zero]

private theorem norm_sum_hayesUnitFourier_zero_le {F : Type*} [Field F] [Finite F]
    {r : F[X]} (hr : r.Monic) [Fintype (MonicModHayes F 0 r)ˣ]
    (Φ : (MonicModHayes F 0 r)ˣ → ℂ) (hΦ : ∀ u, ‖Φ u‖ = 1) :
    ∑ χ ∈ hayesCharactersFinset F 0 r, ‖hayesUnitFourier Φ χ‖ ≤
      Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ) := by
  have hcs :
      (∑ χ ∈ hayesCharactersFinset F 0 r, ‖hayesUnitFourier Φ χ‖) ^ 2 ≤
        ((hayesCharactersFinset F 0 r).card : ℝ) *
          ∑ χ ∈ hayesCharactersFinset F 0 r, ‖hayesUnitFourier Φ χ‖ ^ 2 := by
    simpa [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (hayesCharactersFinset F 0 r)
        (fun _ ↦ (1 : ℝ)) (fun χ ↦ ‖hayesUnitFourier Φ χ‖)
  have hcard : ((hayesCharactersFinset F 0 r).card : ℝ) = (polyTotient r : ℝ) := by
    rw [card_hayesCharactersFinset 0 hr.ne_zero, pow_zero, one_mul]
  have hparseval := hayesUnitFourier_parseval hr.ne_zero Φ
  have hΦ_sq : ∑ u : (MonicModHayes F 0 r)ˣ, ‖Φ u‖ ^ 2 = (polyTotient r : ℝ) := by
    simp_rw [hΦ, one_pow, Finset.sum_const, Finset.card_univ, nsmul_one,
      ← Nat.card_eq_fintype_card, natCard_monicModHayes_units 0 hr.ne_zero, pow_zero, one_mul]
  rw [pow_zero, one_mul, hΦ_sq] at hparseval
  rw [hcard, hparseval] at hcs
  have hsq :
      (∑ χ ∈ hayesCharactersFinset F 0 r, ‖hayesUnitFourier Φ χ‖) ^ 2 ≤
        (Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hnonneg : 0 ≤ Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ) := by positivity
  nlinarith [sq_nonneg ((∑ χ ∈ hayesCharactersFinset F 0 r, ‖hayesUnitFourier Φ χ‖) -
      Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ)),
    Finset.sum_nonneg (s := hayesCharactersFinset F 0 r) fun χ _ ↦
      norm_nonneg (hayesUnitFourier Φ χ)]

private theorem norm_moebius_inner_sum_le {F : Type u} [Field F] [Finite F]
    {a r d : F[X]} (hr : r.Monic) {n : ℕ} (hn : 2 ≤ n) (hr_deg : r.natDegree ≤ n / 2)
    (hd : d ∈ monicDivisors r) (hd_le : d.natDegree ≤ n)
    [DecidablePred (fun g : F[X] ↦ IsCoprime g r)]
    {β : LaurentSeries F}
    (hβ : β = 0 ∨ LaurentSeries.infDeg β ≤ -((r.natDegree : ℤ) + (n / 2 : ℕ) + 1)) :
    ‖∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
        (UniqueFactorizationMonoid.moebius g : ℂ) *
          LaurentSeries.ffAddChar F
            ((LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
              LaurentSeries.polyToLaurentInf F (d * g))‖ ≤
      3 * (2 : ℝ) ^ (2 * n) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n) := by
  classical
  set m : ℕ := n - d.natDegree
  set q : ℝ := (Nat.card F : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by
    change (1 : ℝ) ≤ (Nat.card F : ℝ)
    exact_mod_cast (Finite.one_lt_card (α := F)).le
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have htot_le : (polyTotient r : ℝ) ≤ q ^ r.natDegree := by
    have h1 : polyTotient r ≤ Nat.card F ^ r.natDegree := by
      rw [← hr.polyNorm]
      exact polyTotient_le_polyNorm r
    change (polyTotient r : ℝ) ≤ (Nat.card F : ℝ) ^ r.natDegree
    exact_mod_cast h1
  have htot_pos : (0 : ℝ) < (polyTotient r : ℝ) := by
    have h1 : 0 < polyTotient r := by
      have hcard : 0 < Nat.card (MonicModHayes F 0 r)ˣ := by
        have _ := finite_monicModHayes_units (F := F) 0 hr.ne_zero
        exact Nat.card_pos
      simpa [natCard_monicModHayes_units 0 hr.ne_zero] using hcard
    exact_mod_cast h1
  by_cases hm0 : m = 0
  · rw [hm0]
    have hsub : (monicsOfDegree F 0).filter (fun g ↦ IsCoprime g r) ⊆ {1} := by
      intro g hg
      obtain ⟨hgm, hgd⟩ := mem_monicsOfDegree.mp (Finset.mem_filter.mp hg).1
      exact Finset.mem_singleton.mpr (eq_one_of_monic_natDegree_zero hgm hgd)
    calc ‖∑ g ∈ (monicsOfDegree F 0).filter (fun g ↦ IsCoprime g r),
            (UniqueFactorizationMonoid.moebius g : ℂ) *
              LaurentSeries.ffAddChar F
                ((LaurentSeries.polyToLaurentInf F a *
                    (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
                  LaurentSeries.polyToLaurentInf F (d * g))‖
        ≤ ∑ g ∈ (monicsOfDegree F 0).filter (fun g ↦ IsCoprime g r),
            ‖(UniqueFactorizationMonoid.moebius g : ℂ) *
              LaurentSeries.ffAddChar F
                ((LaurentSeries.polyToLaurentInf F a *
                    (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
                  LaurentSeries.polyToLaurentInf F (d * g))‖ := norm_sum_le _ _
      _ ≤ ∑ _g ∈ (monicsOfDegree F 0).filter (fun g ↦ IsCoprime g r), (1 : ℝ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [norm_mul, LaurentSeries.norm_ffAddChar, mul_one, Complex.norm_intCast]
          have hle : |UniqueFactorizationMonoid.moebius g| ≤ 1 := by
            have hsq := ite_moebius_eq_zero_eq_one_sub_sq g
            have hsq1 : UniqueFactorizationMonoid.moebius g ^ 2 ≤ 1 := by
              split_ifs at hsq <;> omega
            nlinarith [sq_abs (UniqueFactorizationMonoid.moebius g)]
          exact_mod_cast hle
      _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : ((monicsOfDegree F 0).filter (fun g ↦ IsCoprime g r)).card ≤ 1 := by
            simpa using Finset.card_le_card hsub
          exact_mod_cast hcard
      _ ≤ 3 * (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) := by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num)
          have hpow2 : (1 : ℝ) ≤ q ^ ((3 : ℝ) / 4 * n) := Real.one_le_rpow hq1 (by positivity)
          nlinarith
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hdm, hd_dvd⟩ := (mem_monicDivisors_of_ne_zero hr.ne_zero).mp hd
  set γ : LaurentSeries F := β * LaurentSeries.polyToLaurentInf F d
  have hsplit_char : ∀ g : F[X],
      LaurentSeries.ffAddChar F
        ((LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
          LaurentSeries.polyToLaurentInf F (d * g)) =
      LaurentSeries.ffAddChar F
        (LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
          LaurentSeries.polyToLaurentInf F (d * g)) *
      LaurentSeries.ffAddChar F (γ * LaurentSeries.polyToLaurentInf F g) := fun g ↦ by
    rw [add_mul, AddChar.map_add_eq_mul]
    congr 2
    rw [map_mul, ← mul_assoc]
  by_cases hsmall : γ = 0 ∨ LaurentSeries.infDeg γ ≤ -((m : ℤ) + 1)
  · have hγ_zero : ∀ j < m, γ.coeff ((m : ℤ) - j) = 0 := fun j hj ↦ by
      rcases hsmall with h0 | hdeg
      · rw [h0, HahnSeries.coeff_zero]
      · by_cases hγ0 : γ = 0
        · rw [hγ0, HahnSeries.coeff_zero]
        · exact (LaurentSeries.infDeg_le_iff_forall_coeff_eq_zero hγ0).mp hdeg _ (by omega)
    set c₀ : ℂ := LaurentSeries.ffAddChar F (HahnSeries.single 1 (γ.coeff ((m : ℤ) + 1)))
    have hc₀_norm : ‖c₀‖ = 1 := LaurentSeries.norm_ffAddChar _
    have _ := finite_monicModHayes_units (F := F) 0 hr.ne_zero
    have _ : Fintype (MonicModHayes F 0 r)ˣ :=
      Fintype.ofFinite (MonicModHayes F 0 r)ˣ
    let Φ : (MonicModHayes F 0 r)ˣ → ℂ := fun u ↦
      modAddChar hr a d (monicModHayesEquivProd 0 hr.ne_zero (u : MonicModHayes F 0 r)).2
    have hΦ_norm : ∀ u, ‖Φ u‖ = 1 := fun u ↦ norm_modAddChar hr a d _
    have hsum_eq :
        ∑ g ∈ (monicsOfDegree F m).filter (fun g ↦ IsCoprime g r),
          (UniqueFactorizationMonoid.moebius g : ℂ) *
            LaurentSeries.ffAddChar F
              ((LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
                LaurentSeries.polyToLaurentInf F (d * g)) =
        c₀ * ∑ g ∈ (monicsOfDegree F m).filter (fun g ↦ IsCoprime g r),
          (UniqueFactorizationMonoid.moebius g : ℂ) *
            LaurentSeries.ffAddChar F
              (LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
                LaurentSeries.polyToLaurentInf F (d * g)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      obtain ⟨hgm, hgd⟩ := mem_monicsOfDegree.mp (Finset.mem_filter.mp hg).1
      rw [hsplit_char g,
        LaurentSeries.ffAddChar_eq_single_one (γ * LaurentSeries.polyToLaurentInf F g),
        resInf_mul_polyToLaurentInf_of_monic γ hgm hgd]
      have htail0 :
          ∑ j ∈ Finset.range m, nextToLeadingCoeff g (j + 1) * γ.coeff ((m : ℤ) - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hγ_zero j (Finset.mem_range.mp hj), mul_zero]
      rw [htail0, add_zero]
      ring
    rw [hsum_eq, norm_mul, hc₀_norm, one_mul]
    have hinv := sum_monicPolys_coprime_eq_hayesFourier (ℓ := 0) (m := m) hr Φ
      (fun g ↦ LaurentSeries.ffAddChar F
        (LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ *
          LaurentSeries.polyToLaurentInf F (d * g)))
      (fun g _ hgm hcop ↦ by
        simp only [Φ]
        have hval : (((isUnit_hayesQuotMk_iff 0 hr.ne_zero ⟨g, hgm⟩).mpr hcop).unit :
            MonicModHayes F 0 r) = hayesQuotMk 0 r ⟨g, hgm⟩ := rfl
        rw [hval, monicModHayesEquivProd_apply_mk, modAddChar_mk])
    rw [hinv, pow_zero, one_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hsplit1 :
        ∑ χ ∈ hayesCharactersFinset F 0 r,
          hayesUnitFourier Φ χ *
            ∑ g ∈ monicsOfDegree F m,
              (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g =
        hayesUnitFourier Φ 1 *
          ∑ g ∈ monicsOfDegree F m,
            (UniqueFactorizationMonoid.moebius g : ℂ) *
              (1 : HayesCharacter F ℂ 0 r).evalPoly g +
        ∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1,
          hayesUnitFourier Φ χ *
            ∑ g ∈ monicsOfDegree F m,
              (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g :=
      (Finset.add_sum_erase _ _ (mem_hayesCharactersFinset hr.ne_zero 1)).symm
    rw [hsplit1]
    have htriv_bd :
        ‖hayesUnitFourier Φ 1 *
          ∑ g ∈ monicsOfDegree F m,
            (UniqueFactorizationMonoid.moebius g : ℂ) *
              (1 : HayesCharacter F ℂ 0 r).evalPoly g‖ ≤
        (polyTotient r : ℝ) * (2 * q * (2 : ℝ) ^ (m + r.natDegree)) := by
      rw [norm_mul, monicsOfDegree_eq_monicPolysOfNatDegree]
      refine mul_le_mul ?_ (norm_sum_moebius_coprime_le hr.ne_zero hm1)
        (norm_nonneg _) (Nat.cast_nonneg _)
      rw [hayesUnitFourier_def]
      calc ‖∑ u : (MonicModHayes F 0 r)ˣ,
              Φ u * starRingEnd ℂ ((1 : HayesCharacter F ℂ 0 r) (u : MonicModHayes F 0 r))‖
          ≤ ∑ u : (MonicModHayes F 0 r)ˣ,
              ‖Φ u * starRingEnd ℂ ((1 : HayesCharacter F ℂ 0 r) (u : MonicModHayes F 0 r))‖ :=
            norm_sum_le _ _
        _ = ∑ _u : (MonicModHayes F 0 r)ˣ, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [norm_mul, hΦ_norm u, MulChar.one_apply_coe, map_one, norm_one, mul_one]
        _ = (polyTotient r : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
              natCard_monicModHayes_units 0 hr.ne_zero, pow_zero, one_mul]
    have hnontriv_bd :
        ‖∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1,
          hayesUnitFourier Φ χ *
            ∑ g ∈ monicsOfDegree F m,
              (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖ ≤
        Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ) *
          ((2 : ℝ) ^ (m + r.natDegree) * q ^ ((m : ℝ) / 2)) := by
      calc ‖∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1,
              hayesUnitFourier Φ χ *
                ∑ g ∈ monicsOfDegree F m,
                  (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖
          ≤ ∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1,
              ‖hayesUnitFourier Φ χ *
                ∑ g ∈ monicsOfDegree F m,
                  (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖ := norm_sum_le _ _
        _ ≤ ∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1,
              ‖hayesUnitFourier Φ χ‖ * ((2 : ℝ) ^ (m + r.natDegree) * q ^ ((m : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun χ hχ ↦ ?_
            rw [norm_mul, monicsOfDegree_eq_monicPolysOfNatDegree]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hne1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            simpa only [add_zero] using norm_sum_moebius_mul_hayesCharacter_le hr.ne_zero hne1 m
        _ = (∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1, ‖hayesUnitFourier Φ χ‖) *
              ((2 : ℝ) ^ (m + r.natDegree) * q ^ ((m : ℝ) / 2)) := (Finset.sum_mul ..).symm
        _ ≤ (∑ χ ∈ hayesCharactersFinset F 0 r, ‖hayesUnitFourier Φ χ‖) *
              ((2 : ℝ) ^ (m + r.natDegree) * q ^ ((m : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ norm_nonneg _
        _ ≤ (Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ)) *
              ((2 : ℝ) ^ (m + r.natDegree) * q ^ ((m : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (norm_sum_hayesUnitFourier_zero_le hr Φ hΦ_norm)
              (by positivity)
    have hpow2_le : (2 : ℝ) ^ (m + r.natDegree) ≤ (2 : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_le1 : q ≤ q ^ ((3 : ℝ) / 4 * n) := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ ((3 : ℝ) / 4 * n) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hq_le2 : Real.sqrt (polyTotient r : ℝ) * q ^ ((m : ℝ) / 2) ≤ q ^ ((3 : ℝ) / 4 * n) := by
      have hsqrt_le : Real.sqrt (polyTotient r : ℝ) ≤ q ^ ((r.natDegree : ℝ) / 2) := by
        calc Real.sqrt (polyTotient r : ℝ)
            ≤ Real.sqrt (q ^ r.natDegree) := Real.sqrt_le_sqrt htot_le
          _ = q ^ ((r.natDegree : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; congr 1; ring
      have hexp_le : (r.natDegree : ℝ) / 2 + (m : ℝ) / 2 ≤ (3 : ℝ) / 4 * n := by
        have hnat : 2 * (r.natDegree + m) ≤ 3 * n := by omega
        have hreal : (2 : ℝ) * ((r.natDegree : ℝ) + (m : ℝ)) ≤ 3 * (n : ℝ) := by exact_mod_cast hnat
        linarith
      calc Real.sqrt (polyTotient r : ℝ) * q ^ ((m : ℝ) / 2)
          ≤ q ^ ((r.natDegree : ℝ) / 2) * q ^ ((m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hq0 _)
        _ = q ^ ((r.natDegree : ℝ) / 2 + (m : ℝ) / 2) := (Real.rpow_add (by linarith) _ _).symm
        _ ≤ q ^ ((3 : ℝ) / 4 * n) := Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
    calc (polyTotient r : ℝ)⁻¹ *
          ‖hayesUnitFourier Φ 1 *
              ∑ g ∈ monicsOfDegree F m,
                (UniqueFactorizationMonoid.moebius g : ℂ) *
                  (1 : HayesCharacter F ℂ 0 r).evalPoly g +
            ∑ χ ∈ (hayesCharactersFinset F 0 r).erase 1,
              hayesUnitFourier Φ χ *
                ∑ g ∈ monicsOfDegree F m,
                  (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖
        ≤ (polyTotient r : ℝ)⁻¹ *
            ((polyTotient r : ℝ) * (2 * q * (2 : ℝ) ^ (m + r.natDegree)) +
              Real.sqrt (polyTotient r : ℝ) * (polyTotient r : ℝ) *
                ((2 : ℝ) ^ (m + r.natDegree) * q ^ ((m : ℝ) / 2))) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add htriv_bd hnontriv_bd))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 2 * (2 : ℝ) ^ (m + r.natDegree) * q +
            (2 : ℝ) ^ (m + r.natDegree) * (Real.sqrt (polyTotient r : ℝ) * q ^ ((m : ℝ) / 2)) := by
          have hne : (polyTotient r : ℝ) ≠ 0 := htot_pos.ne'
          field_simp [hne]
      _ ≤ 2 * (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) +
            (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) := by
          gcongr
      _ = 3 * (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) := by ring
  · push Not at hsmall
    obtain ⟨hγ_ne, hγ_gt⟩ := hsmall
    have hβ_ne : β ≠ 0 := fun h0 ↦ hγ_ne (by simp [γ, h0])
    have hβ_deg : LaurentSeries.infDeg β ≤ -((r.natDegree : ℤ) + (n / 2 : ℕ) + 1) :=
      hβ.resolve_left hβ_ne
    have hpd_ne : LaurentSeries.polyToLaurentInf F d ≠ 0 := by
      rw [LaurentSeries.polyToLaurentInf_eq_toLaurentInf]
      exact fun h ↦ hdm.ne_zero (by
        have h0 : algebraMap F[X] (RatFunc F) d = 0 :=
          RatFunc.toLaurentInf_injective F (h.trans (map_zero _).symm)
        exact (IsFractionRing.injective F[X] (RatFunc F)) (h0.trans (map_zero _).symm))
    have hpd_deg :
        LaurentSeries.infDeg (LaurentSeries.polyToLaurentInf F d) = (d.natDegree : ℤ) := by
      rw [LaurentSeries.polyToLaurentInf_eq_toLaurentInf, LaurentSeries.infDeg_toLaurentInf_poly]
    have hγ_deg_eq : LaurentSeries.infDeg γ = LaurentSeries.infDeg β + (d.natDegree : ℤ) := by
      rw [show γ = β * LaurentSeries.polyToLaurentInf F d from rfl,
        LaurentSeries.infDeg_mul hβ_ne hpd_ne, hpd_deg]
    have hd_le_r : d.natDegree ≤ r.natDegree := natDegree_le_of_dvd hd_dvd hr.ne_zero
    have hγ_deg_le : LaurentSeries.infDeg γ ≤
        -((r.natDegree : ℤ) + (n / 2 : ℕ) + 1) + (d.natDegree : ℤ) := by
      linarith
    set b : ℤ := LaurentSeries.infDeg γ
    set ℓ : ℕ := ((m : ℤ) + 1 + b).toNat
    have hℓ_pos : 1 ≤ ℓ := by omega
    have hℓ_cast : (ℓ : ℤ) = (m : ℤ) + 1 + b := by omega
    have hℓ_le_m : ℓ ≤ m := by omega
    have hℓ_add_r : ℓ + r.natDegree ≤ n - n / 2 := by omega
    have hγ_tail_zero : ∀ j : ℕ, ℓ ≤ j → j < m → γ.coeff ((m : ℤ) - j) = 0 := fun j hj1 _ ↦ by
      exact (LaurentSeries.infDeg_le_iff_forall_coeff_eq_zero hγ_ne).mp le_rfl _ (by omega)
    set c : F := γ.coeff (-b)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hle_prev : b ≤ b - 1 := by
        refine (LaurentSeries.infDeg_le_iff_forall_coeff_eq_zero hγ_ne).mpr fun k hk ↦ ?_
        by_cases hkb : k = -b
        · rw [hkb]; exact hc0
        · exact (LaurentSeries.infDeg_le_iff_forall_coeff_eq_zero hγ_ne).mp le_rfl k (by omega)
      omega
    have _ := finite_monicModHayes_units (F := F) ℓ hr.ne_zero
    have _ : Fintype (MonicModHayes F ℓ r)ˣ :=
      Fintype.ofFinite (MonicModHayes F ℓ r)ˣ
    let Φ : (MonicModHayes F ℓ r)ˣ → ℂ := fun u ↦
      let p := monicModHayesEquivProd ℓ hr.ne_zero (u : MonicModHayes F ℓ r)
      modAddChar hr a d p.2 *
        LaurentSeries.ffAddChar F (HahnSeries.single 1
          (γ.coeff ((m : ℤ) + 1) + ∑ j : Fin ℓ, p.1 j * γ.coeff ((m : ℤ) - j.val)))
    have hΦ_norm : ∀ u, ‖Φ u‖ = 1 := fun u ↦ by
      simp only [Φ, norm_mul, norm_modAddChar, LaurentSeries.norm_ffAddChar, mul_one]
    have hΦ_shift : ∀ (t : F) (u : (MonicModHayes F ℓ r)ˣ),
        Φ (hayesTopShift hℓ_pos hr.ne_zero t * u) =
          LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) * Φ u := fun t u ↦ by
      simp only [Φ, monicModHayesEquivProd_hayesTopShift_mul]
      set p := monicModHayesEquivProd ℓ hr.ne_zero (u : MonicModHayes F ℓ r)
      have hsum_shift :
          ∑ j : Fin ℓ, (p.1 j + if j.val + 1 = ℓ then t else 0) * γ.coeff ((m : ℤ) - j.val) =
            (∑ j : Fin ℓ, p.1 j * γ.coeff ((m : ℤ) - j.val)) + t * c := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨ℓ - 1, by omega⟩]
        · have hidx : (ℓ - 1 : ℕ) + 1 = ℓ := Nat.sub_add_cancel hℓ_pos
          have harg : (m : ℤ) - ((ℓ - 1 : ℕ) : ℤ) = -b := by omega
          rw [ite_eq_left hidx, harg]
        · intro j _ hjne
          have hne : j.val + 1 ≠ ℓ := fun h ↦ hjne (Fin.ext (show j.val = ℓ - 1 by omega))
          rw [ite_eq_right hne, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsum_shift, ← add_assoc, add_comm (γ.coeff ((m : ℤ) + 1) + _) (t * c),
        HahnSeries.single_add, AddChar.map_add_eq_mul]
      ring
    have htop := norm_sum_hayesUnitFourier_le_of_topShift hℓ_pos hr.ne_zero hc_ne Φ hΦ_norm hΦ_shift
    have hinv := sum_monicPolys_coprime_eq_hayesFourier (ℓ := ℓ) (m := m) hr Φ
      (fun g ↦ LaurentSeries.ffAddChar F
        ((LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
          LaurentSeries.polyToLaurentInf F (d * g)))
      (fun g hg hgm hcop ↦ by
        obtain ⟨_, hgd⟩ := mem_monicsOfDegree.mp (Finset.mem_filter.mp hg).1
        simp only [Φ]
        have hval : (((isUnit_hayesQuotMk_iff ℓ hr.ne_zero ⟨g, hgm⟩).mpr hcop).unit :
            MonicModHayes F ℓ r) = hayesQuotMk ℓ r ⟨g, hgm⟩ := rfl
        rw [hval, monicModHayesEquivProd_apply_mk, modAddChar_mk, hsplit_char g]
        congr 1
        rw [LaurentSeries.ffAddChar_eq_single_one (γ * LaurentSeries.polyToLaurentInf F g),
          resInf_mul_polyToLaurentInf_of_monic γ hgm hgd]
        congr 2
        have htrunc :
            ∑ j ∈ Finset.range m, nextToLeadingCoeff g (j + 1) * γ.coeff ((m : ℤ) - j) =
              ∑ j ∈ Finset.range ℓ, nextToLeadingCoeff g (j + 1) * γ.coeff ((m : ℤ) - j) := by
          symm
          refine Finset.sum_subset (Finset.range_mono hℓ_le_m) fun j hjm hjnot ↦ ?_
          rw [Finset.mem_range] at hjm hjnot
          rw [hγ_tail_zero j (by omega) hjm, mul_zero]
        rw [htrunc, Fin.sum_univ_eq_sum_range (fun j ↦ nextToLeadingCoeff g (j + 1) *
          γ.coeff ((m : ℤ) - j)) ℓ])
    rw [hinv, norm_mul, norm_inv]
    have hdenom_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ ℓ * (polyTotient r : ℝ) := by positivity
    have hdenom_norm : ‖(Nat.card F ^ ℓ * polyTotient r : ℂ)‖ =
        (Nat.card F : ℝ) ^ ℓ * (polyTotient r : ℝ) := by
      have : (Nat.card F ^ ℓ * polyTotient r : ℂ) = ((Nat.card F ^ ℓ * polyTotient r : ℕ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_natCast]
      push_cast; rfl
    rw [hdenom_norm]
    have hsum_bd :
        ‖∑ χ ∈ hayesCharactersFinset F ℓ r,
          hayesUnitFourier Φ χ *
            ∑ g ∈ monicsOfDegree F m,
              (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖ ≤
        Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) * (q ^ ℓ * (polyTotient r : ℝ)) *
          ((2 : ℝ) ^ (m + ℓ + r.natDegree) * q ^ ((m : ℝ) / 2)) := by
      calc ‖∑ χ ∈ hayesCharactersFinset F ℓ r,
              hayesUnitFourier Φ χ *
                ∑ g ∈ monicsOfDegree F m,
                  (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖
          ≤ ∑ χ ∈ hayesCharactersFinset F ℓ r,
              ‖hayesUnitFourier Φ χ *
                ∑ g ∈ monicsOfDegree F m,
                  (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖ := norm_sum_le _ _
        _ ≤ ∑ χ ∈ hayesCharactersFinset F ℓ r,
              ‖hayesUnitFourier Φ χ‖ * ((2 : ℝ) ^ (m + ℓ + r.natDegree) * q ^ ((m : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun χ _ ↦ ?_
            rw [norm_mul, monicsOfDegree_eq_monicPolysOfNatDegree]
            by_cases hχ1 : χ = 1
            · rw [hχ1, htop.1, norm_zero, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left
                (norm_sum_moebius_mul_hayesCharacter_le hr.ne_zero hχ1 m) (norm_nonneg _)
        _ = (∑ χ ∈ hayesCharactersFinset F ℓ r, ‖hayesUnitFourier Φ χ‖) *
              ((2 : ℝ) ^ (m + ℓ + r.natDegree) * q ^ ((m : ℝ) / 2)) := (Finset.sum_mul ..).symm
        _ ≤ (Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) * (q ^ ℓ * (polyTotient r : ℝ))) *
              ((2 : ℝ) ^ (m + ℓ + r.natDegree) * q ^ ((m : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right htop.2 (by positivity)
    have hpow2_le : (2 : ℝ) ^ (m + ℓ + r.natDegree) ≤ (2 : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_le :
        Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) * q ^ ((m : ℝ) / 2) ≤
          q ^ ((3 : ℝ) / 4 * n) := by
      have hsqrt_le :
          Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) ≤
            q ^ ((((ℓ - 1) + r.natDegree : ℕ) : ℝ) / 2) := by
        calc Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ))
            ≤ Real.sqrt (q ^ (ℓ - 1) * q ^ r.natDegree) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htot_le (pow_nonneg hq0 _))
          _ = Real.sqrt (q ^ ((ℓ - 1) + r.natDegree)) := by rw [← pow_add]
          _ = q ^ ((((ℓ - 1) + r.natDegree : ℕ) : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; congr 1; ring
      have hexp_le : ((((ℓ - 1) + r.natDegree : ℕ) : ℝ) / 2) + (m : ℝ) / 2 ≤ (3 : ℝ) / 4 * n := by
        have hnat : 2 * (((ℓ - 1) + r.natDegree) + m) ≤ 3 * n := by omega
        have hreal : (2 : ℝ) * (((((ℓ - 1) + r.natDegree : ℕ) : ℝ)) + (m : ℝ)) ≤ 3 * (n : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) * q ^ ((m : ℝ) / 2)
          ≤ q ^ ((((ℓ - 1) + r.natDegree : ℕ) : ℝ) / 2) * q ^ ((m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hq0 _)
        _ = q ^ (((((ℓ - 1) + r.natDegree : ℕ) : ℝ) / 2) + (m : ℝ) / 2) :=
            (Real.rpow_add (by linarith) _ _).symm
        _ ≤ q ^ ((3 : ℝ) / 4 * n) := Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
    calc (q ^ ℓ * (polyTotient r : ℝ))⁻¹ *
          ‖∑ χ ∈ hayesCharactersFinset F ℓ r,
            hayesUnitFourier Φ χ *
              ∑ g ∈ monicsOfDegree F m,
                (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g‖
        ≤ (q ^ ℓ * (polyTotient r : ℝ))⁻¹ *
            (Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) * (q ^ ℓ * (polyTotient r : ℝ)) *
              ((2 : ℝ) ^ (m + ℓ + r.natDegree) * q ^ ((m : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hdenom_pos.le)
      _ = (2 : ℝ) ^ (m + ℓ + r.natDegree) *
            (Real.sqrt (q ^ (ℓ - 1) * (polyTotient r : ℝ)) * q ^ ((m : ℝ) / 2)) := by
          have hne : q ^ ℓ * (polyTotient r : ℝ) ≠ 0 := hdenom_pos.ne'
          field_simp [hne]
      _ ≤ (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) := by gcongr
      _ ≤ 3 * (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) := by
          have hnn : 0 ≤ (2 : ℝ) ^ (2 * n) * q ^ ((3 : ℝ) / 4 * n) := by positivity
          linarith

/-- **Explicit quantitative Porritt bound (`24 ^ n * |F| ^ ((3 / 4) * n)`)**: for every finite
field `F`, every degree `n ≥ 2`, and every frequency `ξ ∈ LaurentSeries F`,
`‖moebiusFourier F n ξ‖ ≤ 24 ^ n * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n)`, proved unconditionally
under standard Lean axioms via Dirichlet approximation in `LaurentSeries F`, Hayes character
expansion, and the unconditional Weil–Rhin Riemann Hypothesis for Hayes $L$-functions
(`PaperLib.Polynomial.norm_inv_root_hayesLPoly_eq_one_or_sqrt`). -/
theorem norm_moebiusFourier_le_pow_three_fourths (F : Type u) [Field F] [Finite F]
    {n : ℕ} (hn : 2 ≤ n) (ξ : LaurentSeries F) :
    ‖moebiusFourier F n ξ‖ ≤ (24 : ℝ) ^ n * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n) := by
  classical
  obtain ⟨a, r, hr, hr_deg, hβ⟩ := PaperLib.LaurentSeries.exists_dirichlet_approx_poly ξ (n / 2)
  set β : LaurentSeries F :=
    ξ - LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹
  have hξ_eq :
      ξ = LaurentSeries.polyToLaurentInf F a * (LaurentSeries.polyToLaurentInf F r)⁻¹ + β := by
    simp only [β]; ring
  rw [moebiusFourier_eq_sum_monicDivisors hr n ξ]
  calc ‖∑ d ∈ (monicDivisors r).filter (fun d ↦ d.natDegree ≤ n),
          (UniqueFactorizationMonoid.moebius d : ℂ) *
            ∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
              (UniqueFactorizationMonoid.moebius g : ℂ) *
                LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (d * g))‖
      ≤ ∑ d ∈ (monicDivisors r).filter (fun d ↦ d.natDegree ≤ n),
          ‖(UniqueFactorizationMonoid.moebius d : ℂ) *
            ∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
              (UniqueFactorizationMonoid.moebius g : ℂ) *
                LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F (d * g))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ (monicDivisors r).filter (fun d ↦ d.natDegree ≤ n),
          (3 * (2 : ℝ) ^ (2 * n) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        obtain ⟨hd_div, hd_le⟩ := Finset.mem_filter.mp hd
        rw [norm_mul, Complex.norm_intCast, hξ_eq]
        have hmu_le : (|(UniqueFactorizationMonoid.moebius d : ℤ)| : ℝ) ≤ 1 := by
          have hsq := ite_moebius_eq_zero_eq_one_sub_sq d
          have hsq1 : UniqueFactorizationMonoid.moebius d ^ 2 ≤ 1 := by
            split_ifs at hsq <;> omega
          have habs : |UniqueFactorizationMonoid.moebius d| ≤ 1 := by
            nlinarith [sq_abs (UniqueFactorizationMonoid.moebius d)]
          exact_mod_cast habs
        calc (|(UniqueFactorizationMonoid.moebius d : ℤ)| : ℝ) *
              ‖∑ g ∈ (monicsOfDegree F (n - d.natDegree)).filter (fun g ↦ IsCoprime g r),
                (UniqueFactorizationMonoid.moebius g : ℂ) *
                  LaurentSeries.ffAddChar F
                    ((LaurentSeries.polyToLaurentInf F a *
                        (LaurentSeries.polyToLaurentInf F r)⁻¹ + β) *
                      LaurentSeries.polyToLaurentInf F (d * g))‖
            ≤ 1 * (3 * (2 : ℝ) ^ (2 * n) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n)) :=
              mul_le_mul hmu_le
                (norm_moebius_inner_sum_le hr hn hr_deg hd_div hd_le hβ)
                (norm_nonneg _) (by norm_num)
          _ = 3 * (2 : ℝ) ^ (2 * n) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n) := one_mul _
    _ = (((monicDivisors r).filter (fun d ↦ d.natDegree ≤ n)).card : ℝ) *
          (3 * (2 : ℝ) ^ (2 * n) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * (3 * (2 : ℝ) ^ (2 * n) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ((monicDivisors r).filter (fun d ↦ d.natDegree ≤ n)).card ≤ 2 ^ n :=
          (Finset.card_filter_le _ _).trans <|
            (card_monicDivisors_le_two_pow hr.ne_zero).trans <|
              Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hcard
    _ ≤ (24 : ℝ) ^ n * (Nat.card F : ℝ) ^ ((3 : ℝ) / 4 * n) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
          calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
            _ ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        have heq : (2 : ℝ) ^ n * (3 * (2 : ℝ) ^ (2 * n)) = 3 * (8 : ℝ) ^ n := by
          rw [show (8 : ℝ) = (2 : ℝ) * (2 : ℝ) ^ 2 by norm_num, mul_pow, ← pow_mul]
          ring
        rw [heq, show (24 : ℝ) = 3 * 8 by norm_num, mul_pow]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Porritt / Bienvenu–Lê $L^\infty$ bound for polynomial Möbius exponential sums.**
For every `0 < ε < 1 / 4`, there exists `q₀ : ℕ` such that for every finite field `F` of
cardinality `Nat.card F ≥ q₀`, every degree `n ≥ 2`, and every frequency `ξ ∈ LaurentSeries F`,
`‖moebiusFourier F n ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * n)`.

Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
via `norm_moebiusFourier_le_pow_three_fourths`. The degree condition `2 ≤ n` is sharp: at `n = 1`,
`‖moebiusFourier F 1 0‖ = |F| > |F|^{3/4 + ε}` for all `ε < 1 / 4`
(`not_porritt_bienvenuLe_at_degree_one`).

References:
* S. Porritt (2018), *A note on exponential-möbius sums over $\mathbb{F}_q[t]$*,
  Finite Fields Appl. 51, 298–305, Theorem 1.
* P.-Y. Bienvenu and T. H. Lê (2019), *Linear and quadratic uniformity of the Möbius function
  over $\mathbb{F}_q[t]$*, Mathematika 65(3), 505–529, Theorem 1.2. -/
theorem porritt_bienvenuLe_moebius_exp_sum :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Finite F], q₀ ≤ Nat.card F →
        ∀ (n : ℕ), 2 ≤ n → ∀ (ξ : LaurentSeries F),
          ‖moebiusFourier F n ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * n) := by
  intro ε hε0 _
  refine ⟨Nat.ceil ((24 : ℝ) ^ (1 / ε)) + 1, fun F _ _ hq n hn ξ ↦ ?_⟩
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := by
    change (0 : ℝ) < (Nat.card F : ℝ)
    exact_mod_cast Nat.card_pos (α := F)
  have h24_le : (24 : ℝ) ≤ q ^ ε := by
    have hq_ge : (24 : ℝ) ^ (1 / ε) ≤ q := by
      have hceil : (24 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((24 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil ((24 : ℝ) ^ (1 / ε)) ≤ Nat.card F := le_trans (Nat.le_succ _) hq
      have hnatR : (Nat.ceil ((24 : ℝ) ^ (1 / ε)) : ℝ) ≤ (Nat.card F : ℝ) := by
        exact_mod_cast hnat
      exact hceil.trans hnatR
    calc (24 : ℝ) = ((24 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε0.ne', Real.rpow_one]
      _ ≤ q ^ ε := Real.rpow_le_rpow (by positivity) hq_ge hε0.le
  calc ‖moebiusFourier F n ξ‖
      ≤ (24 : ℝ) ^ n * q ^ ((3 : ℝ) / 4 * n) := norm_moebiusFourier_le_pow_three_fourths F hn ξ
    _ ≤ (q ^ ε) ^ n * q ^ ((3 : ℝ) / 4 * n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h24_le n)
          (Real.rpow_nonneg hq_pos.le _)
    _ = q ^ (ε * (n : ℝ)) * q ^ ((3 : ℝ) / 4 * n) := by
        rw [← Real.rpow_natCast (q ^ ε) n, ← Real.rpow_mul hq_pos.le]
    _ = q ^ (((3 : ℝ) / 4 + ε) * n) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring

end PorrittBound

/-! ### 3. Prime-Field, Torus, and `n ≠ 1` Specializations -/

section PillarCorollaries

universe u

/-- Prime-field (`ZMod p`) specialization of `porritt_bienvenuLe_moebius_exp_sum`. -/
theorem norm_moebiusFourier_le_zmod {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ q₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], q₀ ≤ p → ∀ (n : ℕ), 2 ≤ n →
      ∀ (ξ : LaurentSeries (ZMod p)),
        ‖moebiusFourier (ZMod p) n ξ‖ ≤ (p : ℝ) ^ (((3 : ℝ) / 4 + ε) * n) := by
  obtain ⟨q₀, hq₀⟩ := porritt_bienvenuLe_moebius_exp_sum.{0} ε hε0 hε4
  refine ⟨q₀, fun p _ hp n hn ξ ↦ ?_⟩
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  simpa only [hcard] using hq₀ (ZMod p) (by rwa [hcard]) n hn ξ

/-- Function-field torus (`LaurentSeries.InfTorus F`) form of
`porritt_bienvenuLe_moebius_exp_sum`. -/
theorem norm_moebiusFourier_torus_le {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Finite F], q₀ ≤ Nat.card F →
      ∀ (n : ℕ), 2 ≤ n → ∀ (x : LaurentSeries.InfTorus F),
        ‖moebiusFourierTorus F n x‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * n) := by
  obtain ⟨q₀, hq₀⟩ := porritt_bienvenuLe_moebius_exp_sum.{u} ε hε0 hε4
  refine ⟨q₀, fun F _ _ hq n hn x ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [moebiusFourierTorus_mk]
  exact hq₀ F hq n hn ξ

/-- Extension of `porritt_bienvenuLe_moebius_exp_sum` to all degrees `n ≠ 1` (combining the
unconditional `n = 0` identity `‖moebiusFourier F 0 ξ‖ = 1` with the `2 ≤ n` bound). -/
theorem exists_moebiusFourier_bound_of_ne_one {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Finite F], q₀ ≤ Nat.card F →
      ∀ (n : ℕ), n ≠ 1 → ∀ (ξ : LaurentSeries F),
        ‖moebiusFourier F n ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * n) := by
  obtain ⟨q₀, hq₀⟩ := porritt_bienvenuLe_moebius_exp_sum.{u} ε hε0 hε4
  refine ⟨q₀, fun F _ _ hq n hn ξ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact hq₀ F hq n (by omega) ξ

end PillarCorollaries

/-! ### 4. Base Cases and Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section StandardAxiomWitnesses

/-- **Unconditional base case (`n = 0`)**: for every finite field `F`, every `ε : ℝ`, and every
`ξ ∈ LaurentSeries F`, `‖moebiusFourier F 0 ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (0 : ℕ))`
holds with equality `1 = 1` under standard Lean axioms. -/
theorem norm_moebiusFourier_zero_le (F : Type*) [Field F] [Finite F] (ε : ℝ)
    (ξ : LaurentSeries F) :
    ‖moebiusFourier F 0 ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (0 : ℕ)) := by
  simp

/-- **Unconditional degree-`2` cancellation at `ξ = 0` in odd characteristic**: for every finite
field `F` with `ringChar F ≠ 2`, `moebiusFourier F 2 0 = 0`, proved under standard Lean axioms
from the Stickelberger–Swan theorem and character orthogonality `quadraticChar_sum_zero`. -/
theorem moebiusFourier_two_zero_eq_zero (F : Type*) [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    moebiusFourier F 2 0 = 0 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  rw [moebiusFourier_def, monicFourier_zero_point]
  let mkQuad : F × F → F[X] := fun bc ↦ X ^ 2 + C bc.1 * X + C bc.2
  have hmkQuad_mem : ∀ bc : F × F, mkQuad bc ∈ monicsOfDegree F 2 := fun ⟨b, c⟩ ↦ by
    rw [mem_monicsOfDegree]
    have hlt : (C b * X + C c : F[X]).degree < (X ^ 2 : F[X]).degree := by
      rw [degree_X_pow]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_le b).trans_lt (by decide)
      · exact (degree_C_le).trans_lt (by decide)
    have hmon : (X ^ 2 + (C b * X + C c) : F[X]).Monic := (monic_X_pow 2).add_of_left hlt
    have hdeg : (X ^ 2 + (C b * X + C c) : F[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
    simpa only [mkQuad, add_assoc] using ⟨hmon, hdeg⟩
  have hmkQuad_discr : ∀ bc : F × F, (mkQuad bc).discr = bc.1 ^ 2 - 4 * bc.2 := fun ⟨b, c⟩ ↦ by
    have hdeg : (mkQuad (b, c)).natDegree = 2 :=
      (mem_monicsOfDegree.mp (hmkQuad_mem (b, c))).2
    have hdeg' : (mkQuad (b, c)).degree = 2 := by
      rw [Polynomial.degree_eq_natDegree (mem_monicsOfDegree.mp
        (hmkQuad_mem (b, c))).1.ne_zero, hdeg]; rfl
    rw [Polynomial.discr_of_degree_eq_two hdeg']
    simp [mkQuad]
  have hbij : ∑ G ∈ monicsOfDegree F 2,
        (UniqueFactorizationMonoid.moebius G : ℂ) =
      ∑ bc : F × F, (UniqueFactorizationMonoid.moebius (mkQuad bc) : ℂ) := by
    symm
    refine Finset.sum_bij (fun bc _ ↦ mkQuad bc) (fun bc _ ↦ hmkQuad_mem bc) ?_ ?_
      (fun _ _ ↦ rfl)
    · rintro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
      have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) heq
      have h0 := congrArg (fun p : F[X] ↦ p.coeff 0) heq
      simp only [mkQuad, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1 h0
      exact Prod.ext (by simpa using h1) (by simpa using h0)
    · intro G hG
      obtain ⟨hGm, hGdeg⟩ := mem_monicsOfDegree.mp hG
      refine ⟨(G.coeff 1, G.coeff 0), Finset.mem_univ _, ?_⟩
      ext m
      simp only [mkQuad, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      rcases m with _ | _ | _ | m
      · simp
      · simp
      · have hlc : G.coeff 2 = 1 := by
          have h1 : G.coeff G.natDegree = 1 := hGm.leadingCoeff
          rwa [hGdeg] at h1
        simp [hlc]
      · have h0 : G.coeff (m + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
  rw [hbij, Fintype.sum_prod_type]
  have h4_ne : (4 : F) ≠ 0 := by
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hterm : ∀ c : F,
      (UniqueFactorizationMonoid.moebius (mkQuad (b, c)) : ℂ) =
        (quadraticChar F (b ^ 2 - 4 * c) : ℂ) := fun c ↦ by
    obtain ⟨hmon, hdeg⟩ := mem_monicsOfDegree.mp (hmkQuad_mem (b, c))
    have hss := hmon.quadraticChar_discr hchar
    rw [hdeg, hmkQuad_discr (b, c)] at hss
    have hss' : quadraticChar F (b ^ 2 - 4 * c) =
        UniqueFactorizationMonoid.moebius (mkQuad (b, c)) := by
      simpa using hss
    exact_mod_cast hss'.symm
  simp_rw [hterm]
  let e : F ≃ F :=
    { toFun := fun c ↦ b ^ 2 - 4 * c
      invFun := fun u ↦ (b ^ 2 - u) * (4 : F)⁻¹
      left_inv := fun c ↦ by field_simp [h4_ne]; ring
      right_inv := fun u ↦ by field_simp [h4_ne]; ring }
  have hsum : ∑ c : F, (quadraticChar F (b ^ 2 - 4 * c) : ℂ) =
      ((∑ u : F, quadraticChar F u : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hsum, quadraticChar_sum_zero hchar, Int.cast_zero]

/-- **Unconditional base case (`n = 2`, `ξ = 0`, odd characteristic)**: for every finite field
`F` with `ringChar F ≠ 2` and every `ε : ℝ`,
`‖moebiusFourier F 2 0‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (2 : ℕ))` holds under standard
Lean axioms. -/
theorem norm_moebiusFourier_two_zero_le (F : Type*) [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) (ε : ℝ) :
    ‖moebiusFourier F 2 0‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (2 : ℕ)) := by
  rw [moebiusFourier_two_zero_eq_zero F hchar, norm_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- **Hypothesis-sharpness counterexample (`n = 1`)**: for every `ε < 1 / 4` and every threshold
`q₀ : ℕ`, there exist a finite field `F : Type` with `q₀ ≤ Nat.card F` (namely `ZMod p` for a
prime `p ≥ max q₀ 2`) and `ξ ∈ LaurentSeries F` (`ξ = 0`) such that
`(Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (1 : ℕ)) < ‖moebiusFourier F 1 ξ‖`.
Thus the hypothesis `2 ≤ n` in `Polynomial.porritt_bienvenuLe_moebius_exp_sum` cannot be
dropped. -/
theorem not_porritt_bienvenuLe_at_degree_one {ε : ℝ} (hε4 : ε < 1 / 4) (q₀ : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), q₀ ≤ Nat.card F ∧
      ∃ ξ : LaurentSeries F,
        (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (1 : ℕ)) < ‖moebiusFourier F 1 ξ‖ := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max q₀ 2)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨ZMod p, inferInstance, inferInstance, ?_, 0, ?_⟩
  · rw [Nat.card_zmod]; exact le_trans (le_max_left q₀ 2) hp_ge
  · rw [norm_moebiusFourier_one_zero, Nat.card_zmod, Nat.cast_one, mul_one]
    have hp1 : (1 : ℝ) < (p : ℝ) := by
      have hp2 : 2 ≤ p := le_trans (le_max_right q₀ 2) hp_ge
      exact_mod_cast (by omega : 1 < p)
    calc (p : ℝ) ^ ((3 : ℝ) / 4 + ε)
      _ < (p : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = (p : ℝ) := Real.rpow_one (p : ℝ)

end StandardAxiomWitnesses

end Polynomial
