module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Fourier.FejerStability
import PaperLib.Analysis.OrthogonalPolynomials.DiscreteCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev-Cone Universal Optimality on the Unit Circle

This module applies the discrete orthogonal polynomial cone theorem
(`Polynomial.Chebyshev.partialProd_mem_nonnegSpan_of_discreteOrtho`) to prove universal optimality
of equispaced configurations on `UnitAddCircle = ℝ / ℤ` for every polynomial potential with
nonnegative coefficients in `1 + cos (2 π u)`:

1. **Regular $n$-gon discrete orthogonality**: discrete orthogonality of `dirichletPoly` (odd `n`)
   and Chebyshev polynomials of the second kind `U ℝ k` (even `n`) at the off-diagonal equispaced
   cosines `cos (2 π j / n)`, placing every partial product of the `n - 1` Hermite interpolation
   nodes inside `Polynomial.Chebyshev.HasNonnegChebyshevLe`.
2. **Shifted nonnegativity (`Polynomial.Chebyshev.NonnegOneAdd`) and Newton–Hermite division**:
   exact polynomial division by `X - C u` (`-1 ≤ u`) preserves nonnegativity in `1 + X`, yielding
   a nonnegative-Chebyshev lower interpolant of degree `≤ n - 2`.
3. **Universal optimality on `UnitAddCircle`
   (`AddCircle.sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd`)**: for every `0 < n` and every
   polynomial `P` with `NonnegOneAdd P`, the equispaced grid minimizes
   `∑ j, ∑ l, P.eval (AddCircle.cosTwoPi (x j - x l))`.

## Main declarations

* `Polynomial.Chebyshev.NonnegOneAdd`,
  `Polynomial.Chebyshev.nonnegOneAdd_def`,
  `Polynomial.Chebyshev.nonnegOneAdd_one_add_X_pow`,
  `Polynomial.Chebyshev.nonnegOneAdd_C`,
  `Polynomial.Chebyshev.nonnegOneAdd_add`,
  `Polynomial.Chebyshev.nonnegOneAdd_mul`,
  `Polynomial.Chebyshev.nonnegOneAdd_prod`,
  `Polynomial.Chebyshev.nonnegOneAdd_eval_nonneg`.
* `AddCircle.cosTwoPi`, `AddCircle.cosTwoPi_coe`, `AddCircle.cosTwoPi_zero`,
  `AddCircle.sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd`.

## References

* Markus Faulhuber, Stefan Steinerberger, *Maximal Polarization for Periodic Configurations on
  the Real Line*, arXiv:2305.01532 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace Polynomial.Chebyshev

/-! ### 1. Discrete Orthogonality at Regular $n$-gon Angles -/

private lemma sum_cos_equispaced_eq_zero {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs < n) :
    ∑ j : Fin n, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / n) = 0 := by
  have h := AddCircle.expSum_equispaced_eq_zero hn 0 hk1 hk2
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((j : ℕ) : ℝ) / n + (0 : ℝ)) =
      ((-2 * Real.pi * (k : ℝ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  rw [show -2 * Real.pi * (k : ℝ) * (j : ℝ) / n = -(2 * Real.pi * (k : ℝ) * (j : ℝ) / n) by ring,
    Real.cos_neg]

private lemma odd_cos_sum {m : ℕ} (hm : 0 < m) {k : ℤ}
    (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs < 2 * m + 1) :
    ∑ r : Fin m, Real.cos ((k : ℝ) * (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))) =
      -(1 / 2 : ℝ) := by
  have hn : 0 < 2 * m + 1 := by omega
  have htot := sum_cos_equispaced_eq_zero hn hk1 hk2
  have hsplit :
      (∑ j : Fin (2 * m + 1), Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * m + 1))) =
        1 + 2 * ∑ r : Fin m,
          Real.cos ((k : ℝ) * (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))) := by
    let f : ℕ → ℝ := fun j ↦ Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * m + 1))
    have hsym : ∀ j ∈ Finset.Icc 1 m, f (2 * m + 1 - j) = f j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      dsimp only [f]
      have hcast : ((2 * m + 1 - j : ℕ) : ℝ) = (2 * m + 1 : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have harg : 2 * Real.pi * (k : ℝ) * ((2 * m + 1 : ℝ) - j) / (2 * m + 1) =
          -(2 * Real.pi * (k : ℝ) * j / (2 * m + 1)) + (k : ℤ) * (2 * Real.pi) := by
        field_simp [hne]; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hfin : (∑ j : Fin (2 * m + 1), f j) = ∑ j ∈ Finset.range (2 * m + 1), f j :=
      Fin.sum_univ_eq_sum_range f (2 * m + 1)
    have hpart : Finset.range (2 * m + 1) =
        insert 0 (Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by simp
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2; omega
    have hhi : ∑ j ∈ Finset.Icc (m + 1) (2 * m), f j = ∑ j ∈ Finset.Icc 1 m, f j := by
      refine Finset.sum_bij (fun j _ ↦ 2 * m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨2 * m + 1 - b, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        have hmem : 2 * m + 1 - j ∈ Finset.Icc 1 m := by
          rw [Finset.mem_Icc] at hj ⊢; omega
        have hinv : 2 * m + 1 - (2 * m + 1 - j) = j := by
          rw [Finset.mem_Icc] at hj; omega
        rw [← hsym _ hmem, hinv]
    have hrev : ∑ j ∈ Finset.Icc 1 m, f j =
        ∑ r : Fin m,
          Real.cos ((k : ℝ) * (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))) := by
      refine Finset.sum_bij (fun j hj ↦ ⟨m - j, by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        have := congrArg Fin.val hab; dsimp only at this; omega
      · intro r _
        have hr := r.isLt
        refine ⟨m - (r : ℕ), Finset.mem_Icc.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        dsimp only [f]
        have hsub : m - (m - j) = j := by omega
        rw [hsub]; congr 1; ring
    have hf0 : f 0 = 1 := by simp [f]
    calc (∑ j : Fin (2 * m + 1), Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * m + 1)))
        = ∑ j : Fin (2 * m + 1), f j := rfl
      _ = ∑ j ∈ Finset.range (2 * m + 1), f j := hfin
      _ = f 0 + ((∑ j ∈ Finset.Icc 1 m, f j) + ∑ j ∈ Finset.Icc (m + 1) (2 * m), f j) := by
          rw [hpart, Finset.sum_insert h0_not, Finset.sum_union hdisj]
      _ = 1 + 2 * ∑ j ∈ Finset.Icc 1 m, f j := by rw [hf0, hhi]; ring
      _ = _ := by rw [hrev]
  push_cast at htot
  linarith

private lemma odd_nodes_strictMono (m : ℕ) :
    StrictMono (fun r : Fin m ↦
      Real.cos (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))) := by
  intro a b hab
  have hpi := Real.pi_pos
  have hden : (0 : ℝ) < 2 * m + 1 := by positivity
  refine Real.strictAntiOn_cos ?_ ?_ ?_
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hden]
    have h1 : ((m - (b : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m b
    nlinarith
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hden]
    have h1 : ((m - (a : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m a
    nlinarith
  · apply div_lt_div_of_pos_right _ hden
    apply mul_lt_mul_of_pos_left _ Real.two_pi_pos
    exact_mod_cast (by omega : m - (b : ℕ) < m - (a : ℕ))

private lemma odd_dirichletPoly_ortho (m : ℕ) (hm : 0 < m) :
    let s : Fin m → ℝ := fun r ↦
      Real.cos (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))
    let w : Fin m → ℝ := fun r ↦
      2 * Real.sin (Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1)) ^ 2
    (∀ r, 0 < w r) ∧
    (∀ i j : Fin m, i ≠ j →
      ∑ r : Fin m, w r * (dirichletPoly i).eval (s r) * (dirichletPoly j).eval (s r) = 0) := by
  intro s w
  refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_⟩
  · have hpos : 0 < Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1) := by
      have h1 : (0 : ℝ) < ((m - (r : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - (r : ℕ))
      positivity
    have hlt : Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m + 1)]
      have h1 : ((m - (r : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m r
      nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt))
  · have hterm (r : Fin m) :
        w r * (dirichletPoly i).eval (s r) * (dirichletPoly j).eval (s r) =
          Real.cos ((((i : ℤ) - (j : ℤ)) : ℝ) *
            (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))) -
          Real.cos ((((i : ℤ) + (j : ℤ) + 1) : ℝ) *
            (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))) := by
      set θ : ℝ := 2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1)
      have hhalf : Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1) = θ / 2 := by
        dsimp only [θ]; ring
      have h1 := eval_dirichletPoly_cos i θ
      have h2 := eval_dirichletPoly_cos j θ
      have hmul : w r * (dirichletPoly i).eval (s r) * (dirichletPoly j).eval (s r) =
          2 * Real.sin (((i : ℝ) + 1 / 2) * θ) * Real.sin (((j : ℝ) + 1 / 2) * θ) := by
        dsimp only [w, s]
        rw [hhalf]
        calc 2 * Real.sin (θ / 2) ^ 2 * (dirichletPoly i).eval (Real.cos θ) *
              (dirichletPoly j).eval (Real.cos θ)
            = 2 * ((dirichletPoly i).eval (Real.cos θ) * Real.sin (θ / 2)) *
                ((dirichletPoly j).eval (Real.cos θ) * Real.sin (θ / 2)) := by ring
          _ = 2 * Real.sin (((i : ℝ) + 1 / 2) * θ) * Real.sin (((j : ℝ) + 1 / 2) * θ) := by
              rw [h1, h2]
      rw [hmul]
      have ha : (((i : ℤ) - (j : ℤ)) : ℝ) * θ =
          ((i : ℝ) + 1 / 2) * θ - ((j : ℝ) + 1 / 2) * θ := by push_cast; ring
      have hb : (((i : ℤ) + (j : ℤ) + 1) : ℝ) * θ =
          ((i : ℝ) + 1 / 2) * θ + ((j : ℝ) + 1 / 2) * θ := by push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdiff_ne : (i : ℤ) - (j : ℤ) ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    have h1 := odd_cos_sum hm (k := (i : ℤ) - (j : ℤ))
      (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hdiff_ne)) (by omega)
    have h2 := odd_cos_sum hm (k := (i : ℤ) + (j : ℤ) + 1) (by omega) (by omega)
    push_cast at h1 h2 ⊢
    linarith

private lemma odd_partialProd_hasNonnegChebyshevLe {m : ℕ} (hm : 0 < m) {k : ℕ}
    (hk : k ≤ 2 * m - 1) :
    let s : ℕ → ℝ := fun r ↦
      Real.cos (2 * Real.pi * ((m - r % m : ℕ) : ℝ) / (2 * m + 1))
    HasNonnegChebyshevLe k (∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (s r))) := by
  intro s
  let sFin : Fin m → ℝ := fun r ↦
    Real.cos (2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1))
  have ⟨hw, hortho⟩ := odd_dirichletPoly_ortho m hm
  have hs_mono := odd_nodes_strictMono m
  have hsmall : ∀ (t : ℕ) (ht : t < m),
      HasNonnegChebyshevLe t
        (∏ r : Fin t, (Polynomial.X - Polynomial.C (sFin ⟨r, lt_trans r.isLt ht⟩))) := by
    intro t ht
    obtain ⟨c, hc_nn, hc_eq⟩ := partialProd_mem_nonnegSpan_of_discreteOrtho m hw hs_mono
      (p := fun i : Fin m ↦ dirichletPoly i)
      (fun i ↦ natDegree_dirichletPoly i)
      (fun i ↦ by rw [leadingCoeff_dirichletPoly]; positivity)
      hortho ht
    rw [hc_eq]
    refine hasNonnegChebyshevLe_sum Finset.univ fun j _ ↦ ?_
    exact hasNonnegChebyshevLe_smul (hc_nn j)
      (hasNonnegChebyshevLe_mono (Nat.lt_succ_iff.mp j.isLt) (hasNonnegChebyshevLe_dirichletPoly j))
  have hfull :
      (∏ r : Fin m, (Polynomial.X - Polynomial.C (sFin r))) =
        Polynomial.C ((2 : ℝ) ^ m)⁻¹ * dirichletPoly m := by
    have hroot : ∀ r : Fin m, (dirichletPoly m).eval (sFin r) = 0 := by
      intro r
      set θ : ℝ := 2 * Real.pi * ((m - (r : ℕ) : ℕ) : ℝ) / (2 * m + 1)
      have hev := eval_dirichletPoly_cos m θ
      have hsin_eq : Real.sin (((m : ℝ) + 1 / 2) * θ) = 0 := by
        have harg : ((m : ℝ) + 1 / 2) * θ = ((m - (r : ℕ) : ℕ) : ℝ) * Real.pi := by
          dsimp only [θ]; field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity]
        rw [harg, Real.sin_nat_mul_pi]
      rw [hsin_eq] at hev
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
        have hpos : 0 < θ / 2 := by
          dsimp only [θ]
          have h1 : (0 : ℝ) < ((m - (r : ℕ) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < m - (r : ℕ))
          positivity
        have hlt : θ / 2 < Real.pi := by
          dsimp only [θ]
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
            div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m + 1)]
          have h1 : ((m - (r : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m r
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
      exact (mul_eq_zero.mp hev).resolve_right hsin_ne
    have hdvd : (∏ r : Fin m, (Polynomial.X - Polynomial.C (sFin r))) ∣ dirichletPoly m := by
      refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot r)
      intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C hs_mono.injective hab
    obtain ⟨u, hu⟩ := hdvd
    have hpm : (∏ r : Fin m, (Polynomial.X - Polynomial.C (sFin r))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _
    have hpd : (∏ r : Fin m, (Polynomial.X - Polynomial.C (sFin r))).natDegree = m := by
      rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _]; simp
    have hlc_pos : (0 : ℝ) < (dirichletPoly m).leadingCoeff := by
      rw [leadingCoeff_dirichletPoly]; positivity
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu; exact (leadingCoeff_ne_zero.mp hlc_pos.ne') hu
    have hu_deg : u.natDegree = 0 := by
      have hdeg := congrArg natDegree hu
      rw [natDegree_dirichletPoly, natDegree_mul hpm.ne_zero hu_ne, hpd] at hdeg; omega
    have hu_eq : u = Polynomial.C ((2 : ℝ) ^ m) := by
      have hlc := congrArg leadingCoeff hu
      rw [leadingCoeff_dirichletPoly, leadingCoeff_mul, hpm.leadingCoeff, one_mul] at hlc
      have hcoeff : u.coeff 0 = u.leadingCoeff := by rw [leadingCoeff, hu_deg]
      rw [eq_C_of_natDegree_eq_zero hu_deg, hcoeff, ← hlc]
    have hinv : Polynomial.C ((2 : ℝ) ^ m)⁻¹ * Polynomial.C ((2 : ℝ) ^ m) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (by positivity), map_one]
    rw [hu, hu_eq, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, hinv, mul_one]
  have hfull_cheb :
      HasNonnegChebyshevLe m (∏ r : Fin m, (Polynomial.X - Polynomial.C (sFin r))) := by
    rw [hfull]
    exact hasNonnegChebyshevLe_smul (by positivity) (hasNonnegChebyshevLe_dirichletPoly m)
  have hrange_lt (t : ℕ) (ht : t ≤ m) :
      (∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (s r))) =
        ∏ r : Fin t, (Polynomial.X - Polynomial.C (sFin ⟨r, lt_of_lt_of_le r.isLt ht⟩)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hmod : (r : ℕ) % m = (r : ℕ) := Nat.mod_eq_of_lt (lt_of_lt_of_le r.isLt ht)
    dsimp only [s, sFin]
    rw [hmod]
  by_cases hkm : k < m
  · rw [hrange_lt k hkm.le]; exact hsmall k hkm
  · by_cases hkeq : k = m
    · rw [hkeq, hrange_lt m le_rfl]; exact hfull_cheb
    · have hsplit :
          (∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (s r))) =
            (∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (s r))) *
            (∏ r ∈ Finset.range (k - m), (Polynomial.X - Polynomial.C (s r))) := by
        have hk_eq : k = m + (k - m) := by omega
        conv_lhs => rw [hk_eq, Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp only [s]; rw [Nat.add_mod_left]
      rw [hsplit, hrange_lt m le_rfl, hrange_lt (k - m) (by omega)]
      have hmul := hasNonnegChebyshevLe_mul hfull_cheb (hsmall (k - m) (by omega))
      simpa [show m + (k - m) = k by omega] using hmul

private lemma even_cos_sum {m : ℕ} (hm : 2 ≤ m) {k : ℤ}
    (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs < 2 * m) :
    ∑ r : Fin (m - 1),
      Real.cos ((k : ℝ) * (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)) =
      -(1 + (-1 : ℝ) ^ k.natAbs) / 2 := by
  have hn : 0 < 2 * m := by omega
  have htot := sum_cos_equispaced_eq_zero hn hk1 hk2
  let f : ℕ → ℝ := fun j ↦ Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * m))
  have hsym : ∀ j ∈ Finset.Icc 1 (m - 1), f (2 * m - j) = f j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    dsimp only [f]
    have hcast : ((2 * m - j : ℕ) : ℝ) = (2 * m : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have hne : (2 * (m : ℝ)) ≠ 0 := by positivity
    have harg : 2 * Real.pi * (k : ℝ) * ((2 * m : ℝ) - j) / (2 * m) =
        -(2 * Real.pi * (k : ℝ) * j / (2 * m)) + (k : ℤ) * (2 * Real.pi) := by
      field_simp [hne]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hf0 : f 0 = 1 := by simp [f]
  have hfm : f m = (-1 : ℝ) ^ k.natAbs := by
    dsimp only [f]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have harg : 2 * Real.pi * (k : ℝ) * (m : ℝ) / (2 * m) = (k : ℤ) * Real.pi := by
      field_simp [hm_ne]
    rw [harg, Real.cos_int_mul_pi]
    rcases Int.natAbs_eq k with hpos | hneg
    · conv_lhs => rw [hpos]
      rw [zpow_natCast]
    · conv_lhs => rw [hneg]
      rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
      rcases Nat.even_or_odd k.natAbs with he | ho
      · rw [he.neg_one_pow, inv_one]
      · rw [ho.neg_one_pow, inv_neg, inv_one]
  have hpart : Finset.range (2 * m) =
      insert 0 (insert m (Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 1) (2 * m - 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ insert m (Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 1) (2 * m - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hm_not : m ∉ Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc (m + 1) (2 * m - 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2; omega
  have hhi : ∑ j ∈ Finset.Icc (m + 1) (2 * m - 1), f j = ∑ j ∈ Finset.Icc 1 (m - 1), f j := by
    refine Finset.sum_bij (fun j _ ↦ 2 * m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      exact ⟨2 * m - b, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      have hmem : 2 * m - j ∈ Finset.Icc 1 (m - 1) := by
        rw [Finset.mem_Icc] at hj ⊢; omega
      have hinv : 2 * m - (2 * m - j) = j := by rw [Finset.mem_Icc] at hj; omega
      rw [← hsym _ hmem, hinv]
  have hrev : ∑ j ∈ Finset.Icc 1 (m - 1), f j =
      ∑ r : Fin (m - 1), Real.cos ((k : ℝ) * (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)) := by
    refine Finset.sum_bij (fun j hj ↦ ⟨m - 1 - j, by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have := congrArg Fin.val hab; dsimp only at this; omega
    · intro r _
      have hr := r.isLt
      refine ⟨m - 1 - (r : ℕ), Finset.mem_Icc.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      dsimp only [f]
      have hsub : m - 1 - (m - 1 - j) = j := by omega
      rw [hsub]; congr 1
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
  have hsplit :
      (∑ j : Fin (2 * m), Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * m))) =
        1 + (-1 : ℝ) ^ k.natAbs + 2 * ∑ r : Fin (m - 1),
          Real.cos ((k : ℝ) * (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)) := by
    calc (∑ j : Fin (2 * m), Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * m)))
        = ∑ j : Fin (2 * m), f j := rfl
      _ = ∑ j ∈ Finset.range (2 * m), f j := Fin.sum_univ_eq_sum_range f (2 * m)
      _ = f 0 + (f m + ((∑ j ∈ Finset.Icc 1 (m - 1), f j) +
            ∑ j ∈ Finset.Icc (m + 1) (2 * m - 1), f j)) := by
          rw [hpart, Finset.sum_insert h0_not, Finset.sum_insert hm_not, Finset.sum_union hdisj]
      _ = 1 + (-1 : ℝ) ^ k.natAbs + 2 * ∑ j ∈ Finset.Icc 1 (m - 1), f j := by
          rw [hf0, hfm, hhi]; ring
      _ = _ := by rw [hrev]
  push_cast at htot
  linarith

private lemma even_nodes_strictMono (m : ℕ) :
    StrictMono (fun r : Fin (m - 1) ↦
      Real.cos (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)) := by
  intro a b hab
  have hm : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  refine Real.strictAntiOn_cos ?_ ?_ ?_
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm]
    have h1 : ((m - 1 - (b : ℕ) : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (by omega : m - 1 - (b : ℕ) ≤ m)
    nlinarith [Real.pi_pos]
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm]
    have h1 : ((m - 1 - (a : ℕ) : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (by omega : m - 1 - (a : ℕ) ≤ m)
    nlinarith [Real.pi_pos]
  · apply div_lt_div_of_pos_right _ hm
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    exact_mod_cast (by omega : m - 1 - (b : ℕ) < m - 1 - (a : ℕ))

private lemma even_chebyshevU_ortho (m : ℕ) (hm : 2 ≤ m) :
    let s : Fin (m - 1) → ℝ := fun r ↦
      Real.cos (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)
    let w : Fin (m - 1) → ℝ := fun r ↦
      Real.sin (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m) ^ 2
    (∀ r, 0 < w r) ∧
    (∀ i j : Fin (m - 1), i ≠ j →
      ∑ r : Fin (m - 1), w r * (U ℝ (i : ℤ)).eval (s r) * (U ℝ (j : ℤ)).eval (s r) = 0) := by
  intro s w
  refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_⟩
  · have hpos : 0 < Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m := by
      have h1 : (0 : ℝ) < ((m - 1 - (r : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - 1 - (r : ℕ))
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      positivity
    have hlt : Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m < Real.pi := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [div_lt_iff₀ hm_pos]
      have h1 : ((m - 1 - (r : ℕ) : ℕ) : ℝ) < m := by
        exact_mod_cast (by omega : m - 1 - (r : ℕ) < m)
      nlinarith [Real.pi_pos]
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  · have hterm (r : Fin (m - 1)) :
        w r * (U ℝ (i : ℤ)).eval (s r) * (U ℝ (j : ℤ)).eval (s r) =
          (1 / 2 : ℝ) * Real.cos ((((i : ℤ) - (j : ℤ)) : ℝ) *
            (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)) -
          (1 / 2 : ℝ) * Real.cos ((((i : ℤ) + (j : ℤ) + 2) : ℝ) *
            (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)) := by
      set θ : ℝ := Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m
      have h1 := U_real_cos (n := (i : ℤ)) (θ := θ)
      have h2 := U_real_cos (n := (j : ℤ)) (θ := θ)
      have hmul : w r * (U ℝ (i : ℤ)).eval (s r) * (U ℝ (j : ℤ)).eval (s r) =
          Real.sin (((i : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ) := by
        dsimp only [w, s]
        calc Real.sin θ ^ 2 * (U ℝ (i : ℤ)).eval (Real.cos θ) * (U ℝ (j : ℤ)).eval (Real.cos θ)
            = ((U ℝ (i : ℤ)).eval (Real.cos θ) * Real.sin θ) *
                ((U ℝ (j : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
          _ = Real.sin (((i : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ) := by
              rw [h1, h2]; push_cast; rfl
      rw [hmul]
      have ha : (((i : ℤ) - (j : ℤ)) : ℝ) * θ = ((i : ℝ) + 1) * θ - ((j : ℝ) + 1) * θ := by
        push_cast; ring
      have hb : (((i : ℤ) + (j : ℤ) + 2) : ℝ) * θ = ((i : ℝ) + 1) * θ + ((j : ℝ) + 1) * θ := by
        push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiff_ne : (i : ℤ) - (j : ℤ) ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    have h1 := even_cos_sum hm (k := (i : ℤ) - (j : ℤ))
      (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hdiff_ne)) (by omega)
    have h2 := even_cos_sum hm (k := (i : ℤ) + (j : ℤ) + 2) (by omega) (by omega)
    have hpar : (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)).natAbs =
        (-1 : ℝ) ^ ((i : ℤ) + (j : ℤ) + 2).natAbs := by
      have hev : Even (((i : ℤ) - (j : ℤ)).natAbs) ↔ Even (((i : ℤ) + (j : ℤ) + 2).natAbs) := by
        simp only [Nat.even_iff]; omega
      rcases Nat.even_or_odd ((i : ℤ) - (j : ℤ)).natAbs with he | ho
      · rw [he.neg_one_pow, (hev.mp he).neg_one_pow]
      · have ho2 : Odd ((i : ℤ) + (j : ℤ) + 2).natAbs :=
          Nat.not_even_iff_odd.mp fun h ↦ Nat.not_even_iff_odd.mpr ho (hev.mpr h)
        rw [ho.neg_one_pow, ho2.neg_one_pow]
    push_cast at h1 h2 ⊢
    rw [h1, h2, hpar]
    ring

private lemma even_partialProd_hasNonnegChebyshevLe {m : ℕ} (hm : 2 ≤ m) {k : ℕ}
    (hk : k ≤ 2 * m - 2) :
    let s : ℕ → ℝ := fun r ↦
      if r = 0 then -1
      else Real.cos (Real.pi * ((m - 1 - (r - 1) % (m - 1) : ℕ) : ℝ) / m)
    HasNonnegChebyshevLe k (∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (s r))) := by
  intro s
  let d : ℕ := m - 1
  have hd : 0 < d := by omega
  let sFin : Fin d → ℝ := fun r ↦
    Real.cos (Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m)
  have ⟨hw, hortho⟩ := even_chebyshevU_ortho m hm
  have hs_mono := even_nodes_strictMono m
  have hsmall : ∀ (t : ℕ) (ht : t < d),
      HasNonnegChebyshevLe t
        (∏ r : Fin t, (Polynomial.X - Polynomial.C (sFin ⟨r, lt_trans r.isLt ht⟩))) := by
    intro t ht
    obtain ⟨c, hc_nn, hc_eq⟩ := partialProd_mem_nonnegSpan_of_discreteOrtho d hw hs_mono
      (p := fun i : Fin d ↦ U ℝ (i : ℤ))
      (fun i ↦ natDegree_U_natCast ℝ i)
      (fun i ↦ by rw [leadingCoeff_U_natCast]; positivity)
      hortho ht
    rw [hc_eq]
    refine hasNonnegChebyshevLe_sum Finset.univ fun j _ ↦ ?_
    exact hasNonnegChebyshevLe_smul (hc_nn j)
      (hasNonnegChebyshevLe_mono (Nat.lt_succ_iff.mp j.isLt) (hasNonnegChebyshevLe_U j))
  have hfull :
      (∏ r : Fin d, (Polynomial.X - Polynomial.C (sFin r))) =
        Polynomial.C ((2 : ℝ) ^ d)⁻¹ * U ℝ (d : ℤ) := by
    have hroot : ∀ r : Fin d, (U ℝ (d : ℤ)).eval (sFin r) = 0 := by
      intro r
      set θ : ℝ := Real.pi * ((m - 1 - (r : ℕ) : ℕ) : ℝ) / m
      have hev := U_real_cos (n := (d : ℤ)) (θ := θ)
      have hsin_eq : Real.sin ((((d : ℕ) : ℤ) + 1 : ℝ) * θ) = 0 := by
        have harg : ((((d : ℕ) : ℤ) + 1 : ℝ)) * θ = ((m - 1 - (r : ℕ) : ℕ) : ℝ) * Real.pi := by
          dsimp only [θ, d]
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          have hd1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast; rw [hd1]; field_simp [hm_ne]
        rw [harg, Real.sin_nat_mul_pi]
      rw [hsin_eq] at hev
      have hsin_ne : Real.sin θ ≠ 0 := by
        have hpos : 0 < θ := by
          dsimp only [θ]
          have h1 : (0 : ℝ) < ((m - 1 - (r : ℕ) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < m - 1 - (r : ℕ))
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          positivity
        have hlt : θ < Real.pi := by
          dsimp only [θ]
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          rw [div_lt_iff₀ hm_pos]
          have h1 : ((m - 1 - (r : ℕ) : ℕ) : ℝ) < m := by
            exact_mod_cast (by omega : m - 1 - (r : ℕ) < m)
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
      exact (mul_eq_zero.mp hev).resolve_right hsin_ne
    have hdvd : (∏ r : Fin d, (Polynomial.X - Polynomial.C (sFin r))) ∣ U ℝ (d : ℤ) := by
      refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot r)
      intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C hs_mono.injective hab
    obtain ⟨u, hu⟩ := hdvd
    have hpm : (∏ r : Fin d, (Polynomial.X - Polynomial.C (sFin r))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _
    have hpd : (∏ r : Fin d, (Polynomial.X - Polynomial.C (sFin r))).natDegree = d := by
      rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _]; simp
    have hlc_pos : (0 : ℝ) < (U ℝ (d : ℤ)).leadingCoeff := by
      rw [leadingCoeff_U_natCast]; positivity
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu; exact (leadingCoeff_ne_zero.mp hlc_pos.ne') hu
    have hu_deg : u.natDegree = 0 := by
      have hdeg := congrArg natDegree hu
      rw [natDegree_U_natCast, natDegree_mul hpm.ne_zero hu_ne, hpd] at hdeg; omega
    have hu_eq : u = Polynomial.C ((2 : ℝ) ^ d) := by
      have hlc := congrArg leadingCoeff hu
      rw [leadingCoeff_U_natCast, leadingCoeff_mul, hpm.leadingCoeff, one_mul] at hlc
      have hcoeff : u.coeff 0 = u.leadingCoeff := by rw [leadingCoeff, hu_deg]
      rw [eq_C_of_natDegree_eq_zero hu_deg, hcoeff, ← hlc]
    have hinv : Polynomial.C ((2 : ℝ) ^ d)⁻¹ * Polynomial.C ((2 : ℝ) ^ d) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (by positivity), map_one]
    rw [hu, hu_eq, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, hinv, mul_one]
  have hfull_cheb :
      HasNonnegChebyshevLe d (∏ r : Fin d, (Polynomial.X - Polynomial.C (sFin r))) := by
    rw [hfull]
    exact hasNonnegChebyshevLe_smul (by positivity) (hasNonnegChebyshevLe_U d)
  cases k with
  | zero => simpa using hasNonnegChebyshevLe_one
  | succ t =>
    have hsplit0 :
        (∏ r ∈ Finset.range (t + 1), (Polynomial.X - Polynomial.C (s r))) =
          (Polynomial.X + 1) *
            ∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (s (r + 1))) := by
      rw [Finset.prod_range_succ']
      have h0 : Polynomial.X - Polynomial.C (s 0) = Polynomial.X + 1 := by
        simp [s, sub_neg_eq_add]
      rw [h0, mul_comm]
    rw [hsplit0]
    have hrange_lt (u : ℕ) (hu : u ≤ d) :
        (∏ r ∈ Finset.range u, (Polynomial.X - Polynomial.C (s (r + 1)))) =
          ∏ r : Fin u, (Polynomial.X - Polynomial.C (sFin ⟨r, lt_of_lt_of_le r.isLt hu⟩)) := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hmod : (r : ℕ) % d = (r : ℕ) := Nat.mod_eq_of_lt (lt_of_lt_of_le r.isLt hu)
      dsimp only [s, sFin, d]
      rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, hmod]
    have htail : HasNonnegChebyshevLe t
        (∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (s (r + 1)))) := by
      by_cases htd : t < d
      · rw [hrange_lt t htd.le]; exact hsmall t htd
      · by_cases hteq : t = d
        · rw [hteq, hrange_lt d le_rfl]; exact hfull_cheb
        · have hsplit :
              (∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (s (r + 1)))) =
                (∏ r ∈ Finset.range d, (Polynomial.X - Polynomial.C (s (r + 1)))) *
                (∏ r ∈ Finset.range (t - d), (Polynomial.X - Polynomial.C (s (r + 1)))) := by
            have ht_eq : t = d + (t - d) := by omega
            conv_lhs => rw [ht_eq, Finset.prod_range_add]
            congr 1
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            dsimp only [s, d]
            rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _),
              Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_mod_left]
          rw [hsplit, hrange_lt d le_rfl, hrange_lt (t - d) (by omega)]
          have hmul := hasNonnegChebyshevLe_mul hfull_cheb (hsmall (t - d) (by omega))
          simpa [show d + (t - d) = t by omega] using hmul
    have hres := hasNonnegChebyshevLe_mul hasNonnegChebyshevLe_X_add_one htail
    simpa [add_comm] using hres

/-! ### 2. Shifted Nonnegativity `NonnegOneAdd` and Newton–Hermite Division -/

/-- A real polynomial `P` satisfies `NonnegOneAdd P` if every coefficient of `P(X - 1)` is
nonnegative (equivalently, `P` is a nonnegative linear combination of `(1 + X)^s`). -/
def NonnegOneAdd (P : Polynomial ℝ) : Prop :=
  ∀ s : ℕ, 0 ≤ (P.comp (Polynomial.X - 1)).coeff s

/-- Definitional unfolding of `NonnegOneAdd`. -/
theorem nonnegOneAdd_def (P : Polynomial ℝ) :
    NonnegOneAdd P = ∀ s : ℕ, 0 ≤ (P.comp (Polynomial.X - 1)).coeff s := by rfl

/-- `(1 + X)^r` satisfies `NonnegOneAdd`. -/
theorem nonnegOneAdd_one_add_X_pow (r : ℕ) : NonnegOneAdd ((1 + Polynomial.X) ^ r) := by
  intro s
  have hc : ((1 + Polynomial.X : Polynomial ℝ) ^ r).comp (Polynomial.X - 1) =
      Polynomial.X ^ r := by
    rw [pow_comp, add_comp, one_comp, X_comp]; ring
  rw [hc, coeff_X_pow]
  split_ifs <;> norm_num

/-- Nonnegative constants satisfy `NonnegOneAdd`. -/
theorem nonnegOneAdd_C {a : ℝ} (ha : 0 ≤ a) : NonnegOneAdd (Polynomial.C a) := by
  intro s
  rw [C_comp, coeff_C]
  split_ifs <;> [exact ha; exact le_rfl]

/-- Closure of `NonnegOneAdd` under addition. -/
theorem nonnegOneAdd_add {P Q : Polynomial ℝ} (hP : NonnegOneAdd P) (hQ : NonnegOneAdd Q) :
    NonnegOneAdd (P + Q) := by
  intro s
  rw [add_comp, coeff_add]
  exact add_nonneg (hP s) (hQ s)

/-- Closure of `NonnegOneAdd` under multiplication. -/
theorem nonnegOneAdd_mul {P Q : Polynomial ℝ} (hP : NonnegOneAdd P) (hQ : NonnegOneAdd Q) :
    NonnegOneAdd (P * Q) := by
  intro s
  rw [mul_comp, coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP x.1) (hQ x.2)

/-- Closure of `NonnegOneAdd` under finite products. -/
theorem nonnegOneAdd_prod {ι : Type*} (t : Finset ι) {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ t, NonnegOneAdd (f i)) : NonnegOneAdd (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using nonnegOneAdd_C (a := 1) zero_le_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegOneAdd_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any polynomial with `NonnegOneAdd P` is nonnegative on `[-1, ∞)`. -/
theorem nonnegOneAdd_eval_nonneg {P : Polynomial ℝ} (hP : NonnegOneAdd P) {t : ℝ} (ht : -1 ≤ t) :
    0 ≤ P.eval t := by
  have heq : P.eval t = (P.comp (Polynomial.X - 1)).eval (t + 1) := by
    rw [eval_comp, eval_sub, eval_X, eval_one, add_sub_cancel_right]
  rw [heq, eval_eq_sum]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hP s) (pow_nonneg (by linarith) s)

private lemma nonnegOneAdd_div_step {P : Polynomial ℝ} (hP : NonnegOneAdd P) {u : ℝ} (hu : -1 ≤ u) :
    ∃ Q : Polynomial ℝ,
      P = Polynomial.C (P.eval u) + (Polynomial.X - Polynomial.C u) * Q ∧
      0 ≤ P.eval u ∧ NonnegOneAdd Q := by
  let A : Polynomial ℝ := P.comp (Polynomial.X - 1)
  let a : ℝ := u + 1
  have ha : 0 ≤ a := by linarith
  let B : Polynomial ℝ := ∑ s ∈ A.support,
    Polynomial.C (A.coeff s) *
      ∑ i ∈ Finset.range s, Polynomial.C (a ^ (s - 1 - i)) * Polynomial.X ^ i
  let Q : Polynomial ℝ := B.comp (Polynomial.X + 1)
  have hQ_comp : Q.comp (Polynomial.X - 1) = B := by
    dsimp only [Q]
    rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
  have hQ_nn : NonnegOneAdd Q := by
    intro r
    rw [hQ_comp]
    dsimp only [B]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    rw [coeff_C_mul]
    refine mul_nonneg (hP s) ?_
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs
    · exact mul_nonneg (pow_nonneg ha _) zero_le_one
    · rw [mul_zero]
  have hAB : (Polynomial.X - Polynomial.C a) * B = A - Polynomial.C (A.eval a) := by
    dsimp only [B]
    rw [Finset.mul_sum]
    have hterm (s : ℕ) :
        (Polynomial.X - Polynomial.C a) *
          (Polynomial.C (A.coeff s) *
            ∑ i ∈ Finset.range s, Polynomial.C (a ^ (s - 1 - i)) * Polynomial.X ^ i) =
          Polynomial.C (A.coeff s) * (Polynomial.X ^ s - Polynomial.C (a ^ s)) := by
      have hgeom : (Polynomial.X - Polynomial.C a) *
          ∑ i ∈ Finset.range s, Polynomial.C (a ^ (s - 1 - i)) * Polynomial.X ^ i =
          Polynomial.X ^ s - Polynomial.C (a ^ s) := by
        have h := geom_sum₂_mul Polynomial.X (Polynomial.C a) s
        rw [mul_comm, ← map_pow] at h
        rw [← h]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_pow, mul_comm]
      calc (Polynomial.X - Polynomial.C a) *
            (Polynomial.C (A.coeff s) *
              ∑ i ∈ Finset.range s, Polynomial.C (a ^ (s - 1 - i)) * Polynomial.X ^ i)
          = Polynomial.C (A.coeff s) * ((Polynomial.X - Polynomial.C a) *
              ∑ i ∈ Finset.range s, Polynomial.C (a ^ (s - 1 - i)) * Polynomial.X ^ i) := by ring
        _ = Polynomial.C (A.coeff s) * (Polynomial.X ^ s - Polynomial.C (a ^ s)) := by
            rw [hgeom]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
    have hA1 : ∑ s ∈ A.support, Polynomial.C (A.coeff s) * Polynomial.X ^ s = A := by
      simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
      exact A.as_sum_support.symm
    have hA2 : ∑ s ∈ A.support, Polynomial.C (A.coeff s) * Polynomial.C (a ^ s) =
        Polynomial.C (A.eval a) := by
      rw [eval_eq_sum, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ (map_mul _ _ _).symm
    rw [hA1, hA2]
  have hP_comp : A.comp (Polynomial.X + 1) = P := by
    dsimp only [A]
    rw [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X]
  have hP_eval : P.eval u = A.eval a := by
    dsimp only [A, a]
    rw [eval_comp, eval_sub, eval_X, eval_one, add_sub_cancel_right]
  have hPQ : P = Polynomial.C (P.eval u) + (Polynomial.X - Polynomial.C u) * Q := by
    have hcomp := congrArg (fun f : Polynomial ℝ ↦ f.comp (Polynomial.X + 1)) hAB
    rw [mul_comp, sub_comp, X_comp, C_comp, sub_comp, hP_comp, C_comp] at hcomp
    have hx : Polynomial.X + 1 - Polynomial.C a = Polynomial.X - Polynomial.C u := by
      dsimp only [a]; rw [map_add, map_one]; ring
    rw [hx] at hcomp
    rw [hP_eval]
    have hQdef : B.comp (Polynomial.X + 1) = Q := rfl
    rw [hQdef] at hcomp
    linear_combination -hcomp
  exact ⟨Q, hPQ, nonnegOneAdd_eval_nonneg hP hu, hQ_nn⟩

private lemma nonnegOneAdd_newton_decomp (nodes : ℕ → ℝ) :
    ∀ (M : ℕ) {P : Polynomial ℝ}, NonnegOneAdd P → (∀ j < M, -1 ≤ nodes j) →
      ∃ (c : ℕ → ℝ) (Q : Polynomial ℝ),
        (∀ k < M, 0 ≤ c k) ∧ NonnegOneAdd Q ∧
        P = (∑ k ∈ Finset.range M,
              Polynomial.C (c k) * ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (nodes j))) +
            Q * ∏ j ∈ Finset.range M, (Polynomial.X - Polynomial.C (nodes j)) := by
  intro M
  induction M with
  | zero =>
    intro P hP _
    exact ⟨fun _ ↦ 0, P, fun _ hk ↦ by omega, hP, by simp⟩
  | succ M ih =>
    intro P hP hnodes
    obtain ⟨c, Q, hc_nn, hQ_nn, hP_eq⟩ := ih hP fun j hj ↦ hnodes j (Nat.lt_succ_of_lt hj)
    obtain ⟨Q', hQ_eq, hQ_eval_nn, hQ'_nn⟩ :=
      nonnegOneAdd_div_step hQ_nn (hnodes M (Nat.lt_succ_self M))
    refine ⟨fun k ↦ if k = M then Q.eval (nodes M) else c k, Q', fun k hk ↦ ?_, hQ'_nn, ?_⟩
    · dsimp only
      split_ifs with h
      · exact hQ_eval_nn
      · exact hc_nn k (by omega)
    · rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum_eq :
          (∑ k ∈ Finset.range M,
            Polynomial.C (if k = M then Q.eval (nodes M) else c k) *
              ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (nodes j))) =
          ∑ k ∈ Finset.range M,
            Polynomial.C (c k) *
              ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (nodes j)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ M := (Finset.mem_range.mp hk).ne
        simp [hne]
      dsimp only
      conv_lhs => rw [hP_eq, hQ_eq]
      conv_rhs => rw [hsum_eq, ite_eq_left rfl]
      ring

end Polynomial.Chebyshev

/-! ### 3. Circle Cosine Kernel and Polynomial Universal Optimality -/

namespace AddCircle

open Polynomial Polynomial.Chebyshev

private lemma cosTwoPi_periodic : Function.Periodic (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 :=
  fun t ↦ by dsimp only; rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- The `1`-periodic cosine function `u ↦ cos (2 π u)` on `UnitAddCircle = ℝ / ℤ`. -/
def cosTwoPi : UnitAddCircle → ℝ :=
  cosTwoPi_periodic.lift

/-- Evaluation of `AddCircle.cosTwoPi` on real representatives. -/
@[simp]
theorem cosTwoPi_coe (t : ℝ) : cosTwoPi (t : UnitAddCircle) = Real.cos (2 * Real.pi * t) := by
  rfl

@[simp]
theorem cosTwoPi_zero : cosTwoPi 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, cosTwoPi_coe, mul_zero, Real.cos_zero]

private lemma sum_T_cosTwoPi_nonneg (k : ℕ) {n : ℕ} (x : Fin n → UnitAddCircle) :
    0 ≤ ∑ j : Fin n, ∑ l : Fin n, (T ℝ (k : ℤ)).eval (cosTwoPi (x j - x l)) := by
  have hx : ∀ j : Fin n, ∃ t : ℝ, (t : UnitAddCircle) = x j := fun j ↦
    QuotientAddGroup.mk_surjective (x j)
  choose t ht using hx
  have hsum :
      (∑ j : Fin n, ∑ l : Fin n, (T ℝ (k : ℤ)).eval (cosTwoPi (x j - x l))) =
        ‖∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t j : ℂ))‖ ^ 2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self,
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← ht j, ← ht l, ← QuotientAddGroup.mk_sub, cosTwoPi_coe, T_real_cos]
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t j : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t j : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      ring
    rw [hconj, ← Complex.exp_add]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t j : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t l : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * (t j - t l)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Real.cos_neg]
    congr 1; push_cast; ring
  rw [hsum]
  exact sq_nonneg _

private lemma sum_T_cosTwoPi_equispaced_eq_zero {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hk2 : k < n) :
    ∑ j : Fin n, ∑ l : Fin n,
      (T ℝ (k : ℤ)).eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
        (((l : ℝ) / n : ℝ) : UnitAddCircle))) = 0 := by
  have hsum :
      (∑ j : Fin n, ∑ l : Fin n,
        (T ℝ (k : ℤ)).eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
          (((l : ℝ) / n : ℝ) : UnitAddCircle)))) =
        ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) *
          (((j : ℕ) : ℝ) / n + (0 : ℝ)))‖ ^ 2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self,
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← QuotientAddGroup.mk_sub, cosTwoPi_coe, T_real_cos]
    have hconj : starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) *
          (((j : ℕ) : ℝ) / n + (0 : ℝ)))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((j : ℕ) : ℝ) / n) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_zero, map_zero, map_natCast, map_add, map_div₀]
      ring
    rw [hconj, ← Complex.exp_add]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℕ) : ℝ) / n +
        -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((l : ℕ) : ℝ) / n + (0 : ℝ)) =
        (((k : ℝ) * (2 * Real.pi * ((j : ℝ) / n - (l : ℝ) / n)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    congr 1
  have hexp := AddCircle.expSum_equispaced_eq_zero hn 0 (k := (k : ℤ)) (by omega) (by omega)
  simp only [Int.cast_natCast] at hexp
  rw [hsum, hexp]
  simp

private lemma sum_eval_cosTwoPi_ge_equispaced_of_hasNonnegChebyshevLe {n d : ℕ}
    (hn : 0 < n) (hd : d < n) {H : Polynomial ℝ} (hH : HasNonnegChebyshevLe d H)
    (x : Fin n → UnitAddCircle) :
    ∑ j : Fin n, ∑ l : Fin n,
      H.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
        (((l : ℝ) / n : ℝ) : UnitAddCircle))) ≤
    ∑ j : Fin n, ∑ l : Fin n, H.eval (cosTwoPi (x j - x l)) := by
  rw [hasNonnegChebyshevLe_def] at hH
  rcases hH with ⟨c, hc, rfl⟩
  have hev_sum (t : ℝ) :
      (∑ k : Fin (d + 1), Polynomial.C (c k) * T ℝ (k : ℤ)).eval t =
        ∑ k : Fin (d + 1), c k * (T ℝ (k : ℤ)).eval t := by
    simpa only [Polynomial.coe_evalRingHom, eval_mul, eval_C] using
      map_sum (Polynomial.evalRingHom t) (fun k : Fin (d + 1) ↦ Polynomial.C (c k) * T ℝ (k : ℤ))
        Finset.univ
  simp_rw [hev_sum]
  have hswap (y : Fin n → UnitAddCircle) :
      (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin (d + 1),
          c k * (T ℝ (k : ℤ)).eval (cosTwoPi (y j - y l))) =
        ∑ k : Fin (d + 1), c k *
          ∑ j : Fin n, ∑ l : Fin n, (T ℝ (k : ℤ)).eval (cosTwoPi (y j - y l)) := by
    calc (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin (d + 1),
            c k * (T ℝ (k : ℤ)).eval (cosTwoPi (y j - y l)))
        = ∑ j : Fin n, ∑ k : Fin (d + 1), ∑ l : Fin n,
            c k * (T ℝ (k : ℤ)).eval (cosTwoPi (y j - y l)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (d + 1), ∑ j : Fin n, ∑ l : Fin n,
            c k * (T ℝ (k : ℤ)).eval (cosTwoPi (y j - y l)) := Finset.sum_comm
      _ = ∑ k : Fin (d + 1), c k *
            ∑ j : Fin n, ∑ l : Fin n, (T ℝ (k : ℤ)).eval (cosTwoPi (y j - y l)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, hswap]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hc k)
  by_cases hk0 : (k : ℕ) = 0
  · simp [hk0, T_zero]
  · rw [sum_T_cosTwoPi_equispaced_eq_zero hn (Nat.pos_of_ne_zero hk0) (by omega)]
    exact sum_T_cosTwoPi_nonneg k x

private lemma exists_hermite_nodes (n : ℕ) (hn : 2 ≤ n) :
    ∃ nodes : ℕ → ℝ,
      (∀ r < n - 1, -1 ≤ nodes r) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        0 ≤ (∏ r ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (nodes r))).eval t) ∧
      (∀ j l : Fin n, j ≠ l →
        (∏ r ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (nodes r))).eval
          (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
            (((l : ℝ) / n : ℝ) : UnitAddCircle))) = 0) ∧
      (∀ k < n - 1,
        HasNonnegChebyshevLe k
          (∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (nodes r)))) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    by_cases hm_eq : m = 1
    · have hn2 : n = 2 := by omega
      subst hn2
      refine ⟨fun _ ↦ -1, fun _ _ ↦ le_rfl, fun t ht ↦ ?_, fun j l hjl ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [Nat.reduceSub, Finset.range_one, Finset.prod_singleton, eval_sub, eval_X,
          eval_C, sub_neg_eq_add]
        linarith [ht.1]
      · simp only [Nat.reduceSub, Finset.range_one, Finset.prod_singleton, eval_sub, eval_X,
          eval_C, sub_neg_eq_add]
        fin_cases j <;> fin_cases l
        · exact absurd rfl hjl
        · rw [← QuotientAddGroup.mk_sub, cosTwoPi_coe]
          dsimp only
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
          rw [show 2 * Real.pi * ((0 : ℝ) / 2 - 1 / 2) = -Real.pi by ring,
            Real.cos_neg, Real.cos_pi]
          ring
        · rw [← QuotientAddGroup.mk_sub, cosTwoPi_coe]
          dsimp only
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
          rw [show 2 * Real.pi * ((1 : ℝ) / 2 - 0 / 2) = Real.pi by ring, Real.cos_pi]
          ring
        · exact absurd rfl hjl
      · have hk0 : k = 0 := by omega
        subst hk0; simpa using hasNonnegChebyshevLe_one
    · have hm2 : 2 ≤ m := by omega
      have hn_eq : n = 2 * m := by omega
      let d : ℕ := m - 1
      let nodes : ℕ → ℝ := fun r ↦
        if r = 0 then -1
        else Real.cos (Real.pi * ((m - 1 - (r - 1) % (m - 1) : ℕ) : ℝ) / m)
      refine ⟨nodes, fun r _ ↦ ?_, fun t ht ↦ ?_, fun j l hjl ↦ ?_, fun k hk ↦ ?_⟩
      · dsimp only [nodes]
        split_ifs
        · exact le_rfl
        · exact Real.neg_one_le_cos _
      · have hprod_sq :
            (∏ r ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (nodes r))).eval t =
              (t + 1) * (∏ r ∈ Finset.range d, (t - nodes (r + 1))) ^ 2 := by
          have hnm : n - 1 = (d + d) + 1 := by omega
          rw [hnm, Finset.prod_range_succ', eval_mul, eval_sub, eval_X, eval_C]
          have h0 : t - nodes 0 = t + 1 := by simp [nodes]
          rw [h0, mul_comm, Finset.prod_range_add, eval_mul, eval_prod, eval_prod]
          have hrep :
              (∏ x ∈ Finset.range d, (Polynomial.X - Polynomial.C (nodes (d + x + 1))).eval t) =
                ∏ x ∈ Finset.range d, (Polynomial.X - Polynomial.C (nodes (x + 1))).eval t := by
            refine Finset.prod_congr rfl fun x _ ↦ ?_
            dsimp only [nodes, d]
            rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _),
              Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_mod_left]
          rw [hrep, ← sq]
          congr 2
          refine Finset.prod_congr rfl fun x _ ↦ by simp
        rw [hprod_sq]
        exact mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
      · rw [← QuotientAddGroup.mk_sub, cosTwoPi_coe, eval_prod]
        let diff : ℕ := ((j : ℕ) + n - (l : ℕ)) % n
        have hdiff_pos : 0 < diff := by
          dsimp only [diff]
          have h1 : (j : ℕ) < n := j.isLt
          have h2 : (l : ℕ) < n := l.isLt
          have hne : (j : ℕ) ≠ (l : ℕ) := fun h ↦ hjl (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show (j : ℕ) + n - (l : ℕ) = ((j : ℕ) - (l : ℕ)) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hdiff_lt : diff < n := Nat.mod_lt _ (by omega)
        have hcos_eq :
            Real.cos (2 * Real.pi * ((j : ℝ) / n - (l : ℝ) / n)) =
              Real.cos (Real.pi * (diff : ℝ) / m) := by
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          have hsub : ∃ q : ℤ, ((j : ℝ) / n - (l : ℝ) / n) = (diff : ℝ) / n + q := by
            dsimp only [diff]
            rcases le_or_gt (l : ℕ) (j : ℕ) with hlj | hjl'
            · refine ⟨0, ?_⟩
              have hmod : ((j : ℕ) + n - (l : ℕ)) % n = (j : ℕ) - (l : ℕ) := by
                rw [show (j : ℕ) + n - (l : ℕ) = ((j : ℕ) - (l : ℕ)) + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod, Nat.cast_sub hlj]; simp [sub_div]
            · refine ⟨-1, ?_⟩
              have hmod : ((j : ℕ) + n - (l : ℕ)) % n = (j : ℕ) + n - (l : ℕ) :=
                Nat.mod_eq_of_lt (by omega)
              rw [hmod, Nat.cast_sub (by omega), Nat.cast_add]; field_simp [hn_ne]; ring
          rcases hsub with ⟨q, hq⟩
          rw [hq, mul_add, show 2 * Real.pi * (q : ℝ) = (q : ℤ) * (2 * Real.pi) by ring,
            Real.cos_add_int_mul_two_pi]
          congr 1; rw [hn_eq]; push_cast; field_simp [hm_ne]
        rw [hcos_eq]
        by_cases hdm : diff = m
        · refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < n - 1)) ?_
          simp only [eval_sub, eval_X, eval_C, nodes, ↓reduceIte, hdm, sub_neg_eq_add]
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel_right₀ _ hm_ne, Real.cos_pi]; ring
        · let idx : ℕ := if diff < m then diff else 2 * m - diff
          have hidx1 : 1 ≤ idx := by dsimp only [idx]; split_ifs <;> omega
          have hidx2 : idx ≤ m - 1 := by dsimp only [idx]; split_ifs <;> omega
          let r₀ : ℕ := m - idx
          have hr₀_lt : r₀ < n - 1 := by omega
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hr₀_lt) ?_
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
          have hr₀_ne : r₀ ≠ 0 := by omega
          have hmod : (r₀ - 1) % (m - 1) = r₀ - 1 := Nat.mod_eq_of_lt (by omega)
          have hsub_idx : m - 1 - (r₀ - 1) = idx := by omega
          dsimp only [nodes]
          rw [ite_eq_right hr₀_ne, hmod, hsub_idx]
          dsimp only [idx]
          split_ifs with hlt
          · rfl
          · have hcast : ((2 * m - diff : ℕ) : ℝ) = 2 * (m : ℝ) - diff := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hcast]
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            have harg : Real.pi * (2 * (m : ℝ) - diff) / m =
                -(Real.pi * (diff : ℝ) / m) + (1 : ℤ) * (2 * Real.pi) := by
              field_simp [hm_ne]; ring
            rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      · exact even_partialProd_hasNonnegChebyshevLe hm2 (by omega)
  · have hm1 : 0 < m := by omega
    let nodes : ℕ → ℝ := fun r ↦
      Real.cos (2 * Real.pi * ((m - r % m : ℕ) : ℝ) / (2 * m + 1))
    refine ⟨nodes, fun _ _ ↦ Real.neg_one_le_cos _, fun t _ ↦ ?_, fun j l hjl ↦ ?_, fun k hk ↦ ?_⟩
    · have hnm : n - 1 = m + m := by omega
      rw [hnm, Finset.prod_range_add, eval_mul]
      have hrep :
          (∏ x ∈ Finset.range m, (Polynomial.X - Polynomial.C (nodes (m + x)))) =
            ∏ x ∈ Finset.range m, (Polynomial.X - Polynomial.C (nodes x)) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        dsimp only [nodes]; rw [Nat.add_mod_left]
      rw [hrep, ← sq]
      exact sq_nonneg _
    · rw [← QuotientAddGroup.mk_sub, cosTwoPi_coe, eval_prod]
      let diff : ℕ := ((j : ℕ) + n - (l : ℕ)) % n
      have hdiff_pos : 0 < diff := by
        dsimp only [diff]
        have h1 : (j : ℕ) < n := j.isLt
        have h2 : (l : ℕ) < n := l.isLt
        have hne : (j : ℕ) ≠ (l : ℕ) := fun h ↦ hjl (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show (j : ℕ) + n - (l : ℕ) = ((j : ℕ) - (l : ℕ)) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hdiff_lt : diff < n := Nat.mod_lt _ (by omega)
      have hcos_eq :
          Real.cos (2 * Real.pi * ((j : ℝ) / n - (l : ℝ) / n)) =
            Real.cos (2 * Real.pi * (diff : ℝ) / (2 * m + 1)) := by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hsub : ∃ q : ℤ, ((j : ℝ) / n - (l : ℝ) / n) = (diff : ℝ) / n + q := by
          dsimp only [diff]
          rcases le_or_gt (l : ℕ) (j : ℕ) with hlj | hjl'
          · refine ⟨0, ?_⟩
            have hmod : ((j : ℕ) + n - (l : ℕ)) % n = (j : ℕ) - (l : ℕ) := by
              rw [show (j : ℕ) + n - (l : ℕ) = ((j : ℕ) - (l : ℕ)) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, Nat.cast_sub hlj]; simp [sub_div]
          · refine ⟨-1, ?_⟩
            have hmod : ((j : ℕ) + n - (l : ℕ)) % n = (j : ℕ) + n - (l : ℕ) :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod, Nat.cast_sub (by omega), Nat.cast_add]; field_simp [hn_ne]; ring
        rcases hsub with ⟨q, hq⟩
        rw [hq, mul_add, show 2 * Real.pi * (q : ℝ) = (q : ℤ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
        congr 1; rw [hm]; push_cast; ring
      rw [hcos_eq]
      let idx : ℕ := if diff ≤ m then diff else 2 * m + 1 - diff
      have hidx1 : 1 ≤ idx := by dsimp only [idx]; split_ifs <;> omega
      have hidx2 : idx ≤ m := by dsimp only [idx]; split_ifs <;> omega
      let r₀ : ℕ := m - idx
      have hr₀_lt : r₀ < n - 1 := by omega
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hr₀_lt) ?_
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
      have hmod : r₀ % m = r₀ := Nat.mod_eq_of_lt (by omega)
      have hsub_idx : m - r₀ = idx := by omega
      dsimp only [nodes]
      rw [hmod, hsub_idx]
      dsimp only [idx]
      split_ifs with hle
      · rfl
      · have hcast : ((2 * m + 1 - diff : ℕ) : ℝ) = (2 * (m : ℝ) + 1) - diff := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have harg : 2 * Real.pi * ((2 * (m : ℝ) + 1) - diff) / (2 * m + 1) =
            -(2 * Real.pi * (diff : ℝ) / (2 * m + 1)) + (1 : ℤ) * (2 * Real.pi) := by
          field_simp [hden]; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    · exact odd_partialProd_hasNonnegChebyshevLe hm1 (by omega)

/-- **Universal optimality of equispaced configurations on `UnitAddCircle` for `NonnegOneAdd`
polynomial potentials**: for every `0 < n`, every polynomial `P` with nonnegative coefficients in
`1 + X`, and every `x : Fin n → UnitAddCircle`,
`∑ j, ∑ l, P.eval (cosTwoPi (j / n - l / n)) ≤ ∑ j, ∑ l, P.eval (cosTwoPi (x j - x l))`. -/
theorem sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd {n : ℕ} (hn : 0 < n)
    {P : Polynomial ℝ} (hP : NonnegOneAdd P) (x : Fin n → UnitAddCircle) :
    ∑ j : Fin n, ∑ l : Fin n,
      P.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
        (((l : ℝ) / n : ℝ) : UnitAddCircle))) ≤
    ∑ j : Fin n, ∑ l : Fin n, P.eval (cosTwoPi (x j - x l)) := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨nodes, hnodes_ge, hprod_nn, hprod_eq, hpart_cheb⟩ := exists_hermite_nodes n hn2
    obtain ⟨c, Q, hc_nn, hQ_nn, hP_eq⟩ := nonnegOneAdd_newton_decomp nodes (n - 1) hP hnodes_ge
    let H : Polynomial ℝ := ∑ k ∈ Finset.range (n - 1),
      Polynomial.C (c k) * ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (nodes j))
    let W : Polynomial ℝ := ∏ j ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (nodes j))
    have hH_cheb : HasNonnegChebyshevLe (n - 2) H := by
      refine hasNonnegChebyshevLe_sum (Finset.range (n - 1)) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact hasNonnegChebyshevLe_smul (hc_nn k hk)
        (hasNonnegChebyshevLe_mono (by omega) (hpart_cheb k hk))
    have hH_le_P : ∀ u : UnitAddCircle, H.eval (cosTwoPi u) ≤ P.eval (cosTwoPi u) := by
      intro u
      induction u using QuotientAddGroup.induction_on with | H t =>
      rw [cosTwoPi_coe, hP_eq]
      change H.eval (Real.cos (2 * Real.pi * t)) ≤
        (H + Q * W).eval (Real.cos (2 * Real.pi * t))
      rw [eval_add, eval_mul]
      have hmem : Real.cos (2 * Real.pi * t) ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      have hQW : 0 ≤ Q.eval (Real.cos (2 * Real.pi * t)) * W.eval (Real.cos (2 * Real.pi * t)) :=
        mul_nonneg (nonnegOneAdd_eval_nonneg hQ_nn hmem.1) (hprod_nn _ hmem)
      linarith
    have hH_eq_grid : ∀ j l : Fin n, j ≠ l →
        H.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
          (((l : ℝ) / n : ℝ) : UnitAddCircle))) =
        P.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
          (((l : ℝ) / n : ℝ) : UnitAddCircle))) := by
      intro j l hjl
      rw [hP_eq]
      change H.eval _ = (H + Q * W).eval _
      rw [eval_add, eval_mul, hprod_eq j l hjl, mul_zero, add_zero]
    have hH_energy :=
      sum_eval_cosTwoPi_ge_equispaced_of_hasNonnegChebyshevLe hn (by omega) hH_cheb x
    have hsplit (f : Polynomial ℝ) (y : Fin n → UnitAddCircle) :
        (∑ j : Fin n, ∑ l : Fin n, f.eval (cosTwoPi (y j - y l))) =
          (n : ℝ) * f.eval 1 +
          ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, f.eval (cosTwoPi (y j - y l)) := by
      have hrow (j : Fin n) :
          (∑ l : Fin n, f.eval (cosTwoPi (y j - y l))) =
            f.eval 1 + ∑ l ∈ Finset.univ.erase j, f.eval (cosTwoPi (y j - y l)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, cosTwoPi_zero]
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsplit P, hsplit P]
    rw [hsplit H, hsplit H] at hH_energy
    have hoff_eq :
        (∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
          P.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
            (((l : ℝ) / n : ℝ) : UnitAddCircle)))) =
        ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
          H.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
            (((l : ℝ) / n : ℝ) : UnitAddCircle))) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      exact (hH_eq_grid j l (Finset.ne_of_mem_erase hl).symm).symm
    have hoff_le :
        (∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, H.eval (cosTwoPi (x j - x l))) ≤
        ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, P.eval (cosTwoPi (x j - x l)) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hH_le_P (x j - x l)
    linarith

end AddCircle

end
