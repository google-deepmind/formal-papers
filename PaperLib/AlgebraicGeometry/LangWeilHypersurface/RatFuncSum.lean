module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveExpSum

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rational-Function Exponential Sums and Spreading-Out Linear Independence

This module proves an unconditional Bombieri--Chalk--Smith square-root cancellation bound for
complete additive exponential sums of rational functions $A(y) / B(y)$ over prime fields
$\mathbb{Z}/p\mathbb{Z}$, together with a polynomial linear-independence criterion over field
extensions and a spreading-out theorem transferring $\mathbb{Q}$-linear independence of integer
polynomials to $\mathbb{Z}/p\mathbb{Z}$ for all primes $p$ not dividing an explicit nonzero
determinant.

## Main declarations

- `Polynomial.linearIndependent_two_iff_not_exists_C_mul_map`: two univariate polynomials
  $A, B \in K[X]$ with $B \ne 0$ are $K$-linearly independent if and only if $A_L \ne c \cdot B_L$
  for every $c$ in a field extension $L / K$.
- `ZMod.norm_sum_stdAddChar_polyDiv_le`: unconditional rational-function exponential sum bound
  $\bigl\|\sum_{B(y) \ne 0} \psi_p(A(y) / B(y))\bigr\| \le
  (2 \max(\deg A, \deg B + 1)^2 + \deg B)\sqrt{p}$ for $K$-linearly independent $A, B \in
  (\mathbb{Z}/p\mathbb{Z})[X]$ with $B \ne 0$.
- `Polynomial.exists_pos_linearIndependent_zmod_of_linearIndependent_rat`: spreading-out linear
  independence from $\mathbb{Q}[X]$ to $(\mathbb{Z}/p\mathbb{Z})[X]$ for all primes $p \nmid M$.
- `ZMod.norm_sum_stdAddChar_polyDiv_one_X_le`: positive witness for $A = 1, B = X$ yielding the
  explicit bound $9\sqrt{p}$ for every prime $p$.
- `ZMod.counterexample_norm_sum_stdAddChar_polyDiv_X_X_mod_101`: sharpness counterexample
  $A = B = X$ over $\mathbb{Z}/101\mathbb{Z}$ showing that linear independence cannot be omitted.

## References

* Guo-Dong Hong, Zi Li Lim, *Three term rational function progressions in finite fields*,
  arXiv:2401.01137 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Polynomial

/-! ### 1. Polynomial linear independence over field extensions -/

namespace Polynomial

/-- Two univariate polynomials `A, B ∈ K[X]` with `B ≠ 0` are `K`-linearly independent if and only
if `A` is not a constant multiple of `B` over a field extension `L / K`. -/
theorem linearIndependent_two_iff_not_exists_C_mul_map
    {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]} (hB : B ≠ 0) :
    LinearIndependent K ![A, B] ↔
      ∀ c : L, A.map (algebraMap K L) ≠ Polynomial.C c * B.map (algebraMap K L) := by
  let ι : K →+* L := algebraMap K L
  constructor
  · intro hlin c hc
    have hBk : B.coeff B.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
    have hBkL : ι (B.coeff B.natDegree) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hBk
    have hcoeff : ι (A.coeff B.natDegree) = c * ι (B.coeff B.natDegree) := by
      have h := congrArg (fun P ↦ P.coeff B.natDegree) hc
      simpa only [Polynomial.coeff_map, Polynomial.coeff_C_mul] using h
    let c₀ : K := A.coeff B.natDegree * (B.coeff B.natDegree)⁻¹
    have hc_eq : c = ι c₀ := by
      apply mul_right_cancel₀ hBkL
      rw [← hcoeff, ← map_mul]
      dsimp only [c₀]
      rw [mul_assoc, inv_mul_cancel₀ hBk, mul_one]
    have hAB : A = Polynomial.C c₀ * B := by
      apply Polynomial.map_injective ι ι.injective
      rw [hc, hc_eq, Polynomial.map_mul, Polynomial.map_C]
    have hsum : ∑ i : Fin 2, (![1, -c₀] : Fin 2 → K) i • (![A, B] : Fin 2 → K[X]) i = 0 := by
      rw [Fin.sum_univ_two]
      simp [Polynomial.smul_eq_C_mul, hAB]
    have h0 := Fintype.linearIndependent_iff.mp hlin ![1, -c₀] hsum 0
    simp at h0
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.smul_eq_C_mul] at hg
    by_cases hg0 : g 0 = 0
    · rw [hg0, map_zero, zero_mul, zero_add] at hg
      have hg1 : g 1 = 0 := by
        rcases mul_eq_zero.mp hg with hC | hB0
        · exact Polynomial.C_eq_zero.mp hC
        · exact (hB hB0).elim
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    · exfalso
      refine hnot (ι (-(g 0)⁻¹ * g 1)) ?_
      have hAB : A = Polynomial.C (-(g 0)⁻¹ * g 1) * B := by
        have h1 : Polynomial.C (g 0) * A = Polynomial.C (-g 1) * B := by
          rw [map_neg]
          linear_combination hg
        have h2 := congrArg (fun P ↦ Polynomial.C (g 0)⁻¹ * P) h1
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hg0, map_one, one_mul] at h2
        simpa only [neg_mul, mul_neg] using h2
      rw [hAB, Polynomial.map_mul, Polynomial.map_C]

end Polynomial

/-! ### 2. Unconditional rational-function Bombieri exponential sum bound -/

namespace ZMod

section RatFuncHelpers

private noncomputable def embedX0 {R : Type*} [CommSemiring R] :
    R[X] →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private lemma eval_embedX0 {R : Type*} [CommSemiring R] (P : R[X]) (x : Fin 2 → R) :
    MvPolynomial.eval x (embedX0 P) = P.eval (x 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [embedX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.eval_monomial]

private lemma map_embedX0 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : R[X]) :
    MvPolynomial.map φ (embedX0 P) = embedX0 (P.map φ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [embedX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

private lemma coeff_embedX0 {R : Type*} [CommSemiring R] (P : R[X]) (s : Fin 2 →₀ ℕ) :
    (embedX0 P).coeff s = if s 1 = 0 then P.coeff (s 0) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (embedX0 p + embedX0 q).coeff s =
        (embedX0 p).coeff s + (embedX0 q).coeff s := by
      simp
    rw [map_add, hadd, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    have hmon : embedX0 (Polynomial.monomial n a) =
        MvPolynomial.monomial (Finsupp.single 0 n) a := by
      simp [embedX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        MvPolynomial.monomial_eq, Finsupp.prod_single_index]
    rw [hmon, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    have hiff : s = Finsupp.single (0 : Fin 2) n ↔ s 1 = 0 ∧ s 0 = n := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i
        · simpa using h0
        · simpa using h1
    by_cases hs1 : s 1 = 0
    · simp [hs1, hiff]
    · simp [hs1, hiff]

private lemma totalDegree_embedX0_le {R : Type*} [CommSemiring R] (P : R[X]) :
    (embedX0 P).totalDegree ≤ P.natDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, coeff_embedX0] at hs
  split_ifs at hs with h1
  · have hsum : s.sum (fun _ e ↦ e) = s 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, h1, add_zero]
    rw [hsum]
    exact Polynomial.le_natDegree_of_ne_zero hs
  · exact (hs rfl).elim

private lemma eval₂Hom_embedX0 {L : Type*} [CommRing L] (c : L) (P : L[X]) :
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C c] (embedX0 P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [embedX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.C_mul_X_pow_eq_monomial]

end RatFuncHelpers

/-- **Unconditional Rational-Function Bombieri Exponential Sum Bound**: for every prime `p` and
every pair of `(ZMod p)`-linearly independent polynomials `A, B ∈ (ZMod p)[X]` with `B ≠ 0`,
`‖∑_{B(y) ≠ 0} ψ_p(A(y) / B(y))‖ ≤ (2 * max(deg A, deg B + 1)^2 + deg B) * √p`. -/
theorem norm_sum_stdAddChar_polyDiv_le {p : ℕ} [Fact p.Prime]
    {A B : (ZMod p)[X]} (hB : B ≠ 0) (hlin : LinearIndependent (ZMod p) ![A, B]) :
    ‖∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ B.eval y ≠ 0),
        (ZMod.stdAddChar (A.eval y / B.eval y) : ℂ)‖ ≤
      (2 * (max A.natDegree (B.natDegree + 1) : ℝ) ^ 2 + (B.natDegree : ℝ)) * Real.sqrt p := by
  classical
  -- Step 1: divide `A` and `B` by `g = gcd(A, B)` to obtain coprime `A*, B*`.
  let g : (ZMod p)[X] := EuclideanDomain.gcd A B
  obtain ⟨A', hA_eq⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B', hB_eq⟩ := EuclideanDomain.gcd_dvd_right A B
  change A = g * A' at hA_eq
  change B = g * B' at hB_eq
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hB_eq ▸ hB)
  have hB'_ne : B' ≠ 0 := right_ne_zero_of_mul (hB_eq ▸ hB)
  have hcop : IsCoprime A' B' := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    apply mul_left_cancel₀ hg_ne
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    change g = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B at hbez
    calc g * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B')
        = (g * A') * EuclideanDomain.gcdA A B + (g * B') * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by
          rw [← hA_eq, ← hB_eq]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hA'_deg : A'.natDegree ≤ A.natDegree := by
    by_cases hA'0 : A' = 0
    · simp [hA'0]
    · rw [hA_eq, Polynomial.natDegree_mul hg_ne hA'0]
      exact Nat.le_add_left _ _
  have hB'_deg : B'.natDegree ≤ B.natDegree := by
    rw [hB_eq, Polynomial.natDegree_mul hg_ne hB'_ne]
    exact Nat.le_add_left _ _
  have hlin' : LinearIndependent (ZMod p) ![A', B'] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hlin c ?_
    rw [Fin.sum_univ_two] at hc ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.smul_eq_C_mul] at hc ⊢
    have hmul := congrArg (g * ·) hc
    rw [mul_zero] at hmul
    calc Polynomial.C (c 0) * A + Polynomial.C (c 1) * B
        = Polynomial.C (c 0) * (g * A') + Polynomial.C (c 1) * (g * B') := by
          rw [hA_eq, hB_eq]
      _ = g * (Polynomial.C (c 0) * A' + Polynomial.C (c 1) * B') := by ring
      _ = 0 := hmul
  -- Step 2: form the plane curve `f* = B*(X₀) X₁ - A*(X₀)`.
  let f' : MvPolynomial (Fin 2) (ZMod p) := embedX0 B' * MvPolynomial.X 1 - embedX0 A'
  -- Step 3: bound `1 ≤ f*.totalDegree ≤ max A.natDegree (B.natDegree + 1)`.
  have hf'_pos : 1 ≤ f'.totalDegree := by
    let s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 B'.natDegree + Finsupp.single 1 1
    have hs₀_ne : f'.coeff s₀ ≠ 0 := by
      dsimp only [f']
      rw [AddMonoidAlgebra.coeff_sub, sub_apply]
      have hA_coeff : (embedX0 A').coeff s₀ = 0 := by
        rw [coeff_embedX0]
        simp [s₀]
      have hB_coeff : (embedX0 B' * MvPolynomial.X 1).coeff s₀ = B'.leadingCoeff := by
        dsimp only [s₀]
        rw [MvPolynomial.coeff_mul_X, coeff_embedX0]
        simp [Polynomial.coeff_natDegree]
      rw [hA_coeff, hB_coeff, sub_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hB'_ne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs₀_ne)
    have hsum : s₀.sum (fun _ e ↦ e) = B'.natDegree + 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      simp [s₀]
    omega
  have hf'_deg : f'.totalDegree ≤ max A.natDegree (B.natDegree + 1) := by
    dsimp only [f']
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_X]
      have h1 : (embedX0 B').totalDegree +
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤
          B.natDegree + 1 := by
        have := totalDegree_embedX0_le B'
        omega
      exact h1.trans (le_max_right _ _)
    · exact ((totalDegree_embedX0_le A').trans hA'_deg).trans (le_max_left _ _)
  -- Step 4: show `X₁ + c` does not divide `f*` over `AlgebraicClosure (ZMod p)`.
  let L := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* L := algebraMap (ZMod p) L
  have hndvd : ∀ c : L,
      ¬ (MvPolynomial.C (ι 0) * MvPolynomial.X 0 +
          MvPolynomial.C (ι 1) * MvPolynomial.X 1 + MvPolynomial.C c ∣
        MvPolynomial.map ι f') := by
    intro c ⟨q, hq⟩
    let ψ : MvPolynomial (Fin 2) L →+* L[X] :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C (-c)]
    have hlin_zero : ψ (MvPolynomial.C (ι 0) * MvPolynomial.X 0 +
        MvPolynomial.C (ι 1) * MvPolynomial.X 1 + MvPolynomial.C c) = 0 := by
      simp [ψ]
    have hmap_f' : MvPolynomial.map ι f' =
        embedX0 (B'.map ι) * MvPolynomial.X 1 - embedX0 (A'.map ι) := by
      dsimp only [f']
      rw [map_sub, map_mul, MvPolynomial.map_X, map_embedX0, map_embedX0]
    have hψ_f' : ψ (MvPolynomial.map ι f') = 0 := by
      rw [hq, map_mul, hlin_zero, zero_mul]
    rw [hmap_f', map_sub, map_mul, eval₂Hom_embedX0, eval₂Hom_embedX0] at hψ_f'
    have hψX1 : ψ (MvPolynomial.X 1) = Polynomial.C (-c) := by simp [ψ]
    rw [hψX1] at hψ_f'
    have hEq : A'.map ι = Polynomial.C (-c) * B'.map ι := by
      rw [mul_comm]
      exact (sub_eq_zero.mp hψ_f').symm
    exact (Polynomial.linearIndependent_two_iff_not_exists_C_mul_map (L := L) hB'_ne).mp
      hlin' (-c) hEq
  -- Step 5: identify `affineHypersurfaceZeroFinset (ZMod p) f*` with `{y | B*(y) ≠ 0}`.
  let S' : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p ↦ B'.eval y ≠ 0
  let S : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p ↦ B.eval y ≠ 0
  have hsum_curve :
      ∑ x ∈ MvPolynomial.affineHypersurfaceZeroFinset (ZMod p) f',
          (ZMod.stdAddChar ((0 : ZMod p) * x 0 + (1 : ZMod p) * x 1) : ℂ) =
        ∑ y ∈ S', (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) := by
    refine Finset.sum_nbij' (fun x ↦ x 0) (fun y ↦ ![y, A'.eval y / B'.eval y])
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y _ ↦ rfl) (fun x hx ↦ ?_)
    · rw [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff] at hx
      have hev : B'.eval (x 0) * x 1 - A'.eval (x 0) = 0 := by
        simpa [f', eval_embedX0] using hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hB'0 ↦ ?_⟩
      rw [hB'0, zero_mul, zero_sub, neg_eq_zero] at hev
      obtain ⟨u, v, huv⟩ := hcop
      have h1 := congrArg (Polynomial.eval (x 0)) huv
      simp [hev, hB'0] at h1
    · rw [Finset.mem_filter] at hy
      rw [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff]
      simp [f', eval_embedX0, mul_div_cancel₀ _ hy.2]
    · rw [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff] at hx
      have hev : B'.eval (x 0) * x 1 = A'.eval (x 0) :=
        sub_eq_zero.mp (by simpa [f', eval_embedX0] using hx)
      have hB'0 : B'.eval (x 0) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hev
        obtain ⟨u, v, huv⟩ := hcop
        have h1 := congrArg (Polynomial.eval (x 0)) huv
        simp [hev.symm, h0] at h1
      ext i
      fin_cases i
      · rfl
      · simp [← hev, mul_div_cancel_left₀ _ hB'0]
    · rw [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff] at hx
      have hev : B'.eval (x 0) * x 1 = A'.eval (x 0) :=
        sub_eq_zero.mp (by simpa [f', eval_embedX0] using hx)
      have hB'0 : B'.eval (x 0) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hev
        obtain ⟨u, v, huv⟩ := hcop
        have h1 := congrArg (Polynomial.eval (x 0)) huv
        simp [hev.symm, h0] at h1
      simp [← hev, mul_div_cancel_left₀ _ hB'0]
  -- Step 6: compare `S` with `S'` and invoke `norm_sum_stdAddChar_affineHypersurface_le`.
  have hS_sub : S ⊆ S' := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, fun h0 ↦ hy.2 ?_⟩
    rw [hB_eq, Polynomial.eval_mul, h0, mul_zero]
  have hS_eq : ∑ y ∈ S, (ZMod.stdAddChar (A.eval y / B.eval y) : ℂ) =
      ∑ y ∈ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    have hg_ev : g.eval y ≠ 0 := by
      intro h0
      exact hy.2 (by rw [hB_eq, Polynomial.eval_mul, h0, zero_mul])
    rw [hA_eq, hB_eq, Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hg_ev]
  have hsplit : ∑ y ∈ S', (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) =
      ∑ y ∈ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) +
      ∑ y ∈ S' \ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) :=
    (Finset.sum_sdiff hS_sub).symm.trans (add_comm _ _)
  have hdiff_card : (S' \ S).card ≤ B.natDegree := by
    have hsub_roots : S' \ S ⊆ B.roots.toFinset := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_filter] at hy
      have hBy : B.eval y = 0 := by
        by_contra hne
        exact hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hB]
      exact hBy
    exact (Finset.card_le_card hsub_roots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' B))
  have hdiff_norm :
      ‖∑ y ∈ S' \ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖ ≤ (B.natDegree : ℝ) := by
    calc ‖∑ y ∈ S' \ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖
        ≤ ∑ y ∈ S' \ S, ‖(ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _y ∈ S' \ S, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
      _ = ((S' \ S).card : ℝ) := by simp
      _ ≤ (B.natDegree : ℝ) := by exact_mod_cast hdiff_card
  have hb_ne : ((0 : ZMod p), (1 : ZMod p)) ≠ (0, 0) := by
    intro h
    have h1 : (1 : ZMod p) = 0 := congrArg Prod.snd h
    exact one_ne_zero h1
  have hcurve_bound :
      ‖∑ y ∈ S', (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖ ≤
        2 * (max A.natDegree (B.natDegree + 1) : ℝ) ^ 2 * Real.sqrt p := by
    rw [← hsum_curve]
    refine (MvPolynomial.norm_sum_stdAddChar_affineHypersurface_le
      hf'_pos hb_ne hndvd).trans ?_
    have hdeg_real : (f'.totalDegree : ℝ) ≤ (max A.natDegree (B.natDegree + 1) : ℝ) := by
      exact_mod_cast hf'_deg
    have hsq : (f'.totalDegree : ℝ) ^ 2 ≤ (max A.natDegree (B.natDegree + 1) : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) f'.totalDegree]
    nlinarith [Real.sqrt_nonneg p]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).one_le
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp_ge1
  have htri : ‖∑ y ∈ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖ ≤
      ‖∑ y ∈ S', (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖ +
      ‖∑ y ∈ S' \ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ)‖ := by
    have heq : ∑ y ∈ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) =
        ∑ y ∈ S', (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) -
        ∑ y ∈ S' \ S, (ZMod.stdAddChar (A'.eval y / B'.eval y) : ℂ) :=
      eq_sub_of_add_eq hsplit.symm
    rw [heq]
    exact norm_sub_le _ _
  rw [hS_eq]
  have hBdeg_sqrt : (B.natDegree : ℝ) ≤ (B.natDegree : ℝ) * Real.sqrt p := by
    nlinarith [Nat.cast_nonneg (α := ℝ) B.natDegree]
  nlinarith

end ZMod

/-! ### 3. Spreading-out linear independence of integer polynomials mod `p` -/

namespace Polynomial

/-- **Spreading-Out Linear Independence mod `p`**: if `u : Fin n → ℤ[X]` becomes `ℚ`-linearly
independent upon base change to `ℚ[X]`, then there exists a positive integer `M > 0` such that
`u` remains `(ZMod p)`-linearly independent upon reduction modulo `p` for every prime `p ∤ M`. -/
theorem exists_pos_linearIndependent_zmod_of_linearIndependent_rat {n : ℕ} (u : Fin n → ℤ[X])
    (hu : LinearIndependent ℚ (fun i ↦ (u i).map (Int.castRingHom ℚ))) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ M →
      LinearIndependent (ZMod p) (fun i ↦ (u i).map (Int.castRingHom (ZMod p))) := by
  classical
  let D : ℕ := (Finset.univ.sup fun i : Fin n ↦ (u i).natDegree) + 1
  have hcoeff_zero : ∀ (i : Fin n) (d : ℕ), D ≤ d → (u i).coeff d = 0 := fun i d hd ↦ by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle : (u i).natDegree ≤ Finset.univ.sup fun j : Fin n ↦ (u j).natDegree :=
      Finset.le_sup (f := fun j : Fin n ↦ (u j).natDegree) (Finset.mem_univ i)
    omega
  -- Form the `D × n` coefficient matrix `B` over `ℚ`.
  let B : Matrix (Fin D) (Fin n) ℚ := Matrix.of fun d i ↦ ((u i).coeff d.val : ℚ)
  have hv_lin : LinearIndependent ℚ B.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hu c ?_
    ext d
    rw [Polynomial.coeff_zero]
    have hsum : (∑ i : Fin n, c i • (u i).map (Int.castRingHom ℚ)).coeff d =
        ∑ i : Fin n, c i * ((u i).coeff d : ℚ) := by
      simp [Polynomial.coeff_map, smul_eq_mul]
    rw [hsum]
    by_cases hd : d < D
    · have hrow := congrFun hc ⟨d, hd⟩
      simpa [B, Matrix.col, smul_eq_mul] using hrow
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hcoeff_zero i d (by omega)]
  have hrank : B.rank = n := by
    have hfin_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range B.col)) =
        Set.finrank ℚ (Set.range B.col) := rfl
    rw [← Matrix.finrank_span_range_col, hfin_eq,
      ← linearIndependent_iff_card_eq_finrank_span.mp hv_lin, Fintype.card_fin]
  have hspan_top : Submodule.span ℚ (Set.range B.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, hrank, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨t, ht_sub, ht_span, ht_lin⟩ := exists_linearIndependent ℚ (Set.range B.row)
  have ht_top : Submodule.span ℚ (Set.range (Subtype.val : t → Fin n → ℚ)) = ⊤ := by
    simpa [Subtype.range_coe_subtype] using ht_span.trans hspan_top
  let b : Module.Basis t ℚ (Fin n → ℚ) := Module.Basis.mk ht_lin ht_top.ge
  have hcard_t : Nat.card t = n := by
    have hfin := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at hfin
    exact hfin.symm
  have _ : Finite t := Set.Finite.to_subtype ((Set.finite_range B.row).subset ht_sub)
  let e : Fin n ≃ t := (Finite.equivFinOfCardEq hcard_t).symm
  have hr_ex : ∀ j : Fin n, ∃ d : Fin D, B.row d = (e j).val := fun j ↦ ht_sub (e j).property
  let r : Fin n → Fin D := fun j ↦ (hr_ex j).choose
  have hr_spec : ∀ j : Fin n, B.row (r j) = (e j).val := fun j ↦ (hr_ex j).choose_spec
  -- Extract the `n × n` integer minor `M_int` with nonzero determinant.
  let M_int : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j i ↦ (u i).coeff (r j).val
  let Q : Matrix (Fin n) (Fin n) ℚ := M_int.map (Int.castRingHom ℚ)
  have hQ_row : LinearIndependent ℚ Q.row := by
    have hrow_eq : Q.row = (fun x : t ↦ (x : Fin n → ℚ)) ∘ e := by
      funext j i
      have h := congrFun (hr_spec j) i
      simpa [Q, M_int, B, Matrix.row] using h
    rw [hrow_eq]
    exact ht_lin.comp e e.injective
  have hQ_det : Q.det ≠ 0 := by
    have hsurj : Function.Surjective Q.mulVec := hQ_row.mulVec_surjective
    have hlin_bij : Function.Bijective Q.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let E : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := LinearEquiv.ofBijective Q.mulVecLin hlin_bij
    let Qinv : Matrix (Fin n) (Fin n) ℚ := LinearMap.toMatrix' E.symm.toLinearMap
    have hmul : Qinv * Q = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      change (Qinv * Q).mulVecLin x = (1 : Matrix (Fin n) (Fin n) ℚ).mulVecLin x
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
        Matrix.mulVecLin_one, LinearMap.id_apply]
      exact E.symm_apply_apply x
    have hdet_unit : IsUnit Q.det := Matrix.isUnit_det_of_left_inverse hmul
    exact hdet_unit.ne_zero
  have hdet_int_ne : M_int.det ≠ 0 := by
    intro h0
    apply hQ_det
    have hmap : Q.det = (Int.castRingHom ℚ) M_int.det :=
      ((Int.castRingHom ℚ).map_det M_int).symm
    rw [hmap, h0, map_zero]
  refine ⟨M_int.det.natAbs, Int.natAbs_pos.mpr hdet_int_ne, ?_⟩
  intro p _ hp
  let M_p : Matrix (Fin n) (Fin n) (ZMod p) := M_int.map (Int.castRingHom (ZMod p))
  have hMp_det : M_p.det ≠ 0 := by
    have hmap : M_p.det = (Int.castRingHom (ZMod p)) M_int.det :=
      ((Int.castRingHom (ZMod p)).map_det M_int).symm
    rw [hmap, Int.coe_castRingHom]
    intro h0
    have hdvd_int : (p : ℤ) ∣ M_int.det := (ZMod.intCast_zmod_eq_zero_iff_dvd M_int.det p).mp h0
    exact hp (Int.natCast_dvd.mp hdvd_int)
  have hcols : LinearIndependent (ZMod p) M_p.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hMp_det
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fintype.linearIndependent_iff.mp hcols c ?_
  ext j
  have hcoeff := congrArg (fun P ↦ P.coeff (r j).val) hc
  rw [Polynomial.coeff_zero] at hcoeff
  have hsum : (∑ i : Fin n, c i • (u i).map (Int.castRingHom (ZMod p))).coeff (r j).val =
      ∑ i : Fin n, c i * ((u i).coeff (r j).val : ZMod p) := by
    simp [Polynomial.coeff_map, smul_eq_mul]
  rw [hsum] at hcoeff
  simpa [M_p, M_int, Matrix.col, smul_eq_mul] using hcoeff

end Polynomial

/-! ### 4. Concrete positive and sharpness witnesses -/

namespace ZMod

/-- Positive witness for `ZMod.norm_sum_stdAddChar_polyDiv_le`: for every prime `p`, the pair
`A = 1`, `B = X` in `(ZMod p)[X]` is `(ZMod p)`-linearly independent and satisfies the explicit
rational-function exponential sum bound `≤ 9 * √p`. -/
theorem norm_sum_stdAddChar_polyDiv_one_X_le {p : ℕ} [Fact p.Prime] :
    LinearIndependent (ZMod p) ![(1 : (ZMod p)[X]), Polynomial.X] ∧
    ‖∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ (Polynomial.X : (ZMod p)[X]).eval y ≠ 0),
        (ZMod.stdAddChar ((1 : (ZMod p)[X]).eval y / (Polynomial.X : (ZMod p)[X]).eval y) : ℂ)‖ ≤
      9 * Real.sqrt p := by
  have hlin : LinearIndependent (ZMod p) ![(1 : (ZMod p)[X]), Polynomial.X] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.smul_eq_C_mul, mul_one] at hg
    have hg0 : g 0 = 0 := by
      have h := congrArg (fun P ↦ P.coeff 0) hg
      simpa using h
    have hg1 : g 1 = 0 := by
      have h := congrArg (fun P ↦ P.coeff 1) hg
      simpa using h
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  refine ⟨hlin, ?_⟩
  have hbound := norm_sum_stdAddChar_polyDiv_le (p := p) (A := 1) (B := Polynomial.X)
    Polynomial.X_ne_zero hlin
  have hdeg : (2 * (max (1 : (ZMod p)[X]).natDegree
      ((Polynomial.X : (ZMod p)[X]).natDegree + 1) : ℝ) ^ 2 +
      ((Polynomial.X : (ZMod p)[X]).natDegree : ℝ)) * Real.sqrt p = 9 * Real.sqrt p := by
    simp only [Polynomial.natDegree_one, Polynomial.natDegree_X]
    norm_num
  exact hbound.trans_eq hdeg

/-- Sharpness counterexample for `ZMod.norm_sum_stdAddChar_polyDiv_le`: for `A = B = X` over
`ZMod 101`, linear independence fails (`A = C 1 * B`), the rational-function exponential sum has
norm `100`, and `9 * √101 < 100` violates the bound `(2 * max(1, 2)^2 + 1) * √101`. -/
theorem counterexample_norm_sum_stdAddChar_polyDiv_X_X_mod_101 :
    have : Fact (Nat.Prime 101) := ⟨by decide⟩
    ¬ LinearIndependent (ZMod 101) ![(Polynomial.X : (ZMod 101)[X]), Polynomial.X] ∧
    ‖∑ y ∈ Finset.univ.filter (fun y : ZMod 101 ↦ (Polynomial.X : (ZMod 101)[X]).eval y ≠ 0),
        (ZMod.stdAddChar
          ((Polynomial.X : (ZMod 101)[X]).eval y / (Polynomial.X : (ZMod 101)[X]).eval y) : ℂ)‖ =
      100 ∧
    9 * Real.sqrt 101 < 100 := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hlin
    have hsum : ∑ i : Fin 2, (![1, -1] : Fin 2 → ZMod 101) i •
        (![(Polynomial.X : (ZMod 101)[X]), Polynomial.X] : Fin 2 → (ZMod 101)[X]) i = 0 := by
      rw [Fin.sum_univ_two]
      simp
    have h0 := Fintype.linearIndependent_iff.mp hlin ![1, -1] hsum 0
    simp at h0
  · have hfilt : (Finset.univ.filter fun y : ZMod 101 ↦
        (Polynomial.X : (ZMod 101)[X]).eval y ≠ 0) = Finset.univ.erase (0 : ZMod 101) := by
      ext y
      simp
    rw [hfilt]
    have hcongr : ∑ y ∈ Finset.univ.erase (0 : ZMod 101),
        (ZMod.stdAddChar
          ((Polynomial.X : (ZMod 101)[X]).eval y / (Polynomial.X : (ZMod 101)[X]).eval y) : ℂ) =
        ∑ _y ∈ Finset.univ.erase (0 : ZMod 101), (ZMod.stdAddChar (1 : ZMod 101) : ℂ) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      simp [div_self hy0]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    have hchar : ‖(ZMod.stdAddChar (1 : ZMod 101) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [hchar]
    norm_num
  · have hsq : (9 * Real.sqrt 101) ^ 2 < 100 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 101]

end ZMod
