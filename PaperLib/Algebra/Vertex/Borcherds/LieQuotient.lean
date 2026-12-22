module

public import PaperLib.Algebra.Vertex.Morphism.Subalgebra
public import Mathlib.Algebra.Polynomial.Derivation

import PaperLib.Algebra.Vertex.Borcherds.Basic
import TauCeti.Data.Nat.Choose.Sum

/-!
# Skew-Symmetry, $0$-Mode Derivations, and the Canonical Lie Algebra $V / \mathrm{im}\,T$

Skew-symmetry and Lie-algebraic structure of formal vertex algebras (`TauCeti.FormalVertexAxioms`),
building on `PaperLib.Algebra.Vertex.Borcherds.Basic`:

1. **Skew-symmetry**: Pointwise finite support of the skew-symmetry sum over any commutative ring
   `R`, and over a $\mathbb{Q}$-algebra `R`, Borcherds' skew-symmetry identity
   $a_{(n)} b = \sum_{j \ge 0} (-1)^{n+j+1} (j!)^{-1} T^j (b_{(n+j)} a)$ in both finite-cutoff and
   `finsum` forms.
2. **$0$-mode derivations and the Lie algebra `LieQuotient`**: Vanishing of $(T a)_{(0)}$,
   commutation of $T$ with $a_{(0)}$, the $0$-mode Leibniz rule
   $a_{(0)}(b_{(n)} c) = (a_{(0)} b)_{(n)} c + b_{(n)}(a_{(0)} c)$, the canonical quotient carrier
   `TauCeti.FormalVertexAxioms.LieQuotient` ($V / \mathrm{im}\,T$) with its `LieRing` and
   `LieAlgebra R` instances over $\mathbb{Q}$-algebras, and the adjoint Lie homomorphism
   `TauCeti.FormalVertexAxioms.lieQuotientAdjoint`.
3. **Non-vacuity and polynomial differential separation witnesses**: Explicit identification of the
   `LieQuotient` of $(\mathbb{Q}[X], 0)$ with $\mathbb{Q}[X]$, subsingleton witness on
   $(\mathbb{Q}[X], \mathrm{d}/\mathrm{d}X)$, and active central associativity witness.

## Main declarations

- `TauCeti.FormalVertexAxioms.finite_support_translation_pow_ncoeff`,
  `TauCeti.FormalVertexAxioms.finite_support_skewSymmetry`,
  `TauCeti.FormalVertexAxioms.ncoeff_apply_eq_sum_translation_pow`,
  `TauCeti.FormalVertexAxioms.ncoeff_apply_eq_finsum_translation_pow`.
- `TauCeti.FormalVertexAxioms.ncoeff_zero_field_translation`,
  `TauCeti.FormalVertexAxioms.translation_ncoeff_zero_apply`,
  `TauCeti.FormalVertexAxioms.lie_ncoeff_zero`,
  `TauCeti.FormalVertexAxioms.ncoeff_zero_ncoeff_apply`.
- `TauCeti.FormalVertexAxioms.LieQuotient`,
  `TauCeti.FormalVertexAxioms.lieQuotientEquiv`,
  `TauCeti.FormalVertexAxioms.lieQuotientMk`,
  `TauCeti.FormalVertexAxioms.lieQuotientBracketLinear`,
  `TauCeti.FormalVertexAxioms.lie_lieQuotientMk`,
  `TauCeti.FormalVertexAxioms.lieQuotientAdjoint`,
  `TauCeti.FormalVertexAxioms.lie_eq_zero_derivation_formalVertexAxioms`,
  `TauCeti.FormalVertexAxioms.lieQuotientZeroDerivationEquiv`,
  `TauCeti.FormalVertexAxioms.nontrivial_lieQuotient_zero_derivation_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.subsingleton_lieQuotient_derivative_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.center_assoc_witness_derivative_polynomial_rat`.

## References

* Zhe Wang, *Quantum Dispersionless KdV Hierarchy Revisited*, arXiv:2410.16747 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset VertexOperator
open scoped VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.FormalVertexAxioms

/-! ### Internal rational-factorial helpers -/

section InternalHelpers

private lemma eq_inv_factorial_smul_of_factorial_nsmul_eq (R : Type*) {V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Algebra ℚ R] {r : ℕ} {x y : V} (h : r.factorial • x = y) :
    x = algebraMap ℚ R (r.factorial : ℚ)⁻¹ • y := by
  rw [← h, ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul,
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr r.factorial_ne_zero), map_one, one_smul]

private lemma eq_of_factorial_nsmul_eq (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Algebra ℚ R] {r : ℕ} {x y : V} (h : r.factorial • x = r.factorial • y) :
    x = y := by
  rw [eq_inv_factorial_smul_of_factorial_nsmul_eq R h,
    ← eq_inv_factorial_smul_of_factorial_nsmul_eq R (rfl : r.factorial • y = r.factorial • y)]

end InternalHelpers

/-! ### 1. Skew-symmetry -/

section SkewSymmetry
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Pointwise finite support of $T^j (b_{(n+j)} a)$ as $j$ ranges over $\mathbb{N}$. -/
theorem finite_support_translation_pow_ncoeff (A : FormalVertexAxioms R V) (a b : V) (n : ℤ) :
    (Function.support fun j : ℕ ↦ (A.translation ^ j) (((A.field b)[[n + j]]) a)).Finite := by
  obtain ⟨N, hN⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero a
  refine (finite_toSet (range (N + n.natAbs))).subset fun j hj ↦ ?_
  rw [mem_coe, mem_range]; by_contra! hge
  exact hj (by dsimp only; rw [hN _ (by omega), map_zero])

/-- Pointwise finite support of the skew-symmetry summand
$(-1)^{n+j+1} (j!)^{-1} T^j (b_{(n+j)} a)$ over a $\mathbb{Q}$-algebra `R`. -/
theorem finite_support_skewSymmetry [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (a b : V) (n : ℤ) :
    (Function.support fun j : ℕ ↦
      ((n + j + 1).negOnePow : ℤ) • algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
        (A.translation ^ j) (((A.field b)[[n + j]]) a)).Finite :=
  (A.finite_support_translation_pow_ncoeff a b n).subset fun _ hj h0 ↦
    hj (by dsimp only at h0 ⊢; rw [h0, smul_zero, smul_zero])

private lemma ncoeff_apply_translation_pow (A : FormalVertexAxioms R V) (b x : V)
    (s : ℕ) (q : ℤ) :
    ((A.field b)[[q]]) ((A.translation ^ s) x) =
      ∑ jv ∈ HasAntidiagonal.antidiagonal s, (s.choose jv.1 * jv.2.factorial) •
        Ring.choose q jv.2 • (A.translation ^ jv.1) (((A.field b)[[q - jv.2]]) x) := by
  induction s generalizing q with
  | zero => simp [HasAntidiagonal.antidiagonal_zero]
  | succ s ih =>
    have hstep : ((A.field b)[[q]]) ((A.translation ^ (s + 1)) x) =
        A.translation (((A.field b)[[q]]) ((A.translation ^ s) x)) +
          q • ((A.field b)[[q - 1]]) ((A.translation ^ s) x) := by
      have hcov := A.translation_ncoeff_apply b ((A.translation ^ s) x) q
      rw [A.ncoeff_field_translation, LinearMap.smul_apply, neg_smul] at hcov
      rw [pow_succ', mul_apply_eq_comp]; exact eq_add_of_sub_eq' (by rw [hcov]; abel)
    rw [hstep, ih q, ih (q - 1), map_sum, smul_sum]
    let term (j v : ℕ) : V :=
      v.factorial • Ring.choose q v • (A.translation ^ j) (((A.field b)[[q - v]]) x)
    have h1 : ∑ jv ∈ HasAntidiagonal.antidiagonal s, A.translation
          ((s.choose jv.1 * jv.2.factorial) • Ring.choose q jv.2 •
            (A.translation ^ jv.1) (((A.field b)[[q - jv.2]]) x)) =
        ∑ jv ∈ HasAntidiagonal.antidiagonal s, s.choose jv.2 • term (jv.1 + 1) jv.2 :=
      sum_congr rfl fun jv hjv ↦ by
        rw [Nat.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.mp hjv).symm,
          map_nsmul, map_zsmul, mul_nsmul', ← mul_apply_eq_comp, ← pow_succ']
    have h2 : ∑ jv ∈ HasAntidiagonal.antidiagonal s, q •
          ((s.choose jv.1 * jv.2.factorial) • Ring.choose (q - 1) jv.2 •
            (A.translation ^ jv.1) (((A.field b)[[q - 1 - jv.2]]) x)) =
        ∑ jv ∈ HasAntidiagonal.antidiagonal s, s.choose jv.1 • term jv.1 (jv.2 + 1) :=
      sum_congr rfl fun jv _ ↦ by
        dsimp only [term]
        rw [mul_nsmul', smul_comm q (s.choose jv.1)]
        congr 1
        have hmul : q * Ring.choose (q - 1) jv.2 =
            ((jv.2 + 1 : ℕ) : ℤ) * Ring.choose q (jv.2 + 1) := by
          simpa [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul]
            using (Ring.choose_smul_choose q (Nat.succ_pos jv.2)).symm
        rw [← natCast_zsmul (G := V) _ (jv.2.factorial),
          ← natCast_zsmul (G := V) _ ((jv.2 + 1).factorial), smul_smul, smul_smul, smul_smul,
          show q * ↑jv.2.factorial * Ring.choose (q - 1) jv.2 =
            ↑jv.2.factorial * (q * Ring.choose (q - 1) jv.2) by ring,
          hmul, Nat.factorial_succ,
          show q - 1 - (jv.2 : ℤ) = q - ↑(jv.2 + 1) by omega]
        congr 1; push_cast; ring
    rw [h1, h2, add_comm, ← sum_antidiagonal_choose_succ_nsmul term s]
    exact sum_congr rfl fun _ _ ↦ (mul_nsmul' _ _ _).symm

private lemma ncoeff_apply_inv_factorial_translation_pow [Algebra ℚ R]
    (A : FormalVertexAxioms R V) (b x : V) (s : ℕ) (q : ℤ) :
    ((A.field b)[[q]]) (algebraMap ℚ R (s.factorial : ℚ)⁻¹ • (A.translation ^ s) x) =
      ∑ jv ∈ HasAntidiagonal.antidiagonal s, Ring.choose q jv.2 •
        algebraMap ℚ R (jv.1.factorial : ℚ)⁻¹ •
          (A.translation ^ jv.1) (((A.field b)[[q - jv.2]]) x) := by
  rw [map_smul, A.ncoeff_apply_translation_pow b x s q, smul_sum]
  refine sum_congr rfl fun jv hjv ↦ ?_
  have hfact : s.choose jv.1 * jv.1.factorial * jv.2.factorial = s.factorial := by
    rw [← HasAntidiagonal.mem_antidiagonal.mp hjv, Nat.choose_symm_add,
      Nat.add_choose_mul_factorial_mul_factorial]
  have hrat :
      algebraMap ℚ R (s.factorial : ℚ)⁻¹ * ((s.choose jv.1 * jv.2.factorial : ℕ) : R) =
      algebraMap ℚ R (jv.1.factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1
    have hs0 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hj0 : (jv.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr jv.1.factorial_ne_zero
    apply mul_right_cancel₀ hj0
    rw [inv_mul_cancel₀ hj0, mul_assoc, ← Nat.cast_mul,
      show s.choose jv.1 * jv.2.factorial * jv.1.factorial =
        s.choose jv.1 * jv.1.factorial * jv.2.factorial by ring,
      hfact, inv_mul_cancel₀ hs0]
  rw [← Nat.cast_smul_eq_nsmul R (s.choose jv.1 * jv.2.factorial),
    smul_comm _ (Ring.choose q jv.2), smul_comm _ (Ring.choose q jv.2), smul_smul, hrat]

private lemma sum_range_choose_neg_one_pow_choose (N : ℕ) (w : ℤ) (hw : w < (N : ℤ)) :
    (∑ p ∈ range (N + 1),
      if w + 1 ≤ (p : ℤ) then
        (N.choose p : ℤ) * (-1 : ℤ) ^ p * Ring.choose ((p : ℤ) - 1) ((p : ℤ) - w - 1).toNat
      else 0) = ((w + 1).negOnePow : ℤ) := by
  let K : ℕ := ((N : ℤ) - w - 1).toNat
  have hK : (K : ℤ) = (N : ℤ) - w - 1 := Int.toNat_of_nonneg (by omega)
  have hvand := Ring.add_choose_eq K (Commute.all (N : ℤ) (-(w + 1)))
  rw [show (N : ℤ) + -(w + 1) = (K : ℤ) by omega, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one] at hvand
  have hbij : (∑ p ∈ (range (N + 1)).filter (fun p : ℕ ↦ w + 1 ≤ (p : ℤ)),
        (N.choose p : ℤ) * (-1 : ℤ) ^ p *
          Ring.choose ((p : ℤ) - 1) ((p : ℤ) - w - 1).toNat) =
      ∑ uv ∈ (HasAntidiagonal.antidiagonal K).filter (fun uv : ℕ × ℕ ↦ uv.1 ≤ N),
        ((w + 1).negOnePow : ℤ) * (Ring.choose (N : ℤ) uv.1 * Ring.choose (-(w + 1)) uv.2) := by
    refine sum_bij' (fun p _ ↦ (N - p, ((p : ℤ) - w - 1).toNat)) (fun uv _ ↦ N - uv.1)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [mem_filter, mem_range] at hp
      rw [mem_filter, HasAntidiagonal.mem_antidiagonal]; exact ⟨by omega, by omega⟩
    · intro uv huv; rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at huv
      rw [mem_filter, mem_range]; exact ⟨by omega, by omega⟩
    · intro p hp; rw [mem_filter, mem_range] at hp; omega
    · intro uv huv; rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at huv
      exact Prod.ext (by omega) (by omega)
    · intro p hp; rw [mem_filter, mem_range] at hp
      let v : ℕ := ((p : ℤ) - w - 1).toNat
      have hv : (v : ℤ) = (p : ℤ) - w - 1 := Int.toNat_of_nonneg (by omega)
      have hp_eq : (p : ℤ) = w + 1 + v := by omega
      have hsign : ((w + 1).negOnePow : ℤ) * (-1 : ℤ) ^ v = (-1 : ℤ) ^ p := by
        rw [← Int.coe_negOnePow_natCast v, ← Units.val_mul, ← Int.negOnePow_add, ← hp_eq,
          Int.coe_negOnePow_natCast]
      rw [Ring.choose_natCast, Nat.choose_symm (Nat.lt_succ_iff.mp hp.1), Ring.choose_neg,
        Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
        show w + 1 + (v : ℤ) - 1 = (p : ℤ) - 1 by omega]
      change (N.choose p : ℤ) * (-1 : ℤ) ^ p * Ring.choose ((p : ℤ) - 1) v =
        ((w + 1).negOnePow : ℤ) *
          ((N.choose p : ℤ) * ((-1 : ℤ) ^ v * Ring.choose ((p : ℤ) - 1) v))
      linear_combination -(N.choose p : ℤ) * Ring.choose ((p : ℤ) - 1) v * hsign
  have hfilter_antidiag :
      (∑ uv ∈ (HasAntidiagonal.antidiagonal K).filter (fun uv : ℕ × ℕ ↦ uv.1 ≤ N),
        ((w + 1).negOnePow : ℤ) * (Ring.choose (N : ℤ) uv.1 * Ring.choose (-(w + 1)) uv.2)) =
      ∑ uv ∈ HasAntidiagonal.antidiagonal K,
        ((w + 1).negOnePow : ℤ) * (Ring.choose (N : ℤ) uv.1 * Ring.choose (-(w + 1)) uv.2) := by
    refine sum_subset (filter_subset _ _) fun uv huv hnot ↦ ?_
    rw [mem_filter] at hnot
    have hgt : N < uv.1 := not_le.mp (fun hle ↦ hnot ⟨huv, hle⟩)
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, mul_zero]
  rw [← sum_filter, hbij, hfilter_antidiag, ← mul_sum, ← hvand, mul_one]

/-- **Skew-symmetry (finite-cutoff form)**: over a $\mathbb{Q}$-algebra `R`, if
$b_{(n+j)} a = 0$ for all $j \ge M$, then
$a_{(n)} b = \sum_{j = 0}^{M - 1} (-1)^{n+j+1} (j!)^{-1} T^j (b_{(n+j)} a)$. -/
theorem ncoeff_apply_eq_sum_translation_pow [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (a b : V) (n : ℤ) {M : ℕ} (hM : ∀ j : ℕ, M ≤ j → ((A.field b)[[n + j]]) a = 0) :
    ((A.field a)[[n]]) b =
      ∑ j ∈ range M, ((n + j + 1).negOnePow : ℤ) •
        algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
        (A.translation ^ j) (((A.field b)[[n + j]]) a) := by
  obtain ⟨N₁, hN₁⟩ := A.exists_isLocalOfOrder a b
  obtain ⟨N₂, hN₂⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero a
  let N := max N₁ (N₂ + 1)
  have hloc : (A.field a).IsLocalOfOrder (A.field b) N := hN₁.mono (le_max_left _ _)
  have htrunc (w : ℤ) (hw : (N : ℤ) ≤ w) : ((A.field b)[[w]]) a = 0 := hN₂ w (by omega)
  let M' := max M (N + n.natAbs + 1)
  have hloc_vac := LinearMap.congr_fun (isLocalOfOrder_iff.mp hloc (n - N) (-1)) A.vacuum
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, LinearMap.zero_apply, smul_sub, sum_sub_distrib] at hloc_vac
  rw [sum_eq_single (N, 0) (fun ij hij hne ↦ by
      have hj : ij.2 ≠ 0 := fun hj ↦
        hne (Prod.ext (by have := HasAntidiagonal.mem_antidiagonal.mp hij; omega) hj)
      rw [A.ncoeff_field_apply_vacuum_of_nonneg b _ (by omega), map_zero, smul_zero, smul_zero])
    (fun h0 ↦ absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero N)) h0),
    sub_eq_zero] at hloc_vac
  simp only [Nat.choose_self, pow_zero, one_smul, show n - (N : ℤ) + (N : ℤ) = n by omega,
    Nat.cast_zero, add_zero, A.ncoeff_neg_one_field_apply_vacuum] at hloc_vac
  rw [← Nat.sum_antidiagonal_swap] at hloc_vac
  simp only [Prod.fst_swap, Prod.snd_swap] at hloc_vac
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun p u ↦ N.choose u • (-1 : ℤ) ^ p •
    ((A.field b)[[-1 + p]]) (((A.field a)[[n - N + u]]) A.vacuum))] at hloc_vac
  have hp_expand (p : ℕ) (hp : p ∈ range (N + 1)) :
      N.choose (N - p) • (-1 : ℤ) ^ p •
          ((A.field b)[[-1 + p]]) (((A.field a)[[n - N + ↑(N - p)]]) A.vacuum) =
        ∑ j ∈ range M',
          (if n + (j : ℤ) + 1 ≤ p then
            (N.choose p : ℤ) * (-1 : ℤ) ^ p *
              Ring.choose ((p : ℤ) - 1) ((p : ℤ) - (n + j) - 1).toNat
          else 0) • (algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
            (A.translation ^ j) (((A.field b)[[n + j]]) a)) := by
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [Nat.choose_symm hpN, show (-1 : ℤ) + p = (p : ℤ) - 1 by omega,
      show n - (N : ℤ) + ↑(N - p) = n - p by omega]
    by_cases hnp : (p : ℤ) ≤ n
    · rw [A.ncoeff_field_apply_vacuum_of_nonneg a (n - p) (by omega), map_zero, smul_zero,
        smul_zero]
      symm; refine sum_eq_zero fun j _ ↦ ?_
      have hneg : ¬ (n + (j : ℤ) + 1 ≤ p) := by omega
      simp only [hneg, ite_false, zero_smul]
    · push Not at hnp
      let s : ℕ := ((p : ℤ) - n - 1).toNat
      have hvac : ((A.field a)[[n - p]]) A.vacuum =
          algebraMap ℚ R (s.factorial : ℚ)⁻¹ • (A.translation ^ s) a := by
        rw [show n - (p : ℤ) = -(s : ℤ) - 1 by omega]
        exact eq_inv_factorial_smul_of_factorial_nsmul_eq R
          (A.factorial_smul_ncoeff_field_apply_vacuum a s)
      have hsub_M' :
          (∑ j ∈ range (s + 1),
              (if n + (j : ℤ) + 1 ≤ p then (N.choose p : ℤ) * (-1 : ℤ) ^ p *
                Ring.choose ((p : ℤ) - 1) ((p : ℤ) - (n + j) - 1).toNat else 0) •
              (algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
                (A.translation ^ j) (((A.field b)[[n + j]]) a))) =
            ∑ j ∈ range M',
              (if n + (j : ℤ) + 1 ≤ p then (N.choose p : ℤ) * (-1 : ℤ) ^ p *
                Ring.choose ((p : ℤ) - 1) ((p : ℤ) - (n + j) - 1).toNat else 0) •
              (algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
                (A.translation ^ j) (((A.field b)[[n + j]]) a)) :=
        sum_subset (range_mono (by omega : s + 1 ≤ M')) fun j _ hj ↦ by
          rw [mem_range, not_lt] at hj
          have hneg : ¬ (n + (j : ℤ) + 1 ≤ p) := by omega
          simp only [hneg, ite_false, zero_smul]
      rw [hvac, A.ncoeff_apply_inv_factorial_translation_pow b a s ((p : ℤ) - 1),
        Nat.sum_antidiagonal_eq_sum_range_succ (fun j v ↦ Ring.choose ((p : ℤ) - 1) v •
          algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
            (A.translation ^ j) (((A.field b)[[(p : ℤ) - 1 - v]]) a)),
        smul_sum, smul_sum, ← hsub_M', Nat.succ_eq_add_one]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpos : n + (j : ℤ) + 1 ≤ p := by omega
      simp only [hpos, ite_true]
      rw [show ((p : ℤ) - (n + j) - 1).toNat = s - j by omega,
        show (p : ℤ) - 1 - ↑(s - j) = n + j by omega,
        ← natCast_zsmul (G := V) _ (N.choose p), smul_smul, smul_smul]
  rw [hloc_vac, sum_congr rfl hp_expand, sum_comm]
  have hM'_eq : (∑ j ∈ range M', ∑ p ∈ range (N + 1),
        (if n + (j : ℤ) + 1 ≤ p then (N.choose p : ℤ) * (-1 : ℤ) ^ p *
            Ring.choose ((p : ℤ) - 1) ((p : ℤ) - (n + j) - 1).toNat else 0) •
          (algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
            (A.translation ^ j) (((A.field b)[[n + j]]) a))) =
      ∑ j ∈ range M', ((n + j + 1).negOnePow : ℤ) •
        algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
        (A.translation ^ j) (((A.field b)[[n + j]]) a) := by
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hjN : (N : ℤ) ≤ n + j
    · rw [htrunc (n + j) hjN, map_zero, smul_zero, smul_zero, sum_eq_zero fun _ _ ↦ smul_zero _]
    · push Not at hjN
      rw [← sum_smul, sum_range_choose_neg_one_pow_choose N (n + j) hjN]
  rw [hM'_eq]; symm
  exact sum_subset (range_mono (le_max_left M _)) fun j _ hj ↦ by
    rw [mem_range, not_lt] at hj; rw [hM j hj, map_zero, smul_zero, smul_zero]

/-- **Skew-symmetry**: over a $\mathbb{Q}$-algebra `R`, for all $a, b \in V$ and every
$n \in \mathbb{Z}$,
$a_{(n)} b = \sum_{j \ge 0} (-1)^{n+j+1} (j!)^{-1} T^j (b_{(n+j)} a)$. -/
theorem ncoeff_apply_eq_finsum_translation_pow [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (a b : V) (n : ℤ) :
    ((A.field a)[[n]]) b =
      ∑ᶠ j : ℕ, ((n + j + 1).negOnePow : ℤ) •
        algebraMap ℚ R (j.factorial : ℚ)⁻¹ •
        (A.translation ^ j) (((A.field b)[[n + j]]) a) := by
  obtain ⟨N, hN⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero a
  let M := N + n.natAbs
  have hM : ∀ j : ℕ, M ≤ j → ((A.field b)[[n + j]]) a = 0 := fun _ hj ↦ hN _ (by omega)
  rw [A.ncoeff_apply_eq_sum_translation_pow a b n hM,
    finsum_eq_sum_of_support_subset _ (s := range M) fun j hj ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hj (by dsimp only; rw [hM j hge, map_zero, smul_zero, smul_zero])]

end SkewSymmetry

/-! ### 2. $0$-mode derivations and the Lie algebra `LieQuotient` -/

section ZeroModeAndLieQuotient
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Over any commutative ring `R`, the `0`-mode of every translated state $T a$ vanishes:
$(T a)_{(0)} = 0$. -/
theorem ncoeff_zero_field_translation (A : FormalVertexAxioms R V) (a : V) :
    (A.field (A.translation a))[[0]] = 0 := by
  rw [A.ncoeff_field_translation, neg_zero, zero_smul]

/-- Over any commutative ring `R`, `A.translation` commutes with every `0`-mode:
$T(a_{(0)} b) = a_{(0)}(T b)$. -/
theorem translation_ncoeff_zero_apply (A : FormalVertexAxioms R V) (a b : V) :
    A.translation (((A.field a)[[0]]) b) = ((A.field a)[[0]]) (A.translation b) := by
  rw [A.translation_ncoeff_apply, A.ncoeff_zero_field_translation, LinearMap.zero_apply, zero_add]

/-- Over a $\mathbb{Q}$-algebra `R`, $[a_{(0)}, b_{(n)}] = (a_{(0)} b)_{(n)}$ for all
$n \in \mathbb{Z}$. -/
theorem lie_ncoeff_zero [Algebra ℚ R] (A : FormalVertexAxioms R V) (a b : V) (n : ℤ) :
    ⁅(A.field a)[[0]], (A.field b)[[n]]⁆ = (A.field (((A.field a)[[0]]) b))[[n]] := by
  simpa using A.lie_ncoeff_natCast a b 0 n

/-- **$0$-Mode Leibniz Rule**: over a $\mathbb{Q}$-algebra `R`, every `0`-mode $a_{(0)}$ acts as a
derivation of every $n$-th product:
$a_{(0)}(b_{(n)} c) = (a_{(0)} b)_{(n)} c + b_{(n)}(a_{(0)} c)$. -/
theorem ncoeff_zero_ncoeff_apply [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (a b c : V) (n : ℤ) :
    ((A.field a)[[0]]) (((A.field b)[[n]]) c) =
      ((A.field (((A.field a)[[0]]) b))[[n]]) c + ((A.field b)[[n]]) (((A.field a)[[0]]) c) := by
  have h := LinearMap.congr_fun (A.lie_ncoeff_zero a b n) c
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_eq_iff_eq_add] at h

/-- The canonical quotient $R$-module $V / \mathrm{im}\,T$ of a formal vertex algebra `A`, wrapped
as a dedicated carrier so its `0`-mode `LieRing` and `LieAlgebra R` instances are non-orphan. -/
@[ext]
structure LieQuotient (A : FormalVertexAxioms R V) where
  /-- The underlying quotient class in `V ⧸ LinearMap.range A.translation`. -/
  val : V ⧸ LinearMap.range A.translation

/-- Zero element of `A.LieQuotient`. -/
instance instZeroLieQuotient (A : FormalVertexAxioms R V) : Zero A.LieQuotient := ⟨⟨0⟩⟩

/-- Addition on `A.LieQuotient`. -/
instance instAddLieQuotient (A : FormalVertexAxioms R V) : Add A.LieQuotient :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `A.LieQuotient`. -/
instance instNegLieQuotient (A : FormalVertexAxioms R V) : Neg A.LieQuotient :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `A.LieQuotient`. -/
instance instSubLieQuotient (A : FormalVertexAxioms R V) : Sub A.LieQuotient :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication by `R` on `A.LieQuotient`. -/
instance instSMulLieQuotient (A : FormalVertexAxioms R V) : SMul R A.LieQuotient :=
  ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Additive commutative group structure on `A.LieQuotient`. -/
instance instAddCommGroupLieQuotient (A : FormalVertexAxioms R V) :
    AddCommGroup A.LieQuotient where
  add_assoc x y z := LieQuotient.ext (add_assoc x.val y.val z.val)
  zero_add x := LieQuotient.ext (zero_add x.val)
  add_zero x := LieQuotient.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := LieQuotient.ext (zero_nsmul x.val)
  nsmul_succ n x := LieQuotient.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := LieQuotient.ext (zero_zsmul x.val)
  zsmul_succ' n x := LieQuotient.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := LieQuotient.ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg x y := LieQuotient.ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := LieQuotient.ext (neg_add_cancel x.val)
  add_comm x y := LieQuotient.ext (add_comm x.val y.val)

/-- `R`-module structure on `A.LieQuotient`. -/
instance instModuleLieQuotient (A : FormalVertexAxioms R V) : Module R A.LieQuotient where
  one_smul x := LieQuotient.ext (one_smul R x.val)
  mul_smul r s x := LieQuotient.ext (mul_smul r s x.val)
  smul_zero r := LieQuotient.ext (smul_zero r)
  smul_add r x y := LieQuotient.ext (smul_add r x.val y.val)
  add_smul r s x := LieQuotient.ext (add_smul r s x.val)
  zero_smul x := LieQuotient.ext (zero_smul R x.val)

/-- The canonical $R$-linear equivalence identifying `A.LieQuotient` with
`V ⧸ LinearMap.range A.translation`. -/
def lieQuotientEquiv (A : FormalVertexAxioms R V) :
    A.LieQuotient ≃ₗ[R] V ⧸ LinearMap.range A.translation where
  toFun := LieQuotient.val
  invFun := LieQuotient.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `A.lieQuotientEquiv` returns the underlying quotient class `x.val`. -/
@[simp, grind =]
theorem lieQuotientEquiv_apply (A : FormalVertexAxioms R V) (x : A.LieQuotient) :
    A.lieQuotientEquiv x = x.val := by rfl

/-- Applying `A.lieQuotientEquiv.symm` wraps a quotient class in `LieQuotient`. -/
@[simp, grind =]
theorem lieQuotientEquiv_symm_apply (A : FormalVertexAxioms R V)
    (x : V ⧸ LinearMap.range A.translation) : A.lieQuotientEquiv.symm x = ⟨x⟩ := by rfl

/-- The canonical $R$-linear quotient projection $V \to A.\mathrm{LieQuotient}$. -/
def lieQuotientMk (A : FormalVertexAxioms R V) : V →ₗ[R] A.LieQuotient :=
  A.lieQuotientEquiv.symm.toLinearMap ∘ₗ (LinearMap.range A.translation).mkQ

/-- Unfolding lemma expressing `A.lieQuotientMk a` as the wrapped quotient class
`⟨Submodule.Quotient.mk a⟩`. -/
theorem lieQuotientMk_def (A : FormalVertexAxioms R V) (a : V) :
    A.lieQuotientMk a = ⟨Submodule.Quotient.mk a⟩ := by rfl

/-- The underlying quotient class of `A.lieQuotientMk a` is `Submodule.Quotient.mk a`. -/
@[simp, grind =]
theorem val_lieQuotientMk (A : FormalVertexAxioms R V) (a : V) :
    (A.lieQuotientMk a).val = Submodule.Quotient.mk a := by rfl

/-- The quotient projection `A.lieQuotientMk` onto `A.LieQuotient` is surjective. -/
theorem lieQuotientMk_surjective (A : FormalVertexAxioms R V) :
    Function.Surjective A.lieQuotientMk :=
  A.lieQuotientEquiv.symm.surjective.comp (Submodule.mkQ_surjective (LinearMap.range A.translation))

/-- The kernel of `A.lieQuotientMk` is `LinearMap.range A.translation`. -/
@[simp]
theorem ker_lieQuotientMk (A : FormalVertexAxioms R V) :
    LinearMap.ker A.lieQuotientMk = LinearMap.range A.translation := by
  ext a
  rw [LinearMap.mem_ker, LieQuotient.ext_iff, val_lieQuotientMk]
  exact Submodule.Quotient.mk_eq_zero _

/-- `A.lieQuotientMk a = 0` if and only if `a` lies in `LinearMap.range A.translation`. -/
@[simp, grind =]
theorem lieQuotientMk_eq_zero_iff (A : FormalVertexAxioms R V) {a : V} :
    A.lieQuotientMk a = 0 ↔ a ∈ LinearMap.range A.translation := by
  rw [← LinearMap.mem_ker, A.ker_lieQuotientMk]

/-- Every translated state `A.translation a` maps to `0` in `A.LieQuotient`. -/
@[simp, grind =]
theorem lieQuotientMk_translation (A : FormalVertexAxioms R V) (a : V) :
    A.lieQuotientMk (A.translation a) = 0 :=
  A.lieQuotientMk_eq_zero_iff.mpr ⟨a, rfl⟩

private def lieQuotientBracketRight (A : FormalVertexAxioms R V) (a : V) :
    A.LieQuotient →ₗ[R] A.LieQuotient :=
  ((LinearMap.range A.translation).liftQ (A.lieQuotientMk ∘ₗ (A.field a)[[0]]) <| by
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← A.translation_ncoeff_zero_apply,
      A.lieQuotientMk_translation]) ∘ₗ A.lieQuotientEquiv.toLinearMap

private lemma lieQuotientBracketRight_mk (A : FormalVertexAxioms R V) (a b : V) :
    lieQuotientBracketRight A a (A.lieQuotientMk b) = A.lieQuotientMk (((A.field a)[[0]]) b) :=
  by rfl

/-- The `R`-bilinear `0`-mode bracket on `A.LieQuotient` over any commutative ring `R`, sending
`A.lieQuotientMk a` and `A.lieQuotientMk b` to `A.lieQuotientMk (((A.field a)[[0]]) b)`. -/
def lieQuotientBracketLinear (A : FormalVertexAxioms R V) :
    A.LieQuotient →ₗ[R] A.LieQuotient →ₗ[R] A.LieQuotient :=
  ((LinearMap.range A.translation).liftQ
    { toFun := lieQuotientBracketRight A
      map_add' := fun a₁ a₂ ↦ by
        ext x; obtain ⟨b, rfl⟩ := A.lieQuotientMk_surjective x
        simp [lieQuotientBracketRight_mk]
      map_smul' := fun r a ↦ by
        ext x; obtain ⟨b, rfl⟩ := A.lieQuotientMk_surjective x
        simp [lieQuotientBracketRight_mk] } <| by
    rintro _ ⟨a, rfl⟩; rw [LinearMap.mem_ker]; ext x
    obtain ⟨b, rfl⟩ := A.lieQuotientMk_surjective x; simp [lieQuotientBracketRight_mk]) ∘ₗ
    A.lieQuotientEquiv.toLinearMap

/-- Evaluation of `A.lieQuotientBracketLinear` on coset representatives `A.lieQuotientMk a` and
`A.lieQuotientMk b`. -/
@[simp, grind =]
theorem lieQuotientBracketLinear_mk (A : FormalVertexAxioms R V) (a b : V) :
    A.lieQuotientBracketLinear (A.lieQuotientMk a) (A.lieQuotientMk b) =
      A.lieQuotientMk (((A.field a)[[0]]) b) := by rfl

/-- Well-defined `0`-mode bracket $[a + \mathrm{im}\,T,\, b + \mathrm{im}\,T] =
a_{(0)} b + \mathrm{im}\,T$ on `A.LieQuotient` over any commutative ring `R`. -/
instance instBracketLieQuotient (A : FormalVertexAxioms R V) :
    Bracket A.LieQuotient A.LieQuotient where
  bracket x y := A.lieQuotientBracketLinear x y

private lemma bracket_lieQuotient_eq (A : FormalVertexAxioms R V) (x y : A.LieQuotient) :
    ⁅x, y⁆ = A.lieQuotientBracketLinear x y := by rfl

/-- The bracket of `A.lieQuotientMk a` and `A.lieQuotientMk b` in `A.LieQuotient` is
`A.lieQuotientMk (((A.field a)[[0]]) b)`. -/
@[simp, grind =]
theorem lie_lieQuotientMk (A : FormalVertexAxioms R V) (a b : V) :
    ⁅A.lieQuotientMk a, A.lieQuotientMk b⁆ = A.lieQuotientMk (((A.field a)[[0]]) b) := by rfl

/-- Over a $\mathbb{Q}$-algebra `R`, `A.LieQuotient` is a Lie ring under the `0`-mode bracket. -/
instance instLieRingLieQuotient [Algebra ℚ R] (A : FormalVertexAxioms R V) :
    LieRing A.LieQuotient where
  add_lie x y z := by simp only [bracket_lieQuotient_eq, map_add, LinearMap.add_apply]
  lie_add x y z := by simp only [bracket_lieQuotient_eq, map_add]
  lie_self x := by
    obtain ⟨a, rfl⟩ := A.lieQuotientMk_surjective x; rw [A.lie_lieQuotientMk]
    obtain ⟨M, hM⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero a
    have hskew := congrArg A.lieQuotientMk
      (A.ncoeff_apply_eq_sum_translation_pow a a 0 (M := M + 1) (fun _ hj ↦ hM _ (by omega)))
    rw [map_sum, sum_range_succ' _ M, sum_eq_zero (fun _ _ ↦ by
        rw [map_zsmul, map_smul, pow_succ', mul_apply_eq_comp, A.lieQuotientMk_translation,
          smul_zero, smul_zero]), zero_add] at hskew
    simp only [Nat.cast_zero, zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_apply_eq_self,
      one_smul, neg_one_smul, map_neg] at hskew
    have htwo : (2 : ℕ) • A.lieQuotientMk (((A.field a)[[0]]) a) =
        (2 : ℕ) • (0 : A.LieQuotient) := by
      rw [smul_zero, two_nsmul]; conv_lhs => rhs; rw [hskew]
      exact add_neg_cancel _
    exact eq_of_factorial_nsmul_eq R (r := 2) htwo
  leibniz_lie x y z := by
    obtain ⟨a, rfl⟩ := A.lieQuotientMk_surjective x
    obtain ⟨b, rfl⟩ := A.lieQuotientMk_surjective y
    obtain ⟨c, rfl⟩ := A.lieQuotientMk_surjective z
    simp only [A.lie_lieQuotientMk, ← map_add, A.ncoeff_zero_ncoeff_apply a b c 0]

/-- Over a $\mathbb{Q}$-algebra `R`, `A.LieQuotient` is an `R`-Lie algebra under the `0`-mode
bracket. -/
instance instLieAlgebraLieQuotient [Algebra ℚ R] (A : FormalVertexAxioms R V) :
    LieAlgebra R A.LieQuotient where
  lie_smul r x y := by simp only [bracket_lieQuotient_eq, map_smul]

private def lieQuotientAdjointLinear (A : FormalVertexAxioms R V) :
    A.LieQuotient →ₗ[R] Module.End R V :=
  ((LinearMap.range A.translation).liftQ
    { toFun := fun a ↦ (A.field a)[[0]]
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp } <| by
    rintro _ ⟨a, rfl⟩; exact A.ncoeff_zero_field_translation a) ∘ₗ
    A.lieQuotientEquiv.toLinearMap

private lemma lieQuotientAdjointLinear_mk (A : FormalVertexAxioms R V) (a : V) :
    lieQuotientAdjointLinear A (A.lieQuotientMk a) = (A.field a)[[0]] := by rfl

/-- The canonical Lie algebra homomorphism $V / \mathrm{im}\,T \to \mathfrak{gl}_R(V)$ sending
$a + \mathrm{im}\,T \mapsto a_{(0)}$ over a $\mathbb{Q}$-algebra `R`. -/
def lieQuotientAdjoint [Algebra ℚ R] (A : FormalVertexAxioms R V) :
    A.LieQuotient →ₗ⁅R⁆ Module.End R V where
  toLinearMap := lieQuotientAdjointLinear A
  map_lie' {x y} := by
    obtain ⟨a, rfl⟩ := A.lieQuotientMk_surjective x
    obtain ⟨b, rfl⟩ := A.lieQuotientMk_surjective y
    change lieQuotientAdjointLinear A ⁅A.lieQuotientMk a, A.lieQuotientMk b⁆ =
      ⁅lieQuotientAdjointLinear A (A.lieQuotientMk a),
        lieQuotientAdjointLinear A (A.lieQuotientMk b)⁆
    rw [A.lie_lieQuotientMk, lieQuotientAdjointLinear_mk, lieQuotientAdjointLinear_mk,
      lieQuotientAdjointLinear_mk, A.lie_ncoeff_zero]

/-- Over a $\mathbb{Q}$-algebra `R`, `A.lieQuotientAdjoint` sends `A.lieQuotientMk a` to the
`0`-mode endomorphism `(A.field a)[[0]]`. -/
@[simp, grind =]
theorem lieQuotientAdjoint_lieQuotientMk [Algebra ℚ R]
    (A : FormalVertexAxioms R V) (a : V) :
    A.lieQuotientAdjoint (A.lieQuotientMk a) = (A.field a)[[0]] := by rfl

end ZeroModeAndLieQuotient

/-! ### 3. Non-vacuity and polynomial differential separation witnesses -/

section PolynomialWitnesses
open Polynomial

/-- For every differential commutative algebra $(V, D)$, all `0`-modes of
`Derivation.formalVertexAxioms D` vanish, so the Lie bracket on its `LieQuotient` is zero. -/
@[simp]
theorem lie_eq_zero_derivation_formalVertexAxioms {R V : Type*} [CommRing R] [CommRing V]
    [Algebra R V] [Algebra ℚ V] (D : Derivation R V V)
    (x y : (Derivation.formalVertexAxioms D).LieQuotient) : ⁅x, y⁆ = 0 := by
  let A := Derivation.formalVertexAxioms D
  obtain ⟨a, rfl⟩ := A.lieQuotientMk_surjective x
  obtain ⟨b, rfl⟩ := A.lieQuotientMk_surjective y
  rw [A.lie_lieQuotientMk, D.ncoeff_formalVertexAxioms_field_of_nonneg a (le_refl 0),
    LinearMap.zero_apply, map_zero]

private def lieQuotientZeroDerivationForward :
    (Derivation.formalVertexAxioms
      (0 : Derivation ℚ ℚ[X] ℚ[X])).LieQuotient →ₗ[ℚ] ℚ[X] :=
  ((LinearMap.range
      (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).translation).liftQ
    (LinearMap.id : ℚ[X] →ₗ[ℚ] ℚ[X]) fun _ hp ↦ by
      rcases hp with ⟨p, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.id_apply, Derivation.formalVertexAxioms_translation,
        Derivation.coeFn_coe, zero_apply]) ∘ₗ
    (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).lieQuotientEquiv.toLinearMap

/-- Explicit $\mathbb{Q}$-linear equivalence identifying the `LieQuotient` of
`Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])` with $\mathbb{Q}[X]$. -/
def lieQuotientZeroDerivationEquiv :
    (Derivation.formalVertexAxioms
      (0 : Derivation ℚ ℚ[X] ℚ[X])).LieQuotient ≃ₗ[ℚ] ℚ[X] :=
  LinearEquiv.ofLinearMap lieQuotientZeroDerivationForward
    (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).lieQuotientMk
    (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨_, rfl⟩ :=
        (Derivation.formalVertexAxioms
          (0 : Derivation ℚ ℚ[X] ℚ[X])).lieQuotientMk_surjective x
      rfl)

/-- `lieQuotientZeroDerivationEquiv` maps the coset of a polynomial `p : ℚ[X]` back to `p`. -/
@[simp, grind =]
theorem lieQuotientZeroDerivationEquiv_lieQuotientMk (p : ℚ[X]) :
    lieQuotientZeroDerivationEquiv
      ((Derivation.formalVertexAxioms
        (0 : Derivation ℚ ℚ[X] ℚ[X])).lieQuotientMk p) = p := by rfl

/-- The inverse `lieQuotientZeroDerivationEquiv.symm` sends `p : ℚ[X]` to its coset in
`LieQuotient`. -/
@[simp, grind =]
theorem lieQuotientZeroDerivationEquiv_symm_apply (p : ℚ[X]) :
    lieQuotientZeroDerivationEquiv.symm p =
      (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).lieQuotientMk p := by rfl

/-- Concrete `[Nontrivial]` witness: the canonical Lie algebra quotient `LieQuotient` of
$(\mathbb{Q}[X], 0)$ is nontrivial (isomorphic to $\mathbb{Q}[X]$). -/
theorem nontrivial_lieQuotient_zero_derivation_polynomial_rat :
    Nontrivial (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).LieQuotient :=
  lieQuotientZeroDerivationEquiv.toEquiv.nontrivial

/-- Concrete separation witness: for $D = \mathrm{d}/\mathrm{d}X$ on $\mathbb{Q}[X]$,
differentiation is surjective, so `(Derivation.formalVertexAxioms derivative').LieQuotient` is a
subsingleton. -/
theorem subsingleton_lieQuotient_derivative_polynomial_rat :
    Subsingleton
      (Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])).LieQuotient := by
  let A := Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := A.lieQuotientMk_surjective x
  obtain ⟨q, rfl⟩ := A.lieQuotientMk_surjective y
  have hzero (r : ℚ[X]) : A.lieQuotientMk r = 0 := by
    rw [A.lieQuotientMk_eq_zero_iff]
    refine Polynomial.induction_on' r (fun _ _ hf hg ↦ Submodule.add_mem _ hf hg) fun n c ↦ ?_
    refine ⟨((n + 1 : ℕ) : ℚ)⁻¹ • monomial (n + 1) c, ?_⟩
    rw [map_smul, show A.translation = ↑(derivative' : Derivation ℚ ℚ[X] ℚ[X]) from
      Derivation.formalVertexAxioms_translation _, Derivation.coeFn_coe,
      derivative'_apply, derivative_monomial, Nat.add_sub_cancel, smul_monomial]
    congr 1; have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [smul_eq_mul, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [hzero p, hzero q]

/-- Active nontriviality witness for central State--Field associativity on
$(\mathbb{Q}[X], \mathrm{d}/\mathrm{d}X)$: $X$ and $X + 1$ lie in
`PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` with nonzero associative `(-1)`-product
$(X_{(-1)} (X + 1))_{(-1)} X = X^3 + X^2 \ne 0$. -/
theorem center_assoc_witness_derivative_polynomial_rat :
    let A := Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])
    (X : ℚ[X]) ∈ PaperLib.Algebra.Vertex.FormalVertexAxioms.center A ∧
      (X + 1 : ℚ[X]) ∈ PaperLib.Algebra.Vertex.FormalVertexAxioms.center A ∧
      (((A.field (((A.field X)[[-1]]) (X + 1)))[[-1]]) X) ≠ 0 := by
  intro A
  have hX : (X : ℚ[X]) ∈ PaperLib.Algebra.Vertex.FormalVertexAxioms.center A := by simp [A]
  have hX1 : (X + 1 : ℚ[X]) ∈ PaperLib.Algebra.Vertex.FormalVertexAxioms.center A := by
    simp [A]
  refine ⟨hX, hX1, ?_⟩
  rw [A.ncoeff_neg_one_assoc_of_mem_center hX hX1 X]
  simp only [A, Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply]
  intro h0; have heval := congrArg (Polynomial.eval 1) h0; norm_num at heval

end PolynomialWitnesses

end TauCeti.FormalVertexAxioms
