module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Frobenius-Conjugate Factorization and Anisotropic Bounds for Multivariate Polynomials

Over a finite field $F$ of cardinality $q$, this module provides reusable finite-field multivariate
polynomial arithmetic:

1. **Ore zero-count, vanishing field-size, and Chevalley–Warning anisotropic bounds**: nonzero
   homogeneous $f \in F[X_\sigma]$ of degree $n$ has at most $n(q^{\lvert\sigma\rvert-1}-1)$
   nonzero zeros (`MvPolynomial.IsHomogeneous.natCard_ne_zero_eval_eq_zero_le`), giving
   clamping-free affine bounds, the sharp vanishing bound $q < n$
   (`MvPolynomial.IsHomogeneous.natCard_lt_of_forall_eval_eq_zero`), the Chevalley–Warning bound
   $\lvert\sigma\rvert \le n$ (`MvPolynomial.IsHomogeneous.natCard_le_of_anisotropic`), and
   anisotropic irreducibility for $n < 2\lvert\sigma\rvert$
   (`MvPolynomial.IsHomogeneous.irreducible_of_anisotropic`).
2. **Coefficientwise Frobenius maps**: `MvPolynomial.frobeniusCoeffHom` and
   `MvPolynomial.frobeniusCoeffEquiv`, with fixed points equal to `Set.range (map (algebraMap F E))`
   over domains (`MvPolynomial.frobeniusCoeffHom_eq_self_iff`).
3. **Frobenius-conjugate factorization**: every irreducible $f \in F[X_\sigma]$ splits over a
   canonical finite intermediate field $E \subseteq \overline{F}$ of degree $s$ as
   $f_E = \prod_{i < s} \Phi^i(g)$ (absorbing the scalar unit into $g$ via surjectivity of the
   finite-field norm) with $g$ absolutely irreducible, pairwise non-associate conjugates,
   $\deg f = s \deg g$, and $s = 1 \iff f$ is absolutely irreducible
   (`MvPolynomial.exists_frobenius_factorization_of_irreducible`,
   `MvPolynomial.exists_frobenius_factorization_of_irreducible_isHomogeneous`,
   `MvPolynomial.exists_frobenius_factorization_in_extension`).
4. **Prime-degree linear-form splitting, zero subspaces, and pencils**: an irreducible
   non-absolutely irreducible homogeneous form of prime degree $r$ splits into $r$
   Frobenius-conjugate linear forms
   (`MvPolynomial.exists_prime_frobenius_linearForm_factorization`); its $F$-rational zero locus is
   a subspace $W \le F^\sigma$ of codimension $2 \le \mathrm{codim}(W) \le r$
   (`MvPolynomial.exists_submodule_zeroSet_of_prime_degree_not_isAbsolutelyIrreducible`), evaluation
   in any $F$-algebra is $W$-translation invariant
   (`MvPolynomial.aeval_add_of_prime_degree_not_isAbsolutelyIrreducible`), and when anisotropic,
   linearly independent pencils are irreducible of degree $r$ with fiber size $\le r$
   (`MvPolynomial.irreducible_pencil_of_prime_degree_not_isAbsolutelyIrreducible`,
   `MvPolynomial.natCard_pencil_fiber_le_of_anisotropic`).

## Main declarations

- Ore & anisotropic bounds: `IsHomogeneous.natCard_ne_zero_eval_eq_zero_le`,
  `IsHomogeneous.natCard_eval_eq_zero_le`, `IsHomogeneous.natCard_eval_eq_zero_add_le`,
  `IsHomogeneous.le_natCard_eval_ne_zero_add`, `IsHomogeneous.int_le_natCard_eval_ne_zero`,
  `IsHomogeneous.natCard_lt_of_forall_eval_eq_zero`, `IsHomogeneous.natCard_le_of_anisotropic`,
  `IsHomogeneous.irreducible_of_anisotropic`.
- Frobenius action & factorization: `frobeniusCoeffHom`, `frobeniusCoeffEquiv`,
  `frobeniusCoeffHom_eq_self_iff`, `exists_frobenius_factorization_of_irreducible`,
  `exists_frobenius_factorization_of_irreducible_isHomogeneous`,
  `exists_frobenius_factorization_of_algHom`, `exists_frobenius_factorization_in_extension`.
- Prime-degree linear forms & pencils: `IsHomogeneous.linearFormEval`,
  `eval_eq_norm_of_frobenius_prod`, `aeval_add_of_frobenius_prod_linearForm`,
  `exists_prime_frobenius_linearForm_factorization`,
  `exists_submodule_zeroSet_of_prime_degree_not_isAbsolutelyIrreducible`,
  `aeval_add_of_prime_degree_not_isAbsolutelyIrreducible`,
  `irreducible_pencil_of_prime_degree_not_isAbsolutelyIrreducible`,
  `natCard_pencil_fiber_le_of_anisotropic`.
- `ZMod 2` witnesses: `irreducible_quadric_zmodTwo`, `not_isAbsolutelyIrreducible_quadric_zmodTwo`,
  `exists_vanishing_homogeneous_zmodTwo`, `isAbsolutelyIrreducible_X_zero_zmodTwo`.

## References

* Rod Gow, *Properties of determinantal polynomials of subspaces of matrices over a finite
  field*, arXiv:2112.07293 (2021) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial IntermediateField

namespace MvPolynomial

private theorem totalDegree_map_eq_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree = p.totalDegree := by
  have hsupp : (p.map φ).support = p.support := by
    ext m; simp only [mem_support_iff, coeff_map, ne_eq, map_eq_zero_iff φ hφ]
  simp only [totalDegree, hsupp]

/-! ### 1. Homogeneous Ore Zero-Count, Vanishing Field-Size, and Anisotropic Bounds -/

section OreAndAnisotropic

private theorem mul_geom_sum_eq_pow_sub_one {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (q - 1) * ∑ j ∈ Finset.range m, q ^ j = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, pow_succ']
    have := Nat.one_le_pow k q hq
    have := Nat.le_mul_of_pos_left (q ^ k) hq
    omega

private theorem natCard_affineZero_fin_le_aux {L : Type*} [Field L] [Finite L]
    {m : ℕ} {g : MvPolynomial (Fin m) L} (hg : g ≠ 0) :
    Nat.card {w : Fin m → L // eval w g = 0} ≤ g.totalDegree * Nat.card L ^ (m - 1) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [g.eq_C_of_isEmpty] at hg ⊢
    have hempty : IsEmpty {w : Fin 0 → L // eval w (C (g.coeff 0)) = 0} :=
      ⟨fun w ↦ hg (by rw [show g.coeff 0 = 0 by simpa using w.property, map_zero])⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; exact Nat.zero_le _
  · have hsz := schwartz_zippel_totalDegree hg (Finset.univ : Finset L)
    have hpi : (Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset L)) = Finset.univ := by
      ext w; simp
    rw [hpi, Finset.card_univ, show (Finset.univ.filter fun w : Fin m → L ↦ eval w g = 0).card =
      Nat.card {w : Fin m → L // eval w g = 0} by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]] at hsz
    have hq : (0 : ℚ≥0) < (Fintype.card L : ℚ≥0) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul := mul_le_mul_of_nonneg_right hsz (pow_nonneg hq.le m)
    rw [div_mul_cancel₀ _ (pow_ne_zero m hq.ne'),
      show (Fintype.card L : ℚ≥0) ^ m = (Fintype.card L : ℚ≥0) ^ (m - 1) * (Fintype.card L : ℚ≥0)
        by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ],
      div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq.ne'] at hmul
    rw [Nat.card_eq_fintype_card (α := L)]
    exact_mod_cast hmul

private theorem natCard_projectiveZeroSet_le_aux {L : Type*} [Field L] [Finite L]
    {m d : ℕ} {G : MvPolynomial (Fin (m + 1)) L} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0) :
    Nat.card (G.projectiveZeroSet L) ≤ d * ∑ j ∈ Finset.range m, Nat.card L ^ j := by
  induction m generalizing d with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.le_zero, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨x, hx⟩ ↦ hG0 ?_⟩
    have hx0 : eval x.rep G = 0 := by simpa using (hG.mem_projectiveZeroSet_iff_aeval_rep x).mp hx
    have hx_ne : x.rep 0 ≠ 0 := fun h0 ↦ x.rep_ne_zero (funext fun i ↦ Fin.eq_zero i ▸ h0)
    have hval := hG.eval_smul (x.rep 0) (Pi.single (0 : Fin 1) (1 : L))
    rw [show (x.rep 0) • Pi.single (0 : Fin 1) (1 : L) = x.rep from
      funext fun i ↦ by rw [Fin.eq_zero i]; simp, hx0] at hval
    have hev0 := (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero d hx_ne)
    ext s
    by_cases hs : s = Finsupp.single 0 d
    · subst hs; simp [hG.coeff_single_eq_eval 0, hev0]
    · simp [hG.coeff_eq_zero fun hdeg ↦ hs <| by
        ext i; rw [Fin.eq_zero i, Finsupp.single_eq_same]; simpa [Finsupp.degree_eq_sum] using hdeg]
  | succ k ih =>
    rw [hG.natCard_projectiveZeroSet_eq_add L 0, Finset.sum_range_succ, mul_add]
    have hdehom : TauCeti.dehomogenize 0 G ≠ 0 := fun h0 ↦ hG0 <|
      TauCeti.dehomogenize_injOn (R := L) 0 d hG (isHomogeneous_zero _ _ d)
        (h0.trans (map_zero _).symm)
    by_cases hρ : TauCeti.restrictCoordZero 0 G = 0
    · obtain ⟨H, hGH⟩ := (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 0 G).mp hρ
      have htot := hG.totalDegree hG0
      rw [hGH, totalDegree_mul_of_isDomain (X_ne_zero 0) (right_ne_zero_of_mul (hGH ▸ hG0)),
        totalDegree_X] at htot
      have hdeg : (TauCeti.dehomogenize 0 G).totalDegree ≤ d - 1 := by
        rw [hGH, map_mul, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_mul]
        exact (TauCeti.totalDegree_dehomogenize_le 0 H).trans (by omega)
      have haff : Nat.card {a : Fin (k + 1) → L //
          _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 G) = 0} ≤ (d - 1) * Nat.card L ^ k :=
        by simpa [aeval_eq_eval] using
          (natCard_affineZero_fin_le_aux hdehom).trans (Nat.mul_le_mul_right _ hdeg)
      have hinf : Nat.card ((TauCeti.restrictCoordZero 0 G).projectiveZeroSet L) =
          ∑ j ∈ Finset.range (k + 1), Nat.card L ^ j := by
        rw [hρ, projectiveZeroSet_zero, Nat.card_coe_set_eq, Set.ncard_univ,
          Projectivization.card_of_finrank L (Fin (k + 1) → L) (Module.finrank_fin_fun L)]
      rw [hinf, Finset.sum_range_succ]
      have h1 : (d - 1) * Nat.card L ^ k + Nat.card L ^ k = d * Nat.card L ^ k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have h2 : ∑ j ∈ Finset.range k, Nat.card L ^ j ≤ d * ∑ j ∈ Finset.range k, Nat.card L ^ j :=
        by simpa using Nat.le_mul_of_pos_left (∑ j ∈ Finset.range k, Nat.card L ^ j) (by omega)
      omega
    · have haff : Nat.card {a : Fin (k + 1) → L //
          _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 G) = 0} ≤ d * Nat.card L ^ k := by
        simpa [aeval_eq_eval] using (natCard_affineZero_fin_le_aux hdehom).trans
          (Nat.mul_le_mul_right _ ((TauCeti.totalDegree_dehomogenize_le 0 G).trans
            (hG.totalDegree hG0).le))
      have hinf := ih (hG.restrictCoordZero 0) hρ
      omega

/-- **Ore's homogeneous zero bound (nonzero vectors).** Over a finite field `F` and finite variable
set `σ`, a nonzero homogeneous polynomial `f ∈ F[X_σ]` of degree `n` vanishes on at most
`n * (Nat.card F ^ (Nat.card σ - 1) - 1)` nonzero vectors in `σ → F`. -/
theorem IsHomogeneous.natCard_ne_zero_eval_eq_zero_le {F σ : Type*} [Field F] [Finite F]
    [Finite σ] {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) :
    Nat.card {v : σ → F // v ≠ 0 ∧ eval v f = 0} ≤
      n * (Nat.card F ^ (Nat.card σ - 1) - 1) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with hσ0 | hσpos
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ0
    rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨v, hv, _⟩ ↦ hv (Subsingleton.elim v 0)⟩)]
    exact Nat.zero_le _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hσpos.ne'
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hm
    let g : MvPolynomial (Fin (m + 1)) F := rename e f
    have hg : g.IsHomogeneous n := hf.rename_isHomogeneous
    have hg0 : g ≠ 0 := fun h0 ↦ hf0 (rename_injective e e.injective (by simpa [g] using h0))
    have hcard_eq : Nat.card {v : σ → F // v ≠ 0 ∧ eval v f = 0} =
        Nat.card {w : Fin (m + 1) → F // w ≠ 0 ∧ _root_.MvPolynomial.aeval w g = 0} :=
      Nat.card_congr
        { toFun := fun ⟨v, hv, hvf⟩ ↦
            ⟨v ∘ e.symm, fun h0 ↦ hv (_root_.funext fun i ↦ by simpa using congr_fun h0 (e i)),
              by simpa [g, aeval_eq_eval, eval_rename, Function.comp_def] using hvf⟩
          invFun := fun ⟨w, hw, hwg⟩ ↦
            ⟨w ∘ e, fun h0 ↦ hw (_root_.funext fun i ↦ by simpa using congr_fun h0 (e.symm i)),
              by simpa [g, aeval_eq_eval, eval_rename, Function.comp_def] using hwg⟩
          left_inv := fun _ ↦ Subtype.ext (_root_.funext fun i ↦ by simp)
          right_inv := fun _ ↦ Subtype.ext (_root_.funext fun i ↦ by simp) }
    rw [hcard_eq, Nat.card_congr (nonZeroAffineZeroEquivProjectiveZeroSetProdUnits F hg),
      Nat.card_prod, Nat.card_units, mul_comm,
      show Nat.card σ - 1 = m by rw [Nat.card_eq_fintype_card, hm]; omega,
      ← mul_geom_sum_eq_pow_sub_one (Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩) m,
      ← mul_assoc, mul_comm n, mul_assoc]
    exact Nat.mul_le_mul_left _ (natCard_projectiveZeroSet_le_aux hg hg0)

/-- **Ore's homogeneous zero bound (all affine zeros).** Over a finite field `F` and finite
variable set `σ`, a nonzero homogeneous polynomial `f ∈ F[X_σ]` of degree `n` has at most
`n * (Nat.card F ^ (Nat.card σ - 1) - 1) + 1` zeros in `σ → F`. -/
theorem IsHomogeneous.natCard_eval_eq_zero_le {F σ : Type*} [Field F] [Finite F]
    [Finite σ] {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) :
    Nat.card {v : σ → F // eval v f = 0} ≤
      n * (Nat.card F ^ (Nat.card σ - 1) - 1) + 1 := by
  classical
  let fsplit : {v : σ → F // eval v f = 0} →
      Unit ⊕ {v : σ → F // v ≠ 0 ∧ eval v f = 0} := fun v ↦
    if hv : v.val = 0 then Sum.inl () else Sum.inr ⟨v.val, hv, v.property⟩
  have hinj : Function.Injective fsplit := fun a b hab ↦ by
    dsimp only [fsplit] at hab
    split_ifs at hab with ha hb
    · exact Subtype.ext (ha.trans hb.symm)
    · exact Subtype.ext (by simpa using hab)
  have hle := Nat.card_le_card_of_injective fsplit hinj
  rw [Nat.card_sum, Nat.card_unique (α := Unit), add_comm] at hle
  exact hle.trans (Nat.add_le_add_right (hf.natCard_ne_zero_eval_eq_zero_le hf0) 1)

/-- **Clamping-free `ℕ` additive form of Ore's homogeneous zero bound.** -/
theorem IsHomogeneous.natCard_eval_eq_zero_add_le {F σ : Type*} [Field F] [Finite F]
    [Finite σ] {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) :
    Nat.card {v : σ → F // eval v f = 0} + n ≤
      n * Nat.card F ^ (Nat.card σ - 1) + 1 := by
  have hpow := Nat.one_le_pow (Nat.card σ - 1) (Nat.card F)
    (Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩)
  have hbound := hf.natCard_eval_eq_zero_le hf0
  have hmul : n * (Nat.card F ^ (Nat.card σ - 1) - 1) + n = n * Nat.card F ^ (Nat.card σ - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right n hpow)]
  omega

/-- **Clamping-free `ℕ` lower bound on the number of non-zeros of a homogeneous polynomial.** -/
theorem IsHomogeneous.le_natCard_eval_ne_zero_add {F σ : Type*} [Field F] [Finite F]
    [Finite σ] {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) :
    Nat.card F ^ Nat.card σ + n ≤
      Nat.card {v : σ → F // eval v f ≠ 0} + n * Nat.card F ^ (Nat.card σ - 1) + 1 := by
  classical
  have htot : Nat.card {v : σ → F // eval v f = 0} + Nat.card {v : σ → F // eval v f ≠ 0} =
      Nat.card F ^ Nat.card σ := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun v : σ → F ↦ eval v f = 0)),
      Nat.card_fun]
  have := hf.natCard_eval_eq_zero_add_le hf0
  omega

/-- **Signed `ℤ` lower bound on the number of non-zeros of a nonzero homogeneous polynomial.** -/
theorem IsHomogeneous.int_le_natCard_eval_ne_zero {F σ : Type*} [Field F] [Finite F]
    [Finite σ] {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) :
    (Nat.card F : ℤ) ^ Nat.card σ - (n : ℤ) * (Nat.card F : ℤ) ^ (Nat.card σ - 1) +
      (n : ℤ) - 1 ≤ (Nat.card {v : σ → F // eval v f ≠ 0} : ℤ) := by
  have h := hf.le_natCard_eval_ne_zero_add hf0; zify at h; linarith

/-- **Field-size bound for everywhere-vanishing homogeneous polynomials.** If a nonzero homogeneous
polynomial `f ∈ F[X_σ]` of degree `n` over a finite field `F` vanishes on all of `σ → F`, then
`Nat.card F < n`. -/
theorem IsHomogeneous.natCard_lt_of_forall_eval_eq_zero {F σ : Type*} [Field F] [Finite F]
    [Finite σ] {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n)
    (hf0 : f ≠ 0) (hvan : ∀ v : σ → F, eval v f = 0) :
    Nat.card F < n := by
  have hne : Nonempty σ := by
    by_contra hempty
    have : IsEmpty σ := not_nonempty_iff.mp hempty
    apply hf0
    have hconst : f = C (f.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0, coeff_C]; simp
    have h0 : f.coeff 0 = 0 := by
      have := hvan isEmptyElim; rw [hconst, eval_C] at this; exact this
    rw [hconst, h0, map_zero]
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hd : 1 ≤ Nat.card σ := Nat.card_pos_iff.mpr ⟨hne, inferInstance⟩
  have hbound := hf.natCard_eval_eq_zero_add_le hf0
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hvan), Nat.card_fun] at hbound
  by_contra! hle
  have hpow : Nat.card F ^ (Nat.card σ - 1) < Nat.card F ^ Nat.card σ :=
    Nat.pow_lt_pow_right hq (by omega)
  have hmul : n * Nat.card F ^ (Nat.card σ - 1) ≤ Nat.card F ^ Nat.card σ := by
    calc n * Nat.card F ^ (Nat.card σ - 1) ≤ Nat.card F * Nat.card F ^ (Nat.card σ - 1) :=
          Nat.mul_le_mul_right _ hle
      _ = Nat.card F ^ Nat.card σ := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rcases eq_or_ne n 0 with rfl | hn0
  · have := Nat.le_self_pow (by omega : Nat.card σ ≠ 0) (Nat.card F); simp at hbound; omega
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp at hbound; omega
    · omega

/-- **Chevalley–Warning anisotropic degree bound.** If a homogeneous polynomial `f ∈ F[X_σ]` of
positive degree `n > 0` over a finite field `F` has no nontrivial zero in `σ → F`, then
`Nat.card σ ≤ n`. -/
theorem IsHomogeneous.natCard_le_of_anisotropic {F σ : Type*} [Field F] [Finite F] [Finite σ]
    {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hn : 0 < n)
    (haniso : ∀ v : σ → F, eval v f = 0 → v = 0) :
    Nat.card σ ≤ n := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype σ := Fintype.ofFinite σ
  by_contra! hlt
  obtain ⟨p, _⟩ := CharP.exists F
  have hdvd : p ∣ Fintype.card {v : σ → F // eval v f = 0} :=
    char_dvd_card_solutions p (hf.totalDegree_le.trans_lt (Nat.card_eq_fintype_card (α := σ) ▸ hlt))
  have : Unique {v : σ → F // eval v f = 0} :=
    ⟨⟨⟨0, by simpa [eval_zero] using hf.constantCoeff_eq_zero hn.ne'⟩⟩,
      fun ⟨v, hv⟩ ↦ Subtype.ext (haniso v hv)⟩
  rw [Fintype.card_unique] at hdvd
  exact (CharP.char_is_prime F p).not_dvd_one hdvd

/-- **Anisotropic irreducibility criterion.** Over a finite field `F`, if a nonzero homogeneous
polynomial `f ∈ F[X_σ]` of positive degree `n < 2 * Nat.card σ` has no nontrivial zero in `σ → F`,
then `f` is irreducible in `F[X_σ]`. -/
theorem IsHomogeneous.irreducible_of_anisotropic {F σ : Type*} [Field F] [Finite F] [Finite σ]
    {f : MvPolynomial σ F} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) (hn : 0 < n)
    (hdeg : n < 2 * Nat.card σ) (haniso : ∀ v : σ → F, eval v f = 0 → v = 0) :
    Irreducible f := by
  refine ⟨fun hu ↦ hn.ne' (hf.totalDegree hf0 ▸ (isUnit_iff_totalDegree_eq_zero hf0).mp hu),
    fun g h hgh ↦ ?_⟩
  by_contra! hnot
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf0)
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf0)
  have hg_pos : 0 < g.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot.1 ((isUnit_iff_totalDegree_eq_zero hg0).mpr h0)
  have hh_pos : 0 < h.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot.2 ((isUnit_iff_totalDegree_eq_zero hh0).mpr h0)
  have hsum : g.totalDegree + h.totalDegree = n := by
    rw [← totalDegree_mul_of_isDomain hg0 hh0, ← hgh, hf.totalDegree hf0]
  have hle_g := ((hgh ▸ hf).of_mul_left hh0).natCard_le_of_anisotropic hg_pos
    fun v hv ↦ haniso v (by rw [hgh, map_mul, hv, zero_mul])
  have hle_h := ((hgh ▸ hf).of_mul_right hg0).natCard_le_of_anisotropic hh_pos
    fun v hv ↦ haniso v (by rw [hgh, map_mul, hv, mul_zero])
  omega

end OreAndAnisotropic

/-! ### 2. Coefficientwise Frobenius Action on Multivariate Polynomials -/

section FrobeniusCoeff

variable (F E σ : Type*) [Field F] [Finite F] [CommRing E] [Algebra F E]

/-- The `F`-algebra endomorphism of `MvPolynomial σ E` raising every coefficient to the
`Nat.card F`-th power while fixing all indeterminates `X i`. -/
@[expose] noncomputable def frobeniusCoeffHom : MvPolynomial σ E →ₐ[F] MvPolynomial σ E :=
  let _ := Fintype.ofFinite F
  MvPolynomial.mapAlgHom (FiniteField.frobeniusAlgHom F E)

/-- Unfolding formula for `MvPolynomial.frobeniusCoeffHom`. -/
theorem frobeniusCoeffHom_def :
    frobeniusCoeffHom F E σ =
      let _ := Fintype.ofFinite F
      MvPolynomial.mapAlgHom (FiniteField.frobeniusAlgHom F E) := rfl

variable {F E σ}

@[simp, grind =]
theorem coeff_frobeniusCoeffHom (p : MvPolynomial σ E) (m : σ →₀ ℕ) :
    (frobeniusCoeffHom F E σ p).coeff m = (p.coeff m) ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  change (p.map (FiniteField.frobeniusAlgHom F E).toRingHom).coeff m = _
  rw [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FiniteField.frobeniusAlgHom_apply,
    Nat.card_eq_fintype_card]

@[simp, grind =]
theorem frobeniusCoeffHom_C (c : E) :
    frobeniusCoeffHom F E σ (C c) = C (c ^ Nat.card F) := by
  classical
  ext m; rw [coeff_frobeniusCoeffHom, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact zero_pow (Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩).ne'

@[simp, grind =]
theorem frobeniusCoeffHom_X (i : σ) :
    frobeniusCoeffHom F E σ (X i) = X i :=
  let _ := Fintype.ofFinite F
  map_X (FiniteField.frobeniusAlgHom F E).toRingHom i

@[simp, grind =]
theorem frobeniusCoeffHom_map_algebraMap (f : MvPolynomial σ F) :
    frobeniusCoeffHom F E σ (f.map (algebraMap F E)) = f.map (algebraMap F E) := by
  let _ := Fintype.ofFinite F
  ext m; rw [coeff_frobeniusCoeffHom, coeff_map, ← map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card]

/-- Coefficient formula for the `k`-th iterate of `frobeniusCoeffHom`. -/
theorem coeff_frobeniusCoeffHom_pow (k : ℕ) (p : MvPolynomial σ E) (m : σ →₀ ℕ) :
    ((frobeniusCoeffHom F E σ ^ k) p).coeff m = (p.coeff m) ^ (Nat.card F ^ k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, coeff_frobeniusCoeffHom, ih, ← pow_mul, pow_succ]

/-- Action of the `k`-th iterate of `frobeniusCoeffHom` on `C c`. -/
theorem frobeniusCoeffHom_pow_C (k : ℕ) (c : E) :
    (frobeniusCoeffHom F E σ ^ k) (C c) = C (c ^ (Nat.card F ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, frobeniusCoeffHom_C, ← pow_mul, pow_succ]

/-- Action of the `k`-th iterate of `frobeniusCoeffHom` on `X i`. -/
theorem frobeniusCoeffHom_pow_X (k : ℕ) (i : σ) :
    (frobeniusCoeffHom F E σ ^ k) (X i) = X i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, frobeniusCoeffHom_X]

/-- Iterated `frobeniusCoeffHom` fixes every polynomial with coefficients in `F`. -/
theorem frobeniusCoeffHom_pow_map_algebraMap (k : ℕ) (f : MvPolynomial σ F) :
    (frobeniusCoeffHom F E σ ^ k) (f.map (algebraMap F E)) = f.map (algebraMap F E) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, frobeniusCoeffHom_map_algebraMap]

/-- `frobeniusCoeffHom` commutes with coefficient extension along any `F`-algebra homomorphism. -/
theorem frobeniusCoeffHom_map_comm {E' : Type*} [CommRing E'] [Algebra F E']
    (ψ : E →ₐ[F] E') (p : MvPolynomial σ E) :
    (frobeniusCoeffHom F E σ p).map ψ.toRingHom =
      frobeniusCoeffHom F E' σ (p.map ψ.toRingHom) := by
  ext m; rw [coeff_map, coeff_frobeniusCoeffHom, coeff_frobeniusCoeffHom, coeff_map, map_pow]

/-- Iterated `frobeniusCoeffHom` commutes with coefficient extension along any `F`-algebra
homomorphism. -/
theorem frobeniusCoeffHom_pow_map_comm {E' : Type*} [CommRing E'] [Algebra F E']
    (ψ : E →ₐ[F] E') (k : ℕ) (p : MvPolynomial σ E) :
    ((frobeniusCoeffHom F E σ ^ k) p).map ψ.toRingHom =
      (frobeniusCoeffHom F E' σ ^ k) (p.map ψ.toRingHom) := by
  ext m
  rw [coeff_map, coeff_frobeniusCoeffHom_pow, coeff_frobeniusCoeffHom_pow, coeff_map, map_pow]

/-- Evaluating `frobeniusCoeffHom F E σ p` at `algebraMap F E ∘ v` raises
`eval (algebraMap F E ∘ v) p` to the `Nat.card F`-th power. -/
theorem eval_frobeniusCoeffHom_algebraMap (p : MvPolynomial σ E) (v : σ → F) :
    eval (algebraMap F E ∘ v) (frobeniusCoeffHom F E σ p) =
      (eval (algebraMap F E ∘ v) p) ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  let φ : E →+* E := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hcomp : φ ∘ (algebraMap F E ∘ v) = algebraMap F E ∘ v := funext fun i ↦ by
    change (algebraMap F E (v i)) ^ Fintype.card F = algebraMap F E (v i)
    rw [← map_pow, FiniteField.pow_card]
  have hev : eval (algebraMap F E ∘ v) (p.map φ) = φ (eval (algebraMap F E ∘ v) p) := by
    rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
    exact congrArg (eval₂ φ · p) hcomp.symm
  change eval (algebraMap F E ∘ v) (p.map φ) = _
  rw [hev]
  exact congrArg ((eval (algebraMap F E ∘ v) p) ^ ·) Nat.card_eq_fintype_card.symm

/-- Evaluating the `k`-th iterate `(frobeniusCoeffHom F E σ ^ k) p` at `algebraMap F E ∘ v` raises
`eval (algebraMap F E ∘ v) p` to the `(Nat.card F ^ k)`-th power. -/
theorem eval_frobeniusCoeffHom_pow_algebraMap (k : ℕ) (p : MvPolynomial σ E) (v : σ → F) :
    eval (algebraMap F E ∘ v) ((frobeniusCoeffHom F E σ ^ k) p) =
      (eval (algebraMap F E ∘ v) p) ^ (Nat.card F ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgHom.mul_apply, eval_frobeniusCoeffHom_algebraMap, ih, ← pow_mul, pow_succ]

/-- `frobeniusCoeffHom` preserves homogeneity of degree `d`. -/
theorem IsHomogeneous.frobeniusCoeffHom {p : MvPolynomial σ E} {d : ℕ} (hp : p.IsHomogeneous d) :
    (MvPolynomial.frobeniusCoeffHom F E σ p).IsHomogeneous d :=
  let _ := Fintype.ofFinite F
  hp.map (FiniteField.frobeniusAlgHom F E).toRingHom

/-- Iterated `frobeniusCoeffHom` preserves homogeneity of degree `d`. -/
theorem IsHomogeneous.frobeniusCoeffHom_pow {p : MvPolynomial σ E} {d : ℕ}
    (hp : p.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.frobeniusCoeffHom F E σ ^ k) p).IsHomogeneous d := by
  induction k with
  | zero => simpa using hp
  | succ k ih => rw [pow_succ', AlgHom.mul_apply]; exact ih.frobeniusCoeffHom

/-- Over a commutative domain `E` over a finite field `F`, `frobeniusCoeffHom F E σ p = p` if and
only if `p ∈ Set.range (MvPolynomial.map (algebraMap F E))`. -/
theorem frobeniusCoeffHom_eq_self_iff [IsDomain E] (p : MvPolynomial σ E) :
    frobeniusCoeffHom F E σ p = p ↔ p ∈ Set.range (MvPolynomial.map (algebraMap F E)) := by
  refine ⟨fun h ↦ (mem_range_map_iff_coeffs_subset (f := algebraMap F E)).mpr fun c hc ↦ ?_,
    fun ⟨f, hf⟩ ↦ hf ▸ frobeniusCoeffHom_map_algebraMap f⟩
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
    ← coeff_frobeniusCoeffHom, h]

end FrobeniusCoeff

section FrobeniusCoeffEquiv

variable (F E σ : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

/-- For an algebraic field extension `E / F` over a finite field `F`, the coefficientwise Frobenius
automorphism `MvPolynomial σ E ≃ₐ[F] MvPolynomial σ E`. -/
@[expose] noncomputable def frobeniusCoeffEquiv : MvPolynomial σ E ≃ₐ[F] MvPolynomial σ E :=
  let _ := Fintype.ofFinite F
  MvPolynomial.mapAlgEquiv σ (FiniteField.frobeniusAlgEquivOfAlgebraic F E)

/-- Unfolding formula for `MvPolynomial.frobeniusCoeffEquiv`. -/
theorem frobeniusCoeffEquiv_def :
    frobeniusCoeffEquiv F E σ =
      let _ := Fintype.ofFinite F
      MvPolynomial.mapAlgEquiv σ (FiniteField.frobeniusAlgEquivOfAlgebraic F E) := rfl

variable {F E σ}

@[simp, grind =]
theorem frobeniusCoeffEquiv_apply (p : MvPolynomial σ E) :
    frobeniusCoeffEquiv F E σ p = frobeniusCoeffHom F E σ p := by
  let _ := Fintype.ofFinite F
  ext m
  change (p.map (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom).coeff m = _
  rw [coeff_map, coeff_frobeniusCoeffHom, Nat.card_eq_fintype_card]; rfl

/-- Iterated application of `frobeniusCoeffEquiv` agrees with the power of `frobeniusCoeffHom`. -/
theorem frobeniusCoeffEquiv_pow_apply (k : ℕ) (p : MvPolynomial σ E) :
    (frobeniusCoeffEquiv F E σ ^ k) p = (frobeniusCoeffHom F E σ ^ k) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, frobeniusCoeffEquiv_apply, pow_succ', AlgHom.mul_apply]

/-- `frobeniusCoeffEquiv` preserves total degree. -/
theorem totalDegree_frobeniusCoeffEquiv (p : MvPolynomial σ E) :
    (frobeniusCoeffEquiv F E σ p).totalDegree = p.totalDegree :=
  let _ := Fintype.ofFinite F
  totalDegree_map_eq_of_injective _ (FiniteField.frobeniusAlgEquivOfAlgebraic F E).injective p

/-- `frobeniusCoeffEquiv` preserves and reflects irreducibility. -/
theorem irreducible_frobeniusCoeffEquiv_iff {p : MvPolynomial σ E} :
    Irreducible (frobeniusCoeffEquiv F E σ p) ↔ Irreducible p :=
  MulEquiv.irreducible_iff (frobeniusCoeffEquiv F E σ).toMulEquiv

/-- `frobeniusCoeffEquiv` preserves and reflects absolute irreducibility. -/
theorem isAbsolutelyIrreducible_frobeniusCoeffEquiv_iff {p : MvPolynomial σ E} :
    (frobeniusCoeffEquiv F E σ p).IsAbsolutelyIrreducible ↔ p.IsAbsolutelyIrreducible := by
  let _ := Fintype.ofFinite F
  let Ω := AlgebraicClosure E
  let φ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hmap : (frobeniusCoeffEquiv F E σ p).map (algebraMap E Ω) =
      p.map ((algebraMap E Ω).comp φ.toRingHom) := by rw [← map_map]; congr 1
  rw [isAbsolutelyIrreducible_iff_of_isAlgClosed Ω, hmap]
  let _ : Algebra E Ω := ((algebraMap E Ω).comp φ.toRingHom).toAlgebra
  exact (isAbsolutelyIrreducible_iff_of_isAlgClosed (k := E) Ω).symm

end FrobeniusCoeffEquiv

/-! ### 3. Frobenius-Conjugate Factorization of Irreducible Polynomials -/

section FrobeniusFactorization

private theorem finset_prod_dvd_of_pairwise_not_associated {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {p : ι → R} {x : R} (hp : ∀ i ∈ s, Prime (p i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (p i) (p j))
    (hdvd : ∀ i ∈ s, p i ∣ x) : (∏ i ∈ s, p i) ∣ x := by
  classical
  have hprime_prod : ∀ (u : Finset ι) {q : R}, Prime q → q ∣ ∏ i ∈ u, p i → ∃ j ∈ u, q ∣ p j := by
    intro u q hq
    induction u using Finset.induction_on with
    | empty => intro h; exact (hq.not_isUnit (isUnit_of_dvd_one (by simpa using h))).elim
    | insert b v hb ihu =>
      rw [Finset.prod_insert hb]; intro h
      rcases hq.dvd_mul.mp h with hqb | hqv
      · exact ⟨b, Finset.mem_insert_self b v, hqb⟩
      · obtain ⟨j, hj, hqj⟩ := ihu hqv; exact ⟨j, Finset.mem_insert_of_mem hj, hqj⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨y, hy⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦
        hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have ha_p : Prime (p a) := hp a (Finset.mem_insert_self a t)
    have ha_ndvd : ¬ p a ∣ ∏ i ∈ t, p i := fun h ↦ by
      obtain ⟨j, hj, u, hu⟩ := hprime_prod t ha_p h
      have hu_unit := ((hp j (Finset.mem_insert_of_mem hj)).irreducible.isUnit_or_isUnit
        hu).resolve_left ha_p.not_isUnit
      exact hpair a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
        (fun heq ↦ ha (heq ▸ hj)) ⟨hu_unit.unit, hu.symm⟩
    obtain ⟨z, hz⟩ :=
      (ha_p.dvd_mul.mp (hy ▸ hdvd a (Finset.mem_insert_self a t))).resolve_left ha_ndvd
    exact ⟨z, by rw [hy, hz]; ring⟩

private theorem exists_pos_frobeniusCoeffEquiv_pow_eq_self {F σ : Type*} [Field F] [Finite F]
    (g : MvPolynomial σ (AlgebraicClosure F)) :
    ∃ k : ℕ, 0 < k ∧ (frobeniusCoeffEquiv F (AlgebraicClosure F) σ ^ k) g = g := by
  classical
  let _ := Fintype.ofFinite F
  have hsingle : ∀ m : σ →₀ ℕ, ∃ d : ℕ, 0 < d ∧ (g.coeff m) ^ (Nat.card F ^ d) = g.coeff m := by
    intro m
    have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) (g.coeff m)).isIntegral
    refine ⟨(minpoly F (g.coeff m)).natDegree, minpoly.natDegree_pos hint, ?_⟩
    rw [Nat.card_eq_fintype_card]
    exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hint
  choose d hd_pos hd_fix using hsingle
  refine ⟨∏ m ∈ g.support, d m, Finset.prod_pos fun m _ ↦ hd_pos m, ?_⟩
  rw [frobeniusCoeffEquiv_pow_apply]; ext m; rw [coeff_frobeniusCoeffHom_pow]
  by_cases hm : m ∈ g.support
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem d hm
    rw [ht]; clear ht
    induction t with
    | zero => simp
    | succ t iht => rw [mul_add, mul_one, pow_add, pow_mul, iht, hd_fix m]
  · rw [notMem_support_iff.mp hm,
      zero_pow (pow_pos (Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩) _).ne']

private theorem eq_of_associated_of_coeff_eq_one {K σ : Type*} [Field K]
    {p q : MvPolynomial σ K} {m₀ : σ →₀ ℕ} (hp : p.coeff m₀ = 1) (hq : q.coeff m₀ = 1)
    (hassoc : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := hassoc
  have huC : (u : MvPolynomial σ K) = C ((u : MvPolynomial σ K).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
  have hcoeff := congrArg (fun r : MvPolynomial σ K ↦ r.coeff m₀) hu
  rw [huC, mul_comm, coeff_C_mul, hp, hq, mul_one] at hcoeff
  rw [← hu, huC, hcoeff, C_1, mul_one]

private theorem exists_orbit_factor_in_algClosure {F σ : Type*} [Field F] [Finite F]
    {f : MvPolynomial σ F} (hf : Irreducible f) :
    ∃ (s : ℕ) (c : F) (g₁ : MvPolynomial σ (AlgebraicClosure F)),
      0 < s ∧ c ≠ 0 ∧ Irreducible g₁ ∧
      (frobeniusCoeffEquiv F (AlgebraicClosure F) σ ^ s) g₁ = g₁ ∧
      f.map (algebraMap F (AlgebraicClosure F)) =
        C (algebraMap F (AlgebraicClosure F) c) *
          ∏ i ∈ Finset.range s, (frobeniusCoeffEquiv F (AlgebraicClosure F) σ ^ i) g₁ ∧
      (∀ i < s, ∀ j < s, i ≠ j →
        ¬ Associated ((frobeniusCoeffEquiv F (AlgebraicClosure F) σ ^ i) g₁)
          ((frobeniusCoeffEquiv F (AlgebraicClosure F) σ ^ j) g₁)) := by
  classical
  let Ω := AlgebraicClosure F
  let Φ := frobeniusCoeffEquiv F Ω σ
  let fΩ : MvPolynomial σ Ω := f.map (algebraMap F Ω)
  have hfΩ0 : fΩ ≠ 0 := fun h0 ↦
    hf.ne_zero (map_injective _ (algebraMap F Ω).injective (by simpa [fΩ] using h0))
  have hfΩ_nu : ¬ IsUnit fΩ := fun hu ↦
    hf.not_isUnit ((isUnit_iff_totalDegree_eq_zero hf.ne_zero).mpr
      (by rw [← totalDegree_map_eq_of_injective _ (algebraMap F Ω).injective f]
          exact (isUnit_iff_totalDegree_eq_zero hfΩ0).mp hu))
  obtain ⟨g₀, hg₀_irr, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hfΩ_nu hfΩ0
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hg₀_irr.ne_zero
  have hc₀_ne : g₀.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
  let g₁ : MvPolynomial σ Ω := C (g₀.coeff m₀)⁻¹ * g₀
  have hg₁_irr : Irreducible g₁ :=
    (irreducible_isUnit_mul ((IsUnit.mk0 _ (inv_ne_zero hc₀_ne)).map C)).mpr hg₀_irr
  have hg₁_dvd : g₁ ∣ fΩ := by
    obtain ⟨q, hq⟩ := hg₀_dvd
    refine ⟨C (g₀.coeff m₀) * q, ?_⟩
    calc fΩ = g₀ * q := hq
      _ = (C (g₀.coeff m₀)⁻¹ * C (g₀.coeff m₀)) * (g₀ * q) := by
          rw [← C_mul, inv_mul_cancel₀ hc₀_ne, C_1, one_mul]
      _ = g₁ * (C (g₀.coeff m₀) * q) := by dsimp only [g₁]; ring
  have hg₁_m₀ : g₁.coeff m₀ = 1 := by simp [g₁, coeff_C_mul, inv_mul_cancel₀ hc₀_ne]
  have hex_per := exists_pos_frobeniusCoeffEquiv_pow_eq_self g₁
  let s : ℕ := Nat.find hex_per
  have ⟨hs_pos, hs_fix⟩ : 0 < s ∧ (Φ ^ s) g₁ = g₁ := Nat.find_spec hex_per
  have hconj_m₀ : ∀ k, ((Φ ^ k) g₁).coeff m₀ = 1 := fun k ↦ by
    rw [frobeniusCoeffEquiv_pow_apply, coeff_frobeniusCoeffHom_pow, hg₁_m₀, one_pow]
  have hconj_pair : ∀ i < s, ∀ j < s, i ≠ j → ¬ Associated ((Φ ^ i) g₁) ((Φ ^ j) g₁) := by
    intro i hi j hj hij hassoc
    have heq := eq_of_associated_of_coeff_eq_one (hconj_m₀ i) (hconj_m₀ j) hassoc
    have hkill : ∀ a b, a < b → b < s → (Φ ^ a) g₁ = (Φ ^ b) g₁ → False := fun a b hab hbs h ↦
      Nat.find_min hex_per (by omega) ⟨Nat.sub_pos_of_lt hab, (Φ ^ a).injective <| by
        rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, h]⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hkill i j hlt hj heq
    · exact hkill j i hgt hi heq.symm
  let P : MvPolynomial σ Ω := ∏ i ∈ Finset.range s, (Φ ^ i) g₁
  have hΦP : Φ P = P := by
    have hshift : ∀ i ∈ Finset.range s, Φ ((Φ ^ i) g₁) = (Φ ^ (i + 1)) g₁ := fun i _ ↦ by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [map_prod, Finset.prod_congr rfl hshift]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_one_of_ne_zero hs_ne
    have hs_fix' : (Φ ^ s) g₁ = g₁ := hs_fix
    dsimp only [P]
    rw [ht, Finset.prod_range_succ, ← ht, hs_fix', ht, Finset.prod_range_succ', pow_zero,
      AlgEquiv.one_apply, mul_comm]
  obtain ⟨P₀, hP₀_map⟩ := (frobeniusCoeffHom_eq_self_iff P).mp (by simpa [Φ] using hΦP)
  have hconj_prime : ∀ i ∈ Finset.range s, Prime ((Φ ^ i) g₁) := fun i _ ↦
    ((MulEquiv.irreducible_iff (Φ ^ i).toMulEquiv).mpr hg₁_irr).prime
  have hfix_f : ∀ k : ℕ, (Φ ^ k) fΩ = fΩ := fun k ↦ by
    rw [frobeniusCoeffEquiv_pow_apply]; exact frobeniusCoeffHom_pow_map_algebraMap k f
  obtain ⟨Q, hPQ⟩ := finset_prod_dvd_of_pairwise_not_associated hconj_prime
    (fun i hi j hj hij ↦ hconj_pair i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)
    (fun i _ ↦ hfix_f i ▸ map_dvd (Φ ^ i) hg₁_dvd)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hconj_prime i hi).ne_zero
  have hΦQ : Φ Q = Q := mul_left_cancel₀ hP0 <| by
    have h1 := congrArg Φ hPQ
    rw [show Φ fΩ = fΩ from by simpa [Φ] using hfix_f 1, map_mul, hΦP] at h1
    exact h1.symm.trans hPQ
  obtain ⟨Q₀, hQ₀_map⟩ := (frobeniusCoeffHom_eq_self_iff Q).mp (by simpa [Φ] using hΦQ)
  have hf_eq : f = P₀ * Q₀ := map_injective (algebraMap F Ω) (algebraMap F Ω).injective <| by
    rw [map_mul, hP₀_map, hQ₀_map]; exact hPQ
  have hP₀_nu : ¬ IsUnit P₀ := fun hu ↦ hg₁_irr.not_isUnit (isUnit_of_dvd_unit
    (by simpa only [pow_zero, AlgEquiv.one_apply] using
      Finset.dvd_prod_of_mem (fun i ↦ (Φ ^ i) g₁) (Finset.mem_range.mpr hs_pos))
    (hP₀_map ▸ hu.map _))
  have hQ₀_unit := (hf.isUnit_or_isUnit hf_eq).resolve_left hP₀_nu
  let c : F := Q₀.coeff 0
  have hQ₀_eq : Q₀ = C c :=
    totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero hQ₀_unit.ne_zero).mp hQ₀_unit)
  exact ⟨s, c, g₁, hs_pos, fun hc0 ↦ hQ₀_unit.ne_zero (by rw [hQ₀_eq, hc0, C_0]),
    hg₁_irr, hs_fix, by change fΩ = _; rw [hPQ, ← hQ₀_map, hQ₀_eq, map_C, mul_comm], hconj_pair⟩

/-- **Frobenius-conjugate factorization of irreducible multivariate polynomials.** Over a finite
field `F`, every irreducible polynomial `f ∈ F[X_σ]` factors over a canonical finite intermediate
field `E : IntermediateField F (AlgebraicClosure F)` of degree `s = Module.finrank F E > 0` as
`f.map (algebraMap F E) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F E σ ^ i) g`, where `g` is
absolutely irreducible, `f.totalDegree = s * g.totalDegree`, the `s` Frobenius conjugates are
pairwise non-associate, and `s = 1 ↔ f.IsAbsolutelyIrreducible`. -/
theorem exists_frobenius_factorization_of_irreducible {F σ : Type*} [Field F] [Finite F]
    {f : MvPolynomial σ F} (hf : Irreducible f) :
    ∃ (s : ℕ) (E : IntermediateField F (AlgebraicClosure F)) (g : MvPolynomial σ E),
      0 < s ∧ Module.finrank F E = s ∧ g.IsAbsolutelyIrreducible ∧
      f.totalDegree = s * g.totalDegree ∧
      f.map (algebraMap F E) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F E σ ^ i) g ∧
      (∀ i < s, ∀ j < s, i ≠ j →
        ¬ Associated ((frobeniusCoeffHom F E σ ^ i) g) ((frobeniusCoeffHom F E σ ^ j) g)) ∧
      (s = 1 ↔ f.IsAbsolutelyIrreducible) := by
  let _ := Fintype.ofFinite F
  let Ω := AlgebraicClosure F
  let Φ := frobeniusCoeffEquiv F Ω σ
  obtain ⟨s, c, g₁, hs_pos, hc_ne, hg₁_irr, hs_fix, hfactΩ, hconj_pair⟩ :=
    exists_orbit_factor_in_algClosure hf
  let E : IntermediateField F Ω := IntermediateField.frobeniusPow F Ω s
  have hE_eq : E = IntermediateField.fixedField
      (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω ^ s)) :=
    IntermediateField.ext fun x ↦ by
      rw [IntermediateField.mem_frobeniusPow, IntermediateField.mem_fixedField_zpowers_iff,
        AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        Nat.card_eq_fintype_card]
  have hE_fin : Module.finrank F E = s :=
    hE_eq ▸ TauCeti.finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F Ω hs_pos.ne'
  have hE_card : Nat.card E = Fintype.card F ^ s :=
    hE_eq ▸ TauCeti.natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F Ω hs_pos.ne'
  have : Finite E := Nat.finite_of_card_ne_zero
    (by rw [hE_card]; exact pow_ne_zero s Fintype.card_ne_zero)
  obtain ⟨gE, hgE_map⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E Ω)).mpr fun a ha ↦ by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    refine ⟨⟨g₁.coeff m, IntermediateField.mem_frobeniusPow.mpr ?_⟩, rfl⟩
    have hc := congrArg (fun p : MvPolynomial σ Ω ↦ p.coeff m) hs_fix
    rwa [frobeniusCoeffEquiv_pow_apply, coeff_frobeniusCoeffHom_pow] at hc
  obtain ⟨μ, hμ⟩ := FiniteField.unitsMap_norm_surjective F E (Units.mk0 c hc_ne)
  have hμ_prod : ∏ i ∈ Finset.range s, (μ : E) ^ (Nat.card F ^ i) = algebraMap F E c := by
    rw [← show Algebra.norm F (μ : E) = c by simpa [Units.ext_iff] using hμ,
      FiniteField.algebraMap_norm_eq_prod_pow F E (μ : E), hE_fin]
  let g : MvPolynomial σ E := C (μ : E) * gE
  have hg_abs : g.IsAbsolutelyIrreducible := (isAbsolutelyIrreducible_C_mul_iff μ.ne_zero).mpr
    ((isAbsolutelyIrreducible_iff_of_isAlgClosed Ω).mpr (hgE_map.symm ▸ hg₁_irr))
  have hmap_term : ∀ k : ℕ, ((frobeniusCoeffHom F E σ ^ k) g).map (algebraMap E Ω) =
      C (algebraMap E Ω ((μ : E) ^ (Nat.card F ^ k))) * (Φ ^ k) g₁ := fun k ↦ by
    dsimp only [g]; rw [map_mul, frobeniusCoeffHom_pow_C, map_mul, map_C]
    congr 1
    have hcomm := frobeniusCoeffHom_pow_map_comm (F := F) (IsScalarTower.toAlgHom F E Ω) k gE
    change ((frobeniusCoeffHom F E σ ^ k) gE).map (algebraMap E Ω) =
      (frobeniusCoeffHom F Ω σ ^ k) (gE.map (algebraMap E Ω)) at hcomm
    rw [hcomm, hgE_map, ← frobeniusCoeffEquiv_pow_apply]
  have hfact_E : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range s, (frobeniusCoeffHom F E σ ^ i) g := by
    apply map_injective (algebraMap E Ω) (algebraMap E Ω).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq F E Ω, map_prod,
      Finset.prod_congr rfl fun i _ ↦ hmap_term i, Finset.prod_mul_distrib, ← map_prod,
      ← map_prod, hμ_prod, ← IsScalarTower.algebraMap_apply F E Ω, hfactΩ]
  have hg_pair : ∀ i < s, ∀ j < s, i ≠ j →
      ¬ Associated ((frobeniusCoeffHom F E σ ^ i) g) ((frobeniusCoeffHom F E σ ^ j) g) := by
    intro i hi j hj hij hassoc
    have hrel : ∀ k, Associated (((frobeniusCoeffHom F E σ ^ k) g).map (algebraMap E Ω))
        ((Φ ^ k) g₁) := fun k ↦ hmap_term k ▸ associated_unit_mul_left _ _
          (((IsUnit.mk0 _ (pow_ne_zero _ μ.ne_zero)).map (algebraMap E Ω)).map C)
    exact hconj_pair i hi j hj hij
      ((hrel i).symm.trans ((hassoc.map (MvPolynomial.map (algebraMap E Ω))).trans (hrel j)))
  have hdeg_eq : f.totalDegree = s * g.totalDegree := by
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    have hconj_deg : ∀ k : ℕ, ((frobeniusCoeffHom F E σ ^ k) g).totalDegree = g.totalDegree := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [← frobeniusCoeffEquiv_pow_apply, pow_succ', AlgEquiv.mul_apply,
          totalDegree_frobeniusCoeffEquiv, frobeniusCoeffEquiv_pow_apply, ih]
    have hconj_ne : ∀ k : ℕ, (frobeniusCoeffHom F E σ ^ k) g ≠ 0 := fun k h0 ↦
      hg_abs.ne_zero ((frobeniusCoeffEquiv F E σ ^ k).injective
        (by rw [frobeniusCoeffEquiv_pow_apply, h0, map_zero]))
    have hprod_deg : ∀ n : ℕ,
        (∏ i ∈ Finset.range n, (frobeniusCoeffHom F E σ ^ i) g).totalDegree = n * g.totalDegree :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ,
            totalDegree_mul_of_isDomain (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hconj_ne i)
              (hconj_ne n), ih, hconj_deg n, Nat.add_one_mul]
    rw [← totalDegree_map_eq_of_injective _ (algebraMap F E).injective f, hfact_E, hprod_deg]
  have hs_one_iff : s = 1 ↔ f.IsAbsolutelyIrreducible := by
    refine ⟨fun hs1 ↦ ?_, fun habs ↦ ?_⟩
    · rw [hs1, Finset.range_one, Finset.prod_singleton, pow_zero, AlgHom.one_apply] at hfact_E
      exact isAbsolutelyIrreducible_map_iff.mp (hfact_E ▸ hg_abs)
    · by_contra hs_ne
      have hsplit : f.map (algebraMap F Ω) =
          g₁ * (C (algebraMap F Ω c) * ∏ i ∈ (Finset.range s).erase 0, (Φ ^ i) g₁) := by
        rw [hfactΩ, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hs_pos), pow_zero,
          AlgEquiv.one_apply]; ring
      refine (((isAbsolutelyIrreducible_iff_of_isAlgClosed Ω).mp habs).isUnit_or_isUnit
        hsplit).elim hg₁_irr.not_isUnit fun hu ↦
          ((MulEquiv.irreducible_iff (Φ ^ 1).toMulEquiv).mpr hg₁_irr).not_isUnit
            (isUnit_of_dvd_unit (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
              (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩)) _) hu)
  exact ⟨s, E, g, hs_pos, hE_fin, hg_abs, hdeg_eq, hfact_E, hg_pair, hs_one_iff⟩

/-- **Homogeneous Frobenius-conjugate factorization.** If `f ∈ F[X_σ]` is homogeneous of degree `n`
and irreducible over a finite field `F`, then the absolutely irreducible Frobenius factor `g` over
the canonical degree-`s` intermediate field `E` is homogeneous of positive degree `m` with
`s * m = n`. -/
theorem exists_frobenius_factorization_of_irreducible_isHomogeneous {F σ : Type*} [Field F]
    [Finite F] {f : MvPolynomial σ F} {n : ℕ} (hfh : f.IsHomogeneous n) (hf : Irreducible f) :
    ∃ (s m : ℕ) (E : IntermediateField F (AlgebraicClosure F)) (g : MvPolynomial σ E),
      0 < s ∧ 0 < m ∧ s * m = n ∧ Module.finrank F E = s ∧
      g.IsHomogeneous m ∧ g.IsAbsolutelyIrreducible ∧
      f.map (algebraMap F E) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F E σ ^ i) g ∧
      (∀ i < s, ∀ j < s, i ≠ j →
        ¬ Associated ((frobeniusCoeffHom F E σ ^ i) g) ((frobeniusCoeffHom F E σ ^ j) g)) ∧
      (s = 1 ↔ f.IsAbsolutelyIrreducible) := by
  obtain ⟨s, E, g, hs_pos, hE_fin, hg_abs, hdeg, hfact, hpair, hs_iff⟩ :=
    exists_frobenius_factorization_of_irreducible hf
  have hfm_ne : f.map (algebraMap F E) ≠ 0 :=
    fun h0 ↦ hf.ne_zero (map_injective _ (algebraMap F E).injective (by simpa using h0))
  obtain ⟨r, hr⟩ : g ∣ f.map (algebraMap F E) := hfact.symm ▸ by
    simpa only [pow_zero, AlgHom.one_apply] using
      Finset.dvd_prod_of_mem (fun i ↦ (frobeniusCoeffHom F E σ ^ i) g) (Finset.mem_range.mpr hs_pos)
  exact ⟨s, g.totalDegree, E, g, hs_pos, hg_abs.totalDegree_pos,
    by rw [← hdeg, hfh.totalDegree hf.ne_zero], hE_fin,
    (hr ▸ hfh.map (algebraMap F E)).of_mul_left (right_ne_zero_of_mul (hr ▸ hfm_ne)),
    hg_abs, hfact, hpair, hs_iff⟩

private theorem associated_of_associated_map {E L σ : Type*} [Field E] [Field L] (ψ : E →+* L)
    {p q : MvPolynomial σ E} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : Associated (p.map ψ) (q.map ψ)) : Associated p q := by
  obtain ⟨u, hu⟩ := h
  have huC : (u : MvPolynomial σ L) = C ((u : MvPolynomial σ L).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hp
  have hpm₀ : p.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
  have hc_eq : (u : MvPolynomial σ L).coeff 0 = ψ (q.coeff m₀ * (p.coeff m₀)⁻¹) := by
    have hm := congrArg (fun r : MvPolynomial σ L ↦ r.coeff m₀) hu
    rw [huC, mul_comm, coeff_C_mul, coeff_map, coeff_map] at hm
    apply mul_right_cancel₀ ((map_ne_zero ψ).mpr hpm₀)
    rw [hm, map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ ((map_ne_zero ψ).mpr hpm₀), mul_one]
  have hq_eq : p * C (q.coeff m₀ * (p.coeff m₀)⁻¹) = q :=
    map_injective ψ ψ.injective (by rw [map_mul, map_C, ← hc_eq, ← huC]; exact hu)
  have hqm₀ : q.coeff m₀ ≠ 0 := fun h0 ↦ hq (by rw [← hq_eq, h0, zero_mul, C_0, mul_zero])
  exact ⟨((IsUnit.mk0 _ (mul_ne_zero hqm₀ (inv_ne_zero hpm₀))).map C).unit, hq_eq⟩

/-- **Transfer of Frobenius-conjugate factorization along any `F`-algebra embedding.** Given a
Frobenius-conjugate factorization over a finite extension `E / F` of degree `s`, the same
factorization transfers into any field extension `L / F` (not necessarily finite) via any
`F`-algebra embedding `ψ : E →ₐ[F] L`. -/
theorem exists_frobenius_factorization_of_algHom {F E L σ : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Finite E] [Field L] [Algebra F L]
    (ψ : E →ₐ[F] L) {f : MvPolynomial σ F} {g : MvPolynomial σ E} {s : ℕ}
    (hg_abs : g.IsAbsolutelyIrreducible)
    (hfact : f.map (algebraMap F E) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F E σ ^ i) g)
    (hpair : ∀ i < s, ∀ j < s, i ≠ j →
      ¬ Associated ((frobeniusCoeffHom F E σ ^ i) g) ((frobeniusCoeffHom F E σ ^ j) g)) :
    ∃ gL : MvPolynomial σ L,
      gL.IsAbsolutelyIrreducible ∧ gL.totalDegree = g.totalDegree ∧
      (∀ d, g.IsHomogeneous d → gL.IsHomogeneous d) ∧
      f.map (algebraMap F L) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F L σ ^ i) gL ∧
      (∀ i < s, ∀ j < s, i ≠ j →
        ¬ Associated ((frobeniusCoeffHom F L σ ^ i) gL) ((frobeniusCoeffHom F L σ ^ j) gL)) := by
  let _ : Algebra E L := ψ.toRingHom.toAlgebra
  refine ⟨g.map ψ.toRingHom, ?_, totalDegree_map_eq_of_injective _ ψ.injective g,
    fun d hd ↦ hd.map ψ.toRingHom, ?_, ?_⟩
  · change (g.map (algebraMap E L)).IsAbsolutelyIrreducible; exact hg_abs.map
  · have h1 := congrArg (MvPolynomial.map ψ.toRingHom) hfact
    rw [map_map, map_prod, show ψ.toRingHom.comp (algebraMap F E) = algebraMap F L from
      RingHom.ext fun x ↦ ψ.commutes x] at h1
    exact h1.trans (Finset.prod_congr rfl fun i _ ↦ frobeniusCoeffHom_pow_map_comm ψ i g)
  · intro i hi j hj hij hassoc
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    have hne : ∀ k, (frobeniusCoeffHom F E σ ^ k) g ≠ 0 := fun k h0 ↦
      hg_abs.ne_zero ((frobeniusCoeffEquiv F E σ ^ k).injective
        (by rw [frobeniusCoeffEquiv_pow_apply, h0, map_zero]))
    rw [← frobeniusCoeffHom_pow_map_comm ψ i g, ← frobeniusCoeffHom_pow_map_comm ψ j g] at hassoc
    exact hpair i hi j hj hij (associated_of_associated_map ψ.toRingHom (hne i) (hne j) hassoc)

/-- **Transfer of Frobenius-conjugate factorization to any finite extension of divisible degree.**
Given a Frobenius-conjugate factorization over a finite extension `E / F` of degree `s`, the same
factorization transfers into any finite field extension `L / F` with `s ∣ Module.finrank F L`. -/
theorem exists_frobenius_factorization_in_extension {F E L σ : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Finite E] [Field L] [Algebra F L] [Finite L]
    {f : MvPolynomial σ F} {g : MvPolynomial σ E} {s : ℕ}
    (hE : Module.finrank F E = s) (hdvd : s ∣ Module.finrank F L)
    (hg_abs : g.IsAbsolutelyIrreducible)
    (hfact : f.map (algebraMap F E) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F E σ ^ i) g)
    (hpair : ∀ i < s, ∀ j < s, i ≠ j →
      ¬ Associated ((frobeniusCoeffHom F E σ ^ i) g) ((frobeniusCoeffHom F E σ ^ j) g)) :
    ∃ gL : MvPolynomial σ L,
      gL.IsAbsolutelyIrreducible ∧ gL.totalDegree = g.totalDegree ∧
      (∀ d, g.IsHomogeneous d → gL.IsHomogeneous d) ∧
      f.map (algebraMap F L) = ∏ i ∈ Finset.range s, (frobeniusCoeffHom F L σ ^ i) gL ∧
      (∀ i < s, ∀ j < s, i ≠ j →
        ¬ Associated ((frobeniusCoeffHom F L σ ^ i) gL) ((frobeniusCoeffHom F L σ ^ j) gL)) := by
  obtain ⟨ψ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := E) (L := L)
    (hE.symm ▸ hdvd)
  exact exists_frobenius_factorization_of_algHom ψ hg_abs hfact hpair

end FrobeniusFactorization

/-! ### 4. Linear Forms, Prime-Degree Splitting, Rational Zero Subspace, and Pencils -/

section PrimeDegreeLinearForms

/-- A homogeneous polynomial of degree `1` is additive under evaluation. -/
theorem IsHomogeneous.eval_add_of_one {R σ : Type*} [CommSemiring R] {L : MvPolynomial σ R}
    (hL : L.IsHomogeneous 1) (u v : σ → R) :
    eval (u + v) L = eval u L + eval v L := by
  classical
  conv_lhs => rw [L.as_sum, map_sum]
  conv_rhs => rw [L.as_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.sum (fun _ k ↦ k) = 1 := by
    simpa [Finsupp.weight_apply] using hL (mem_support_iff.mp hs)
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff s).mp hdeg
  simp [eval_monomial, mul_add]

/-- A homogeneous polynomial of degree `1` is additive under `aeval` in any commutative algebra. -/
theorem IsHomogeneous.aeval_add_of_one {R A σ : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {L : MvPolynomial σ R} (hL : L.IsHomogeneous 1) (u v : σ → A) :
    _root_.MvPolynomial.aeval (u + v) L =
      _root_.MvPolynomial.aeval u L + _root_.MvPolynomial.aeval v L := by
  simpa only [aeval_def, ← eval_map] using (hL.map (algebraMap R A)).eval_add_of_one u v

/-- Given a homogeneous linear form `L ∈ E[X_σ]` over an `F`-algebra `E`, `hL.linearFormEval F` is
the `F`-linear map `(σ → F) →ₗ[F] E` sending `v ↦ eval (algebraMap F E ∘ v) L`. -/
@[expose] noncomputable def IsHomogeneous.linearFormEval (F : Type*) {E σ : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] {L : MvPolynomial σ E} (hL : L.IsHomogeneous 1) :
    (σ → F) →ₗ[F] E where
  toFun v := eval (algebraMap F E ∘ v) L
  map_add' u v := by
    rw [show algebraMap F E ∘ (u + v) = algebraMap F E ∘ u + algebraMap F E ∘ v from
      _root_.funext fun i ↦ by simp, hL.eval_add_of_one]
  map_smul' c v := by
    rw [show algebraMap F E ∘ (c • v) = (algebraMap F E c) • (algebraMap F E ∘ v) from
      _root_.funext fun i ↦ by simp [Algebra.smul_def], hL.eval_smul, pow_one, RingHom.id_apply,
      Algebra.smul_def]

/-- Unfolding formula for `MvPolynomial.IsHomogeneous.linearFormEval`. -/
theorem IsHomogeneous.linearFormEval_def (F : Type*) {E σ : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] {L : MvPolynomial σ E} (hL : L.IsHomogeneous 1) (v : σ → F) :
    hL.linearFormEval F v = eval (algebraMap F E ∘ v) L := rfl

@[simp, grind =]
theorem IsHomogeneous.linearFormEval_apply (F : Type*) {E σ : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] {L : MvPolynomial σ E} (hL : L.IsHomogeneous 1) (v : σ → F) :
    hL.linearFormEval F v = eval (algebraMap F E ∘ v) L := rfl

/-- If `f ∈ F[X_σ]` factors over a finite extension `E / F` as the product of the `[E : F]`
Frobenius conjugates of `g ∈ E[X_σ]`, then
`eval v f = Algebra.norm F (eval (algebraMap F E ∘ v) g)`. -/
theorem eval_eq_norm_of_frobenius_prod {F E σ : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Finite E] {f : MvPolynomial σ F} {g : MvPolynomial σ E}
    (hfact : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range (Module.finrank F E), (frobeniusCoeffHom F E σ ^ i) g)
    (v : σ → F) :
    eval v f = Algebra.norm F (eval (algebraMap F E ∘ v) g) := by
  apply (algebraMap F E).injective
  rw [FiniteField.algebraMap_norm_eq_prod_pow F E,
    show algebraMap F E (eval v f) = eval (algebraMap F E ∘ v) (f.map (algebraMap F E)) by
      rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]; rfl,
    hfact, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ eval_frobeniusCoeffHom_pow_algebraMap i g v

/-- Under a Frobenius-conjugate product factorization over a finite field extension `E / F`, an
`F`-rational point `v : σ → F` is a zero of `f` if and only if it is a zero of `g`. -/
theorem eval_eq_zero_iff_eval_linearForm_eq_zero {F E σ : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Finite E] {f : MvPolynomial σ F} {g : MvPolynomial σ E}
    (hfact : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range (Module.finrank F E), (frobeniusCoeffHom F E σ ^ i) g)
    (v : σ → F) :
    eval v f = 0 ↔ eval (algebraMap F E ∘ v) g = 0 := by
  rw [eval_eq_norm_of_frobenius_prod hfact v, Algebra.norm_eq_zero_iff]

/-- **Translation invariance of a Frobenius linear-form product along rational zeros.** Suppose
`f ∈ F[X_σ]` splits over a finite extension `E / F` as the Frobenius-conjugate product of a
homogeneous linear form `L ∈ E[X_σ]`. Then for any commutative `F`-algebra `A`, any `u : σ → A`,
and any `v₀ : σ → F` with `eval v₀ f = 0`, we have `aeval (u + algebraMap F A ∘ v₀) f = aeval u f`.
-/
theorem aeval_add_of_frobenius_prod_linearForm {F E A σ : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Finite E] [CommRing A] [Algebra F A] {f : MvPolynomial σ F}
    {L : MvPolynomial σ E} (hL : L.IsHomogeneous 1)
    (hfact : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range (Module.finrank F E), (frobeniusCoeffHom F E σ ^ i) L)
    (u : σ → A) {v₀ : σ → F} (hv₀ : eval v₀ f = 0) :
    aeval (u + algebraMap F A ∘ v₀) f = aeval u f := by
  open scoped TensorProduct in
  obtain ⟨r, hr⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  let ι : A →ₐ[F] A ⊗[F] E := Algebra.TensorProduct.includeLeft
  let ιR : E →ₐ[F] A ⊗[F] E := Algebra.TensorProduct.includeRight
  apply (show Function.Injective ι from fun a₁ a₂ ha ↦ by
    simpa [ι, Algebra.TensorProduct.includeLeft_apply, hr1] using
      congrArg (fun x ↦ TensorProduct.rid F A (LinearMap.lTensor A r x)) ha)
  let _ : Algebra E (A ⊗[F] E) := ιR.toRingHom.toAlgebra
  have hst : IsScalarTower F E (A ⊗[F] E) := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change ι (algebraMap F A x) = ιR (algebraMap F E x)
    simp [ι, ιR, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.algebraMap_eq_smul_one]
  have hbridge : ∀ w : σ → A, ι (aeval w f) = aeval (ι ∘ w) (f.map (algebraMap F E)) := fun w ↦ by
    change ι.toRingHom (aeval w f) = _
    rw [map_aeval, coe_eval₂Hom, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq F E (A ⊗[F] E)]
    congr 1
  rw [hbridge, hbridge, hfact, map_prod, map_prod]
  have hv₀L := (eval_eq_zero_iff_eval_linearForm_eq_zero hfact v₀).mp hv₀
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsplit : ι ∘ (u + algebraMap F A ∘ v₀) =
      ι ∘ u + algebraMap E (A ⊗[F] E) ∘ (algebraMap F E ∘ v₀) := funext fun j ↦ by
    simp only [Function.comp_apply, Pi.add_apply, map_add, AlgHom.commutes,
      IsScalarTower.algebraMap_apply F E (A ⊗[F] E)]
  have hzero : aeval (algebraMap E (A ⊗[F] E) ∘ (algebraMap F E ∘ v₀))
      ((frobeniusCoeffHom F E σ ^ i) L) = 0 := by
    rw [show aeval (algebraMap E (A ⊗[F] E) ∘ (algebraMap F E ∘ v₀))
        ((frobeniusCoeffHom F E σ ^ i) L) =
        algebraMap E (A ⊗[F] E) (eval (algebraMap F E ∘ v₀) ((frobeniusCoeffHom F E σ ^ i) L)) by
      rw [aeval_def, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]; rfl,
      eval_frobeniusCoeffHom_pow_algebraMap, hv₀L,
      zero_pow (pow_pos (Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩) i).ne', map_zero]
  rw [hsplit, (hL.frobeniusCoeffHom_pow i).aeval_add_of_one, hzero, add_zero]

/-- **Prime-degree Frobenius linear-form factorization.** Over a finite field `F`, if `f ∈ F[X_σ]`
is homogeneous of prime degree `r`, irreducible over `F`, and not absolutely irreducible, then
there exist a canonical degree-`r` intermediate field `E : IntermediateField F (AlgebraicClosure F)`
and a nonzero homogeneous linear form `L ∈ E[X_σ]` such that
`f.map (algebraMap F E) = ∏ i ∈ Finset.range r, (frobeniusCoeffHom F E σ ^ i) L`, with pairwise
non-associate conjugates. -/
theorem exists_prime_frobenius_linearForm_factorization {F σ : Type*} [Field F] [Finite F]
    {f : MvPolynomial σ F} {r : ℕ} (hr : Nat.Prime r) (hfh : f.IsHomogeneous r)
    (hf : Irreducible f) (hnotabs : ¬ f.IsAbsolutelyIrreducible) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (L : MvPolynomial σ E),
      Module.finrank F E = r ∧ L.IsHomogeneous 1 ∧ L ≠ 0 ∧
      f.map (algebraMap F E) = ∏ i ∈ Finset.range r, (frobeniusCoeffHom F E σ ^ i) L ∧
      (∀ i < r, ∀ j < r, i ≠ j →
        ¬ Associated ((frobeniusCoeffHom F E σ ^ i) L) ((frobeniusCoeffHom F E σ ^ j) L)) := by
  obtain ⟨s, m, E, L, _, _, hsm, hE_fin, hL_hom, hL_abs, hfact, hpair, hs_iff⟩ :=
    exists_frobenius_factorization_of_irreducible_isHomogeneous hfh hf
  have hs_eq : s = r := (hr.eq_one_or_self_of_dvd s ⟨m, hsm.symm⟩).resolve_left
    fun hs1 ↦ hnotabs (hs_iff.mp hs1)
  have hm_eq : m = 1 :=
    Nat.eq_of_mul_eq_mul_left hr.pos ((hs_eq ▸ hsm).trans (mul_one r).symm)
  subst hs_eq; subst hm_eq
  exact ⟨E, L, hE_fin, hL_hom, hL_abs.ne_zero, hfact, hpair⟩

/-- **Rational zero locus of a prime-degree irreducible non-absolutely-irreducible form.** If
`f ∈ F[X_σ]` is homogeneous of prime degree `r`, irreducible over `F`, and not absolutely
irreducible, then its `F`-rational zero set `{v : σ → F | eval v f = 0}` is an `F`-linear subspace
`W : Submodule F (σ → F)`, whose codimension satisfies `2 ≤ Module.finrank F ((σ → F) ⧸ W) ≤ r`
whenever `σ` is finite. -/
theorem exists_submodule_zeroSet_of_prime_degree_not_isAbsolutelyIrreducible {F σ : Type*}
    [Field F] [Finite F] {f : MvPolynomial σ F} {r : ℕ} (hr : Nat.Prime r)
    (hfh : f.IsHomogeneous r) (hf : Irreducible f) (hnotabs : ¬ f.IsAbsolutelyIrreducible) :
    ∃ W : Submodule F (σ → F),
      {v : σ → F | eval v f = 0} = (W : Set (σ → F)) ∧
      (∀ [Finite σ],
        2 ≤ Module.finrank F ((σ → F) ⧸ W) ∧ Module.finrank F ((σ → F) ⧸ W) ≤ r) := by
  obtain ⟨E, L, hE_fin, hL_hom, hL_ne, hfact, _⟩ :=
    exists_prime_frobenius_linearForm_factorization hr hfh hf hnotabs
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE_fin]; exact hr.pos)
  have : Finite E := Module.finite_of_finite F
  let φ : (σ → F) →ₗ[F] E := hL_hom.linearFormEval F
  refine ⟨LinearMap.ker φ, Set.ext fun v ↦ ?_, fun {_} ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, IsHomogeneous.linearFormEval_apply]
    exact eval_eq_zero_iff_eval_linearForm_eq_zero (hE_fin.symm ▸ hfact) v
  · rw [LinearEquiv.finrank_eq φ.quotKerEquivRange]
    refine ⟨?_, (Submodule.finrank_le _).trans hE_fin.le⟩
    by_contra! hlt
    have hspan : ∃ α : E, LinearMap.range φ ≤ Submodule.span F {α} := by
      rcases Nat.eq_zero_or_pos (Module.finrank F (LinearMap.range φ)) with h0 | hpos
      · exact ⟨0, by rw [Submodule.finrank_eq_zero.mp h0]; exact bot_le⟩
      · have h1 : Module.finrank F (LinearMap.range φ) = 1 := by omega
        obtain ⟨α, hα_mem, hα_ne⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.range φ) fun hbot ↦ by
            rw [hbot, finrank_bot] at h1; omega
        exact ⟨α, (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem))
          (by rw [finrank_span_singleton hα_ne, h1])).symm.le⟩
    obtain ⟨α, hα⟩ := hspan
    classical
    have : Fintype σ := Fintype.ofFinite σ
    have hcoeff_ex : ∀ i : σ, ∃ c : F, algebraMap F E c * α = L.coeff (Finsupp.single i 1) := by
      intro i
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hα ⟨Pi.single i 1, by
        change eval (algebraMap F E ∘ Pi.single i (1 : F)) L = L.coeff (Finsupp.single i 1)
        rw [show algebraMap F E ∘ Pi.single i (1 : F) = Pi.single i (1 : E) from funext fun j ↦ by
          by_cases hj : j = i <;> simp [hj], ← hL_hom.coeff_single_eq_eval i]⟩)
      exact ⟨c, by simpa [Algebra.smul_def] using hc⟩
    choose c hc using hcoeff_ex
    let L₀ : MvPolynomial σ F := ∑ i : σ, C (c i) * X i
    have hL_eq : L = C α * L₀.map (algebraMap F E) := by
      rw [(homogeneousComponent_eq_self hL_hom).symm.trans (homogeneousComponent_one_eq_sum L),
        map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, map_C, map_X, ← mul_assoc, ← C_mul, mul_comm α, hc i, smul_eq_C_mul]
    have hL₀_hom : L₀.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (isHomogeneous_C σ (c i)).mul (isHomogeneous_X F i)
    have hL₀_ne : L₀ ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, map_zero, mul_zero])
    have hf_pow : f = C (Algebra.norm F α) * L₀ ^ r := by
      apply map_injective (algebraMap F E) (algebraMap F E).injective
      rw [hfact, map_mul, map_C, map_pow, FiniteField.algebraMap_norm_eq_prod_pow F E α,
        hE_fin, map_prod, show (L₀.map (algebraMap F E)) ^ r =
          ∏ _i ∈ Finset.range r, L₀.map (algebraMap F E) from by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [hL_eq, map_mul, frobeniusCoeffHom_pow_C, frobeniusCoeffHom_pow_map_algebraMap]
    have hL₀_nu : ¬ IsUnit L₀ := fun hu ↦
      one_ne_zero (hL₀_hom.totalDegree hL₀_ne ▸ (isUnit_iff_totalDegree_eq_zero hL₀_ne).mp hu)
    have hr2 := hr.two_le
    have hf_split : f = L₀ * (C (Algebra.norm F α) * L₀ ^ (r - 1)) := by
      rw [hf_pow]; conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
      ring
    exact (hf.isUnit_or_isUnit hf_split).elim hL₀_nu fun hu ↦
      hL₀_nu (isUnit_of_dvd_unit (dvd_mul_of_dvd_right (dvd_pow_self L₀ (by omega)) _) hu)

/-- **Algebra-level translation invariance along rational zeros (prime-degree case).** If
`f ∈ F[X_σ]` is homogeneous of prime degree `r`, irreducible over `F`, and not absolutely
irreducible, then for every commutative `F`-algebra `A`, every `u : σ → A`, and every `v₀ : σ → F`
with `eval v₀ f = 0`, we have `aeval (u + algebraMap F A ∘ v₀) f = aeval u f`. -/
theorem aeval_add_of_prime_degree_not_isAbsolutelyIrreducible {F A σ : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {f : MvPolynomial σ F} {r : ℕ} (hr : Nat.Prime r)
    (hfh : f.IsHomogeneous r) (hf : Irreducible f) (hnotabs : ¬ f.IsAbsolutelyIrreducible)
    (u : σ → A) {v₀ : σ → F} (hv₀ : eval v₀ f = 0) :
    aeval (u + algebraMap F A ∘ v₀) f = aeval u f := by
  obtain ⟨E, L, hE_fin, hL_hom, _, hfact, _⟩ :=
    exists_prime_frobenius_linearForm_factorization hr hfh hf hnotabs
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE_fin]; exact hr.pos)
  have : Finite E := Module.finite_of_finite F
  exact aeval_add_of_frobenius_prod_linearForm hL_hom (hE_fin.symm ▸ hfact) u hv₀

private theorem pencil_map_eq_C_mul_prod {F E σ : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Finite E] {f : MvPolynomial σ F} {L : MvPolynomial σ E}
    (hL : L.IsHomogeneous 1)
    (hfact : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range (Module.finrank F E), (frobeniusCoeffHom F E σ ^ i) L)
    (v₁ v₂ : σ → F) (ha₁ : eval (algebraMap F E ∘ v₁) L ≠ 0) :
    (aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f).map
        (algebraMap F E) =
      Polynomial.C (algebraMap F E (eval v₁ f)) *
        ∏ k ∈ Finset.range (Module.finrank F E),
          (Polynomial.X - Polynomial.C
            (((eval (algebraMap F E ∘ v₁) L)⁻¹ * eval (algebraMap F E ∘ v₂) L) ^
              (Nat.card F ^ k))) := by
  let ψ : Polynomial F →+* Polynomial E := Polynomial.mapRingHom (algebraMap F E)
  have h1 : (aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f).map
      (algebraMap F E) =
      aeval (fun i ↦ Polynomial.C (algebraMap F E (v₁ i)) * Polynomial.X -
        Polynomial.C (algebraMap F E (v₂ i))) (f.map (algebraMap F E)) := by
    change ψ (aeval _ f) = _
    rw [map_aeval, coe_eval₂Hom, aeval_def, eval₂_map]
    congr 1
    · exact RingHom.ext fun x ↦ by simp [ψ, Polynomial.algebraMap_eq]
    · exact funext fun i ↦ by simp [ψ]
  rw [h1, hfact, map_prod, eval_eq_norm_of_frobenius_prod hfact v₁,
    FiniteField.algebraMap_norm_eq_prod_pow F E, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hvec : (fun i ↦ Polynomial.C (algebraMap F E (v₁ i)) * Polynomial.X -
      Polynomial.C (algebraMap F E (v₂ i))) =
      (Polynomial.X : Polynomial E) • (Polynomial.C ∘ (algebraMap F E ∘ v₁)) +
        (-1 : Polynomial E) • (Polynomial.C ∘ (algebraMap F E ∘ v₂)) := funext fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, neg_mul, one_mul,
      sub_eq_add_neg, mul_comm]
  have hevC : ∀ w : σ → E, aeval (Polynomial.C ∘ w) ((frobeniusCoeffHom F E σ ^ k) L) =
      Polynomial.C (eval w ((frobeniusCoeffHom F E σ ^ k) L)) := fun w ↦ by
    rw [aeval_def, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]; rfl
  have hLk := hL.frobeniusCoeffHom_pow (F := F) k
  rw [hvec, hLk.aeval_add_of_one, hLk.aeval_smul_of_algebra, hLk.aeval_smul_of_algebra, pow_one,
    pow_one, hevC, hevC, eval_frobeniusCoeffHom_pow_algebraMap,
    eval_frobeniusCoeffHom_pow_algebraMap]
  simp only [smul_eq_mul, neg_mul, one_mul, mul_sub, ← Polynomial.C_mul, mul_pow]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha₁, one_pow, one_mul, mul_comm Polynomial.X,
    sub_eq_add_neg]

private theorem injOn_pow_card_pow_range_prime {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Finite E] {r : ℕ} (hr : Nat.Prime r) (hE_fin : Module.finrank F E = r)
    {α : E} (hα_notF : α ∉ Set.range (algebraMap F E)) :
    Set.InjOn (fun k : ℕ ↦ α ^ (Nat.card F ^ k)) (Finset.range r : Set ℕ) := by
  let _ := Fintype.ofFinite F
  have hdiff : ∀ a b, a < b → b < r → α ^ (Nat.card F ^ a) = α ^ (Nat.card F ^ b) → False := by
    intro a b hab hbr heq
    have hpow_fix : α ^ (Nat.card F ^ (b - a)) = α :=
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ a).injective <| by
        rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
        dsimp only
        rw [← pow_mul, ← Nat.card_eq_fintype_card, ← pow_add, Nat.sub_add_cancel hab.le]
        exact heq.symm
    have hgcd : Nat.gcd (b - a) r = 1 :=
      (hr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hab) (by omega))).symm.gcd_eq_one
    have hbot : IntermediateField.frobeniusPow F E (b - a) = ⊥ := by
      rw [IntermediateField.frobeniusPow_eq_gcd, hE_fin, hgcd, IntermediateField.frobeniusPow_one]
    exact hα_notF (IntermediateField.mem_bot.mp
      (hbot ▸ IntermediateField.mem_frobeniusPow.mpr hpow_fix))
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdiff i j hlt hj hij
  · exact hdiff j i hgt hi hij.symm

/-- **Irreducibility of linear pencils of prime-degree anisotropic Frobenius-splitting forms.**
If `f ∈ F[X_σ]` is homogeneous of prime degree `r`, irreducible, not absolutely irreducible, and
anisotropic (`∀ v, eval v f = 0 → v = 0`), then for any `v₁, v₂ : σ → F` with `v₁ ≠ 0` and
`∀ c : F, v₂ ≠ c • v₁`, the univariate pencil polynomial
`aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f` is irreducible in
`Polynomial F` of degree `r`. -/
theorem irreducible_pencil_of_prime_degree_not_isAbsolutelyIrreducible {F σ : Type*} [Field F]
    [Finite F] {f : MvPolynomial σ F} {r : ℕ} (hr : Nat.Prime r) (hfh : f.IsHomogeneous r)
    (hf : Irreducible f) (hnotabs : ¬ f.IsAbsolutelyIrreducible)
    (haniso : ∀ v : σ → F, eval v f = 0 → v = 0)
    {v₁ v₂ : σ → F} (hv₁ : v₁ ≠ 0) (hindep : ∀ c : F, v₂ ≠ c • v₁) :
    let p : Polynomial F :=
      aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f
    Irreducible p ∧ p.natDegree = r := by
  classical
  intro p
  obtain ⟨E, L, hE_fin, hL_hom, _, hfact, _⟩ :=
    exists_prime_frobenius_linearForm_factorization hr hfh hf hnotabs
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE_fin]; exact hr.pos)
  have : Finite E := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  have hfact' : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range (Module.finrank F E), (frobeniusCoeffHom F E σ ^ i) L :=
    hE_fin.symm ▸ hfact
  set a₁ : E := eval (algebraMap F E ∘ v₁) L
  set a₂ : E := eval (algebraMap F E ∘ v₂) L
  have ha₁ : a₁ ≠ 0 := fun h0 ↦
    hv₁ (haniso v₁ ((eval_eq_zero_iff_eval_linearForm_eq_zero hfact' v₁).mpr h0))
  set α : E := a₁⁻¹ * a₂
  have hα_notF : α ∉ Set.range (algebraMap F E) := fun ⟨c, hc⟩ ↦ by
    have hzeroL : eval (algebraMap F E ∘ (v₂ - c • v₁)) L = 0 := by
      have hlin := (hL_hom.linearFormEval F).map_sub v₂ (c • v₁)
      rw [LinearMap.map_smul, IsHomogeneous.linearFormEval_apply,
        IsHomogeneous.linearFormEval_apply, IsHomogeneous.linearFormEval_apply] at hlin
      rw [hlin, Algebra.smul_def, hc]
      change a₂ - (a₁⁻¹ * a₂) * a₁ = 0
      rw [mul_comm a₁⁻¹ a₂, mul_assoc, inv_mul_cancel₀ ha₁, mul_one, sub_self]
    exact hindep c (sub_eq_zero.mp (haniso _
      ((eval_eq_zero_iff_eval_linearForm_eq_zero hfact' _).mpr hzeroL)))
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hmin_deg : (minpoly F α).natDegree = r := by
    refine (hr.eq_one_or_self_of_dvd _ ?_).resolve_left fun h1 ↦ ?_
    · rw [← hE_fin, ← IntermediateField.adjoin.finrank hα_int]
      exact ⟨Module.finrank F⟮α⟯ E, (Module.finrank_mul_finrank F F⟮α⟯ E).symm⟩
    · have hbot : F⟮α⟯ = ⊥ := (IntermediateField.eq_of_le_of_finrank_eq bot_le
        (by rw [IntermediateField.finrank_bot, IntermediateField.adjoin.finrank hα_int, h1])).symm
      exact hα_notF (IntermediateField.mem_bot.mp
        (hbot ▸ IntermediateField.mem_adjoin_simple_self F α))
  have hinj := injOn_pow_card_pow_range_prime hr hE_fin hα_notF
  have horb_eq : (minpoly F α).map (algebraMap F E) =
      ∏ k ∈ Finset.range r, (Polynomial.X - Polynomial.C (α ^ (Nat.card F ^ k))) := by
    rw [TauCeti.FiniteField.map_minpoly_eq_prod_orbit F α]
    have himg : (Finset.range r).image (fun k ↦ α ^ (Nat.card F ^ k)) =
        (TauCeti.FiniteField.finite_orbit F α).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun β hβ ↦ ?_) ?_
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hβ
        rw [Set.Finite.mem_toFinset, Nat.card_eq_fintype_card]
        exact TauCeti.FiniteField.pow_card_pow_mem_orbit F α k
      · rw [← Set.ncard_eq_toFinset_card _ (TauCeti.FiniteField.finite_orbit F α),
          ← Nat.card_coe_set_eq, TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly F α,
          hmin_deg, Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [← himg, Finset.prod_image hinj]
  have hp_eq : p = Polynomial.C (eval v₁ f) * minpoly F α :=
    Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective <| by
      rw [Polynomial.map_mul, Polynomial.map_C, horb_eq,
        pencil_map_eq_C_mul_prod hL_hom hfact' v₁ v₂ ha₁, hE_fin]
  have hev₁ : eval v₁ f ≠ 0 := fun h0 ↦ hv₁ (haniso v₁ h0)
  exact ⟨hp_eq ▸ (irreducible_isUnit_mul ((IsUnit.mk0 _ hev₁).map Polynomial.C)).mpr
      (minpoly.irreducible hα_int),
    by rw [hp_eq, Polynomial.natDegree_C_mul hev₁, hmin_deg]⟩

/-- **Fiber bound for pencils of prime-degree anisotropic Frobenius-splitting forms.** For any
fixed nonzero `v₁ : σ → F` and any `q₀ : Polynomial F`, at most `r` vectors `v₂ : σ → F` satisfy
`aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f = q₀`. -/
theorem natCard_pencil_fiber_le_of_anisotropic {F σ : Type*} [Field F] [Finite F]
    {f : MvPolynomial σ F} {r : ℕ} (hr : Nat.Prime r) (hfh : f.IsHomogeneous r)
    (hf : Irreducible f) (hnotabs : ¬ f.IsAbsolutelyIrreducible)
    (haniso : ∀ v : σ → F, eval v f = 0 → v = 0) {v₁ : σ → F} (hv₁ : v₁ ≠ 0)
    (q₀ : Polynomial F) :
    Nat.card {v₂ : σ → F //
      aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f = q₀} ≤ r := by
  classical
  obtain ⟨E, L, hE_fin, hL_hom, _, hfact, _⟩ :=
    exists_prime_frobenius_linearForm_factorization hr hfh hf hnotabs
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE_fin]; exact hr.pos)
  have : Finite E := Module.finite_of_finite F
  have hfact' : f.map (algebraMap F E) =
      ∏ i ∈ Finset.range (Module.finrank F E), (frobeniusCoeffHom F E σ ^ i) L :=
    hE_fin.symm ▸ hfact
  set a₁ : E := eval (algebraMap F E ∘ v₁) L
  have ha₁ : a₁ ≠ 0 := fun h0 ↦
    hv₁ (haniso v₁ ((eval_eq_zero_iff_eval_linearForm_eq_zero hfact' v₁).mpr h0))
  let S := {v₂ : σ → F //
    aeval (fun i ↦ Polynomial.C (v₁ i) * Polynomial.X - Polynomial.C (v₂ i)) f = q₀}
  by_cases hne : Nonempty S
  · obtain ⟨⟨v₀, hv₀⟩⟩ := hne
    have hq₀_map := hv₀ ▸ pencil_map_eq_C_mul_prod hL_hom hfact' v₁ v₀ ha₁
    rw [hE_fin] at hq₀_map
    let R : Finset E :=
      (Finset.range r).image fun k ↦ (a₁⁻¹ * eval (algebraMap F E ∘ v₀) L) ^ (Nat.card F ^ k)
    have hev₁ : eval v₁ f ≠ 0 := fun h0 ↦ hv₁ (haniso v₁ h0)
    let g : S → R := fun ⟨v₂, hv₂⟩ ↦ ⟨a₁⁻¹ * eval (algebraMap F E ∘ v₂) L, by
      have hroot : (q₀.map (algebraMap F E)).eval (a₁⁻¹ * eval (algebraMap F E ∘ v₂) L) = 0 := by
        rw [← hv₂, pencil_map_eq_C_mul_prod hL_hom hfact' v₁ v₂ ha₁, hE_fin,
          Polynomial.eval_mul, Polynomial.eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hr.pos)
          (by simp [a₁]))
      rw [hq₀_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hroot
      obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp
        ((mul_eq_zero.mp hroot).resolve_left ((map_ne_zero (algebraMap F E)).mpr hev₁))
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk0
      exact Finset.mem_image.mpr ⟨k, hk, hk0.symm⟩⟩
    have hg_inj : Function.Injective g := fun ⟨v₂, _⟩ ⟨v₃, _⟩ hEq ↦ by
      have hL_eq := mul_left_cancel₀ (inv_ne_zero ha₁) (congrArg Subtype.val hEq)
      have hsub : eval (algebraMap F E ∘ (v₂ - v₃)) L = 0 := by
        simpa [IsHomogeneous.linearFormEval_apply, hL_eq] using
          (hL_hom.linearFormEval F).map_sub v₂ v₃
      exact Subtype.ext (sub_eq_zero.mp
        (haniso _ ((eval_eq_zero_iff_eval_linearForm_eq_zero hfact' _).mpr hsub)))
    exact (Nat.card_le_card_of_injective g hg_inj).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.card_image_le.trans (by rw [Finset.card_range]))
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))]; exact Nat.zero_le r

end PrimeDegreeLinearForms

/-! ### 5. Concrete Nontriviality and Sharpness Witnesses on `ZMod 2` -/

section Witnesses

/-- Over `ZMod 2`, the binary norm quadric `X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2` is irreducible. -/
theorem irreducible_quadric_zmodTwo :
    Irreducible (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) := by
  have hhom : (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).IsHomogeneous 2 :=
    ((isHomogeneous_X_pow (R := ZMod 2) (0 : Fin 2) 2).add
      ((isHomogeneous_X (ZMod 2) (0 : Fin 2)).mul (isHomogeneous_X (ZMod 2) (1 : Fin 2)))).add
      (isHomogeneous_X_pow 1 2)
  refine hhom.irreducible_of_anisotropic (fun h0 ↦ by simpa using congrArg (eval ![1, 0]) h0)
    (by norm_num) (by simp) fun v hv ↦ ?_
  simp only [map_add, map_pow, map_mul, eval_X] at hv
  obtain ⟨h0, h1⟩ := (by decide : ∀ a b : ZMod 2, a ^ 2 + a * b + b ^ 2 = 0 → a = 0 ∧ b = 0)
    (v 0) (v 1) hv
  exact funext fun i ↦ by fin_cases i <;> assumption

/-- Over `ZMod 2`, `X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2` is not absolutely irreducible: over
`GaloisField 2 2` it splits into two Frobenius-conjugate linear forms. -/
theorem not_isAbsolutelyIrreducible_quadric_zmodTwo :
    ¬ (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).IsAbsolutelyIrreducible := by
  classical
  intro habs
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 2
  have : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]; norm_num
  obtain ⟨α, hα0, hα1⟩ : ∃ α : E, α ≠ 0 ∧ α ≠ 1 := by
    by_contra! h
    have : Fintype.card E ≤ 2 :=
      (Finset.card_le_card (s := Finset.univ) (t := ({0, 1} : Finset E)) fun x _ ↦ by
        by_cases hx0 : x = 0 <;> simp [hx0, h]).trans Finset.card_le_two
    omega
  have hα3 : α ^ 3 = 1 := by simpa [hcard] using FiniteField.pow_card_sub_one_eq_one α hα0
  have hα_quad : α ^ 2 + α + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hα3 : (α - 1) * (α ^ 2 + α + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hα1)
  have hsplit : (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).map
      (algebraMap (ZMod 2) E) = (X 0 + C α * X 1) * (X 0 + C (α ^ 2) * X 1) := by
    rw [map_add, map_add, map_pow, map_pow, map_mul, map_X, map_X]
    have hchar : (2 : E) = 0 := by simpa using (CharP.cast_eq_zero_iff E 2 2).mpr dvd_rfl
    have h1 : α + α ^ 2 = 1 := by linear_combination hα_quad - hchar * 1
    have h2 : α * α ^ 2 = 1 := by simpa [pow_succ'] using hα3
    calc (X (0 : Fin 2) : MvPolynomial (Fin 2) E) ^ 2 + X 0 * X 1 + X 1 ^ 2
        = X 0 ^ 2 + C (α + α ^ 2) * (X 0 * X 1) + C (α * α ^ 2) * X 1 ^ 2 := by
          rw [h1, h2, C_1, one_mul, one_mul]
      _ = (X 0 + C α * X 1) * (X 0 + C (α ^ 2) * X 1) := by rw [C_add, C_mul]; ring
  have hnu : ∀ c : E, ¬ IsUnit (X 0 + C c * X 1 : MvPolynomial (Fin 2) E) := fun c hu ↦ by
    have hne : (X 0 + C c * X 1 : MvPolynomial (Fin 2) E) ≠ 0 := fun h0 ↦ by
      simpa using congrArg (eval ![1, 0]) h0
    have hhom : (X 0 + C c * X 1 : MvPolynomial (Fin 2) E).IsHomogeneous 1 :=
      (isHomogeneous_X E 0).add
        (by simpa using (isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X E 1))
    exact one_ne_zero (hhom.totalDegree hne ▸ (isUnit_iff_totalDegree_eq_zero hne).mp hu)
  exact ((habs.irreducible_map E).isUnit_or_isUnit hsplit).elim (hnu α) (hnu (α ^ 2))

/-- Sharpness witness for `natCard_lt_of_forall_eval_eq_zero`: over `ZMod 2`,
`X 0 * X 1 * (X 0 + X 1)` is nonzero, homogeneous of degree `3 = Nat.card (ZMod 2) + 1`, and
vanishes everywhere on `Fin 2 → ZMod 2`. -/
theorem exists_vanishing_homogeneous_zmodTwo :
    ∃ f : MvPolynomial (Fin 2) (ZMod 2),
      f ≠ 0 ∧ f.IsHomogeneous 3 ∧ ∀ v : Fin 2 → ZMod 2, eval v f = 0 := by
  refine ⟨X 0 * X 1 * (X 0 + X 1),
    mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
      fun h0 ↦ by simpa using congrArg (eval ![1, 0]) h0,
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
      ((isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)), fun v ↦ ?_⟩
  simp only [map_mul, map_add, eval_X]
  exact (by decide : ∀ a b : ZMod 2, a * b * (a + b) = 0) (v 0) (v 1)

/-- Positive witness for `s = 1` in `exists_frobenius_factorization_of_irreducible`: over `ZMod 2`,
`X 0 ∈ (ZMod 2)[X_0, X_1]` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_X_zero_zmodTwo :
    (X 0 : MvPolynomial (Fin 2) (ZMod 2)).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, map_X]
  exact (MvPolynomial.prime_X (i := (0 : Fin 2))).irreducible

end Witnesses

end MvPolynomial
