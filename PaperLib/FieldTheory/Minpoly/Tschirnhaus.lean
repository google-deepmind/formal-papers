module

public import PaperLib.FieldTheory.Minpoly.Charpoly
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.Polynomial.Tschirnhaus

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Tschirnhaus Resultant Formula for Polynomial Images of Algebraic Elements

Let `L / K` be a field extension, let `α : L` be algebraic over `K`, and let `P : K[X]`. Evaluating
`P` on the left-multiplication matrix of `α` on `K⟮α⟯` identifies the characteristic polynomial of
`Algebra.lmul K K⟮α⟯ (Polynomial.aeval (AdjoinSimple.gen K α) P)` with the Tschirnhaus transform
`(minpoly K α).tschirnhausPolynomial P = Res_X(minpoly K α, Y - P(X))`
(`Polynomial.tschirnhausPolynomial` from `TauCeti.RingTheory.Polynomial.Tschirnhaus`). Combining
this resultant identity with the characteristic-polynomial power law from
`PaperLib.FieldTheory.Minpoly.Charpoly` yields
`(minpoly K α).tschirnhausPolynomial P = minpoly K (aeval α P) ^ (K⟮aeval α P⟯.relfinrank K⟮α⟯)`
without any separability or ambient finite-dimensionality hypothesis.

From this power identity we deduce universal divisibility over arbitrary commutative `K`-algebras,
root-set identities in commutative domains, a four-way equivalence characterizing when
`(minpoly K α).tschirnhausPolynomial P = minpoly K (aeval α P)`, a six-way separable extension
characterizing Tschirnhaus admissibility (`Polynomial.TschirnhausAdmissible`), and a concrete
`[Nontrivial]` witness on `Real.sqrt 2 : ℝ` over `ℚ` contrasting an admissible shift `X + 1` with
a root-collapsing square `X ^ 2`.

## Main declarations

* `Polynomial.Monic.aeval_tschirnhausPolynomial_eq_zero`, `minpoly.dvd_tschirnhausPolynomial`:
  universal annihilation of `aeval x P` by `f.tschirnhausPolynomial P` for monic `f` over any
  commutative ring and divisibility `minpoly K (aeval x P) ∣ (minpoly K x).tschirnhausPolynomial P`
  over commutative `K`-algebras (generalizing the upstream domain-only versions).
* `IntermediateField.charpoly_lmul_aeval_gen_eq_tschirnhausPolynomial`,
  `minpoly.tschirnhausPolynomial_eq_pow`, `minpoly.tschirnhausPolynomial_eq_pow_of_adjoin_eq_top`:
  identifies the characteristic polynomial of `P(α)` on `K⟮α⟯` with
  `(minpoly K α).tschirnhausPolynomial P` and proves the minimal-polynomial power formula.
* `minpoly.rootSet_aeval_eq`, `minpoly.rootSet_aeval_eq_image`: identifies the root set of
  `minpoly K (aeval α P)` in any commutative domain `E` over `K` with that of
  `(minpoly K α).tschirnhausPolynomial P` and (when `minpoly K α` splits) with
  `(fun r ↦ aeval r P) '' (minpoly K α).rootSet E`.
* `minpoly.tschirnhausPolynomial_eq_minpoly_iff_adjoin_eq`,
  `minpoly.irreducible_tschirnhausPolynomial_iff_adjoin_eq`,
  `minpoly.tschirnhausPolynomial_eq_minpoly_tfae`,
  `IsSeparable.tschirnhausPolynomial_eq_minpoly_tfae`,
  `IsSeparable.tschirnhausAdmissible_minpoly_iff_adjoin_eq`,
  `IsSeparable.tschirnhausPolynomial_eq_minpoly_iff_tschirnhausAdmissible`,
  `IsSeparable.tschirnhausPolynomial_eq_minpoly_iff_separable`: four-way general and six-way
  separable equivalences for `(minpoly K α).tschirnhausPolynomial P = minpoly K (aeval α P)`.
* `Polynomial.tschirnhaus_sqrt_two_witness`: concrete `[Nontrivial]` witness over `ℚ` and `ℝ`
  exhibiting both admissible (`X + 1`) and non-admissible (`X ^ 2`) Tschirnhaus transforms of
  `minpoly ℚ (Real.sqrt 2)`.
-/

public section

open Polynomial IntermediateField

/-! ### Universal Annihilation and Divisibility over Commutative Algebras -/

section TschirnhausUniversal

/-- Over any commutative ring `R` and commutative `R`-algebra `A`, if a monic polynomial `f : R[X]`
vanishes at `x : A`, then the Tschirnhaus transform `f.tschirnhausPolynomial P` vanishes at
`Polynomial.aeval x P` for every `P : R[X]`. -/
theorem Polynomial.Monic.aeval_tschirnhausPolynomial_eq_zero {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {f : R[X]} (hf : f.Monic) (P : R[X]) {x : A}
    (hx : Polynomial.aeval x f = 0) :
    Polynomial.aeval (Polynomial.aeval x P) (f.tschirnhausPolynomial P) = 0 := by
  by_cases hd : f.natDegree = 0
  · obtain rfl : f = 1 := eq_one_of_monic_natDegree_zero hf hd
    have h1 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · let y := Polynomial.aeval x P
    let φ : R[X] →+* A := (Polynomial.aeval y).toRingHom
    have hφC : φ.comp C = algebraMap R A := RingHom.ext fun r ↦ by simp [φ]
    have hres : Polynomial.aeval y (f.tschirnhausPolynomial P) =
        resultant (f.map (algebraMap R A)) (C y - P.map (algebraMap R A))
          f.natDegree P.natDegree := by
      rw [tschirnhausPolynomial_eq_resultant hf P le_rfl]
      change φ (resultant (f.map C) (C X - P.map C) f.natDegree P.natDegree) = _
      rw [← resultant_map_map]
      congr 1
      · simp [Polynomial.map_map, hφC]
      · rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hφC]
        simp [φ]
    have hdeg1 : (f.map (algebraMap R A)).natDegree ≤ f.natDegree := natDegree_map_le
    have hdeg2 : (C y - P.map (algebraMap R A) : A[X]).natDegree ≤ P.natDegree :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_map_le)
    obtain ⟨U, V, -, -, hUV⟩ := exists_mul_add_mul_eq_C_resultant
      (f.map (algebraMap R A)) (C y - P.map (algebraMap R A)) hdeg1 hdeg2 (Or.inl hd)
    have hev := congrArg (eval x) hUV
    have hy : eval x (C y - P.map (algebraMap R A)) = 0 := by simp [y, eval_map_algebraMap]
    have hf0 : eval x (f.map (algebraMap R A)) = 0 := by simpa [eval_map_algebraMap] using hx
    simp only [eval_add, eval_mul, hf0, hy, zero_mul, add_zero, eval_C] at hev
    rw [hres, ← hev]

/-- Over a field `K` and any commutative `K`-algebra `A`, for any element `x : A` integral over `K`
and any polynomial `P : K[X]`, `minpoly K (Polynomial.aeval x P)` divides
`(minpoly K x).tschirnhausPolynomial P`. -/
theorem minpoly.dvd_tschirnhausPolynomial {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : A} (hx : IsIntegral K x) (P : K[X]) :
    minpoly K (Polynomial.aeval x P) ∣ (minpoly K x).tschirnhausPolynomial P :=
  minpoly.dvd K (Polynomial.aeval x P)
    ((minpoly.monic hx).aeval_tschirnhausPolynomial_eq_zero P (minpoly.aeval K x))

end TschirnhausUniversal

/-! ### Characteristic-Polynomial Power Law and Exact Minimal-Polynomial Criteria -/

section TschirnhausFieldExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In any field extension `L / K`, for `α : L` with `K⟮α⟯` finite-dimensional over `K` and any
`P : K[X]`, left multiplication on `K⟮α⟯` by `Polynomial.aeval (AdjoinSimple.gen K α) P` has
characteristic polynomial `(minpoly K α).tschirnhausPolynomial P`. -/
theorem IntermediateField.charpoly_lmul_aeval_gen_eq_tschirnhausPolynomial (α : L)
    [FiniteDimensional K K⟮α⟯] (P : K[X]) :
    (Algebra.lmul K K⟮α⟯ (Polynomial.aeval (AdjoinSimple.gen K α) P)).charpoly =
      (minpoly K α).tschirnhausPolynomial P := by
  classical
  have hα : IsIntegral K α := by
    have h1 := (Algebra.IsIntegral.isIntegral (R := K) (AdjoinSimple.gen K α)).map K⟮α⟯.val
    rwa [coe_val, AdjoinSimple.coe_gen] at h1
  let pb := adjoin.powerBasis hα
  let M := Algebra.leftMulMatrix pb.basis pb.gen
  have hgen : pb.gen = AdjoinSimple.gen K α := adjoin.powerBasis_gen hα
  have hM_charpoly : M.charpoly = minpoly K α := by
    rw [show M = Algebra.leftMulMatrix pb.basis pb.gen from rfl, charpoly_leftMulMatrix, hgen,
      minpoly_gen]
  have hM_dim : Fintype.card (Fin pb.dim) = (minpoly K α).natDegree := by
    rw [Fintype.card_fin, adjoin.powerBasis_dim hα]
  have hmat : Algebra.leftMulMatrix pb.basis (Polynomial.aeval (AdjoinSimple.gen K α) P) =
      Polynomial.aeval M P := by
    rw [← hgen, ← aeval_algHom_apply (Algebra.leftMulMatrix pb.basis) pb.gen P]
  rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply, hmat,
    Matrix.charpoly_aeval_eq_resultant M P le_rfl, hM_charpoly, hM_dim,
    tschirnhausPolynomial_eq_resultant (minpoly.monic hα) P le_rfl]

namespace minpoly

/-- **Tschirnhaus minimal-polynomial power formula.** For an element `α : L` integral over `K` in
any field extension `L / K` and any polynomial `P : K[X]`, the Tschirnhaus transform
`(minpoly K α).tschirnhausPolynomial P` equals `minpoly K (Polynomial.aeval α P)` raised to the
relative degree `K⟮Polynomial.aeval α P⟯.relfinrank K⟮α⟯`. -/
theorem tschirnhausPolynomial_eq_pow {α : L} (hα : IsIntegral K α) (P : K[X]) :
    (minpoly K α).tschirnhausPolynomial P =
      minpoly K (Polynomial.aeval α P) ^ (K⟮Polynomial.aeval α P⟯.relfinrank K⟮α⟯) := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  rw [← IntermediateField.charpoly_lmul_aeval_gen_eq_tschirnhausPolynomial α P,
    IntermediateField.charpoly_lmul_aeval_gen α P]

/-- When `α : L` is a primitive element (`K⟮α⟯ = ⊤`) of a finite-dimensional field extension
`L / K`, `(minpoly K α).tschirnhausPolynomial P` equals `minpoly K (Polynomial.aeval α P)` raised
to `Module.finrank K⟮Polynomial.aeval α P⟯ L`. -/
theorem tschirnhausPolynomial_eq_pow_of_adjoin_eq_top [FiniteDimensional K L] {α : L}
    (htop : K⟮α⟯ = ⊤) (P : K[X]) :
    (minpoly K α).tschirnhausPolynomial P =
      minpoly K (Polynomial.aeval α P) ^ Module.finrank K⟮Polynomial.aeval α P⟯ L := by
  rw [tschirnhausPolynomial_eq_pow (Algebra.IsIntegral.isIntegral α) P, htop,
    IntermediateField.relfinrank_top_right]

/-- In any commutative domain `E` over `K`, the root set of `minpoly K (Polynomial.aeval α P)`
coincides with the root set of `(minpoly K α).tschirnhausPolynomial P` whenever `α : L` is integral
over `K`. -/
theorem rootSet_aeval_eq {E : Type*} [CommRing E] [IsDomain E] [Algebra K E] {α : L}
    (hα : IsIntegral K α) (P : K[X]) :
    (minpoly K (Polynomial.aeval α P)).rootSet E =
      ((minpoly K α).tschirnhausPolynomial P).rootSet E := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have haeval : ((Polynomial.aeval (AdjoinSimple.gen K α) P : K⟮α⟯) : L) =
      Polynomial.aeval α P := by
    change K⟮α⟯.val (Polynomial.aeval (AdjoinSimple.gen K α) P) = Polynomial.aeval α P
    rw [← aeval_algHom_apply, coe_val, AdjoinSimple.coe_gen]
  have hmin : minpoly K (Polynomial.aeval (AdjoinSimple.gen K α) P) =
      minpoly K (Polynomial.aeval α P) := by
    simpa only [IntermediateField.algebraMap_apply, haeval] using
      (minpoly.algebraMap_eq (algebraMap K⟮α⟯ L).injective
        (Polynomial.aeval (AdjoinSimple.gen K α) P)).symm
  rw [← IntermediateField.charpoly_lmul_aeval_gen_eq_tschirnhausPolynomial α P,
    Algebra.rootSet_charpoly_lmul, hmin]

/-- In any commutative domain `E` over `K` in which `(minpoly K α).map (algebraMap K E)` splits,
the root set of `minpoly K (Polynomial.aeval α P)` is the image under `r ↦ Polynomial.aeval r P`
of `(minpoly K α).rootSet E`. -/
theorem rootSet_aeval_eq_image {E : Type*} [CommRing E] [IsDomain E] [Algebra K E] {α : L}
    (hα : IsIntegral K α) (hs : ((minpoly K α).map (algebraMap K E)).Splits) (P : K[X]) :
    (minpoly K (Polynomial.aeval α P)).rootSet E =
      (fun r ↦ Polynomial.aeval r P) '' (minpoly K α).rootSet E := by
  rw [rootSet_aeval_eq hα P, rootSet_tschirnhausPolynomial (minpoly.monic hα) hs P]

/-- **Exact minimal-polynomial criterion for Tschirnhaus transforms.** For `α : L` integral over
`K` in a field extension `L / K` and `P : K[X]`, the following four conditions are equivalent:
1. `(minpoly K α).tschirnhausPolynomial P = minpoly K (Polynomial.aeval α P)`;
2. `Irreducible ((minpoly K α).tschirnhausPolynomial P)`;
3. `(minpoly K (Polynomial.aeval α P)).natDegree = (minpoly K α).natDegree`;
4. `K⟮Polynomial.aeval α P⟯ = K⟮α⟯`. -/
theorem tschirnhausPolynomial_eq_minpoly_tfae {α : L} (hα : IsIntegral K α) (P : K[X]) :
    List.TFAE
      [(minpoly K α).tschirnhausPolynomial P = minpoly K (Polynomial.aeval α P),
       Irreducible ((minpoly K α).tschirnhausPolynomial P),
       (minpoly K (Polynomial.aeval α P)).natDegree = (minpoly K α).natDegree,
       K⟮Polynomial.aeval α P⟯ = K⟮α⟯] := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  let γ : K⟮α⟯ := Polynomial.aeval (AdjoinSimple.gen K α) P
  have hγL : (γ : L) = Polynomial.aeval α P := by
    change K⟮α⟯.val (Polynomial.aeval (AdjoinSimple.gen K α) P) = Polynomial.aeval α P
    rw [← aeval_algHom_apply, coe_val, AdjoinSimple.coe_gen]
  have hmin : minpoly K γ = minpoly K (Polynomial.aeval α P) := by
    simpa only [IntermediateField.algebraMap_apply, hγL] using
      (minpoly.algebraMap_eq (algebraMap K⟮α⟯ L).injective γ).symm
  have hchar : (Algebra.lmul K K⟮α⟯ γ).charpoly = (minpoly K α).tschirnhausPolynomial P :=
    IntermediateField.charpoly_lmul_aeval_gen_eq_tschirnhausPolynomial α P
  have hle : K⟮Polynomial.aeval α P⟯ ≤ K⟮α⟯ := adjoin_simple_le_iff.mpr (hγL ▸ γ.property)
  have htop : K⟮γ⟯ = ⊤ ↔ K⟮Polynomial.aeval α P⟯ = K⟮α⟯ := by
    rw [← IntermediateField.finrank_eq_one_iff_eq_top,
      IntermediateField.finrank_adjoin_simple_coe K⟮α⟯ γ, hγL]
    refine ⟨fun h1 ↦ ?_, fun heq ↦ by rw [heq, relfinrank_self]⟩
    have hmul : Module.finrank K K⟮Polynomial.aeval α P⟯ *
        K⟮Polynomial.aeval α P⟯.relfinrank K⟮α⟯ = Module.finrank K K⟮α⟯ := by
      rw [← relfinrank_bot_left K⟮Polynomial.aeval α P⟯, ← relfinrank_bot_left K⟮α⟯]
      exact relfinrank_mul_relfinrank bot_le hle
    rw [h1, mul_one] at hmul
    exact eq_of_le_of_finrank_eq hle hmul
  tfae_have 1 ↔ 4 := by
    rw [← hchar, ← hmin, Algebra.charpoly_lmul_eq_minpoly_iff, htop]
  tfae_have 2 ↔ 4 := by
    rw [← hchar, Algebra.irreducible_charpoly_lmul_iff, htop]
  tfae_have 3 ↔ 4 := by
    rw [← hmin, ← adjoin.finrank hα, ← Algebra.charpoly_lmul_eq_minpoly_iff_natDegree_eq γ,
      Algebra.charpoly_lmul_eq_minpoly_iff γ, htop]
  tfae_finish

/-- For `α : L` integral over `K`, `(minpoly K α).tschirnhausPolynomial P` equals
`minpoly K (Polynomial.aeval α P)` if and only if `K⟮Polynomial.aeval α P⟯ = K⟮α⟯`. -/
theorem tschirnhausPolynomial_eq_minpoly_iff_adjoin_eq {α : L} (hα : IsIntegral K α) (P : K[X]) :
    (minpoly K α).tschirnhausPolynomial P = minpoly K (Polynomial.aeval α P) ↔
      K⟮Polynomial.aeval α P⟯ = K⟮α⟯ :=
  (tschirnhausPolynomial_eq_minpoly_tfae hα P).out 1 4

/-- For `α : L` integral over `K`, `(minpoly K α).tschirnhausPolynomial P` is irreducible in `K[X]`
if and only if `K⟮Polynomial.aeval α P⟯ = K⟮α⟯`. -/
theorem irreducible_tschirnhausPolynomial_iff_adjoin_eq {α : L} (hα : IsIntegral K α) (P : K[X]) :
    Irreducible ((minpoly K α).tschirnhausPolynomial P) ↔ K⟮Polynomial.aeval α P⟯ = K⟮α⟯ :=
  (tschirnhausPolynomial_eq_minpoly_tfae hα P).out 2 4

end minpoly

/-- **Separable six-way minimal-polynomial and admissibility equivalence.** When `α : L` is
separable over `K`, the four conditions of `minpoly.tschirnhausPolynomial_eq_minpoly_tfae` are also
equivalent to `Polynomial.TschirnhausAdmissible (minpoly K α) P` and to separability of
`((minpoly K α).tschirnhausPolynomial P)`. -/
theorem IsSeparable.tschirnhausPolynomial_eq_minpoly_tfae {α : L} (hsep : IsSeparable K α)
    (P : K[X]) :
    List.TFAE
      [(minpoly K α).tschirnhausPolynomial P = minpoly K (Polynomial.aeval α P),
       Irreducible ((minpoly K α).tschirnhausPolynomial P),
       (minpoly K (Polynomial.aeval α P)).natDegree = (minpoly K α).natDegree,
       K⟮Polynomial.aeval α P⟯ = K⟮α⟯,
       Polynomial.TschirnhausAdmissible (minpoly K α) P,
       ((minpoly K α).tschirnhausPolynomial P).Separable] := by
  have hα : IsIntegral K α := hsep.isIntegral
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have h14 := minpoly.tschirnhausPolynomial_eq_minpoly_tfae hα P
  tfae_have 1 ↔ 4 := h14.out 1 4
  tfae_have 2 ↔ 4 := h14.out 2 4
  tfae_have 3 ↔ 4 := h14.out 3 4
  tfae_have 6 ↔ 5 := by
    rw [separable_tschirnhausPolynomial_iff (minpoly.ne_zero hα) P]
    exact and_iff_right hsep
  tfae_have 6 ↔ 4 := by
    let γ : K⟮α⟯ := Polynomial.aeval (AdjoinSimple.gen K α) P
    have hγL : (γ : L) = Polynomial.aeval α P := by
      change K⟮α⟯.val (Polynomial.aeval (AdjoinSimple.gen K α) P) = Polynomial.aeval α P
      rw [← aeval_algHom_apply, coe_val, AdjoinSimple.coe_gen]
    have hle : K⟮Polynomial.aeval α P⟯ ≤ K⟮α⟯ := adjoin_simple_le_iff.mpr (hγL ▸ γ.property)
    have : Algebra.IsSeparable K K⟮α⟯ :=
      (isSeparable_adjoin_simple_iff_isSeparable K L).mpr hsep
    rw [← IntermediateField.charpoly_lmul_aeval_gen_eq_tschirnhausPolynomial α P,
      Algebra.separable_charpoly_lmul_iff,
      and_iff_right (Algebra.IsSeparable.isSeparable K γ),
      ← IntermediateField.finrank_eq_one_iff_eq_top,
      IntermediateField.finrank_adjoin_simple_coe K⟮α⟯ γ, hγL]
    refine ⟨fun h1 ↦ ?_, fun heq ↦ by rw [heq, relfinrank_self]⟩
    have hmul : Module.finrank K K⟮Polynomial.aeval α P⟯ *
        K⟮Polynomial.aeval α P⟯.relfinrank K⟮α⟯ = Module.finrank K K⟮α⟯ := by
      rw [← relfinrank_bot_left K⟮Polynomial.aeval α P⟯, ← relfinrank_bot_left K⟮α⟯]
      exact relfinrank_mul_relfinrank bot_le hle
    rw [h1, mul_one] at hmul
    exact eq_of_le_of_finrank_eq hle hmul
  tfae_finish

/-- When `α : L` is separable over `K`, `P : K[X]` is Tschirnhaus-admissible for `minpoly K α` if
and only if `K⟮Polynomial.aeval α P⟯ = K⟮α⟯`. -/
theorem IsSeparable.tschirnhausAdmissible_minpoly_iff_adjoin_eq {α : L} (hsep : IsSeparable K α)
    (P : K[X]) :
    Polynomial.TschirnhausAdmissible (minpoly K α) P ↔ K⟮Polynomial.aeval α P⟯ = K⟮α⟯ :=
  (hsep.tschirnhausPolynomial_eq_minpoly_tfae P).out 5 4

/-- When `α : L` is separable over `K`, `(minpoly K α).tschirnhausPolynomial P` equals
`minpoly K (Polynomial.aeval α P)` if and only if `P` is Tschirnhaus-admissible for
`minpoly K α`. -/
theorem IsSeparable.tschirnhausPolynomial_eq_minpoly_iff_tschirnhausAdmissible {α : L}
    (hsep : IsSeparable K α) (P : K[X]) :
    (minpoly K α).tschirnhausPolynomial P = minpoly K (Polynomial.aeval α P) ↔
      Polynomial.TschirnhausAdmissible (minpoly K α) P :=
  (hsep.tschirnhausPolynomial_eq_minpoly_tfae P).out 1 5

/-- When `α : L` is separable over `K`, `(minpoly K α).tschirnhausPolynomial P` equals
`minpoly K (Polynomial.aeval α P)` if and only if `(minpoly K α).tschirnhausPolynomial P` is
separable. -/
theorem IsSeparable.tschirnhausPolynomial_eq_minpoly_iff_separable {α : L}
    (hsep : IsSeparable K α) (P : K[X]) :
    (minpoly K α).tschirnhausPolynomial P = minpoly K (Polynomial.aeval α P) ↔
      ((minpoly K α).tschirnhausPolynomial P).Separable :=
  (hsep.tschirnhausPolynomial_eq_minpoly_tfae P).out 1 6

end TschirnhausFieldExtension

/-! ### Concrete Rational-Real Tschirnhaus Witness -/

namespace Polynomial

section Witness

/-- Concrete `[Nontrivial]` witness for Tschirnhaus admissibility vs. non-admissibility on
`α = Real.sqrt 2 : ℝ` over `ℚ`:
1. `P₁ = X + 1 : ℚ[X]` is Tschirnhaus-admissible for `minpoly ℚ √2 = X ^ 2 - 2`, so
   `(minpoly ℚ √2).tschirnhausPolynomial (X + 1) = minpoly ℚ (√2 + 1)` is irreducible and
   separable;
2. `P₂ = X ^ 2 : ℚ[X]` collapses `±√2 ↦ 2` (`¬ TschirnhausAdmissible`), so
   `(minpoly ℚ √2).tschirnhausPolynomial (X ^ 2) = (X - 2) ^ 2 = minpoly ℚ 2 ^ 2` is neither
   irreducible nor separable. -/
theorem tschirnhaus_sqrt_two_witness :
    Nontrivial ℚ ∧
      Nontrivial ℝ ∧
      Polynomial.TschirnhausAdmissible (minpoly ℚ (Real.sqrt 2)) (X + 1) ∧
      (minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X + 1) =
        minpoly ℚ (Real.sqrt 2 + 1) ∧
      Irreducible ((minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X + 1)) ∧
      ¬ Polynomial.TschirnhausAdmissible (minpoly ℚ (Real.sqrt 2)) (X ^ 2) ∧
      (minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X ^ 2) =
        minpoly ℚ ((2 : ℝ)) ^ 2 ∧
      ¬ Irreducible ((minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X ^ 2)) := by
  have h2mon : (X ^ 2 - C (2 : ℚ)).Monic := monic_X_pow_sub_C (2 : ℚ) (by norm_num)
  have h2aev : Polynomial.aeval (Real.sqrt 2) (X ^ 2 - C (2 : ℚ)) = 0 := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2int : IsIntegral ℚ (Real.sqrt 2) := ⟨X ^ 2 - C (2 : ℚ), h2mon, h2aev⟩
  have h2irr : Irreducible (X ^ 2 - C (2 : ℚ)) := by
    simpa using TauCeti.Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two
  have h2min : minpoly ℚ (Real.sqrt 2) = X ^ 2 - 2 :=
    (minpoly.eq_of_irreducible_of_monic h2irr h2aev h2mon).symm.trans (by rw [C_ofNat])
  have h2sep : IsSeparable ℚ (Real.sqrt 2) := (minpoly.irreducible h2int).separable
  have haev1 : Polynomial.aeval (Real.sqrt 2) (X + 1 : ℚ[X]) = Real.sqrt 2 + 1 := by simp
  have hadj1 : ℚ⟮Real.sqrt 2 + 1⟯ = ℚ⟮Real.sqrt 2⟯ := by
    simpa using adjoin_simple_add_algebraMap (F := ℚ) (Real.sqrt 2) 1
  have hadm1 : Polynomial.TschirnhausAdmissible (minpoly ℚ (Real.sqrt 2)) (X + 1) := by
    rw [h2sep.tschirnhausAdmissible_minpoly_iff_adjoin_eq, haev1]
    exact hadj1
  have heq1 : (minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X + 1) =
      minpoly ℚ (Real.sqrt 2 + 1) := by
    rw [← haev1]
    exact (minpoly.tschirnhausPolynomial_eq_minpoly_iff_adjoin_eq h2int (X + 1)).mpr
      (by rwa [haev1])
  have hirr1 : Irreducible ((minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X + 1)) := by
    rw [heq1]
    exact minpoly.irreducible (by simpa [haev1] using h2int.add isIntegral_one)
  have haev2 : Polynomial.aeval (Real.sqrt 2) (X ^ 2 : ℚ[X]) = (2 : ℝ) := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbot2 : ℚ⟮(2 : ℝ)⟯ = ⊥ := by
    rw [adjoin_simple_eq_bot_iff]
    exact ofNat_mem ⊥ 2
  have hfin2 : Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 := by
    rw [adjoin.finrank h2int, h2min, ← C_ofNat 2]
    exact natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  have hne2 : ℚ⟮(2 : ℝ)⟯ ≠ ℚ⟮Real.sqrt 2⟯ := by
    intro heq
    have h1 : Module.finrank ℚ ℚ⟮(2 : ℝ)⟯ = 1 := by rw [hbot2, IntermediateField.finrank_bot]
    rw [heq, hfin2] at h1
    omega
  have hnadm2 : ¬ Polynomial.TschirnhausAdmissible (minpoly ℚ (Real.sqrt 2)) (X ^ 2) := by
    rw [h2sep.tschirnhausAdmissible_minpoly_iff_adjoin_eq, haev2]
    exact hne2
  have hrel2 : ℚ⟮(2 : ℝ)⟯.relfinrank ℚ⟮Real.sqrt 2⟯ = 2 := by
    rw [hbot2, relfinrank_bot_left, hfin2]
  have hpow2 : (minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X ^ 2) =
      minpoly ℚ ((2 : ℝ)) ^ 2 := by
    rw [minpoly.tschirnhausPolynomial_eq_pow h2int (X ^ 2), haev2, hrel2]
  have hnirr2 : ¬ Irreducible ((minpoly ℚ (Real.sqrt 2)).tschirnhausPolynomial (X ^ 2)) := by
    rw [minpoly.irreducible_tschirnhausPolynomial_iff_adjoin_eq h2int (X ^ 2), haev2]
    exact hne2
  exact ⟨inferInstance, inferInstance, hadm1, heq1, hirr1, hnadm2, hpow2, hnirr2⟩

end Witness

end Polynomial

end
