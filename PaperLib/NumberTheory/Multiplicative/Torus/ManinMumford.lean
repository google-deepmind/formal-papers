/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Torus.Defs

import PaperLib.NumberTheory.Multiplicative.Torus.BinomialLatticeIdeal
import PaperLib.NumberTheory.Multiplicative.Torus.CyclotomicDescent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Laurent's Multiplicative Manin–Mumford Theorem and the Ihara–Serre–Tate Corollary

This module proves Laurent's multiplicative Manin–Mumford theorem (`laurent_maninMumford`) under
standard Lean axioms for Zariski-closed, Zariski-irreducible affine subvarieties `V ⊆ σ → ℂ` with
Zariski-dense torsion intersection `V ∩ μ_∞^σ`, derives the bivariate Ihara–Serre–Tate theorem
(`ihara_serre_tate`) characterizing irreducible plane curves in `ℂ²` with infinitely many torsion
points, and proves unconditional zero-dimensional base and non-torsion line sharpness results.

## Main results

- `PaperLib.MultiplicativeTorus.laurent_maninMumford`: Laurent's multiplicative Manin–Mumford
  theorem (M. Laurent, *Invent. Math.* **78**(2) (1984), 299–327, Theorem 2).
- `PaperLib.MultiplicativeTorus.ihara_serre_tate`: bivariate Ihara–Serre–Tate corollary
  characterizing irreducible polynomials `f : MvPolynomial (Fin 2) ℂ` with infinitely many zeroes
  in `μ_∞²` as nonzero scalar multiples of cleared binomials `clearedBinomial ![m, n] ζ`.
- `PaperLib.MultiplicativeTorus.laurent_maninMumford_isEmpty`: unconditional proof (under standard
  Lean axioms) of the conclusion of `laurent_maninMumford` over an empty index type `[IsEmpty σ]`.
- `PaperLib.MultiplicativeTorus.not_torusCoset_torsion_line_two`: unconditional sharpness witness
  (under standard Lean axioms) showing that the irreducible Zariski-closed line
  `{z : Fin 2 → ℂ | z 0 = 2}` has empty torsion locus and its torus trace is not a `torusCoset`
  with root-of-unity right-hand sides.

## References

* M. Laurent, *Équations diophantiennes exponentielles*, Invent. Math. **78**(2) (1984),
  299–327.
* S. Lang, Bull. Soc. Math. France **93** (1965), 177–192.
* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex MvPolynomial Set

namespace PaperLib.MultiplicativeTorus

/-! ### Laurent's Multiplicative Manin–Mumford Theorem -/

/-- **Laurent's multiplicative Manin–Mumford theorem** (M. Laurent, *Equations diophantiennes
exponentielles*, Invent. Math. **78**(2) (1984), 299–327, Theorem 2): every Zariski-closed,
Zariski-irreducible subset `V ⊆ idx → ℂ` over a finite coordinate index type `idx` whose torsion
points `V ∩ μ_∞^idx` are Zariski dense in `V` intersects `(ℂˣ)^idx` in a multiplicative coset
`torusCoset idx a w` with root-of-unity right-hand sides `w i`, and equals both the Zariski closure
of that coset and the common zero locus of the corresponding cleared binomials. -/
theorem laurent_maninMumford {idx : Type*} [Fintype idx] {V : Set (idx → ℂ)}
    (hV_closed : @IsClosed (idx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ idx) V)
    (hV_irred : @IsIrreducible (idx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ idx) V)
    (hV_dense : V ⊆ MvPolynomial.zariskiClosure ℂ (V ∩ {z | ∀ k, IsRootOfUnity (z k)})) :
    ∃ (r : ℕ) (a : Fin r → (idx → ℤ)) (w : Fin r → ℂ),
      (∀ i, IsRootOfUnity (w i)) ∧
        V ∩ {z | ∀ k, z k ≠ 0} = torusCoset idx a w ∧
        V = MvPolynomial.zariskiClosure ℂ (torusCoset idx a w) ∧
        V = MvPolynomial.zeroLocus ℂ
          (Ideal.span (Set.range fun i ↦ clearedBinomial (a i) (w i))) := by
  classical
  let S : Set (idx → ℂ) := V ∩ {z | ∀ k, IsRootOfUnity (z k)}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ :=
      @IsIrreducible.nonempty _ (AlgebraicGeometry.affineZariskiTopology ℂ idx) _ hV_irred
    have hx₀_cl : x₀ ∈ MvPolynomial.zariskiClosure ℂ S := hV_dense hx₀
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, MvPolynomial.zariskiClosure_empty] at hx₀_cl
    exact hx₀_cl
  obtain ⟨z₀, hz₀⟩ := hS_ne
  have hz₀_root : ∀ k, IsRootOfUnity (z₀ k) := hz₀.2
  have hz₀_ne : ∀ k, z₀ k ≠ 0 := fun k ↦ (hz₀_root k).ne_zero
  have hS_nz : ∀ z ∈ S, ∀ k, z k ≠ 0 := fun z hz k ↦ (hz.2 k).ne_zero
  let L : AddSubgroup (idx → ℤ) :=
    { carrier := {a : idx → ℤ | ∀ z ∈ S, laurentEval z a = laurentEval z₀ a}
      zero_mem' := fun z _ ↦ by simp only [laurentEval_zero]
      add_mem' := fun {a b} ha hb z hz ↦ by
        rw [laurentEval_add (hS_nz z hz), laurentEval_add hz₀_ne, ha z hz, hb z hz]
      neg_mem' := fun {a} ha z hz ↦ by
        rw [laurentEval_neg, laurentEval_neg, ha z hz] }
  have hL_tf : ∀ (m : ℕ) (a : idx → ℤ), 0 < m → m • a ∈ L → a ∈ L := by
    intro m a hm hma
    have hpow : ∀ z ∈ S, (laurentEval z a) ^ m = (laurentEval z₀ a) ^ m := by
      intro z hz
      have hlaur_pow (y : idx → ℂ) : (laurentEval y a) ^ m = laurentEval y (m • a) := by
        rw [laurentEval_def, laurentEval_def, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Pi.smul_apply, nsmul_eq_mul, mul_comm (m : ℤ) (a k), zpow_mul, zpow_natCast]
      rw [hlaur_pow z, hlaur_pow z₀]
      exact hma z hz
    obtain ⟨ω, _, hω⟩ := forall_laurentEval_eq_of_pow_eq_of_irreducible
      hV_irred hV_dense Set.inter_subset_left hS_nz a hm hpow
    have hω_one : ω = 1 := by
      have h0 : laurentEval z₀ a * 1 = laurentEval z₀ a * ω := by
        simpa [mul_one] using hω z₀ hz₀
      exact (mul_left_cancel₀ (laurentEval_ne_zero hz₀_ne a) h0).symm
    intro z hz
    rw [hω z hz, hω_one, mul_one]
  let I_L : Ideal (MvPolynomial idx ℂ) :=
    Ideal.span {q : MvPolynomial idx ℂ | ∃ a ∈ L, q = clearedBinomial a (laurentEval z₀ a)}
  have hvan_eq : MvPolynomial.vanishingIdeal ℂ V = I_L := by
    apply le_antisymm
    · intro p hpV
      have hp_van : ∀ (z : idx → ℂ) (hz : ∀ k, z k ≠ 0),
          z ∈ S → laurentEvalAlgHom hz (mvPolyToLaurent idx p) = 0 := by
        intro z hz hzS
        rw [laurentEvalAlgHom_mvPolyToLaurent]
        exact hpV z hzS.1
      have hmemJ := mem_ideal_binomial_of_eval_eq_zero_on_torsion
        hV_irred hV_dense hz₀ (mvPolyToLaurent idx p) hp_van
      have hp_torus : ∀ h ∈ latticeOrthogonalTorus L,
          MvPolynomial.eval (fun k ↦ z₀ k * (h k : ℂ)) p = 0 := by
        intro h hh
        have hzh : ∀ k, z₀ k * (h k : ℂ) ≠ 0 := fun k ↦ mul_ne_zero (hz₀_ne k) (h k).ne_zero
        let kerHom : Ideal (AddMonoidAlgebra ℂ (idx → ℤ)) :=
          RingHom.ker (laurentEvalAlgHom hzh).toRingHom
        have hsub : Ideal.span {q : AddMonoidAlgebra ℂ (idx → ℤ) | ∃ a : idx → ℤ,
            (∀ z ∈ S, laurentEval z a = laurentEval z₀ a) ∧
              q = AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single 0 (laurentEval z₀ a)} ≤
            kerHom := by
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨a, haL, rfl⟩
          change laurentEvalAlgHom hzh
            (AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single 0 (laurentEval z₀ a)) = 0
          rw [map_sub, laurentEvalAlgHom_single, laurentEvalAlgHom_single, one_mul,
            laurentEval_zero, mul_one, laurentEval_mul,
            (mem_latticeOrthogonalTorus_iff L h).mp hh a haL, mul_one, sub_self]
        have hker_mem := hsub hmemJ
        change laurentEvalAlgHom hzh (mvPolyToLaurent idx p) = 0 at hker_mem
        rwa [laurentEvalAlgHom_mvPolyToLaurent] at hker_mem
      exact mem_binomialSpan_of_eval_mul_torus_eq_zero hz₀_ne hL_tf hp_torus
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, haL, rfl⟩
      have hmemS : clearedBinomial a (laurentEval z₀ a) ∈ MvPolynomial.vanishingIdeal ℂ S := by
        intro z hz
        change MvPolynomial.eval z (clearedBinomial a (laurentEval z₀ a)) = 0
        rw [eval_clearedBinomial_eq_zero_iff (hS_nz z hz)]
        exact haL z hz
      have hle : MvPolynomial.vanishingIdeal ℂ S ≤ MvPolynomial.vanishingIdeal ℂ V := by
        rw [← MvPolynomial.vanishingIdeal_zariskiClosure (k := ℂ) S]
        exact MvPolynomial.vanishingIdeal_anti_mono hV_dense
      exact hle hmemS
  obtain ⟨r, a, _, hspan⟩ := exists_fin_clearedBinomial_span_eq z₀ L hvan_eq
  let w : Fin r → ℂ := fun i ↦ laurentEval z₀ (a i)
  have hw_root : ∀ i, IsRootOfUnity (w i) := fun i ↦ by
    dsimp [w]
    rw [laurentEval_def]
    exact Finset.prod_induction (fun k ↦ z₀ k ^ a i k) IsRootOfUnity
      (fun _ _ hx hy ↦ hx.mul hy) isRootOfUnity_one fun k _ ↦ (hz₀_root k).zpow (a i k)
  have hV_locus : V = MvPolynomial.zeroLocus ℂ
      (Ideal.span (Set.range fun i ↦ clearedBinomial (a i) (w i))) := by
    have hV_cl : MvPolynomial.zariskiClosure ℂ V = V :=
      AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mp hV_closed
    rw [← hV_cl, MvPolynomial.zariskiClosure_apply, hspan]
  have hV_coset : V ∩ {z | ∀ k, z k ≠ 0} = torusCoset idx a w := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_torusCoset_iff, hV_locus,
      MvPolynomial.zeroLocus_span, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨hz_van, hznz⟩
      refine ⟨hznz, fun i ↦ ?_⟩
      exact (eval_clearedBinomial_eq_zero_iff hznz (a i) (w i)).mp (hz_van i)
    · rintro ⟨hznz, hcos⟩
      refine ⟨fun i ↦ ?_, hznz⟩
      exact (eval_clearedBinomial_eq_zero_iff hznz (a i) (w i)).mpr (hcos i)
  have hV_zar : V = MvPolynomial.zariskiClosure ℂ (torusCoset idx a w) := by
    apply subset_antisymm
    · have hS_sub : S ⊆ torusCoset idx a w := by
        rw [← hV_coset]
        exact Set.inter_subset_inter_right V fun _ hz k ↦ (hz k).ne_zero
      exact hV_dense.trans ((MvPolynomial.zariskiClosure ℂ).monotone hS_sub)
    · have hcos_sub : torusCoset idx a w ⊆ V := by
        rw [← hV_coset]
        exact Set.inter_subset_left
      have hV_cl : MvPolynomial.zariskiClosure ℂ V = V :=
        AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mp hV_closed
      calc MvPolynomial.zariskiClosure ℂ (torusCoset idx a w)
          ⊆ MvPolynomial.zariskiClosure ℂ V := (MvPolynomial.zariskiClosure ℂ).monotone hcos_sub
        _ = V := hV_cl
  exact ⟨r, a, w, hw_root, hV_coset, hV_zar, hV_locus⟩

/-! ### Bivariate Bézout Elimination and Zariski Density of Infinite Plane Subsets -/

private noncomputable def finTwoPolyEquiv :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))

private lemma finTwoPolyEquiv_eval (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    ((finTwoPolyEquiv p).map (Polynomial.evalRingHom (z 1))).eval (z 0) =
      MvPolynomial.eval z p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : (MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.C c) =
        Polynomial.C (MvPolynomial.C c) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    have h2 : (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)) (MvPolynomial.C c) = Polynomial.C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]
    rw [finTwoPolyEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, h1, Polynomial.map_C,
      RingHom.coe_coe, h2, Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, hp]
    congr 1
    fin_cases k
    · change Polynomial.eval (z 0) (Polynomial.map (Polynomial.evalRingHom (z 1))
        (finTwoPolyEquiv (MvPolynomial.X 0))) = MvPolynomial.eval z (MvPolynomial.X 0)
      rw [finTwoPolyEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
        MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.map_X, Polynomial.eval_X,
        MvPolynomial.eval_X]
    · change Polynomial.eval (z 0) (Polynomial.map (Polynomial.evalRingHom (z 1))
        (finTwoPolyEquiv (MvPolynomial.X (Fin.succ 0)))) =
        MvPolynomial.eval z (MvPolynomial.X (Fin.succ 0))
      rw [finTwoPolyEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
        MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, RingHom.coe_coe]
      change ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)) (MvPolynomial.X 0) :
        Polynomial ℂ).eval₂ (RingHom.id ℂ) (z 1) = MvPolynomial.eval z (MvPolynomial.X (Fin.succ 0))
      rw [MvPolynomial.eval₂_const_uniqueAlgEquiv]
      simp

private lemma dvd_C_X_sub_C_of_map_eval_eq_zero {P : Polynomial (Polynomial ℂ)} {y₀ : ℂ}
    (h0 : P.map (Polynomial.evalRingHom y₀) = 0) :
    Polynomial.C (Polynomial.X - Polynomial.C y₀) ∣ P := by
  classical
  have hcoeff (n : ℕ) : Polynomial.X - Polynomial.C y₀ ∣ P.coeff n := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hcn := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) h0
    simpa [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using hcn
  choose q hq using hcoeff
  refine ⟨∑ n ∈ P.support, Polynomial.monomial n (q n), ?_⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n
      (fun k _ hkn ↦ by simp [Polynomial.coeff_monomial, hkn])
      (fun h ↦ (h hn).elim)]
    simp [hq n]
  · rw [Finset.sum_eq_zero fun k hk ↦ ?_]
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    · have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      simp [Polynomial.coeff_monomial, hkn]

private lemma exists_infinite_fiber_of_mapsTo_finset {S : Set (Fin 2 → ℂ)} (hS : S.Infinite)
    (T : Finset ℂ) (hmaps : ∀ p ∈ S, p 1 ∈ T) :
    ∃ y₀ ∈ T, {p ∈ S | p 1 = y₀}.Infinite := by
  by_contra hno
  push Not at hno
  have hcov : S ⊆ ⋃ y₀ ∈ (T : Set ℂ), {p ∈ S | p 1 = y₀} := fun p hp ↦
    Set.mem_biUnion (hmaps p hp) ⟨hp, rfl⟩
  exact hS ((T.finite_toSet.biUnion fun y₀ hy₀ ↦ hno y₀ hy₀).subset hcov)

private lemma map_eval_eq_zero_of_infinite_fiber {P : Polynomial (Polynomial ℂ)}
    {S : Set (Fin 2 → ℂ)} {y₀ : ℂ} (hfib : {p ∈ S | p 1 = y₀}.Infinite)
    (hroot : ∀ p ∈ S, (P.map (Polynomial.evalRingHom (p 1))).eval (p 0) = 0) :
    P.map (Polynomial.evalRingHom y₀) = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (hfib.image (f := fun p : Fin 2 → ℂ ↦ p 0) ?_).mono ?_
  · intro p₁ hp₁ p₂ hp₂ h0
    ext k
    fin_cases k
    · exact h0
    · exact hp₁.2.trans hp₂.2.symm
  · rintro _ ⟨p, ⟨hpS, hp1⟩, rfl⟩
    change (P.map (Polynomial.evalRingHom y₀)).eval (p 0) = 0
    rw [← hp1]
    exact hroot p hpS

private lemma exists_bezout_over_base {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {F G : Polynomial R}
    (hF_irr : Irreducible F) (hdeg : F.natDegree ≠ 0) (hFG_ndvd : ¬ (F ∣ G)) :
    ∃ (A B : Polynomial R) (D : R), D ≠ 0 ∧ A * F + B * G = Polynomial.C D := by
  have hprim : F.IsPrimitive := hF_irr.isPrimitive hdeg
  have hFK_irr : Irreducible (F.map (algebraMap R K)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hF_irr
  have hFK_ndvd : ¬ (F.map (algebraMap R K) ∣ G.map (algebraMap R K)) :=
    fun hd ↦ hFG_ndvd ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr hd)
  have hcop : IsCoprime (F.map (algebraMap R K)) (G.map (algebraMap R K)) :=
    (EuclideanDomain.dvd_or_coprime _ _ hFK_irr).resolve_left hFK_ndvd
  obtain ⟨AK, BK, hbez⟩ := hcop
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) AK
  obtain ⟨d, hd0, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) BK
  have hc_ne : (c : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc0
  have hd_ne : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd0
  let A₀ : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) AK
  let B₀ : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) BK
  refine ⟨Polynomial.C (d : R) * A₀, Polynomial.C (c : R) * B₀, (c : R) * (d : R),
    mul_ne_zero hc_ne hd_ne, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  have hc' : A₀.map (algebraMap R K) = Polynomial.C (algebraMap R K c) * AK := by
    simpa [A₀, Algebra.smul_def, Polynomial.algebraMap_apply] using hc
  have hd' : B₀.map (algebraMap R K) = Polynomial.C (algebraMap R K d) * BK := by
    simpa [B₀, Algebra.smul_def, Polynomial.algebraMap_apply] using hd
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hc', hd', map_mul]
  linear_combination Polynomial.C (algebraMap R K c) * Polynomial.C (algebraMap R K d) * hbez

private lemma dvd_of_irreducible_of_infinite_common_zeros {f g : MvPolynomial (Fin 2) ℂ}
    (hf : Irreducible f)
    (hinf : {p : Fin 2 → ℂ | MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval p g = 0}.Infinite) :
    f ∣ g := by
  by_contra hndvd
  let F : Polynomial (Polynomial ℂ) := finTwoPolyEquiv f
  let G : Polynomial (Polynomial ℂ) := finTwoPolyEquiv g
  have hF_irr : Irreducible F :=
    (MulEquiv.irreducible_iff finTwoPolyEquiv.toRingEquiv.toMulEquiv).mpr hf
  have hFG_ndvd : ¬ (F ∣ G) := fun ⟨Q, hQ⟩ ↦ hndvd ⟨finTwoPolyEquiv.symm Q, by
    apply finTwoPolyEquiv.injective
    simpa [F, G, map_mul] using hQ⟩
  let Z : Set (Fin 2 → ℂ) :=
    {p : Fin 2 → ℂ | MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval p g = 0}
  have hF_eval (p : Fin 2 → ℂ) (hp : p ∈ Z) :
      (F.map (Polynomial.evalRingHom (p 1))).eval (p 0) = 0 := by
    rw [finTwoPolyEquiv_eval]; exact hp.1
  have hG_eval (p : Fin 2 → ℂ) (hp : p ∈ Z) :
      (G.map (Polynomial.evalRingHom (p 1))).eval (p 0) = 0 := by
    rw [finTwoPolyEquiv_eval]; exact hp.2
  by_cases hdeg : F.natDegree = 0
  · have hFC : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    let f₀ : Polynomial ℂ := F.coeff 0
    have hFC' : F = Polynomial.C f₀ := hFC
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hF_irr.ne_zero (by rw [hFC', h0, Polynomial.C_0])
    have hf₀_irr : Irreducible f₀ := by
      refine ⟨fun hu ↦ hF_irr.not_isUnit (hFC' ▸ hu.map Polynomial.C), fun a b hab ↦ ?_⟩
      have hmul : F = Polynomial.C a * Polynomial.C b := by rw [hFC', hab, Polynomial.C_mul]
      rcases hF_irr.isUnit_or_isUnit hmul with ha | hb
      · left
        have h1 : IsUnit ((Polynomial.evalRingHom 0) (Polynomial.C a)) := ha.map _
        simpa [Polynomial.coe_evalRingHom] using h1
      · right
        have h1 : IsUnit ((Polynomial.evalRingHom 0) (Polynomial.C b)) := hb.map _
        simpa [Polynomial.coe_evalRingHom] using h1
    have hmaps : ∀ p ∈ Z, p 1 ∈ f₀.roots.toFinset := by
      intro p hp
      have hev := hF_eval p hp
      rw [hFC'] at hev
      simp only [Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
      simp [hf₀_ne, hev]
    obtain ⟨y₀, hy₀, hfib⟩ := exists_infinite_fiber_of_mapsTo_finset hinf f₀.roots.toFinset hmaps
    have hy₀_root : f₀.eval y₀ = 0 := by
      simpa [hf₀_ne] using hy₀
    obtain ⟨u, hu⟩ : Polynomial.X - Polynomial.C y₀ ∣ f₀ :=
      Polynomial.dvd_iff_isRoot.mpr hy₀_root
    have hu_unit : IsUnit u :=
      (hf₀_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C y₀).not_isUnit
    have hf₀_dvd_lin : f₀ ∣ Polynomial.X - Polynomial.C y₀ := by
      obtain ⟨u₀, rfl⟩ := hu_unit
      exact ⟨↑u₀⁻¹, by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
    have hG0 : G.map (Polynomial.evalRingHom y₀) = 0 :=
      map_eval_eq_zero_of_infinite_fiber hfib hG_eval
    have hlin_dvd_G : Polynomial.C (Polynomial.X - Polynomial.C y₀) ∣ G :=
      dvd_C_X_sub_C_of_map_eval_eq_zero hG0
    have hFC_dvd_lin : F ∣ Polynomial.C (Polynomial.X - Polynomial.C y₀) := by
      rw [hFC']
      exact map_dvd Polynomial.C hf₀_dvd_lin
    exact hFG_ndvd (hFC_dvd_lin.trans hlin_dvd_G)
  · have hprim : F.IsPrimitive := hF_irr.isPrimitive hdeg
    obtain ⟨A, B, D, hD_ne, hbez_R⟩ :=
      exists_bezout_over_base (FractionRing (Polynomial ℂ)) hF_irr hdeg hFG_ndvd
    have hmaps : ∀ p ∈ Z, p 1 ∈ D.roots.toFinset := by
      intro p hp
      have hev := congrArg
        (fun Q : Polynomial (Polynomial ℂ) ↦ (Q.map (Polynomial.evalRingHom (p 1))).eval (p 0))
        hbez_R
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        hF_eval p hp, hG_eval p hp, mul_zero, add_zero] at hev
      simp [hD_ne, hev.symm]
    obtain ⟨y₀, _, hfib⟩ := exists_infinite_fiber_of_mapsTo_finset hinf D.roots.toFinset hmaps
    have hF0 : F.map (Polynomial.evalRingHom y₀) = 0 :=
      map_eval_eq_zero_of_infinite_fiber hfib hF_eval
    have hlin_dvd_F : Polynomial.C (Polynomial.X - Polynomial.C y₀) ∣ F :=
      dvd_C_X_sub_C_of_map_eval_eq_zero hF0
    have hlin_unit : IsUnit (Polynomial.X - Polynomial.C y₀) :=
      Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim _ hlin_dvd_F
    exact (Polynomial.irreducible_X_sub_C y₀).not_isUnit hlin_unit

/-! ### Laurent Ring Embedding and Irreducibility of Coprime Plane Binomials -/

private def natExpToInt {σ : Type*} (m : σ →₀ ℕ) : σ → ℤ :=
  fun k ↦ (m k : ℤ)

private lemma natExpToInt_injective {σ : Type*} : Function.Injective (@natExpToInt σ) := by
  intro m₁ m₂ h
  ext k
  exact Nat.cast_injective (congrFun h k)

private lemma mvPolyToLaurent_monomial {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (c : ℂ) :
    mvPolyToLaurent σ (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (natExpToInt m) c := by
  induction m using Finsupp.induction with
  | zero =>
    have h0 : natExpToInt (0 : σ →₀ ℕ) = 0 := by ext k; simp [natExpToInt]
    rw [h0, MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  | single_add k n f hkf _ ih =>
    have hexp : natExpToInt (Finsupp.single k n + f) =
        n • (Pi.single k (1 : ℤ) : σ → ℤ) + natExpToInt f := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [natExpToInt]
      · simp [natExpToInt, hjk]
    have hpow :
        (AddMonoidAlgebra.single (Pi.single k (1 : ℤ) : σ → ℤ) (1 : ℂ)) ^ n =
          AddMonoidAlgebra.single (n • (Pi.single k (1 : ℤ) : σ → ℤ)) (1 : ℂ) := by
      rw [AddMonoidAlgebra.single_pow, one_pow]
    have hmon : MvPolynomial.monomial (Finsupp.single k n + f) c =
        MvPolynomial.X k ^ n * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, map_pow, ih, mvPolyToLaurent_X, hpow,
      AddMonoidAlgebra.single_mul_single, one_mul, hexp]

private lemma mvPolyToLaurent_coeff_natExpToInt {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (mvPolyToLaurent σ p).coeff (natExpToInt m) = p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
    by_cases hnm : n = m
    · subst hnm; simp
    · have hne : natExpToInt n ≠ natExpToInt m := fun h ↦ hnm (natExpToInt_injective h)
      simp [Ne.symm hnm, Finsupp.single_eq_of_ne (Ne.symm hne)]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add,
      add_apply, hp, hq]

private lemma mvPolyToLaurent_injective (σ : Type*) [DecidableEq σ] :
    Function.Injective (mvPolyToLaurent σ) := by
  intro p q hpq
  ext m
  rw [← mvPolyToLaurent_coeff_natExpToInt, ← mvPolyToLaurent_coeff_natExpToInt, hpq]

private lemma mvPolyToLaurent_clearedBinomial_mul_neg {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : σ → ℤ) (ζ : ℂ) :
    let aNeg : σ → ℤ := fun k ↦ if a k < 0 then -a k else 0
    mvPolyToLaurent σ (clearedBinomial a ζ) =
      (AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single 0 ζ) *
        AddMonoidAlgebra.single aNeg 1 := by
  intro aNeg
  let aPos : σ → ℤ := fun k ↦ if 0 < a k then a k else 0
  have hprod_single {f : σ → ℕ} :
      ∏ k : σ, mvPolyToLaurent σ (MvPolynomial.X k ^ f k) =
        AddMonoidAlgebra.single (fun k ↦ (f k : ℤ)) 1 := by
    have hterm (k : σ) :
        mvPolyToLaurent σ (MvPolynomial.X k ^ f k) =
          AddMonoidAlgebra.single (Pi.single k (f k : ℤ) : σ → ℤ) 1 := by
      rw [map_pow, mvPolyToLaurent_X, AddMonoidAlgebra.single_pow, one_pow]
      congr 1
      ext j
      by_cases hjk : j = k <;> simp [hjk]
    simp_rw [hterm]
    have hsum : (∑ k : σ, (Pi.single k (f k : ℤ) : σ → ℤ)) = fun k ↦ (f k : ℤ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun k _ hkj ↦ Pi.single_eq_of_ne (Ne.symm hkj) _)
        (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same]
    rw [← hsum]
    clear hsum hterm
    induction (Finset.univ : Finset σ) using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert k s hks ih =>
      rw [Finset.prod_insert hks, Finset.sum_insert hks, ih,
        AddMonoidAlgebra.single_mul_single, one_mul]
  have hpos_map :
      mvPolyToLaurent σ (∏ k : σ, if 0 < a k then MvPolynomial.X k ^ (a k).toNat else 1) =
        AddMonoidAlgebra.single aPos 1 := by
    have heq :
        (∏ k : σ, if 0 < a k then MvPolynomial.X k ^ (a k).toNat else (1 : MvPolynomial σ ℂ)) =
          ∏ k : σ, MvPolynomial.X k ^ (if 0 < a k then (a k).toNat else 0) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [heq, map_prod, hprod_single]
    congr 1
    ext k
    by_cases hk : 0 < a k
    · simp [aPos, hk, Int.toNat_of_nonneg hk.le]
    · simp [aPos, hk]
  have hneg_map :
      mvPolyToLaurent σ (∏ k : σ, if a k < 0 then MvPolynomial.X k ^ (-a k).toNat else 1) =
        AddMonoidAlgebra.single aNeg 1 := by
    have heq :
        (∏ k : σ, if a k < 0 then MvPolynomial.X k ^ (-a k).toNat else (1 : MvPolynomial σ ℂ)) =
          ∏ k : σ, MvPolynomial.X k ^ (if a k < 0 then (-a k).toNat else 0) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [heq, map_prod, hprod_single]
    congr 1
    ext k
    by_cases hk : a k < 0
    · simp [aNeg, hk, Int.toNat_of_nonneg (by omega : 0 ≤ -a k)]
    · simp [aNeg, hk]
  have hC_map : mvPolyToLaurent σ (MvPolynomial.C ζ) = AddMonoidAlgebra.single 0 ζ := by
    have h := mvPolyToLaurent_monomial (0 : σ →₀ ℕ) ζ
    have h0 : natExpToInt (0 : σ →₀ ℕ) = 0 := by ext k; simp [natExpToInt]
    rwa [MvPolynomial.monomial_zero', h0] at h
  rw [clearedBinomial_def, map_sub, map_mul, hpos_map, hC_map, hneg_map, sub_mul,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    one_mul, mul_one, zero_add]
  have hexp : aPos = a + aNeg := by
    ext k
    by_cases hpos : 0 < a k
    · have hnotneg : ¬ a k < 0 := not_lt.mpr hpos.le
      simp [aPos, aNeg, hpos, hnotneg]
    · by_cases hneg : a k < 0
      · simp [aPos, aNeg, hpos, hneg]
      · have h0 : a k = 0 := by omega
        simp [aPos, aNeg, h0]
  rw [hexp]

private noncomputable def laurentMonomialUnit {σ : Type*} (g : σ → ℤ) (c : ℂˣ) :
    (AddMonoidAlgebra ℂ (σ → ℤ))ˣ where
  val := AddMonoidAlgebra.single g (c : ℂ)
  inv := AddMonoidAlgebra.single (-g) ((c⁻¹ : ℂˣ) : ℂ)
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

private lemma associated_mvPolyToLaurent_clearedBinomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : σ → ℤ) (ζ : ℂ) (c : ℂˣ) :
    Associated (mvPolyToLaurent σ ((c : ℂ) • clearedBinomial a ζ))
      (AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single 0 ζ) := by
  symm
  let aNeg : σ → ℤ := fun k ↦ if a k < 0 then -a k else 0
  refine ⟨laurentMonomialUnit aNeg c, ?_⟩
  change (AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single 0 ζ) *
      AddMonoidAlgebra.single aNeg (c : ℂ) =
    mvPolyToLaurent σ ((c : ℂ) • clearedBinomial a ζ)
  have h1 : AddMonoidAlgebra.single aNeg (c : ℂ) =
      AddMonoidAlgebra.single aNeg 1 * AddMonoidAlgebra.single 0 (c : ℂ) := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, add_zero]
  have hC : mvPolyToLaurent σ (MvPolynomial.C (c : ℂ)) = AddMonoidAlgebra.single 0 (c : ℂ) := by
    have h := mvPolyToLaurent_monomial (0 : σ →₀ ℕ) (c : ℂ)
    have h0 : natExpToInt (0 : σ →₀ ℕ) = 0 := by ext k; simp [natExpToInt]
    rwa [MvPolynomial.monomial_zero', h0] at h
  rw [h1, ← mul_assoc, ← mvPolyToLaurent_clearedBinomial_mul_neg,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, hC, mul_comm]

private lemma mvPolyToLaurent_diag_pow (N : ℕ) :
    mvPolyToLaurent (Fin 2) ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ N) =
      AddMonoidAlgebra.single ![(N : ℤ), (N : ℤ)] 1 := by
  have h1 : mvPolyToLaurent (Fin 2) (MvPolynomial.X 0 * MvPolynomial.X 1) =
      AddMonoidAlgebra.single ![1, 1] 1 := by
    rw [map_mul, mvPolyToLaurent_X, mvPolyToLaurent_X,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext k
    fin_cases k <;> rfl
  rw [map_pow, h1, AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  ext k
  fin_cases k <;> simp

private lemma exists_mul_diag_eq_mvPolyToLaurent (x : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    ∃ (N : ℕ) (p : MvPolynomial (Fin 2) ℂ),
      x * mvPolyToLaurent (Fin 2) ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ N) =
        mvPolyToLaurent (Fin 2) p := by
  classical
  let S : Finset (Fin 2 → ℤ) := x.coeff.support
  let N : ℕ := S.sup fun g ↦ max (-g 0).toNat (-g 1).toNat
  have hsum_single (t : Finset (Fin 2 → ℤ)) (m : Fin 2 → ℤ) :
      (∑ g ∈ t, Finsupp.single g (x.coeff g)) m = if m ∈ t then x.coeff m else 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, add_apply, ih]
      by_cases hma : m = a
      · subst hma; simp [has]
      · simp [hma]
  have hx_sum : x = ∑ g ∈ S, AddMonoidAlgebra.single g (x.coeff g) := by
    apply AddMonoidAlgebra.ext
    ext m
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    rw [hsum_single]
    by_cases hm : m ∈ S
    · simp [hm]
    · simp [hm, Finsupp.notMem_support_iff.mp hm]
  let e : (Fin 2 → ℤ) → (Fin 2 →₀ ℕ) := fun g ↦
    Finsupp.equivFunOnFinite.symm ![(g 0 + (N : ℤ)).toNat, (g 1 + (N : ℤ)).toNat]
  have he_exp {g : Fin 2 → ℤ} (hg : g ∈ S) :
      natExpToInt (e g) = g + ![(N : ℤ), (N : ℤ)] := by
    have hle : max (-g 0).toNat (-g 1).toNat ≤ N :=
      Finset.le_sup (f := fun h : Fin 2 → ℤ ↦ max (-h 0).toNat (-h 1).toNat) hg
    have h0 : 0 ≤ g 0 + (N : ℤ) := by
      have : (-g 0).toNat ≤ N := le_trans (le_max_left _ _) hle
      omega
    have h1 : 0 ≤ g 1 + (N : ℤ) := by
      have : (-g 1).toNat ≤ N := le_trans (le_max_right _ _) hle
      omega
    ext k
    fin_cases k
    · simp [natExpToInt, e, Int.toNat_of_nonneg h0]
    · simp [natExpToInt, e, Int.toNat_of_nonneg h1]
  refine ⟨N, ∑ g ∈ S, MvPolynomial.monomial (e g) (x.coeff g), ?_⟩
  rw [mvPolyToLaurent_diag_pow, map_sum]
  conv_lhs => rw [hx_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [AddMonoidAlgebra.single_mul_single, mul_one, mvPolyToLaurent_monomial, he_exp hg]

private lemma irreducible_X0_sub_C (ω : ℂ) :
    Irreducible (MvPolynomial.X 0 - MvPolynomial.C ω : MvPolynomial (Fin 2) ℂ) := by
  let e := MvPolynomial.finSuccEquiv ℂ 1
  rw [← MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv]
  change Irreducible (e (MvPolynomial.X 0 - MvPolynomial.C ω))
  have he : e (MvPolynomial.X 0 - MvPolynomial.C ω) =
      Polynomial.X - Polynomial.C (MvPolynomial.C ω) := by
    rw [map_sub, MvPolynomial.finSuccEquiv_X_zero]
    congr 1
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
  rw [he]
  exact Polynomial.irreducible_X_sub_C _

private lemma irreducible_X_fin2 (k : Fin 2) :
    Irreducible (MvPolynomial.X k : MvPolynomial (Fin 2) ℂ) := by
  fin_cases k
  · simpa using irreducible_X0_sub_C 0
  · let sw : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
    rw [← MulEquiv.irreducible_iff sw.toRingEquiv.toMulEquiv]
    change Irreducible (sw (MvPolynomial.X 1))
    have hsw : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [sw]
    rw [hsw]
    simpa using irreducible_X0_sub_C 0

private lemma irreducible_laurent_X0_sub_C {ω : ℂ} (hω : ω ≠ 0) :
    Irreducible
      (AddMonoidAlgebra.single ![1, 0] (1 : ℂ) -
        AddMonoidAlgebra.single (0 : Fin 2 → ℤ) ω) := by
  let ι := mvPolyToLaurent (Fin 2)
  have hlin_map : ι (MvPolynomial.X 0 - MvPolynomial.C ω) =
      AddMonoidAlgebra.single ![1, 0] (1 : ℂ) - AddMonoidAlgebra.single 0 ω := by
    have hC : ι (MvPolynomial.C ω) = AddMonoidAlgebra.single 0 ω := by
      have h := mvPolyToLaurent_monomial (0 : Fin 2 →₀ ℕ) ω
      have h0 : natExpToInt (0 : Fin 2 →₀ ℕ) = 0 := by ext k; simp [natExpToInt]
      rwa [MvPolynomial.monomial_zero', h0] at h
    rw [map_sub, hC]
    congr 1
    simp only [ι, mvPolyToLaurent_X]
    congr 1
    ext k
    fin_cases k <;> rfl
  rw [← hlin_map]
  refine ⟨fun hu ↦ ?_, fun α β hαβ ↦ ?_⟩
  · have hz : ∀ k : Fin 2, (![ω, 1] : Fin 2 → ℂ) k ≠ 0 := fun k ↦ by
      fin_cases k <;> [exact hω; exact one_ne_zero]
    have hev := hu.map (laurentEvalAlgHom hz)
    rw [laurentEvalAlgHom_mvPolyToLaurent] at hev
    simp at hev
  · obtain ⟨N₁, a, ha⟩ := exists_mul_diag_eq_mvPolyToLaurent α
    obtain ⟨N₂, b, hb⟩ := exists_mul_diag_eq_mvPolyToLaurent β
    let s : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1
    have hmul_ab : (MvPolynomial.X 0 - MvPolynomial.C ω) * s ^ (N₁ + N₂) = a * b := by
      apply mvPolyToLaurent_injective (Fin 2)
      change ι ((MvPolynomial.X 0 - MvPolynomial.C ω) * s ^ (N₁ + N₂)) = ι (a * b)
      rw [map_mul, pow_add, map_mul, hαβ, map_mul, ← ha, ← hb]
      ring
    have hp : Prime (MvPolynomial.X 0 - MvPolynomial.C ω : MvPolynomial (Fin 2) ℂ) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_X0_sub_C ω)
    rcases hp.dvd_or_dvd ⟨s ^ (N₁ + N₂), hmul_ab.symm⟩ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
    · right
      have hcancel : s ^ (N₁ + N₂) = a₁ * b :=
        mul_left_cancel₀ hp.ne_zero (by linear_combination hmul_ab)
      have hunit : IsUnit (ι (s ^ (N₁ + N₂))) := by
        change IsUnit (mvPolyToLaurent (Fin 2) ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ (N₁ + N₂)))
        rw [mvPolyToLaurent_diag_pow]
        exact (laurentMonomialUnit ![(N₁ + N₂ : ℤ), (N₁ + N₂ : ℤ)] 1).isUnit
      rw [hcancel, map_mul, ← hb] at hunit
      have hunit' : IsUnit (β * (ι a₁ * ι (s ^ N₂))) := by
        convert hunit using 1; ring
      exact isUnit_of_mul_isUnit_left hunit'
    · left
      have hcancel : s ^ (N₁ + N₂) = a * b₁ :=
        mul_left_cancel₀ hp.ne_zero (by linear_combination hmul_ab)
      have hunit : IsUnit (ι (s ^ (N₁ + N₂))) := by
        change IsUnit (mvPolyToLaurent (Fin 2) ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ (N₁ + N₂)))
        rw [mvPolyToLaurent_diag_pow]
        exact (laurentMonomialUnit ![(N₁ + N₂ : ℤ), (N₁ + N₂ : ℤ)] 1).isUnit
      rw [hcancel, map_mul, ← ha] at hunit
      have hunit' : IsUnit (α * (ι b₁ * ι (s ^ N₁))) := by
        convert hunit using 1; ring
      exact isUnit_of_mul_isUnit_left hunit'

private def bezoutAddEquiv {m n : ℤ} (hcop : Int.gcd m n = 1) :
    (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
  let u : ℤ := Int.gcdA m n
  let v : ℤ := Int.gcdB m n
  have hbez : m * u + n * v = 1 := by
    have h := Int.gcd_eq_gcd_ab m n
    rw [hcop] at h
    simpa using h.symm
  { toFun := fun x ↦ ![u * x 0 + v * x 1, -n * x 0 + m * x 1]
    invFun := fun y ↦ ![m * y 0 - v * y 1, n * y 0 + u * y 1]
    left_inv := fun x ↦ by
      ext k
      fin_cases k <;> simp <;> [linear_combination x 0 * hbez; linear_combination x 1 * hbez]
    right_inv := fun y ↦ by
      ext k
      fin_cases k <;> simp <;> [linear_combination y 0 * hbez; linear_combination y 1 * hbez]
    map_add' := fun x y ↦ by
      ext k
      fin_cases k <;> simp <;> ring }

private lemma irreducible_laurent_coprime_binomial {m n : ℤ} (hcop : Int.gcd m n = 1)
    {ω : ℂ} (hω : ω ≠ 0) :
    Irreducible
      (AddMonoidAlgebra.single ![m, n] (1 : ℂ) -
        AddMonoidAlgebra.single (0 : Fin 2 → ℤ) ω) := by
  let φ := bezoutAddEquiv hcop
  let Φ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    AddMonoidAlgebra.domCongr ℂ ℂ φ
  rw [← MulEquiv.irreducible_iff Φ.toRingEquiv.toMulEquiv]
  change Irreducible
    (Φ (AddMonoidAlgebra.single ![m, n] (1 : ℂ) - AddMonoidAlgebra.single 0 ω))
  have hφ_mn : φ ![m, n] = ![1, 0] := by
    have hbez : m * Int.gcdA m n + n * Int.gcdB m n = 1 := by
      have h := Int.gcd_eq_gcd_ab m n
      rw [hcop] at h
      simpa using h.symm
    ext k
    fin_cases k
    · simp [φ, bezoutAddEquiv]; linear_combination hbez
    · simp [φ, bezoutAddEquiv]; ring
  have hφ_zero : φ 0 = 0 := φ.map_zero
  have hΦ_eq :
      Φ (AddMonoidAlgebra.single ![m, n] (1 : ℂ) - AddMonoidAlgebra.single 0 ω) =
        AddMonoidAlgebra.single ![1, 0] (1 : ℂ) - AddMonoidAlgebra.single 0 ω := by
    rw [map_sub, AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.domCongr_single,
      hφ_mn, hφ_zero]
  rw [hΦ_eq]
  exact irreducible_laurent_X0_sub_C hω

private lemma not_X0_dvd_clearedBinomial {m n : ℤ} (hcop : Int.gcd m n = 1) {ω : ℂ}
    (hω : ω ≠ 0) :
    ¬ (MvPolynomial.X 0 ∣ clearedBinomial ![m, n] ω) := by
  rintro ⟨q, hq⟩
  have heval_zero (z : ℂ) : MvPolynomial.eval ![0, z] (clearedBinomial ![m, n] ω) = 0 := by
    rw [hq, map_mul, MvPolynomial.eval_X]
    simp
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have h1 := heval_zero 1
    have hnotpos : ¬ (0 < m) := not_lt.mpr hm_neg.le
    have hpow0 : (0 : ℂ) ^ (-m).toNat = 0 :=
      zero_pow (by omega : (-m).toNat ≠ 0)
    simp only [clearedBinomial_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hnotpos, hm_neg, ↓reduceIte, map_sub, map_mul, eval_C] at h1
    split_ifs at h1 <;> simp [hpow0] at h1
  · have hn_abs : n.natAbs = 1 := by simpa using hcop
    have h0 := heval_zero 0
    rcases Int.natAbs_eq n with hn_eq | hn_eq
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [clearedBinomial_def, Fin.prod_univ_two, hω] at h0
    · have hn1 : n = -1 := by omega
      subst hn1
      simp [clearedBinomial_def, Fin.prod_univ_two] at h0
  · have h1 := heval_zero 1
    have hnotneg : ¬ (m < 0) := not_lt.mpr hm_pos.le
    have hpow0 : (0 : ℂ) ^ m.toNat = 0 :=
      zero_pow (by omega : m.toNat ≠ 0)
    simp only [clearedBinomial_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hm_pos, hnotneg, ↓reduceIte, map_sub, map_mul, eval_C] at h1
    split_ifs at h1 <;> simp [hpow0, hω] at h1

private lemma not_X1_dvd_clearedBinomial {m n : ℤ} (hcop : Int.gcd m n = 1) {ω : ℂ}
    (hω : ω ≠ 0) :
    ¬ (MvPolynomial.X 1 ∣ clearedBinomial ![m, n] ω) := by
  rintro ⟨q, hq⟩
  let sw : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
  have hsw_cb : sw (clearedBinomial ![m, n] ω) = clearedBinomial ![n, m] ω := by
    simp only [clearedBinomial_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_sub, map_mul]
    have hC : sw (MvPolynomial.C ω) = MvPolynomial.C ω := by simp [sw]
    have hX0 : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [sw]
    have hX1 : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [sw]
    rw [hC]
    congr 1
    · by_cases hm : 0 < m <;> by_cases hn : 0 < n <;> simp [hm, hn, hX0, hX1, mul_comm]
    · congr 1
      by_cases hm : m < 0 <;> by_cases hn : n < 0 <;> simp [hm, hn, hX0, hX1, mul_comm]
  have hdvd : MvPolynomial.X 0 ∣ clearedBinomial ![n, m] ω := by
    refine ⟨sw q, ?_⟩
    rw [← hsw_cb, hq, map_mul]
    congr 1
    simp [sw]
  exact not_X0_dvd_clearedBinomial (by rwa [Int.gcd_comm]) hω hdvd

private lemma isUnit_of_dvd_clearedBinomial_of_isUnit_laurent {m n : ℤ}
    (hcop : Int.gcd m n = 1) {ω : ℂ} (hω : ω ≠ 0) {p : MvPolynomial (Fin 2) ℂ}
    (hp_dvd : p ∣ clearedBinomial ![m, n] ω)
    (hp_unit : IsUnit (mvPolyToLaurent (Fin 2) p)) :
    IsUnit p := by
  by_contra hp_nu
  obtain ⟨u, hu⟩ := hp_unit
  let γ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ↑u⁻¹
  have hmul1 : mvPolyToLaurent (Fin 2) p * γ = 1 := by
    rw [← hu]
    exact Units.mul_inv u
  obtain ⟨N, r, hr⟩ := exists_mul_diag_eq_mvPolyToLaurent γ
  have hpr : p * r = (MvPolynomial.X 0 * MvPolynomial.X 1) ^ N := by
    apply mvPolyToLaurent_injective (Fin 2)
    rw [map_mul, ← hr, ← mul_assoc, hmul1, one_mul]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hpr
    exact pow_ne_zero N (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
      hpr.symm
  obtain ⟨π, hπ_irr, hπ_dvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hp_nu hp_ne
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hπ_dvd_pow : π ∣ (MvPolynomial.X 0 * MvPolynomial.X 1) ^ N :=
    hπ_dvd_p.trans ⟨r, hpr.symm⟩
  have hπ_dvd_mul : π ∣ MvPolynomial.X 0 * MvPolynomial.X 1 :=
    hπ_prime.dvd_of_dvd_pow hπ_dvd_pow
  rcases hπ_prime.dvd_or_dvd hπ_dvd_mul with hπ0 | hπ1
  · obtain ⟨v, hv⟩ := hπ0
    have hv_unit : IsUnit v :=
      ((irreducible_X_fin2 0).isUnit_or_isUnit hv).resolve_left hπ_irr.not_isUnit
    obtain ⟨v₀, rfl⟩ := hv_unit
    have hX0_dvd_π : MvPolynomial.X 0 ∣ π :=
      ⟨↑v₀⁻¹, by rw [hv, mul_assoc, Units.mul_inv, mul_one]⟩
    exact not_X0_dvd_clearedBinomial hcop hω ((hX0_dvd_π.trans hπ_dvd_p).trans hp_dvd)
  · obtain ⟨v, hv⟩ := hπ1
    have hv_unit : IsUnit v :=
      ((irreducible_X_fin2 1).isUnit_or_isUnit hv).resolve_left hπ_irr.not_isUnit
    obtain ⟨v₀, rfl⟩ := hv_unit
    have hX1_dvd_π : MvPolynomial.X 1 ∣ π :=
      ⟨↑v₀⁻¹, by rw [hv, mul_assoc, Units.mul_inv, mul_one]⟩
    exact not_X1_dvd_clearedBinomial hcop hω ((hX1_dvd_π.trans hπ_dvd_p).trans hp_dvd)

private lemma irreducible_clearedBinomial_of_gcd_eq_one {m n : ℤ} (hcop : Int.gcd m n = 1)
    {ω : ℂ} (hω : ω ≠ 0) :
    Irreducible (clearedBinomial ![m, n] ω) := by
  have hL_irr : Irreducible (mvPolyToLaurent (Fin 2) (clearedBinomial ![m, n] ω)) := by
    have hassoc :
        Associated (mvPolyToLaurent (Fin 2) (clearedBinomial ![m, n] ω))
          (AddMonoidAlgebra.single ![m, n] 1 - AddMonoidAlgebra.single 0 ω) := by
      simpa using associated_mvPolyToLaurent_clearedBinomial ![m, n] ω 1
    exact hassoc.symm.irreducible (irreducible_laurent_coprime_binomial hcop hω)
  refine ⟨fun hu ↦ hL_irr.not_isUnit (hu.map (mvPolyToLaurent (Fin 2))), fun p q hpq ↦ ?_⟩
  have hmul :
      mvPolyToLaurent (Fin 2) (clearedBinomial ![m, n] ω) =
        mvPolyToLaurent (Fin 2) p * mvPolyToLaurent (Fin 2) q := by
    rw [hpq, map_mul]
  rcases hL_irr.isUnit_or_isUnit hmul with hp_u | hq_u
  · exact Or.inl
      (isUnit_of_dvd_clearedBinomial_of_isUnit_laurent hcop hω ⟨q, hpq⟩ hp_u)
  · exact Or.inr
      (isUnit_of_dvd_clearedBinomial_of_isUnit_laurent hcop hω ⟨p, by rw [hpq, mul_comm]⟩ hq_u)

/-! ### Cyclotomic Factorization of Non-Primitive Plane Binomials -/

private lemma exists_rootOfUnity_pow_eq {ζ : ℂ} (hζ : IsRootOfUnity ζ) {d : ℕ} (hd : 0 < d) :
    ∃ ξ : ℂ, IsRootOfUnity ξ ∧ ξ ^ d = ζ := by
  obtain ⟨N, hN, hζN⟩ := hζ
  have hζne : ζ ≠ 0 := IsRootOfUnity.ne_zero ⟨N, hN, hζN⟩
  have hpow : Complex.exp ((N : ℂ) * Complex.log ζ) = 1 := by
    rw [Complex.exp_natCast_mul, Complex.exp_log hζne, hζN]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpow
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hζ_exp : ζ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
    have hlog : Complex.log ζ = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by
      calc Complex.log ζ = ((N : ℂ) * Complex.log ζ) / (N : ℂ) := by field_simp [hN0]
        _ = (k * (2 * Real.pi * Complex.I)) / (N : ℂ) := by rw [hk]
        _ = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring
    rw [← Complex.exp_log hζne, hlog]
  refine ⟨Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((N * d : ℕ) : ℂ)),
    isRootOfUnity_exp_two_pi_I_div k (Nat.mul_pos hN hd), ?_⟩
  rw [hζ_exp, ← Complex.exp_natCast_mul]
  congr 1
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp [hN0, hd0]

private lemma clearedBinomial_eq_prod_coprime_factors {a : Fin 2 → ℤ} (ha : a ≠ 0)
    {ζ₀ : ℂ} (hζ₀ : IsRootOfUnity ζ₀) :
    ∃ (m n : ℤ) (S : Finset ℂ),
      Int.gcd m n = 1 ∧
        (∀ ω ∈ S, IsRootOfUnity ω) ∧
        clearedBinomial a ζ₀ = ∏ ω ∈ S, clearedBinomial ![m, n] ω := by
  classical
  let d : ℕ := Int.gcd (a 0) (a 1)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 : a 0 = 0 ∧ a 1 = 0 := Int.gcd_eq_zero_iff.mp hd0
    apply ha
    ext k
    fin_cases k <;> [exact h0.1; exact h0.2]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  let m : ℤ := a 0 / (d : ℤ)
  let n : ℤ := a 1 / (d : ℤ)
  have ha0 : a 0 = (d : ℤ) * m := (Int.mul_ediv_cancel' (Int.gcd_dvd_left (a 0) (a 1))).symm
  have ha1 : a 1 = (d : ℤ) * n := (Int.mul_ediv_cancel' (Int.gcd_dvd_right (a 0) (a 1))).symm
  have hcop : Int.gcd m n = 1 := by
    have hgcd : d = d * Int.gcd m n := by
      conv_lhs => rw [show d = Int.gcd (a 0) (a 1) from rfl, ha0, ha1, Int.gcd_mul_left,
        Int.natAbs_natCast]
    nlinarith
  obtain ⟨ξ, hξ_root, hξd⟩ := exists_rootOfUnity_pow_eq hζ₀ hd_pos
  let Ppos : MvPolynomial (Fin 2) ℂ :=
    ∏ k : Fin 2, if 0 < (![m, n] : Fin 2 → ℤ) k
      then MvPolynomial.X k ^ ((![m, n] : Fin 2 → ℤ) k).toNat else 1
  let Pneg : MvPolynomial (Fin 2) ℂ :=
    ∏ k : Fin 2, if (![m, n] : Fin 2 → ℤ) k < 0
      then MvPolynomial.X k ^ (-(![m, n] : Fin 2 → ℤ) k).toNat else 1
  have ha_eq (k : Fin 2) : a k = (d : ℤ) * (![m, n] : Fin 2 → ℤ) k := by
    fin_cases k <;> [exact ha0; exact ha1]
  have hPpos_pow :
      (∏ k : Fin 2, if 0 < a k then MvPolynomial.X k ^ (a k).toNat else 1) = Ppos ^ d := by
    dsimp only [Ppos]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpos_iff : 0 < a k ↔ 0 < (![m, n] : Fin 2 → ℤ) k := by
      rw [ha_eq k]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    by_cases hk : 0 < (![m, n] : Fin 2 → ℤ) k
    · have hk' : 0 < a k := hpos_iff.mpr hk
      have hnat : (a k).toNat = ((![m, n] : Fin 2 → ℤ) k).toNat * d := by
        rw [ha_eq k, mul_comm, Int.toNat_mul hk.le (Nat.cast_nonneg d), Int.toNat_natCast]
      simp [hk, hk', hnat, pow_mul]
    · have hk' : ¬ (0 < a k) := fun h ↦ hk (hpos_iff.mp h)
      simp [hk, hk']
  have hPneg_pow :
      (∏ k : Fin 2, if a k < 0 then MvPolynomial.X k ^ (-a k).toNat else 1) = Pneg ^ d := by
    dsimp only [Pneg]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hneg_iff : a k < 0 ↔ (![m, n] : Fin 2 → ℤ) k < 0 := by
      rw [ha_eq k]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    by_cases hk : (![m, n] : Fin 2 → ℤ) k < 0
    · have hk' : a k < 0 := hneg_iff.mpr hk
      have hnat : (-a k).toNat = (-(![m, n] : Fin 2 → ℤ) k).toNat * d := by
        have hneg_eq : -a k = (-(![m, n] : Fin 2 → ℤ) k) * (d : ℤ) := by
          rw [ha_eq k]; ring
        have hnonneg : 0 ≤ -(![m, n] : Fin 2 → ℤ) k := by omega
        rw [hneg_eq, Int.toNat_mul hnonneg (Nat.cast_nonneg d), Int.toNat_natCast]
      simp [hk, hk', hnat, pow_mul]
    · have hk' : ¬ (a k < 0) := fun h ↦ hk (hneg_iff.mp h)
      simp [hk, hk']
  let ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hprim_C : IsPrimitiveRoot ζp d := Complex.isPrimitiveRoot_exp d hd_ne
  have hprim_P : IsPrimitiveRoot (MvPolynomial.C ζp : MvPolynomial (Fin 2) ℂ) d :=
    hprim_C.map_of_injective (MvPolynomial.C_injective (Fin 2) ℂ)
  let R₁ := Polynomial.nthRootsFinset d (1 : ℂ)
  let R₂ := Polynomial.nthRootsFinset d (1 : MvPolynomial (Fin 2) ℂ)
  have hbij :
      ∏ μ ∈ R₂, (Ppos - μ * (MvPolynomial.C ξ * Pneg)) =
        ∏ μ₀ ∈ R₁, (Ppos - MvPolynomial.C μ₀ * (MvPolynomial.C ξ * Pneg)) := by
    have himg : R₁.image (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) = R₂ :=
      Finset.eq_of_subset_of_card_le
        (fun _ h ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
          exact Polynomial.map_mem_nthRootsFinset_one ha _)
        (by
          rw [Finset.card_image_of_injective _ (MvPolynomial.C_injective (Fin 2) ℂ),
            hprim_C.card_nthRootsFinset, hprim_P.card_nthRootsFinset])
    rw [← himg, Finset.prod_image (fun a _ b _ h ↦ MvPolynomial.C_injective (Fin 2) ℂ h)]
  have hmul_inj : Function.Injective (fun μ₀ : ℂ ↦ μ₀ * ξ) :=
    mul_left_injective₀ hξ_root.ne_zero
  refine ⟨m, n, R₁.image (fun μ₀ : ℂ ↦ μ₀ * ξ), hcop, ?_, ?_⟩
  · intro ω hω
    obtain ⟨μ₀, hμ₀, rfl⟩ := Finset.mem_image.mp hω
    have hμ₀_pow : μ₀ ^ d = 1 :=
      (Polynomial.mem_nthRootsFinset hd_pos (1 : ℂ)).mp hμ₀
    exact IsRootOfUnity.mul ⟨d, hd_pos, hμ₀_pow⟩ hξ_root
  · rw [Finset.prod_image fun a₁ _ a₂ _ h ↦ hmul_inj h]
    calc clearedBinomial a ζ₀
        = Ppos ^ d - MvPolynomial.C ζ₀ * Pneg ^ d := by
            rw [clearedBinomial_def, hPpos_pow, hPneg_pow]
      _ = Ppos ^ d - (MvPolynomial.C ξ * Pneg) ^ d := by
            rw [mul_pow, ← map_pow, hξd]
      _ = ∏ μ ∈ R₂, (Ppos - μ * (MvPolynomial.C ξ * Pneg)) :=
            hprim_P.pow_sub_pow_eq_prod_sub_mul Ppos (MvPolynomial.C ξ * Pneg) hd_pos
      _ = ∏ μ₀ ∈ R₁, (Ppos - MvPolynomial.C μ₀ * (MvPolynomial.C ξ * Pneg)) := hbij
      _ = ∏ μ₀ ∈ R₁, clearedBinomial ![m, n] (μ₀ * ξ) := by
            refine Finset.prod_congr rfl fun μ₀ _ ↦ ?_
            rw [clearedBinomial_def, ← mul_assoc, ← map_mul]

private lemma exists_mem_finset_dvd_of_prime {α β : Type*} [CommMonoidWithZero α] {p : α}
    (hp : Prime p) {s : Finset β} {g : β → α} (hdvd : p ∣ ∏ x ∈ s, g x) :
    ∃ x ∈ s, p ∣ g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | insert b t hbt ih =>
    rw [Finset.prod_insert hbt] at hdvd
    rcases hp.dvd_or_dvd hdvd with hb | ht
    · exact ⟨b, Finset.mem_insert_self b t, hb⟩
    · obtain ⟨x, hxt, hxd⟩ := ih ht
      exact ⟨x, Finset.mem_insert_of_mem hxt, hxd⟩

/-! ### The Bivariate Ihara–Serre–Tate Corollary -/

/-- **Bivariate Ihara–Serre–Tate theorem** (deduced from `laurent_maninMumford`; originally
conjectured by Ihara, Serre, and Tate and proved independently by S. Lang, *Bull. Soc. Math.
France* **93** (1965), 177–192, and M. Liardet): every irreducible bivariate polynomial
`f : MvPolynomial (Fin 2) ℂ` vanishing on infinitely many torsion points `p ∈ μ_∞²` is a nonzero
scalar multiple of a nondegenerate cleared binomial `clearedBinomial ![m, n] ζ` with
`IsRootOfUnity ζ` and `(m, n) ≠ (0, 0)`, and its image in the Laurent polynomial ring
`AddMonoidAlgebra ℂ (Fin 2 → ℤ)` is associated to `single ![m, n] 1 - single 0 ζ`. -/
theorem ihara_serre_tate {f : MvPolynomial (Fin 2) ℂ} (hf_irred : Irreducible f)
    (hf_inf : {p : Fin 2 → ℂ | (∀ k, IsRootOfUnity (p k)) ∧ MvPolynomial.eval p f = 0}.Infinite) :
    ∃ (m n : ℤ) (ζ : ℂ) (c : ℂˣ),
      IsRootOfUnity ζ ∧
        (m ≠ 0 ∨ n ≠ 0) ∧
        f = (c : ℂ) • clearedBinomial ![m, n] ζ ∧
        Associated (mvPolyToLaurent (Fin 2) f)
          (AddMonoidAlgebra.single ![m, n] 1 - AddMonoidAlgebra.single 0 ζ) := by
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {f}
  let V : Set (Fin 2 → ℂ) := MvPolynomial.zeroLocus ℂ I
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irred
  have hI_prime : I.IsPrime := (Ideal.span_singleton_prime hf_irred.ne_zero).mpr hf_prime
  have hvan_V : MvPolynomial.vanishingIdeal ℂ V = I :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I
  have hV_closed : @IsClosed (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V :=
    AlgebraicGeometry.isClosed_affineZariski_zeroLocus I
  have hV_irred :
      @IsIrreducible (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V :=
    AlgebraicGeometry.isIrreducible_affineZariski_of_zeroLocus_isPrime hI_prime hvan_V
  let S : Set (Fin 2 → ℂ) := V ∩ {z | ∀ k, IsRootOfUnity (z k)}
  have hS_eq :
      S = {p : Fin 2 → ℂ | (∀ k, IsRootOfUnity (p k)) ∧ MvPolynomial.eval p f = 0} := by
    ext p
    simp [S, V, I, MvPolynomial.zeroLocus_span, and_comm]
  have hS_inf : S.Infinite := hS_eq ▸ hf_inf
  have hvan_S_le : MvPolynomial.vanishingIdeal ℂ S ≤ I := by
    intro g hg
    rw [Ideal.mem_span_singleton]
    refine dvd_of_irreducible_of_infinite_common_zeros hf_irred (hS_inf.mono fun p hp ↦ ?_)
    have hp_f : MvPolynomial.eval p f = 0 := by
      have hp' : p ∈ {q : Fin 2 → ℂ | (∀ k, IsRootOfUnity (q k)) ∧ MvPolynomial.eval q f = 0} :=
        hS_eq ▸ hp
      exact hp'.2
    have hp_g : MvPolynomial.eval p g = 0 := hg p hp
    exact ⟨hp_f, hp_g⟩
  have hV_dense : V ⊆ MvPolynomial.zariskiClosure ℂ S := by
    rw [MvPolynomial.zariskiClosure_apply]
    exact MvPolynomial.zeroLocus_anti_mono hvan_S_le
  obtain ⟨r, a, ζ, hζ, -, -, hV_zero⟩ := laurent_maninMumford hV_closed hV_irred hV_dense
  have hexists_i : ∃ i : Fin r, clearedBinomial (a i) (ζ i) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hspan_bot :
        Ideal.span (Set.range fun i : Fin r ↦ clearedBinomial (a i) (ζ i)) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact hzero i
    have hV_univ : V = Set.univ := by
      rw [hV_zero, hspan_bot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
    have hI_bot : I = ⊥ := by
      rw [← hvan_V, hV_univ, MvPolynomial.vanishingIdeal_univ]
    exact hf_irred.ne_zero (Ideal.span_singleton_eq_bot.mp hI_bot)
  obtain ⟨i, hBi_ne⟩ := hexists_i
  have hai_ne : a i ≠ 0 := by
    intro hai0
    obtain ⟨p₀, hp₀⟩ := hS_inf.nonempty
    have hp₀_Bi : MvPolynomial.eval p₀ (clearedBinomial (a i) (ζ i)) = 0 := by
      have hp₀_V : p₀ ∈ MvPolynomial.zeroLocus ℂ
          (Ideal.span (Set.range fun j ↦ clearedBinomial (a j) (ζ j))) := hV_zero ▸ hp₀.1
      exact hp₀_V _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [hai0] at hp₀_Bi hBi_ne
    have hcb0 : clearedBinomial (0 : Fin 2 → ℤ) (ζ i) = MvPolynomial.C (1 - ζ i) := by
      simp [clearedBinomial_def]
    rw [hcb0, MvPolynomial.eval_C] at hp₀_Bi
    rw [hcb0, hp₀_Bi, map_zero] at hBi_ne
    exact hBi_ne rfl
  have hf_dvd_Bi : f ∣ clearedBinomial (a i) (ζ i) := by
    rw [← Ideal.mem_span_singleton]
    change clearedBinomial (a i) (ζ i) ∈ I
    rw [← hvan_V, hV_zero]
    exact MvPolynomial.le_vanishingIdeal_zeroLocus _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨m, n, T, hcop, hT_roots, hBi_prod⟩ :=
    clearedBinomial_eq_prod_coprime_factors hai_ne (hζ i)
  rw [hBi_prod] at hf_dvd_Bi
  obtain ⟨ω, hωT, hf_dvd_ω⟩ := exists_mem_finset_dvd_of_prime hf_prime hf_dvd_Bi
  have hω_root : IsRootOfUnity ω := hT_roots ω hωT
  have hBω_irr : Irreducible (clearedBinomial ![m, n] ω) :=
    irreducible_clearedBinomial_of_gcd_eq_one hcop hω_root.ne_zero
  obtain ⟨u, hu⟩ := hf_dvd_ω
  have hu_unit : IsUnit u :=
    (hBω_irr.isUnit_or_isUnit hu).resolve_left hf_irred.not_isUnit
  obtain ⟨d, hd_unit, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu_unit
  obtain ⟨u₀, rfl⟩ := hd_unit
  let c : ℂˣ := u₀⁻¹
  have hf_eq : f = (c : ℂ) • clearedBinomial ![m, n] ω := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, hu, ← mul_assoc, mul_comm _ f, mul_assoc,
      ← map_mul]
    simp [c]
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨rfl, rfl⟩
    simp at hcop
  refine ⟨m, n, ω, c, hω_root, hmn_ne, hf_eq, ?_⟩
  rw [hf_eq]
  exact associated_mvPolyToLaurent_clearedBinomial ![m, n] ω c

/-! ### Unconditional Zero-Dimensional Base Case and Non-Torsion Line Sharpness -/

/-- **Unconditional empty-index Manin–Mumford theorem** (proved under standard Lean axioms):
when `[IsEmpty σ]`, every Zariski-irreducible subset `V ⊆ σ → ℂ` satisfies the full conclusion of
`laurent_maninMumford` unconditionally (`r = 0`). -/
theorem laurent_maninMumford_isEmpty {σ : Type*} [Fintype σ] [IsEmpty σ] {V : Set (σ → ℂ)}
    (hV_irred : @IsIrreducible (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ) V) :
    ∃ (r : ℕ) (a : Fin r → (σ → ℤ)) (ζ : Fin r → ℂ),
      (∀ i, IsRootOfUnity (ζ i)) ∧
        V ∩ {z | ∀ k, z k ≠ 0} = torusCoset σ a ζ ∧
        V = MvPolynomial.zariskiClosure ℂ (torusCoset σ a ζ) ∧
        V = MvPolynomial.zeroLocus ℂ
          (Ideal.span (Set.range fun i ↦ clearedBinomial (a i) (ζ i))) := by
  obtain ⟨z₀, hz₀⟩ :=
    @IsIrreducible.nonempty _ (AlgebraicGeometry.affineZariskiTopology ℂ σ) _ hV_irred
  have hV_univ : V = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    have heq : z = z₀ := funext fun k ↦ isEmptyElim k
    rwa [heq]
  have hcoset_univ :
      torusCoset σ (Fin.elim0 : Fin 0 → (σ → ℤ)) (Fin.elim0 : Fin 0 → ℂ) = Set.univ := by
    ext z
    simp only [mem_torusCoset_iff, Set.mem_univ, iff_true]
    exact ⟨fun k ↦ isEmptyElim k, fun i ↦ i.elim0⟩
  refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_, ?_, ?_⟩
  · rw [hV_univ, hcoset_univ]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq, true_and, iff_true]
    exact fun k ↦ isEmptyElim k
  · rw [hV_univ, hcoset_univ, MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_univ,
      MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  · have hspan_bot :
        Ideal.span (Set.range fun i : Fin 0 ↦
          clearedBinomial ((Fin.elim0 : Fin 0 → (σ → ℤ)) i) ((Fin.elim0 : Fin 0 → ℂ) i)) = ⊥ := by
      simp
    change V = MvPolynomial.zeroLocus ℂ (Ideal.span _)
    rw [hspan_bot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ, hV_univ]

/-- **Unconditional non-torsion line sharpness witness** (proved under standard Lean axioms):
the affine line `V = {z : Fin 2 → ℂ | z 0 = 2}` is Zariski-closed and Zariski-irreducible, yet
its torsion locus `V ∩ μ_∞²` is empty (hence not Zariski dense in `V`), and `V ∩ (ℂˣ)²` is not
equal to any multiplicative coset `torusCoset (Fin 2) a ζ` with root-of-unity right-hand sides
`∀ i, IsRootOfUnity (ζ i)`. -/
theorem not_torusCoset_torsion_line_two :
    let V : Set (Fin 2 → ℂ) := {z : Fin 2 → ℂ | z 0 = 2}
    @IsClosed (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V ∧
      @IsIrreducible (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V ∧
      V ∩ {z | ∀ k, IsRootOfUnity (z k)} = ∅ ∧
      ¬ (V ⊆ MvPolynomial.zariskiClosure ℂ (V ∩ {z | ∀ k, IsRootOfUnity (z k)})) ∧
      ¬ ∃ (r : ℕ) (a : Fin r → (Fin 2 → ℤ)) (ζ : Fin r → ℂ),
          (∀ i, IsRootOfUnity (ζ i)) ∧
            V ∩ {z | ∀ k, z k ≠ 0} = torusCoset (Fin 2) a ζ := by
  intro V
  have hV_locus :
      V = MvPolynomial.zeroLocus ℂ
        (Ideal.span {MvPolynomial.X 0 - MvPolynomial.C 2} : Ideal (MvPolynomial (Fin 2) ℂ)) := by
    ext z
    simp [V, MvPolynomial.zeroLocus_span, sub_eq_zero]
  have hV_closed :
      @IsClosed (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V := by
    rw [hV_locus]
    exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _
  have hV_irred :
      @IsIrreducible (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V := by
    rw [hV_locus]
    have hp : Prime (MvPolynomial.X 0 - MvPolynomial.C 2 : MvPolynomial (Fin 2) ℂ) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_X0_sub_C 2)
    have hI :
        (Ideal.span {MvPolynomial.X 0 - MvPolynomial.C 2} :
          Ideal (MvPolynomial (Fin 2) ℂ)).IsPrime :=
      (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    exact AlgebraicGeometry.isIrreducible_affineZariski_of_zeroLocus_isPrime hI
      (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _)
  have hV_tors_empty : V ∩ {z | ∀ k, IsRootOfUnity (z k)} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzV hz_root
    have hnorm : ‖z 0‖ = 1 := (hz_root 0).norm_eq_one
    have hz0 : z 0 = 2 := hzV
    rw [hz0] at hnorm
    norm_num at hnorm
  have hV_not_dense :
      ¬ (V ⊆ MvPolynomial.zariskiClosure ℂ (V ∩ {z | ∀ k, IsRootOfUnity (z k)})) := by
    rw [hV_tors_empty, MvPolynomial.zariskiClosure_empty]
    intro hsub
    exact hsub (show (![2, 1] : Fin 2 → ℂ) ∈ V from rfl)
  refine ⟨hV_closed, hV_irred, hV_tors_empty, hV_not_dense, ?_⟩
  rintro ⟨r, a, ζ, hζ, hcos⟩
  have hnorm_two_zpow : ∀ {k : ℤ}, (2 : ℝ) ^ k = 1 → k = 0 := by
    intro k hk
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · have hlt1 : (2 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
      linarith
    · have hgt1 : 1 < (2 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hgt
      linarith
  have hp21 : (![2, 1] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
    rw [← hcos]
    exact ⟨rfl, fun j ↦ by fin_cases j <;> norm_num⟩
  have hp22 : (![2, 2] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
    rw [← hcos]
    exact ⟨rfl, fun j ↦ by fin_cases j <;> norm_num⟩
  have ha0 : ∀ i : Fin r, a i = 0 ∧ ζ i = 1 := fun i ↦ by
    have hn1 : ‖laurentEval ![2, 1] (a i)‖ = 1 := by
      rw [hp21.2 i, (hζ i).norm_eq_one]
    have h2_a0 : (2 : ℝ) ^ (a i 0) = 1 := by
      simpa [laurentEval_def, Fin.prod_univ_two, norm_zpow] using hn1
    have ha_i0 : a i 0 = 0 := hnorm_two_zpow h2_a0
    have hζ_i1 : ζ i = 1 := by
      have h := (hp21.2 i).symm
      simpa [laurentEval_def, Fin.prod_univ_two, ha_i0] using h
    have hn2 : ‖laurentEval ![2, 2] (a i)‖ = 1 := by
      rw [hp22.2 i, (hζ i).norm_eq_one]
    have h2_a1 : (2 : ℝ) ^ (a i 1) = 1 := by
      simpa [laurentEval_def, Fin.prod_univ_two, ha_i0, norm_zpow] using hn2
    have ha_i1 : a i 1 = 0 := hnorm_two_zpow h2_a1
    refine ⟨?_, hζ_i1⟩
    ext j
    fin_cases j <;> [exact ha_i0; exact ha_i1]
  have hp11 : (![1, 1] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ ?_⟩
    rw [(ha0 i).1, laurentEval_zero, (ha0 i).2]
  rw [← hcos] at hp11
  have h12 : (1 : ℂ) = 2 := hp11.1
  norm_num at h12

end PaperLib.MultiplicativeTorus
