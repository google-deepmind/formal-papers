module

public import PaperLib.RingTheory.Jacobian.Birational
public import PaperLib.RingTheory.Jacobian.PolyImageDim
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# Injective Polynomial Endomorphisms are Automorphisms

Over an algebraically closed field `K` of characteristic zero and a finite variable index type `σ`,
every polynomial endomorphism `P : σ → MvPolynomial σ K` whose induced affine map
`(x : σ → K) ↦ (fun i ↦ eval x (P i))` is injective admits a two-sided polynomial inverse
(`MvPolynomial.HasPolyInverse P`). This classic result of Białynicki-Birula and Rosenlicht (1962)
(see also Cynk and Rusek, 1991, for regular injective endomorphisms of affine varieties) combines:

1. **Ax–Grothendieck bijectivity and algebraic independence** (valid in arbitrary characteristic
   over `[IsAlgClosed K]`): an injective polynomial map `(σ → K) → (σ → K)` is surjective, has full
   affine image `polyImage P = Set.univ`, and induces an injective `K`-algebra endomorphism
   `aeval P : MvPolynomial σ K →ₐ[K] MvPolynomial σ K`.
2. **Birationality via generic fiber separability** (`[IsAlgClosed K] [CharZero K]`): for each
   coordinate `X i`, its minimal primitive annihilating polynomial `Q` over the subalgebra
   `aeval P (MvPolynomial σ K)` generates the prime relation kernel and is separable in
   characteristic zero; if `1 < Q.natDegree`, Chevalley constructibility of the dominant spectrum
   map together with separability produces a point `y : σ → K` with at least two distinct fiber
   preimages `x₁ ≠ x₂`, contradicting injectivity. Hence `Q.natDegree = 1` and
   `IsBirationalPolyMap P`.
3. **Surjective birational invertibility** (valid in arbitrary characteristic over
   `[IsAlgClosed K]`): if `IsBirationalPolyMap P` and `eval · P` is surjective, clearing greatest
   common divisors in the unique factorization domain `MvPolynomial σ K` and applying Hilbert's
   Nullstellensatz forces every reduced denominator of `X i` in the fraction field of `aeval P` to
   be a nonzero scalar constant, yielding a left (hence two-sided) polynomial inverse.
4. **Sharpness counterexamples**: dropping `[IsAlgClosed K]` fails for `X₀ ↦ X₀³` over `ℝ`, and
   dropping `[CharZero K]` fails for the Frobenius power map `X₀ ↦ X₀ᵖ` over
   `AlgebraicClosure (ZMod p)`.

## Main declarations

- `MvPolynomial.eval_surjective_of_eval_injective`,
  `MvPolynomial.eval_bijective_of_eval_injective`,
  `MvPolynomial.polyImage_eq_univ_of_eval_injective`,
  `MvPolynomial.aeval_injective_of_eval_surjective`,
  `MvPolynomial.aeval_injective_of_eval_injective`,
  `MvPolynomial.algebraicIndependent_of_eval_injective`: Ax–Grothendieck surjectivity/bijectivity
  and injectivity of `aeval P` over algebraically closed fields.
- `MvPolynomial.isBirationalPolyMap_of_eval_injective`: birationality of injective polynomial
  endomorphisms over algebraically closed fields of characteristic zero.
- `MvPolynomial.hasPolyInverse_of_isBirationalPolyMap_of_eval_surjective`: birational polynomial
  endomorphisms that are surjective on `K`-points over `[IsAlgClosed K]` are polynomially
  invertible.
- `MvPolynomial.hasPolyInverse_of_eval_injective`,
  `MvPolynomial.hasPolyInverse_iff_eval_injective`,
  `MvPolynomial.hasPolyInverse_iff_eval_bijective`,
  `MvPolynomial.isUnit_det_jacobianMatrix_of_eval_injective`,
  `MvPolynomial.det_jacobianMatrix_eq_C_of_eval_injective`,
  `MvPolynomial.hasPolyInverse_iff_eval_injective_complex`,
  `MvPolynomial.hasPolyInverse_iff_euclideanSpace_injective`: the Białynicki-Birula–Rosenlicht /
  Cynk–Rusek polynomial automorphism theorem and its Jacobian, complex, and Euclidean corollaries.
- `MvPolynomial.eval_injective_cube_fin1_real`,
  `MvPolynomial.not_hasPolyInverse_cube_fin1_real`,
  `MvPolynomial.eval_injective_pow_prime_fin1_algebraicClosure`,
  `MvPolynomial.not_hasPolyInverse_pow_prime_fin1_algebraicClosure`: hypothesis-sharpness
  counterexamples when `[IsAlgClosed K]` or `[CharZero K]` is omitted.

## References

* Álvaro Castañeda, Ignacio Huerta, Gonzalo Robledo, *An application of a nonuniform global
  stability problem to the study of parametrized polynomial automorphisms*, arXiv:2108.06416
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped nonZeroDivisors Polynomial

namespace MvPolynomial

/-! ### 1. Ax–Grothendieck bijectivity and algebraic independence -/

section AxGrothendieckAndDominance

/-- Over an infinite integral domain `R`, if the polynomial map
`(x : σ → R) ↦ (fun i : ι ↦ eval x (P i))` is surjective, then the substitution homomorphism
`aeval P : MvPolynomial ι R →ₐ[R] MvPolynomial σ R` is injective. -/
theorem aeval_injective_of_eval_surjective {R σ ι : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {P : ι → MvPolynomial σ R}
    (hsurj : Function.Surjective (fun (x : σ → R) (i : ι) ↦ eval x (P i))) :
    Function.Injective (aeval P : MvPolynomial ι R →ₐ[R] MvPolynomial σ R) := by
  refine (injective_iff_map_eq_zero (aeval P : MvPolynomial ι R →ₐ[R] MvPolynomial σ R)).mpr
    fun f hf ↦ MvPolynomial.funext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  have hev := eval_compPoly (fun _ : Unit ↦ f) P x ()
  rw [compPoly_apply, hf, map_zero] at hev
  exact hev.symm

section AlgClosed

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- By the Ax–Grothendieck theorem, every injective polynomial endomorphism of `σ → K` over an
algebraically closed field `K` (`[Finite σ]`) is surjective. -/
theorem eval_surjective_of_eval_injective {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    Function.Surjective (fun (x : σ → K) (i : σ) ↦ eval x (P i)) :=
  ax_grothendieck_univ P hinj

/-- Every injective polynomial endomorphism of `σ → K` over an algebraically closed field `K`
(`[Finite σ]`) is bijective. -/
theorem eval_bijective_of_eval_injective {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    Function.Bijective (fun (x : σ → K) (i : σ) ↦ eval x (P i)) :=
  ⟨hinj, eval_surjective_of_eval_injective hinj⟩

/-- Every injective polynomial endomorphism `P : σ → MvPolynomial σ K` over an algebraically closed
field `K` (`[Finite σ]`) has full affine image `polyImage P = Set.univ`. -/
theorem polyImage_eq_univ_of_eval_injective {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    polyImage P = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ (mem_polyImage_iff).mpr (eval_surjective_of_eval_injective hinj y)

/-- Over an algebraically closed field `K` (`[Finite σ]`), if `P : σ → MvPolynomial σ K` induces an
injective map on `σ → K`, then `aeval P : MvPolynomial σ K →ₐ[K] MvPolynomial σ K` is injective. -/
theorem aeval_injective_of_eval_injective {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    Function.Injective (aeval P : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :=
  aeval_injective_of_eval_surjective (eval_surjective_of_eval_injective hinj)

/-- Over an algebraically closed field `K` (`[Finite σ]`), the coordinate polynomials of an
injective polynomial endomorphism `P : σ → MvPolynomial σ K` are algebraically independent over
`K`. -/
theorem algebraicIndependent_of_eval_injective {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    AlgebraicIndependent K P :=
  aeval_injective_of_eval_injective hinj

end AlgClosed

end AxGrothendieckAndDominance

/-! ### 2. Birationality of injective polynomial endomorphisms in characteristic zero -/

section BirationalOfInjective

private lemma exists_mul_add_mul_eq_C_of_isCoprime_map {A : Type*} [CommRing A] [IsDomain A]
    {p q : A[X]}
    (hcop : IsCoprime (p.map (algebraMap A (FractionRing A)))
      (q.map (algebraMap A (FractionRing A)))) :
    ∃ r : A, r ≠ 0 ∧ ∃ u v : A[X], u * p + v * q = Polynomial.C r := by
  obtain ⟨uF, vF, huv⟩ := hcop
  obtain ⟨b₁, hb₁, hu₁⟩ := IsLocalization.integerNormalization_spec A⁰ uF
  obtain ⟨b₂, hb₂, hv₂⟩ := IsLocalization.integerNormalization_spec A⁰ vF
  refine ⟨b₁ * b₂, mem_nonZeroDivisors_iff_ne_zero.mp (Submonoid.mul_mem _ hb₁ hb₂),
    Polynomial.C b₂ * IsLocalization.integerNormalization A⁰ uF,
    Polynomial.C b₁ * IsLocalization.integerNormalization A⁰ vF, ?_⟩
  refine Polynomial.map_injective (algebraMap A (FractionRing A))
    (IsFractionRing.injective A (FractionRing A)) ?_
  have hsmul : ∀ (b : A) (w : (FractionRing A)[X]),
      b • w = Polynomial.C (algebraMap A (FractionRing A) b) * w := fun b w ↦ by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing A)[X],
      Polynomial.algebraMap_eq]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu₁, hv₂, hsmul, map_mul]
  calc Polynomial.C (algebraMap A (FractionRing A) b₂) *
          (Polynomial.C (algebraMap A (FractionRing A) b₁) * uF) *
          p.map (algebraMap A (FractionRing A)) +
        Polynomial.C (algebraMap A (FractionRing A) b₁) *
          (Polynomial.C (algebraMap A (FractionRing A) b₂) * vF) *
          q.map (algebraMap A (FractionRing A))
      = Polynomial.C (algebraMap A (FractionRing A) b₁) *
          Polynomial.C (algebraMap A (FractionRing A) b₂) *
          (uF * p.map (algebraMap A (FractionRing A)) +
            vF * q.map (algebraMap A (FractionRing A))) := by ring
    _ = Polynomial.C (algebraMap A (FractionRing A) b₁) *
          Polynomial.C (algebraMap A (FractionRing A) b₂) := by rw [huv, mul_one]

private noncomputable def coordEvalAlgHom {K σ : Type*} [CommSemiring K]
    (P : σ → MvPolynomial σ K) (i : σ) :
    (MvPolynomial σ K)[X] →ₐ[K] MvPolynomial σ K :=
  (aeval (Option.elim' (X i) P)).comp (optionEquivLeft K σ).symm.toAlgHom

private lemma coordEvalAlgHom_C {K σ : Type*} [CommSemiring K]
    (P : σ → MvPolynomial σ K) (i : σ) (a : MvPolynomial σ K) :
    coordEvalAlgHom P i (Polynomial.C a) = aeval P a := by
  have hcomp : (coordEvalAlgHom P i).toRingHom.comp Polynomial.C = (aeval P).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change coordEvalAlgHom P i (Polynomial.C (C r)) = aeval P (C r)
      rw [← MvPolynomial.algebraMap_eq, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (MvPolynomial σ K)[X],
        AlgHom.commutes, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
    · intro j
      change aeval (Option.elim' (X i) P) ((optionEquivLeft K σ).symm (Polynomial.C (X j))) =
        aeval P (X j)
      have hsymm : (optionEquivLeft K σ).symm (Polynomial.C (X j)) = X (some j) :=
        (optionEquivLeft K σ).injective (by simp)
      simp [hsymm]
  exact RingHom.congr_fun hcomp a

private lemma coordEvalAlgHom_X {K σ : Type*} [CommSemiring K]
    (P : σ → MvPolynomial σ K) (i : σ) :
    coordEvalAlgHom P i Polynomial.X = X i := by
  change aeval (Option.elim' (X i) P) ((optionEquivLeft K σ).symm Polynomial.X) = X i
  have hsymm : (optionEquivLeft K σ).symm Polynomial.X = X none :=
    (optionEquivLeft K σ).injective (by simp)
  simp [hsymm]

private noncomputable def pointPolyEvalAlgHom {K σ : Type*} [CommSemiring K]
    (y : σ → K) (t : K) :
    (MvPolynomial σ K)[X] →ₐ[K] K :=
  (aeval (Option.elim' t y)).comp (optionEquivLeft K σ).symm.toAlgHom

private lemma pointPolyEvalAlgHom_eq_eval_map {K σ : Type*} [CommSemiring K]
    (y : σ → K) (t : K) (R : (MvPolynomial σ K)[X]) :
    pointPolyEvalAlgHom y t R = (R.map (aeval y : MvPolynomial σ K →ₐ[K] K).toRingHom).eval t := by
  have hhom : (pointPolyEvalAlgHom y t).toRingHom =
      (Polynomial.evalRingHom t).comp
        (Polynomial.mapRingHom (aeval y : MvPolynomial σ K →ₐ[K] K).toRingHom) := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro r
        change pointPolyEvalAlgHom y t (Polynomial.C (C r)) = _
        rw [← MvPolynomial.algebraMap_eq, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (MvPolynomial σ K)[X],
          AlgHom.commutes]
        simp
      · intro j
        change aeval (Option.elim' t y) ((optionEquivLeft K σ).symm (Polynomial.C (X j))) = _
        have hsymm : (optionEquivLeft K σ).symm (Polynomial.C (X j)) = X (some j) :=
          (optionEquivLeft K σ).injective (by simp)
        simp [hsymm]
    · change aeval (Option.elim' t y) ((optionEquivLeft K σ).symm Polynomial.X) = _
      have hsymm : (optionEquivLeft K σ).symm Polynomial.X = X none :=
        (optionEquivLeft K σ).injective (by simp)
      simp [hsymm]
  exact RingHom.congr_fun hhom R

private lemma exists_primitive_irreducible_ker_coordEvalAlgHom {K σ : Type*} [Field K] [Finite σ]
    {P : σ → MvPolynomial σ K}
    (hf_inj : Function.Injective (aeval P : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)) (i : σ) :
    ∃ Q : (MvPolynomial σ K)[X],
      Q.IsPrimitive ∧ Q ≠ 0 ∧ 1 ≤ Q.natDegree ∧ Irreducible Q ∧
      RingHom.ker (coordEvalAlgHom P i).toRingHom =
        Ideal.span ({Q} : Set (MvPolynomial σ K)[X]) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let A := MvPolynomial σ K
  let Ψ := coordEvalAlgHom P i
  have hnot_inj : ¬ Function.Injective Ψ := fun hΨ_inj ↦ by
    let Φ : MvPolynomial (Option σ) K →ₐ[K] A := Ψ.comp (optionEquivLeft K σ).toAlgHom
    have hΦ_inj : Function.Injective Φ := hΨ_inj.comp (optionEquivLeft K σ).injective
    have htr := trdeg_le_of_injective Φ hΦ_inj
    rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype,
      Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le,
      Fintype.card_option] at htr
    exact Nat.not_succ_le_self _ htr
  obtain ⟨Q₀, hQ₀_ev, hQ₀_ne⟩ : ∃ Q₀ : A[X], Ψ Q₀ = 0 ∧ Q₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot_inj ((injective_iff_map_eq_zero Ψ).mpr h)
  let : NormalizedGCDMonoid A := Nonempty.some inferInstance
  let Pred : ℕ → Prop := fun m ↦ ∃ R : A[X], R ≠ 0 ∧ R.natDegree = m ∧ Ψ R = 0
  have hPred_ex : ∃ m, Pred m := ⟨Q₀.natDegree, Q₀, hQ₀_ne, rfl, hQ₀_ev⟩
  obtain ⟨Q₁, hQ₁_ne, hQ₁_deg, hQ₁_ev⟩ := Nat.find_spec hPred_ex
  let Q : A[X] := Q₁.primPart
  have hQ_prim : Q.IsPrimitive := Q₁.isPrimitive_primPart
  have hQ_ne : Q ≠ 0 := Q₁.primPart_ne_zero
  have hQ_deg : Q.natDegree = Nat.find hPred_ex := Q₁.natDegree_primPart.trans hQ₁_deg
  have hC_ne : ∀ c : A, c ≠ 0 → Ψ (Polynomial.C c) ≠ 0 := fun c hc h0 ↦
    hc (hf_inj ((coordEvalAlgHom_C P i c).symm.trans h0 |>.trans (map_zero _).symm))
  have hQ_ev : Ψ Q = 0 := by
    have hmul : Ψ (Polynomial.C Q₁.content) * Ψ Q = 0 := by
      rw [← map_mul, ← Q₁.eq_C_content_mul_primPart, hQ₁_ev]
    exact (mul_eq_zero.mp hmul).resolve_left
      (hC_ne Q₁.content (Polynomial.content_eq_zero_iff.not.mpr hQ₁_ne))
  have hdeg_pos : 1 ≤ Q.natDegree := by
    by_contra h0
    have hQC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have hc0 : Q.coeff 0 ≠ 0 := fun hc ↦ hQ_ne (by rw [hQC, hc, map_zero])
    exact hC_ne (Q.coeff 0) hc0 (hQC ▸ hQ_ev)
  have hQ_nunit : ¬ IsUnit Q := fun hu ↦
    not_isUnit_zero (hQ_ev ▸ Ψ.toRingHom.isUnit_map hu)
  have hQ_irr : Irreducible Q := by
    refine irreducible_iff.mpr ⟨hQ_nunit, fun R₁ R₂ hmul ↦ ?_⟩
    have hR₁_ne : R₁ ≠ 0 := fun h ↦ hQ_ne (by rw [hmul, h, zero_mul])
    have hR₂_ne : R₂ ≠ 0 := fun h ↦ hQ_ne (by rw [hmul, h, mul_zero])
    have hdeg_add : Q.natDegree = R₁.natDegree + R₂.natDegree := by
      rw [hmul, Polynomial.natDegree_mul hR₁_ne hR₂_ne]
    have hprod_ev : Ψ R₁ * Ψ R₂ = 0 := by rw [← map_mul, ← hmul, hQ_ev]
    rcases mul_eq_zero.mp hprod_ev with h₁ | h₂
    · have hmin : Q.natDegree ≤ R₁.natDegree :=
        hQ_deg ▸ Nat.find_min' hPred_ex ⟨R₁, hR₁_ne, rfl, h₁⟩
      have hR₂_deg : R₂.natDegree = 0 := by omega
      have hR₂_C := Polynomial.eq_C_of_natDegree_eq_zero hR₂_deg
      have hc_dvd : Polynomial.C (R₂.coeff 0) ∣ Q := ⟨R₁, by rw [hmul, mul_comm, ← hR₂_C]⟩
      exact Or.inr (hR₂_C ▸ (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hQ_prim _ hc_dvd).map
        Polynomial.C)
    · have hmin : Q.natDegree ≤ R₂.natDegree :=
        hQ_deg ▸ Nat.find_min' hPred_ex ⟨R₂, hR₂_ne, rfl, h₂⟩
      have hR₁_deg : R₁.natDegree = 0 := by omega
      have hR₁_C := Polynomial.eq_C_of_natDegree_eq_zero hR₁_deg
      have hc_dvd : Polynomial.C (R₁.coeff 0) ∣ Q := ⟨R₂, by rw [hmul, ← hR₁_C]⟩
      exact Or.inl (hR₁_C ▸ (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hQ_prim _ hc_dvd).map
        Polynomial.C)
  refine ⟨Q, hQ_prim, hQ_ne, hdeg_pos, hQ_irr, le_antisymm (fun R hR ↦ ?_)
    ((RingHom.ker Ψ.toRingHom).span_singleton_le_iff_mem.mpr hQ_ev)⟩
  rw [Ideal.mem_span_singleton]
  have hQ_F_irr : Irreducible (Q.map (algebraMap A (FractionRing A))) :=
    (hQ_prim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).mp hQ_irr
  refine hQ_prim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A) ?_
  by_contra hndvd
  have hcop : IsCoprime (Q.map (algebraMap A (FractionRing A)))
      (R.map (algebraMap A (FractionRing A))) :=
    (Irreducible.coprime_iff_not_dvd hQ_F_irr).mpr hndvd
  obtain ⟨d, hd_ne, u, v, huv⟩ := exists_mul_add_mul_eq_C_of_isCoprime_map hcop
  have hd_ev : Ψ (Polynomial.C d) = 0 := by
    rw [← huv, map_add, map_mul, map_mul, hQ_ev, show Ψ R = 0 from hR, mul_zero, mul_zero, add_zero]
  exact hC_ne d hd_ne hd_ev

private lemma not_one_lt_natDegree_of_eval_injective {K σ : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [Finite σ] {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) (i : σ)
    {Q : (MvPolynomial σ K)[X]} (hQ_prim : Q.IsPrimitive) (hQ_ne : Q ≠ 0) (hQ_irr : Irreducible Q)
    (hker : RingHom.ker (coordEvalAlgHom P i).toRingHom =
      Ideal.span ({Q} : Set (MvPolynomial σ K)[X])) :
    ¬ 1 < Q.natDegree := by
  classical
  intro hdeg_gt1
  let A := MvPolynomial σ K
  let Ψ := coordEvalAlgHom P i
  let 𝔭 : Ideal A[X] := RingHom.ker Ψ.toRingHom
  have : 𝔭.IsPrime := RingHom.ker_isPrime Ψ.toRingHom
  have : IsDomain (A[X] ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  let Ψ_bar : (A[X] ⧸ 𝔭) →ₐ[K] A := Ideal.Quotient.liftₐ 𝔭 Ψ fun _ h ↦ h
  have hΨ_bar_inj : Function.Injective Ψ_bar := by
    refine (injective_iff_map_eq_zero Ψ_bar).mpr fun z hz ↦ ?_
    obtain ⟨R, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hft : Ψ_bar.FiniteType := RingHom.FiniteType.of_comp_finiteType
    (f := algebraMap K (A[X] ⧸ 𝔭)) (g := Ψ_bar.toRingHom)
    (Ψ_bar.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨P₀, hP₀⟩ := ((PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)).dense_interior
      (RingHom.denseRange_comap_of_injective Ψ_bar.toRingHom hΨ_bar_inj)).nonempty
  obtain ⟨_, ⟨g_bar, rfl⟩, hP₀g, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP₀ isOpen_interior
  have hg_ne : g_bar ≠ 0 := fun h0 ↦ hP₀g (by simp [h0])
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective g_bar
  have hh_ndvd : ¬ Q ∣ h := fun hdvd ↦ hg_ne <| Ideal.Quotient.eq_zero_iff_mem.mpr
    (show h ∈ RingHom.ker (coordEvalAlgHom P i).toRingHom from
      hker.symm ▸ Ideal.mem_span_singleton.mpr hdvd)
  have : CharZero A := charZero_of_injective_algebraMap
    ((MvPolynomial.algebraMap_eq K σ).symm ▸ C_injective σ K)
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have hQ_F_irr : Irreducible (Q.map (algebraMap A (FractionRing A))) :=
    (hQ_prim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).mp hQ_irr
  have hcop_h : IsCoprime (Q.map (algebraMap A (FractionRing A)))
      (h.map (algebraMap A (FractionRing A))) :=
    (Irreducible.coprime_iff_not_dvd hQ_F_irr).mpr fun hdvd ↦
      hh_ndvd (hQ_prim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A) hdvd)
  have hcop_d : IsCoprime (Q.map (algebraMap A (FractionRing A)))
      (Q.derivative.map (algebraMap A (FractionRing A))) := by
    rw [← Polynomial.derivative_map]
    exact hQ_F_irr.separable
  have hcop_prod : IsCoprime (Q.map (algebraMap A (FractionRing A)))
      ((h * Q.derivative).map (algebraMap A (FractionRing A))) := by
    rw [Polynomial.map_mul]
    exact hcop_h.mul_right hcop_d
  obtain ⟨r, hr_ne, u, v, huv⟩ := exists_mul_add_mul_eq_C_of_isCoprime_map hcop_prod
  have hprod_ne : Q.leadingCoeff * r ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) hr_ne
  obtain ⟨y, hy⟩ : ∃ y : σ → K, eval y (Q.leadingCoeff * r) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod_ne (MvPolynomial.funext fun y ↦ by simpa using hall y)
  rw [map_mul] at hy
  have hlead_y : eval y Q.leadingCoeff ≠ 0 := left_ne_zero_of_mul hy
  have hr_y : eval y r ≠ 0 := right_ne_zero_of_mul hy
  let ev_y : A →+* K := (aeval y : A →ₐ[K] K).toRingHom
  let q_y : K[X] := Q.map ev_y
  have hqy_deg : q_y.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero ev_y (by simpa [ev_y] using hlead_y)
  have huv_y : u.map ev_y * q_y + v.map ev_y * (h.map ev_y * q_y.derivative) =
      Polynomial.C (eval y r) := by
    have hm := congrArg (Polynomial.map ev_y) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, Polynomial.map_C] at hm
    rwa [show ev_y r = eval y r by simp [ev_y]] at hm
  have hcop_qy : IsCoprime q_y (h.map ev_y * q_y.derivative) :=
    ⟨Polynomial.C (eval y r)⁻¹ * u.map ev_y, Polynomial.C (eval y r)⁻¹ * v.map ev_y, by
      calc Polynomial.C (eval y r)⁻¹ * u.map ev_y * q_y +
            Polynomial.C (eval y r)⁻¹ * v.map ev_y * (h.map ev_y * q_y.derivative)
          = Polynomial.C (eval y r)⁻¹ *
              (u.map ev_y * q_y + v.map ev_y * (h.map ev_y * q_y.derivative)) := by ring
        _ = 1 := by rw [huv_y, ← Polynomial.C_mul, inv_mul_cancel₀ hr_y, Polynomial.C_1]⟩
  have hqy_sep : q_y.Separable := IsCoprime.of_mul_right_right hcop_qy
  have hcard_roots : 1 < q_y.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hqy_sep),
      IsAlgClosed.card_roots_eq_natDegree, hqy_deg]
    exact hdeg_gt1
  obtain ⟨t₁, ht₁_mem, t₂, ht₂_mem, ht₁₂⟩ := Finset.one_lt_card.mp hcard_roots
  have hlift_root : ∀ t ∈ q_y.roots.toFinset,
      ∃ x : σ → K, (fun j ↦ eval x (P j)) = y ∧ x i = t := by
    intro t ht
    have ht_root : q_y.eval t = 0 :=
      (Polynomial.mem_roots
        (by intro hz; rw [hz, Polynomial.natDegree_zero] at hqy_deg; omega)).mp
        (Multiset.mem_toFinset.mp ht)
    have hht_ne : (h.map ev_y).eval t ≠ 0 := fun hht0 ↦ by
      have hev := congrArg (Polynomial.eval t) huv_y
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ht_root, hht0,
        mul_zero, zero_mul, add_zero] at hev
      exact hr_y hev.symm
    let ε_t : A[X] →ₐ[K] K := pointPolyEvalAlgHom y t
    have hker_le : 𝔭 ≤ RingHom.ker ε_t.toRingHom := by
      rw [show 𝔭 = Ideal.span {Q} from hker, (RingHom.ker ε_t.toRingHom).span_singleton_le_iff_mem]
      change ε_t Q = 0
      rw [pointPolyEvalAlgHom_eq_eval_map]
      exact ht_root
    let ε_bar : (A[X] ⧸ 𝔭) →ₐ[K] K := Ideal.Quotient.liftₐ 𝔭 ε_t fun _ ha ↦ hker_le ha
    have hε_h : ε_bar (Ideal.Quotient.mk 𝔭 h) ≠ 0 := by
      change ε_t h ≠ 0
      rw [pointPolyEvalAlgHom_eq_eval_map]
      exact hht_ne
    obtain ⟨P_spec, hP_spec⟩ := interior_subset (hg (show (⟨RingHom.ker ε_bar.toRingHom,
      RingHom.ker_isPrime _⟩ : PrimeSpectrum (A[X] ⧸ 𝔭)) ∈
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk 𝔭 h) by simpa using hε_h))
    obtain ⟨φ_t, hφ_t⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker Ψ_bar hft ε_bar P_spec hP_spec
    let x : σ → K := fun j ↦ φ_t (X j)
    have hφ_eq : φ_t = aeval x := by ext j; simp [x]
    have hcomp_R : ∀ R : A[X], φ_t (Ψ R) = ε_t R := fun R ↦
      DFunLike.congr_fun hφ_t (Ideal.Quotient.mk 𝔭 R)
    refine ⟨x, _root_.funext fun j ↦ ?_, ?_⟩
    · have hj := hcomp_R (Polynomial.C (X j))
      rw [coordEvalAlgHom_C, aeval_X, hφ_eq, aeval_eq_eval, pointPolyEvalAlgHom_eq_eval_map,
        Polynomial.map_C, Polynomial.eval_C] at hj
      simpa [aeval_eq_eval] using hj
    · have hi := hcomp_R Polynomial.X
      rw [coordEvalAlgHom_X, hφ_eq, aeval_X, pointPolyEvalAlgHom_eq_eval_map,
        Polynomial.map_X, Polynomial.eval_X] at hi
      exact hi
  obtain ⟨x₁, hx₁_P, hx₁_i⟩ := hlift_root t₁ ht₁_mem
  obtain ⟨x₂, hx₂_P, hx₂_i⟩ := hlift_root t₂ ht₂_mem
  have hx_eq : x₁ = x₂ := hinj (hx₁_P.trans hx₂_P.symm)
  exact ht₁₂ (hx₁_i.symm.trans (congrFun hx_eq i |>.trans hx₂_i))

/-- Over an algebraically closed field `K` of characteristic zero and a finite index type `σ`,
every injective polynomial endomorphism `P : σ → MvPolynomial σ K` is birational
(`MvPolynomial.IsBirationalPolyMap P`). -/
theorem isBirationalPolyMap_of_eval_injective {K σ : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Finite σ] {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    IsBirationalPolyMap P := by
  have hf_inj :
      Function.Injective (aeval P : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :=
    aeval_injective_of_eval_injective hinj
  rw [isBirationalPolyMap_iff_exists_mul_eq]
  intro i
  obtain ⟨Q, hQ_prim, hQ_ne, hdeg_pos, hQ_irr, hker⟩ :=
    exists_primitive_irreducible_ker_coordEvalAlgHom hf_inj i
  have hQ_ev : coordEvalAlgHom P i Q = 0 := by
    have : Q ∈ RingHom.ker (coordEvalAlgHom P i).toRingHom :=
      hker.symm ▸ Ideal.mem_span_singleton_self Q
    exact this
  have hdeg1 : Q.natDegree ≤ 1 :=
    not_lt.mp (not_one_lt_natDegree_of_eval_injective hinj i hQ_prim hQ_ne hQ_irr hker)
  have hQ_lin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1
  have hdeg_eq1 : Q.natDegree = 1 := le_antisymm hdeg1 hdeg_pos
  have hc1_ne : Q.coeff 1 ≠ 0 := by
    rw [← hdeg_eq1]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hfb_ne : aeval P (Q.coeff 1) ≠ 0 :=
    fun h ↦ hc1_ne (hf_inj (h.trans (map_zero _).symm))
  refine ⟨-Q.coeff 0, Q.coeff 1, hfb_ne, ?_⟩
  have hexp : coordEvalAlgHom P i Q = aeval P (Q.coeff 1) * X i + aeval P (Q.coeff 0) := by
    conv_lhs => rw [hQ_lin]
    rw [map_add, map_mul, coordEvalAlgHom_C, coordEvalAlgHom_X, coordEvalAlgHom_C]
  rw [map_neg, eq_neg_of_add_eq_zero_left (hexp.symm.trans hQ_ev)]

end BirationalOfInjective

/-! ### 3. Polynomial invertibility and corollaries -/

section PolynomialInvertibility

/-- Over an algebraically closed field `K` (of arbitrary characteristic) and a finite index type
`σ`, every birational polynomial map `P : σ → MvPolynomial σ K` whose induced map on `σ → K` is
surjective admits a two-sided polynomial inverse (`MvPolynomial.HasPolyInverse P`). -/
theorem hasPolyInverse_of_isBirationalPolyMap_of_eval_surjective {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {P : σ → MvPolynomial σ K} (hbir : IsBirationalPolyMap P)
    (hsurj : Function.Surjective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    HasPolyInverse P := by
  classical
  let A := MvPolynomial σ K
  have hf_inj : Function.Injective (aeval P : A →ₐ[K] A) := aeval_injective_of_eval_surjective hsurj
  have hex_Q : ∀ i : σ, ∃ qi : A, aeval P qi = X i := fun i ↦ by
    obtain ⟨a₀, b₀, hb₀_ev, hmul₀⟩ := (isBirationalPolyMap_iff_exists_mul_eq P).mp hbir i
    have hb₀_ne : b₀ ≠ 0 := fun h ↦ hb₀_ev (by rw [h, map_zero])
    let : NormalizedGCDMonoid A := Nonempty.some inferInstance
    set g : A := GCDMonoid.gcd a₀ b₀
    have hg_ne : g ≠ 0 := fun h ↦ hb₀_ne (zero_dvd_iff.mp (h ▸ GCDMonoid.gcd_dvd_right a₀ b₀))
    obtain ⟨a, ha_eq⟩ := GCDMonoid.gcd_dvd_left a₀ b₀
    obtain ⟨b, hb_eq⟩ := GCDMonoid.gcd_dvd_right a₀ b₀
    have hb_ne : b ≠ 0 := fun h ↦ hb₀_ne (by rw [hb_eq, h, mul_zero])
    have hg_ev_ne : aeval P g ≠ 0 := fun h ↦ hg_ne (hf_inj (h.trans (map_zero _).symm))
    have hmul : aeval P b * X i = aeval P a := mul_left_cancel₀ hg_ev_ne <| by
      calc aeval P g * (aeval P b * X i)
          = aeval P b₀ * X i := by rw [← mul_assoc, ← map_mul, ← hb_eq]
        _ = aeval P g * aeval P a := by rw [hmul₀, ha_eq, map_mul]
    have hb_unit : IsUnit b := by
      by_contra hnb
      obtain ⟨π, hπ_irr, hπ_b⟩ := WfDvdMonoid.exists_irreducible_factor hnb hb_ne
      have hπ_not_a : ¬ π ∣ a := fun hπ_a ↦ by
        have hπ_one : π ∣ 1 := (mul_dvd_mul_iff_left hg_ne).mp (by
          simpa only [mul_one] using
            GCDMonoid.dvd_gcd (ha_eq ▸ mul_dvd_mul_left g hπ_a) (hb_eq ▸ mul_dvd_mul_left g hπ_b))
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one hπ_one)
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      let I_π : Ideal A := Ideal.span ({π} : Set A)
      have : I_π.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
      have ha_notMem : a ∉ vanishingIdeal K (zeroLocus K I_π) := by
        rw [IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton]
        exact hπ_not_a
      rw [mem_vanishingIdeal_iff] at ha_notMem
      push Not at ha_notMem
      obtain ⟨y₀, hy₀_mem, hy₀_a⟩ := ha_notMem
      have hy₀_π : eval y₀ π = 0 := by
        simpa [aeval_eq_eval] using hy₀_mem π (Ideal.mem_span_singleton_self π)
      obtain ⟨b_q, rfl⟩ := hπ_b
      have hy₀_b : eval y₀ (π * b_q) = 0 := by rw [map_mul, hy₀_π, zero_mul]
      obtain ⟨x₀, hx₀⟩ := hsurj y₀
      have hev_eq := congrArg (eval x₀) hmul
      rw [map_mul, eval_X, show eval x₀ (aeval P (π * b_q)) = eval y₀ (π * b_q) from by
        simpa [hx₀] using eval_compPoly (fun _ : Unit ↦ π * b_q) P x₀ (),
        show eval x₀ (aeval P a) = eval y₀ a from by
        simpa [hx₀] using eval_compPoly (fun _ : Unit ↦ a) P x₀ (),
        hy₀_b, zero_mul] at hev_eq
      exact hy₀_a (by simpa [aeval_eq_eval] using hev_eq.symm)
    obtain ⟨hbC, hr_unit⟩ := eq_C_of_isUnit hb_unit
    set c : K := eval 0 b
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [map_mul, aeval_C, ← hmul, hbC, aeval_C, MvPolynomial.algebraMap_eq,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ hr_unit.ne_zero, map_one, one_mul]
  choose Q hQ using hex_Q
  exact (hasPolyInverse_iff_exists_compPoly_eq_X P).mpr
    ⟨Q, _root_.funext fun i ↦ by simpa [compPoly_apply] using hQ i⟩

section CharZeroAlgClosed

variable {K σ : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Białynicki-Birula–Rosenlicht / Cynk–Rusek Theorem**: over an algebraically closed field `K`
of characteristic zero and a finite variable index type `σ`, every polynomial endomorphism
`P : σ → MvPolynomial σ K` whose evaluation map `(x : σ → K) ↦ (fun i ↦ eval x (P i))` is
injective admits a two-sided polynomial inverse (`MvPolynomial.HasPolyInverse P`). -/
theorem hasPolyInverse_of_eval_injective [Finite σ] {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    HasPolyInverse P :=
  hasPolyInverse_of_isBirationalPolyMap_of_eval_surjective
    (isBirationalPolyMap_of_eval_injective hinj) (eval_surjective_of_eval_injective hinj)

/-- Over an algebraically closed field `K` of characteristic zero (`[Finite σ]`), a square
polynomial map `P : σ → MvPolynomial σ K` has a polynomial inverse if and only if its induced map
on `σ → K` is injective. -/
theorem hasPolyInverse_iff_eval_injective [Finite σ] (P : σ → MvPolynomial σ K) :
    HasPolyInverse P ↔ Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i)) := by
  refine ⟨fun hP x₁ x₂ hx ↦ ?_, hasPolyInverse_of_eval_injective⟩
  obtain ⟨Q, hQ⟩ := (hasPolyInverse_def P).mp hP
  have hQP := ((isPolyInverse_iff_eval P Q).mp hQ).1
  have h₁ := hQP x₁
  dsimp only at hx
  rw [hx] at h₁
  exact h₁.symm.trans (hQP x₂)

/-- Over an algebraically closed field `K` of characteristic zero (`[Finite σ]`), a square
polynomial map `P : σ → MvPolynomial σ K` has a polynomial inverse if and only if its induced map
on `σ → K` is bijective. -/
theorem hasPolyInverse_iff_eval_bijective [Finite σ] (P : σ → MvPolynomial σ K) :
    HasPolyInverse P ↔ Function.Bijective (fun (x : σ → K) (i : σ) ↦ eval x (P i)) :=
  (hasPolyInverse_iff_eval_injective P).trans
    ⟨eval_bijective_of_eval_injective, Function.Bijective.injective⟩

/-- Over an algebraically closed field `K` of characteristic zero (`[Fintype σ] [DecidableEq σ]`),
every injective polynomial endomorphism `P : σ → MvPolynomial σ K` has a unit formal Jacobian
determinant `(jacobianMatrix P).det`. -/
theorem isUnit_det_jacobianMatrix_of_eval_injective [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det :=
  (hasPolyInverse_of_eval_injective hinj).isUnit_det_jacobianMatrix

/-- Over an algebraically closed field `K` of characteristic zero (`[Fintype σ] [DecidableEq σ]`),
the formal Jacobian determinant of any injective polynomial endomorphism `P` is a nonzero constant
polynomial `C (eval 0 (jacobianMatrix P).det)`. -/
theorem det_jacobianMatrix_eq_C_of_eval_injective [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ K}
    (hinj : Function.Injective (fun (x : σ → K) (i : σ) ↦ eval x (P i))) :
    (PaperLib.MvPolynomial.jacobianMatrix P).det = C (eval 0 (PaperLib.MvPolynomial.jacobianMatrix
      P).det) ∧
      IsUnit (eval 0 (PaperLib.MvPolynomial.jacobianMatrix P).det) :=
  eq_C_of_isUnit (isUnit_det_jacobianMatrix_of_eval_injective hinj)

/-- Over an algebraically closed field `K` of characteristic zero (`[Finite σ]`), polynomial
invertibility of `P : σ → MvPolynomial σ K` is equivalent to injectivity of the induced polynomial
map on `EuclideanSpace K σ`. -/
theorem hasPolyInverse_iff_euclideanSpace_injective [Finite σ] (P : σ → MvPolynomial σ K) :
    HasPolyInverse P ↔
      Function.Injective
        (fun x : EuclideanSpace K σ ↦ WithLp.toLp 2 (fun i : σ ↦ eval (WithLp.ofLp x) (P i))) := by
  rw [hasPolyInverse_iff_eval_injective]
  refine ⟨fun hinj x₁ x₂ h ↦ ?_, fun hinj x₁ x₂ h ↦ ?_⟩
  · exact (WithLp.equiv 2 (σ → K)).injective (hinj (congrArg WithLp.ofLp h))
  · exact congrArg WithLp.ofLp (hinj (congrArg (WithLp.toLp 2) h))

end CharZeroAlgClosed

/-- Over `ℂ` (`[Finite σ]`), a polynomial endomorphism `P : σ → MvPolynomial σ ℂ` admits a
polynomial inverse if and only if its evaluation map `(z : σ → ℂ) ↦ (fun i ↦ eval z (P i))` is
injective. -/
theorem hasPolyInverse_iff_eval_injective_complex {σ : Type*} [Finite σ]
    (P : σ → MvPolynomial σ ℂ) :
    HasPolyInverse P ↔ Function.Injective (fun (z : σ → ℂ) (i : σ) ↦ eval z (P i)) :=
  hasPolyInverse_iff_eval_injective P

end PolynomialInvertibility

/-! ### 4. Hypothesis-sharpness counterexamples -/

section Sharpness

/-- **Algebraic-closure sharpness (injectivity)**: over `ℝ`, the univariate cubic map
`P(X₀) = X₀³` defines an injective function `(Fin 1 → ℝ) → (Fin 1 → ℝ)`. -/
theorem eval_injective_cube_fin1_real :
    Function.Injective
      (fun (x : Fin 1 → ℝ) (i : Fin 1) ↦
        eval x ((fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) ℝ) ^ 3) i)) := by
  intro x₁ x₂ h
  have h0 : x₁ 0 ^ 3 = x₂ 0 ^ 3 := by simpa using congrFun h 0
  have hx0 : x₁ 0 = x₂ 0 := (Odd.strictMono_pow (by decide : Odd 3)).injective h0
  ext i
  fin_cases i
  exact hx0

/-- **Algebraic-closure sharpness (non-invertibility)**: over `ℝ`, the injective cubic polynomial
map `P(X₀) = X₀³` does not admit a polynomial inverse (`¬ HasPolyInverse P`), showing that
`[IsAlgClosed K]` cannot be omitted in `hasPolyInverse_of_eval_injective`. -/
theorem not_hasPolyInverse_cube_fin1_real :
    ¬ HasPolyInverse (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) ℝ) ^ 3) := by
  intro h
  have hu : IsUnit (eval (0 : Fin 1 → ℝ)
      (PaperLib.MvPolynomial.jacobianMatrix (fun _ : Fin 1 ↦ (X 0 : MvPolynomial
        (Fin 1) ℝ) ^ 3)).det) :=
    (eval (0 : Fin 1 → ℝ)).isUnit_map h.isUnit_det_jacobianMatrix
  rw [Matrix.det_fin_one, jacobianMatrix_apply] at hu
  simp [Derivation.leibniz_pow] at hu

/-- **Characteristic-zero sharpness (injectivity)**: for every prime `p`, the Frobenius power map
`P(X₀) = X₀ᵖ` over the algebraically closed field `AlgebraicClosure (ZMod p)` defines an injective
(hence bijective) function on `Fin 1 → AlgebraicClosure (ZMod p)`. -/
theorem eval_injective_pow_prime_fin1_algebraicClosure (p : ℕ) [Fact p.Prime] :
    Function.Injective
      (fun (x : Fin 1 → AlgebraicClosure (ZMod p)) (i : Fin 1) ↦
        eval x ((fun _ : Fin 1 ↦
          (X 0 : MvPolynomial (Fin 1) (AlgebraicClosure (ZMod p))) ^ p) i)) := by
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    (Algebra.charP_iff (ZMod p) (AlgebraicClosure (ZMod p)) p).mp inferInstance
  intro x₁ x₂ h
  have h0 : x₁ 0 ^ p = x₂ 0 ^ p := by simpa using congrFun h 0
  have hsub : (x₁ 0 - x₂ 0) ^ p = 0 := by rw [sub_pow_char, h0, sub_self]
  have hx0 : x₁ 0 = x₂ 0 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  ext i
  fin_cases i
  exact hx0

/-- **Characteristic-zero sharpness (non-invertibility)**: for every prime `p`, the injective
Frobenius power map `P(X₀) = X₀ᵖ` over `AlgebraicClosure (ZMod p)` does not admit a polynomial
inverse (`¬ HasPolyInverse P`), showing that `[CharZero K]` cannot be omitted in
`hasPolyInverse_of_eval_injective`. -/
theorem not_hasPolyInverse_pow_prime_fin1_algebraicClosure (p : ℕ) [Fact p.Prime] :
    ¬ HasPolyInverse
      (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) (AlgebraicClosure (ZMod p))) ^ p) := by
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have : CharP (MvPolynomial (Fin 1) K) p :=
    (RingHom.charP_iff (C : K →+* MvPolynomial (Fin 1) K) (C_injective (Fin 1) K) p).mp
      inferInstance
  intro h
  have hu : IsUnit (PaperLib.MvPolynomial.jacobianMatrix (fun _ : Fin 1 ↦
    (X 0 : MvPolynomial (Fin 1) K) ^ p)).det :=
    h.isUnit_det_jacobianMatrix
  rw [Matrix.det_fin_one, jacobianMatrix_apply, Derivation.leibniz_pow, smul_eq_mul,
    pderiv_X_self, mul_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul] at hu
  exact not_isUnit_zero hu

end Sharpness

end MvPolynomial
