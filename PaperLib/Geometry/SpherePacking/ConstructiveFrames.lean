module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace

/-!
# Mutually Unbiased Bases, Realification Dictionaries, and DeVore Sparse Polynomial Frames

Mutually unbiased bases (`InnerProductGeometry.IsMutuallyUnbiased`) on complex inner product spaces
and their flattened unit-vector dictionaries (`InnerProductGeometry.mubFlatten`); unconditional
construction of complete families of `s + 1` mutually unbiased bases in `ℂˢ` for every prime power
`s` (`InnerProductGeometry.exists_complete_mub_of_isPrimePow`) via quadratic trace characters in odd
characteristic and `ZMod 4`-lifted quadratic trace forms in characteristic `2` (Wootters & Fields,
1989; Bandyopadhyay, Boykin, Roychowdhury & Vatan, 2002); the real inner-product identity for
`TauCeti.complexEuclideanRealLinearIsometryEquiv` (`ℂˢ ≃ₗᵢ[ℝ] ℝ^{2s}`) and induced real
`s(s + 1)`-vector low-coherence dictionaries
(`InnerProductGeometry.exists_mub_real_dictionary_of_isPrimePow`); and DeVore's deterministic
nonnegative `s`-sparse polynomial dictionaries of size `s^{r + 1}` in `ℝ^{s²}` with coherence at
most `r / s` (`InnerProductGeometry.devoreDictionary`,
`InnerProductGeometry.exists_devore_dictionary_of_isPrimePow`; DeVore, 2007).

## References

- W. K. Wootters and B. D. Fields, *Optimal state-determination by mutually unbiased measurements*,
  Annals of Physics 191 (1989), no. 2, 363–381.
- S. Bandyopadhyay, P. O. Boykin, V. Roychowdhury, and F. Vatan, *A new proof for the existence of
  mutually unbiased bases*, Algorithmica 34 (2002), no. 4, 512–528.
- R. A. DeVore, *Deterministic constructions of compressed sensing matrices*, Journal of Complexity
  23 (2007), no. 4–6, 918–925.
* Ayoub Ghriss, Sourav Chakraborty, *Kernelized Linear Attention: Breaking the Capacity Wall
  with Symmetric Cones*, arXiv:2607.17419 (2026) (source licensed under CC BY 4.0).

## Main declarations

- **Mutually unbiased bases (`InnerProductGeometry`)**:
  - `InnerProductGeometry.IsMutuallyUnbiased`, `InnerProductGeometry.isMutuallyUnbiased_def`,
    `InnerProductGeometry.isMutuallyUnbiased_iff`, `InnerProductGeometry.mubFlatten`:
    orthonormal basis families with uniform inter-basis overlap `1 / √s` and their flattened
    `m * s`-vector unit frames.
- **Complete prime-power MUBs (`InnerProductGeometry`)**:
  - `InnerProductGeometry.exists_complete_mub_of_isPrimePow`: existence of `s + 1` mutually
    unbiased bases in `EuclideanSpace ℂ (Fin s)` for every prime power `s`.
- **Realification & real MUB dictionaries (`InnerProductGeometry`)**:
  - `InnerProductGeometry.inner_complexEuclideanRealLinearIsometryEquiv`,
    `InnerProductGeometry.abs_inner_complexEuclideanRealLinearIsometryEquiv_le`,
    `InnerProductGeometry.mubRealDictionary`,
    `InnerProductGeometry.exists_mub_real_dictionary_of_isPrimePow`: inner-product bounds for the
    realification linear isometry equivalence `TauCeti.complexEuclideanRealLinearIsometryEquiv`
    (`ℂˢ ≃ₗᵢ[ℝ] ℝ^{2s}`) and `s(s + 1)`-element unit dictionaries in `ℝ^{2s}` with pairwise
    coherence `≤ 1 / √s = √(2 / (2s))`.
- **DeVore sparse polynomial dictionaries (`InnerProductGeometry`)**:
  - `InnerProductGeometry.devorePoly`, `InnerProductGeometry.devoreFieldDictionary`,
    `InnerProductGeometry.devoreDictionary`,
    `InnerProductGeometry.exists_devore_dictionary_of_isPrimePow`: deterministic `s`-sparse
    `{0, 1 / √s}`-valued unit dictionaries of cardinality `s^{r + 1}` in `ℝ^{s²}` with pairwise
    inner products in `[0, r / s]`.
-/

@[expose] public section

namespace InnerProductGeometry

open scoped Real

/-! ### 1. Mutually Unbiased Bases and Flattened Unit Dictionaries -/

section MubFlatten

variable {E : Type*}

/-- Flattening of an `m`-tuple of `s`-element families `B : Fin m → Fin s → E` into an
`(m * s)`-tuple indexed via `finProdFinEquiv : Fin m × Fin s ≃ Fin (m * s)`. -/
def mubFlatten {m s : ℕ} (B : Fin m → Fin s → E) (p : Fin (m * s)) : E :=
  B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Definitional expansion of `InnerProductGeometry.mubFlatten`. -/
theorem mubFlatten_def {m s : ℕ} (B : Fin m → Fin s → E) :
    mubFlatten B = fun p ↦ B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

/-- Evaluation of `InnerProductGeometry.mubFlatten` at index `p`. -/
theorem mubFlatten_apply {m s : ℕ} (B : Fin m → Fin s → E) (p : Fin (m * s)) :
    mubFlatten B p = B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

/-- Evaluation of `InnerProductGeometry.mubFlatten` at `finProdFinEquiv (a, i)`. -/
@[simp, grind =]
theorem mubFlatten_finProdFinEquiv {m s : ℕ} (B : Fin m → Fin s → E) (a : Fin m) (i : Fin s) :
    mubFlatten B (finProdFinEquiv (a, i)) = B a i := by
  simp [mubFlatten]

end MubFlatten

section MutuallyUnbiased

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A family `B : Fin m → Fin s → E` of `m` tuples of `s` vectors in a complex inner product space
`E` is *mutually unbiased* if each `B a` is orthonormal over `ℂ` and vectors from distinct tuples
`a ≠ b` satisfy `‖⟪B a i, B b j⟫_ℂ‖ = 1 / √s`. -/
def IsMutuallyUnbiased {m s : ℕ} (B : Fin m → Fin s → E) : Prop :=
  (∀ a, Orthonormal ℂ (B a)) ∧
    ∀ a b i j, a ≠ b → ‖inner ℂ (B a i) (B b j)‖ = 1 / √(s : ℝ)

/-- Definitional expansion of `InnerProductGeometry.IsMutuallyUnbiased`. -/
theorem isMutuallyUnbiased_def {m s : ℕ} (B : Fin m → Fin s → E) :
    IsMutuallyUnbiased B =
      ((∀ a, Orthonormal ℂ (B a)) ∧
        ∀ a b i j, a ≠ b → ‖inner ℂ (B a i) (B b j)‖ = 1 / √(s : ℝ)) := rfl

/-- Characterization of `InnerProductGeometry.IsMutuallyUnbiased`. -/
@[simp, grind =]
theorem isMutuallyUnbiased_iff {m s : ℕ} {B : Fin m → Fin s → E} :
    IsMutuallyUnbiased B ↔
      (∀ a, Orthonormal ℂ (B a)) ∧
        ∀ a b i j, a ≠ b → ‖inner ℂ (B a i) (B b j)‖ = 1 / √(s : ℝ) := Iff.rfl

/-- Each tuple `B a` in a mutually unbiased family is orthonormal over `ℂ`. -/
theorem IsMutuallyUnbiased.orthonormal {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) (a : Fin m) : Orthonormal ℂ (B a) :=
  hB.1 a

/-- Every vector in a mutually unbiased family has unit norm. -/
theorem IsMutuallyUnbiased.norm_eq_one {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) (a : Fin m) (i : Fin s) : ‖B a i‖ = 1 :=
  (hB.orthonormal a).1 i

/-- Diagonal self-inner product of any vector in a mutually unbiased family equals `1`. -/
theorem IsMutuallyUnbiased.inner_self {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) (a : Fin m) (i : Fin s) : inner ℂ (B a i) (B a i) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hB.norm_eq_one a i]
  norm_num

/-- Distinct vectors within the same tuple `B a` are orthogonal. -/
theorem IsMutuallyUnbiased.inner_eq_zero_of_ne {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) (a : Fin m) {i j : Fin s} (hij : i ≠ j) :
    inner ℂ (B a i) (B a j) = 0 :=
  (hB.orthonormal a).2 hij

/-- Vectors belonging to distinct tuples `a ≠ b` have inner-product modulus `1 / √s`. -/
theorem IsMutuallyUnbiased.norm_inner_of_ne {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) {a b : Fin m} (hab : a ≠ b) (i j : Fin s) :
    ‖inner ℂ (B a i) (B b j)‖ = 1 / √(s : ℝ) :=
  hB.2 a b i j hab

/-- Selecting an injectively indexed subfamily of bases preserves `IsMutuallyUnbiased`. -/
theorem IsMutuallyUnbiased.comp_injective {m m' s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) {f : Fin m' → Fin m} (hf : Function.Injective f) :
    IsMutuallyUnbiased (fun a ↦ B (f a)) :=
  ⟨fun a ↦ hB.orthonormal (f a), fun _ _ i j hab ↦ hB.norm_inner_of_ne (hf.ne hab) i j⟩

/-- Applying a complex linear isometry preserves `IsMutuallyUnbiased`. -/
theorem IsMutuallyUnbiased.map_linearIsometry {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) (L : E →ₗᵢ[ℂ] F) :
    IsMutuallyUnbiased (fun a i ↦ L (B a i)) := by
  refine ⟨fun a ↦ (hB.orthonormal a).comp_linearIsometry L, fun a b i j hab ↦ ?_⟩
  rw [L.inner_map_map]
  exact hB.norm_inner_of_ne hab i j

/-- Every vector in `mubFlatten B` has unit norm when `IsMutuallyUnbiased B`. -/
theorem IsMutuallyUnbiased.norm_mubFlatten {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) (p : Fin (m * s)) :
    ‖mubFlatten B p‖ = 1 :=
  hB.norm_eq_one _ _

/-- Any two distinct indices in `mubFlatten B` have inner-product modulus at most `1 / √s`. -/
theorem IsMutuallyUnbiased.norm_inner_mubFlatten_le {m s : ℕ} {B : Fin m → Fin s → E}
    (hB : IsMutuallyUnbiased B) {p q : Fin (m * s)} (hpq : p ≠ q) :
    ‖inner ℂ (mubFlatten B p) (mubFlatten B q)‖ ≤ 1 / √(s : ℝ) := by
  simp only [mubFlatten_apply]
  set u := finProdFinEquiv.symm p
  set v := finProdFinEquiv.symm q
  have huv : u ≠ v := finProdFinEquiv.symm.injective.ne hpq
  by_cases hab : u.1 = v.1
  · have hij : u.2 ≠ v.2 := fun h2 ↦ huv (Prod.ext hab h2)
    rw [hab, hB.inner_eq_zero_of_ne v.1 hij, norm_zero]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · rw [hB.norm_inner_of_ne hab u.2 v.2]

end MutuallyUnbiased

/-! ### 2. Complete Sets of `s + 1` Mutually Unbiased Bases for Prime Powers -/

section PrimePowerMUB

private lemma norm_rootOfUnity {N : ℕ} (a : ZMod N) :
    ‖WeylHeisenberg.rootOfUnity a‖ = 1 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_rootOfUnity_mul {N : ℕ} [NeZero N] (a b : ZMod N) :
    star (WeylHeisenberg.rootOfUnity a) * WeylHeisenberg.rootOfUnity b =
      WeylHeisenberg.rootOfUnity (b - a) := by
  rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add, neg_add_eq_sub]

private lemma sum_eq_zero_of_mul_add {G : Type*} [AddGroup G] [Fintype G]
    (χ : G → ℂ) (hadd : ∀ x y, χ (x + y) = χ x * χ y) (hne : ∃ x₀, χ x₀ ≠ 1) :
    ∑ x : G, χ x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hshift : ∑ x : G, χ (x₀ + x) = ∑ x : G, χ x :=
    Fintype.sum_equiv (Equiv.addLeft x₀) (fun x ↦ χ (x₀ + x)) χ (fun _ ↦ rfl)
  have hmul : χ x₀ * ∑ x : G, χ x = ∑ x : G, χ x := by
    rw [Finset.mul_sum]
    simpa only [hadd] using hshift
  have hsub : (χ x₀ - 1) * ∑ x : G, χ x = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hx₀)

private lemma exists_trace_mul_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] {c : K} (hc : c ≠ 0) :
    ∃ x₀ : K, Algebra.trace (ZMod p) K (c * x₀) ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) K).1 c
  simp_rw [Algebra.traceForm_apply] at htr
  by_contra! hzero
  exact hc (htr hzero)

private lemma sum_rootOfUnity_trace_mul_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod p) K] {c : K} (hc : c ≠ 0) :
    ∑ x : K, WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) K (c * x)) = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply sum_eq_zero_of_mul_add
  · intro x y
    rw [mul_add, map_add, WeylHeisenberg.rootOfUnity_add]
  · obtain ⟨x₀, hx₀⟩ := exists_trace_mul_ne_zero (p := p) hc
    exact ⟨x₀, mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hx₀⟩

private lemma norm_sum_sq_eq_card_of_shift_sum_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → ℂ) (hunit : ∀ x, ‖g x‖ = 1)
    (hshift : ∀ h : G, h ≠ 0 → ∑ y : G, star (g y) * g (y + h) = 0) :
    ‖∑ x : G, g x‖ ^ 2 = (Fintype.card G : ℝ) := by
  classical
  apply Complex.ofReal_injective
  have hconj : (((‖∑ x : G, g x‖ ^ 2 : ℝ) : ℂ)) =
      star (∑ y : G, g y) * ∑ x : G, g x := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [hconj, RCLike.star_def, map_sum, Finset.sum_mul]
  simp_rw [← RCLike.star_def, Finset.mul_sum]
  have hreind : ∀ y : G, (∑ x : G, star (g y) * g x) = ∑ h : G, star (g y) * g (y + h) :=
    fun y ↦ (Fintype.sum_equiv (Equiv.addLeft y)
      (fun h ↦ star (g y) * g (y + h)) (fun x ↦ star (g y) * g x) (fun _ ↦ rfl)).symm
  simp_rw [hreind]
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : G)]
  · have hdiag : ∀ y : G, star (g y) * g (y + 0) = (1 : ℂ) := fun y ↦ by
      rw [add_zero, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, hunit y]
      norm_num
    simp_rw [hdiag]
    simp
  · intro h _ hh0
    exact hshift h hh0
  · intro h0
    exact (h0 (Finset.mem_univ 0)).elim

/-- General bridge turning a unit-modulus phase kernel `ψ : K → K → K → ℂ` with row orthogonality
and inter-basis Gauss-sum modulus `√|K|` into `s + 1` mutually unbiased bases in `ℂˢ`. -/
private lemma exists_mub_of_phase_kernel {K : Type*} [Fintype K] {s : ℕ}
    (hs_pos : 0 < s) (hcard : Fintype.card K = s) (ψ : K → K → K → ℂ)
    (hunit : ∀ a m x, ‖ψ a m x‖ = 1)
    (hortho : ∀ a m m', m ≠ m' → ∑ x : K, star (ψ a m x) * ψ a m' x = 0)
    (hgauss : ∀ a a' m m', a ≠ a' →
      ‖∑ x : K, star (ψ a m x) * ψ a' m' x‖ ^ 2 = (s : ℝ)) :
    ∃ B : Fin (s + 1) → Fin s → EuclideanSpace ℂ (Fin s), IsMutuallyUnbiased B := by
  classical
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hsqrt_pos : (0 : ℝ) < √(s : ℝ) := Real.sqrt_pos.mpr hsR
  let eK : Fin s ≃ K := (Fintype.equivFinOfCardEq hcard).symm
  let eOpt : Fin (s + 1) ≃ Option K :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_option, hcard])).symm
  let c : ℂ := ((1 / √(s : ℝ) : ℝ) : ℂ)
  have hc_norm : ‖c‖ = 1 / √(s : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc_conj_mul : star c * c = ((1 / (s : ℝ) : ℝ) : ℂ) := by
    simp only [c, RCLike.star_def, Complex.conj_ofReal]
    norm_cast
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hsR.le]
  let vec : Option K → Fin s → EuclideanSpace ℂ (Fin s)
    | none, i => EuclideanSpace.single i 1
    | some a, m => WithLp.toLp 2 (fun i : Fin s ↦ c * ψ a (eK m) (eK i))
  refine ⟨fun idx m ↦ vec (eOpt idx) m, ?_, ?_⟩
  · intro idx
    change Orthonormal ℂ (vec (eOpt idx))
    cases eOpt idx with
    | none =>
      exact EuclideanSpace.orthonormal_single
    | some a =>
      rw [orthonormal_iff_ite]
      intro i j
      have hinner :
          inner ℂ (vec (some a) i) (vec (some a) j) =
            ((1 / (s : ℝ) : ℝ) : ℂ) *
              ∑ x : K, star (ψ a (eK i) x) * ψ a (eK j) x := by
        rw [PiLp.inner_apply]
        have hsumK :
            (∑ r : Fin s, inner ℂ ((vec (some a) i) r) ((vec (some a) j) r)) =
              ∑ x : K, star (c * ψ a (eK i) x) * (c * ψ a (eK j) x) := by
          refine Fintype.sum_equiv eK _ _ fun r ↦ ?_
          simp only [vec, RCLike.inner_apply, RCLike.star_def]
          ring
        rw [hsumK, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [star_mul', ← hc_conj_mul]
        ring
      rw [hinner]
      by_cases hij : i = j
      · subst hij
        have hterm : ∀ x : K, star (ψ a (eK i) x) * ψ a (eK i) x = 1 := fun x ↦ by
          rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq, hunit a (eK i) x]
          norm_num
        simp only [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
          ↓reduceIte, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
        exact one_div_mul_cancel hsC
      · rw [hortho a (eK i) (eK j) (eK.injective.ne hij), mul_zero,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  · intro idx₁ idx₂ i j hne
    have hopt_ne : eOpt idx₁ ≠ eOpt idx₂ := eOpt.injective.ne hne
    change ‖inner ℂ (vec (eOpt idx₁) i) (vec (eOpt idx₂) j)‖ = 1 / √(s : ℝ)
    cases h1 : eOpt idx₁ <;> cases h2 : eOpt idx₂
    · exact (hopt_ne (h1.trans h2.symm)).elim
    · rename_i b
      dsimp only [vec]
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, WithLp.ofLp_toLp,
        norm_mul, hc_norm, hunit b (eK j) (eK i), mul_one]
    · rename_i a
      rw [norm_inner_symm]
      dsimp only [vec]
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, WithLp.ofLp_toLp,
        norm_mul, hc_norm, hunit a (eK i) (eK j), mul_one]
    · rename_i a b
      have hab : a ≠ b := fun h ↦ hopt_ne (by rw [h1, h2, h])
      have hinner :
          inner ℂ (vec (some a) i) (vec (some b) j) =
            ((1 / (s : ℝ) : ℝ) : ℂ) *
              ∑ x : K, star (ψ a (eK i) x) * ψ b (eK j) x := by
        rw [PiLp.inner_apply]
        have hsumK :
            (∑ r : Fin s, inner ℂ ((vec (some a) i) r) ((vec (some b) j) r)) =
              ∑ x : K, star (c * ψ a (eK i) x) * (c * ψ b (eK j) x) := by
          refine Fintype.sum_equiv eK _ _ fun r ↦ ?_
          simp only [vec, RCLike.inner_apply, RCLike.star_def]
          ring
        rw [hsumK, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [star_mul', ← hc_conj_mul]
        ring
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hnormS : ‖∑ x : K, star (ψ a (eK i) x) * ψ b (eK j) x‖ = √(s : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hgauss a b (eK i) (eK j) hab]
      rw [hnormS]
      calc (1 / (s : ℝ)) * √(s : ℝ)
          = √(s : ℝ) / (√(s : ℝ) * √(s : ℝ)) := by
            rw [Real.mul_self_sqrt hsR.le, one_div_mul_eq_div]
        _ = 1 / √(s : ℝ) := by
            field_simp [hsqrt_pos.ne']

/-- Odd-characteristic construction of `s + 1` mutually unbiased bases via quadratic trace phases
`ω^{Tr(a x² + m x)}`. -/
private lemma exists_complete_mub_odd_prime_pow {p k s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hps : p ^ k = s) :
    ∃ B : Fin (s + 1) → Fin s → EuclideanSpace ℂ (Fin s), IsMutuallyUnbiased B := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hps]
  have hs_pos : 0 < s := hps ▸ Nat.pow_pos hp.pos
  have htwo_zmod : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have htwo_K : (2 : K) ≠ 0 := by
    intro h2K
    apply htwo_zmod
    exact (RingHom.injective (algebraMap (ZMod p) K)) (by rw [map_ofNat, map_zero, h2K])
  let ψ : K → K → K → ℂ := fun a m x ↦
    WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) K (a * x ^ 2 + m * x))
  refine exists_mub_of_phase_kernel hs_pos hcard ψ
    (fun _ _ _ ↦ norm_rootOfUnity _) ?_ ?_
  · intro a m m' hmm'
    have hpair : ∀ x : K, star (ψ a m x) * ψ a m' x =
        WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) K ((m' - m) * x)) := fun x ↦ by
      simp only [ψ, star_rootOfUnity_mul, ← map_sub]
      congr 2
      ring
    simp_rw [hpair]
    exact sum_rootOfUnity_trace_mul_eq_zero (sub_ne_zero.mpr hmm'.symm)
  · intro a a' m m' haa'
    have hpair : ∀ x : K, star (ψ a m x) * ψ a' m' x =
        WeylHeisenberg.rootOfUnity
          (Algebra.trace (ZMod p) K ((a' - a) * x ^ 2 + (m' - m) * x)) := fun x ↦ by
      simp only [ψ, star_rootOfUnity_mul, ← map_sub]
      congr 2
      ring
    simp_rw [hpair]
    rw [← hcard]
    refine norm_sum_sq_eq_card_of_shift_sum_zero _ (fun _ ↦ norm_rootOfUnity _) ?_
    intro h hh0
    have hdiff : ∀ y : K,
        star (WeylHeisenberg.rootOfUnity
            (Algebra.trace (ZMod p) K ((a' - a) * y ^ 2 + (m' - m) * y))) *
          WeylHeisenberg.rootOfUnity
            (Algebra.trace (ZMod p) K ((a' - a) * (y + h) ^ 2 + (m' - m) * (y + h))) =
          WeylHeisenberg.rootOfUnity
            (Algebra.trace (ZMod p) K ((a' - a) * h ^ 2 + (m' - m) * h)) *
            WeylHeisenberg.rootOfUnity
              (Algebra.trace (ZMod p) K ((2 * (a' - a) * h) * y)) := fun y ↦ by
      rw [star_rootOfUnity_mul, ← WeylHeisenberg.rootOfUnity_add, ← map_sub, ← map_add]
      congr 2
      ring
    simp_rw [hdiff, ← Finset.mul_sum]
    have hcoef : 2 * (a' - a) * h ≠ 0 :=
      mul_ne_zero (mul_ne_zero htwo_K (sub_ne_zero.mpr haa'.symm)) hh0
    rw [sum_rootOfUnity_trace_mul_eq_zero hcoef, mul_zero]

/-- Canonical set-theoretic lift `ZMod 2 → ZMod 4` sending `u` to `(u.val : ZMod 4)`. -/
private def zmodTwoLift (u : ZMod 2) : ZMod 4 := (u.val : ZMod 4)

private lemma zmodTwoLift_zero : zmodTwoLift 0 = 0 := rfl

private lemma zmodTwoLift_add (u v : ZMod 2) :
    zmodTwoLift (u + v) = zmodTwoLift u + zmodTwoLift v + 2 * zmodTwoLift u * zmodTwoLift v := by
  revert u v; decide

private lemma zmodTwoLift_mul (u v : ZMod 2) :
    zmodTwoLift (u * v) = zmodTwoLift u * zmodTwoLift v := by
  revert u v; decide

private lemma two_mul_zmodTwoLift_add (u v : ZMod 2) :
    2 * zmodTwoLift (u + v) = 2 * zmodTwoLift u + 2 * zmodTwoLift v := by
  revert u v; decide

private lemma two_mul_zmodTwoLift_sub (u v : ZMod 2) :
    2 * zmodTwoLift (u - v) = 2 * zmodTwoLift u - 2 * zmodTwoLift v := by
  revert u v; decide

private lemma two_mul_zmodTwoLift_ne_zero_of_ne_zero {u : ZMod 2} (hu : u ≠ 0) :
    2 * zmodTwoLift u ≠ 0 := by
  revert u; decide

private lemma two_mul_zmodTwoLift_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    2 * zmodTwoLift (∑ i ∈ s, f i) = ∑ i ∈ s, 2 * zmodTwoLift (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodTwoLift_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, two_mul_zmodTwoLift_add, ih]

/-- `ZMod 4`-valued quadratic trace form associated to a `ZMod 2`-basis `b` of `K` and parameter
`a : K` (Wootters–Fields / Bandyopadhyay et al.). -/
private noncomputable def quadTraceLift {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin n) (ZMod 2) K) (a x : K) : ZMod 4 :=
  (∑ r : Fin n, zmodTwoLift (Algebra.trace (ZMod 2) K (a * b r * b r)) *
      zmodTwoLift (b.repr x r)) +
    ∑ r : Fin n, ∑ r' : Fin n,
      if r < r' then
        2 * zmodTwoLift
          (Algebra.trace (ZMod 2) K (a * b r * b r') * b.repr x r * b.repr x r')
      else 0

private lemma quadTraceLift_add_sub {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin n) (ZMod 2) K) (a y h : K) :
    quadTraceLift b a (y + h) - quadTraceLift b a y =
      quadTraceLift b a h + 2 * zmodTwoLift (Algebra.trace (ZMod 2) K (a * y * h)) := by
  set M : Fin n → Fin n → ZMod 2 := fun r r' ↦ Algebra.trace (ZMod 2) K (a * b r * b r')
  have hMsymm : ∀ r r', M r r' = M r' r := fun r r' ↦ by simp only [M, mul_right_comm]
  have hdiag :
      (∑ r : Fin n, zmodTwoLift (M r r) * zmodTwoLift (b.repr y r + b.repr h r)) -
        (∑ r : Fin n, zmodTwoLift (M r r) * zmodTwoLift (b.repr y r)) =
      (∑ r : Fin n, zmodTwoLift (M r r) * zmodTwoLift (b.repr h r)) +
        ∑ r : Fin n, 2 * zmodTwoLift (M r r * b.repr y r * b.repr h r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [zmodTwoLift_add, zmodTwoLift_mul, zmodTwoLift_mul]
    ring
  have hoff :
      (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then
            2 * zmodTwoLift (M r r' * (b.repr y r + b.repr h r) * (b.repr y r' + b.repr h r'))
          else 0) -
        (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr y r') else 0) =
      (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then 2 * zmodTwoLift (M r r' * b.repr h r * b.repr h r') else 0) +
        (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0) +
        (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then 2 * zmodTwoLift (M r r' * b.repr h r * b.repr y r') else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    split_ifs with hlt
    · have hexp :
          M r r' * (b.repr y r + b.repr h r) * (b.repr y r' + b.repr h r') =
            (M r r' * b.repr y r * b.repr y r' + M r r' * b.repr h r * b.repr h r') +
              (M r r' * b.repr y r * b.repr h r' + M r r' * b.repr h r * b.repr y r') := by ring
      rw [hexp, two_mul_zmodTwoLift_add, two_mul_zmodTwoLift_add, two_mul_zmodTwoLift_add]
      ring
    · ring
  have hswap :
      (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then 2 * zmodTwoLift (M r r' * b.repr h r * b.repr y r') else 0) =
        ∑ r : Fin n, ∑ r' : Fin n,
          if r' < r then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [hMsymm r' r]
    congr 3
    ring
  have htri :
      (∑ r : Fin n, 2 * zmodTwoLift (M r r * b.repr y r * b.repr h r)) +
        (∑ r : Fin n, ∑ r' : Fin n,
          if r < r' then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0) +
        (∑ r : Fin n, ∑ r' : Fin n,
          if r' < r then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0) =
      ∑ r : Fin n, ∑ r' : Fin n, 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') := by
    have hdiag2 :
        (∑ r : Fin n, 2 * zmodTwoLift (M r r * b.repr y r * b.repr h r)) =
          ∑ r : Fin n, ∑ r' : Fin n,
            if r = r' then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hdiag2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rcases lt_trichotomy r r' with hlt | rfl | hgt
    · simp [hlt, hlt.ne, asymm hlt]
    · simp
    · simp [hgt, hgt.ne', asymm hgt]
  have htrace_bilin :
      (∑ r : Fin n, ∑ r' : Fin n, M r r' * b.repr y r * b.repr h r') =
        Algebra.trace (ZMod 2) K (a * y * h) := by
    have hterm : ∀ r r' : Fin n,
        M r r' * b.repr y r * b.repr h r' =
          Algebra.trace (ZMod 2) K (a * (b.repr y r • b r) * (b.repr h r' • b r')) := by
      intro r r'
      simp only [M]
      rw [Algebra.smul_def (b.repr y r), Algebra.smul_def (b.repr h r')]
      have hmul :
          a * (algebraMap (ZMod 2) K (b.repr y r) * b r) *
              (algebraMap (ZMod 2) K (b.repr h r') * b r') =
            (b.repr y r * b.repr h r') • (a * b r * b r') := by
        rw [Algebra.smul_def, map_mul]
        ring
      rw [hmul, LinearMap.map_smul, smul_eq_mul]
      ring
    simp_rw [hterm, ← map_sum]
    congr 1
    simp_rw [← Finset.mul_sum, b.sum_repr h, ← Finset.sum_mul]
    rw [← Finset.mul_sum, b.sum_repr y]
  calc quadTraceLift b a (y + h) - quadTraceLift b a y
      = ((∑ r : Fin n, zmodTwoLift (M r r) * zmodTwoLift (b.repr y r + b.repr h r)) -
          (∑ r : Fin n, zmodTwoLift (M r r) * zmodTwoLift (b.repr y r))) +
        ((∑ r : Fin n, ∑ r' : Fin n,
            if r < r' then
              2 * zmodTwoLift (M r r' * (b.repr y r + b.repr h r) * (b.repr y r' + b.repr h r'))
            else 0) -
          (∑ r : Fin n, ∑ r' : Fin n,
            if r < r' then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr y r') else 0)) := by
          simp only [quadTraceLift, map_add, add_apply, M]
          ring
    _ = quadTraceLift b a h +
          ((∑ r : Fin n, 2 * zmodTwoLift (M r r * b.repr y r * b.repr h r)) +
            (∑ r : Fin n, ∑ r' : Fin n,
              if r < r' then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0) +
            (∑ r : Fin n, ∑ r' : Fin n,
              if r' < r then 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') else 0)) := by
          rw [hdiag, hoff, hswap]
          simp only [quadTraceLift, M]
          ring
    _ = quadTraceLift b a h +
          ∑ r : Fin n, ∑ r' : Fin n, 2 * zmodTwoLift (M r r' * b.repr y r * b.repr h r') := by
          rw [htri]
    _ = quadTraceLift b a h + 2 * zmodTwoLift (Algebra.trace (ZMod 2) K (a * y * h)) := by
          simp_rw [← two_mul_zmodTwoLift_sum]
          rw [htrace_bilin]

private lemma sum_rootOfUnity_two_zmodTwoLift_trace_eq_zero {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {c : K} (hc : c ≠ 0) :
    ∑ x : K,
      WeylHeisenberg.rootOfUnity (2 * zmodTwoLift (Algebra.trace (ZMod 2) K (c * x))) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply sum_eq_zero_of_mul_add
  · intro x y
    rw [mul_add, map_add, two_mul_zmodTwoLift_add, WeylHeisenberg.rootOfUnity_add]
  · obtain ⟨x₀, hx₀⟩ := exists_trace_mul_ne_zero (p := 2) hc
    refine ⟨x₀, mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp ?_⟩
    exact two_mul_zmodTwoLift_ne_zero_of_ne_zero hx₀

/-- Characteristic-`2` construction of `s + 1` mutually unbiased bases in `ℂˢ` (`s = 2 ^ k`) via
`ZMod 4`-lifted quadratic trace forms. -/
private lemma exists_complete_mub_two_pow {k s : ℕ} (hk : 0 < k) (h2s : 2 ^ k = s) :
    ∃ B : Fin (s + 1) → Fin s → EuclideanSpace ℂ (Fin s), IsMutuallyUnbiased B := by
  have h2_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk.ne', h2s]
  have hs_pos : 0 < s := h2s ▸ Nat.pow_pos (by decide : 0 < 2)
  let b : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K :=
    Module.finBasis (ZMod 2) K
  let ψ : K → K → K → ℂ := fun a m x ↦
    WeylHeisenberg.rootOfUnity
      (quadTraceLift b a x + 2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m * x)))
  refine exists_mub_of_phase_kernel hs_pos hcard ψ
    (fun _ _ _ ↦ norm_rootOfUnity _) ?_ ?_
  · intro a m m' hmm'
    have hpair : ∀ x : K, star (ψ a m x) * ψ a m' x =
        WeylHeisenberg.rootOfUnity
          (2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * x))) := fun x ↦ by
      simp only [ψ, star_rootOfUnity_mul]
      congr 1
      rw [show (quadTraceLift b a x + 2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m' * x))) -
            (quadTraceLift b a x + 2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m * x))) =
          2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m' * x)) -
            2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m * x)) by ring]
      rw [← two_mul_zmodTwoLift_sub, ← map_sub, sub_mul]
    simp_rw [hpair]
    exact sum_rootOfUnity_two_zmodTwoLift_trace_eq_zero (sub_ne_zero.mpr hmm'.symm)
  · intro a a' m m' haa'
    have hpair : ∀ x : K, star (ψ a m x) * ψ a' m' x =
        WeylHeisenberg.rootOfUnity
          ((quadTraceLift b a' x - quadTraceLift b a x) +
            2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * x))) := fun x ↦ by
      simp only [ψ, star_rootOfUnity_mul]
      congr 1
      have hlin :
          2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * x)) =
            2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m' * x)) -
              2 * zmodTwoLift (Algebra.trace (ZMod 2) K (m * x)) := by
        rw [← two_mul_zmodTwoLift_sub, ← map_sub, sub_mul]
      linear_combination -hlin
    simp_rw [hpair]
    rw [← hcard]
    refine norm_sum_sq_eq_card_of_shift_sum_zero _ (fun _ ↦ norm_rootOfUnity _) ?_
    intro h hh0
    have hdiff : ∀ y : K,
        star (WeylHeisenberg.rootOfUnity
            ((quadTraceLift b a' y - quadTraceLift b a y) +
              2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * y)))) *
          WeylHeisenberg.rootOfUnity
            ((quadTraceLift b a' (y + h) - quadTraceLift b a (y + h)) +
              2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * (y + h)))) =
          WeylHeisenberg.rootOfUnity
            ((quadTraceLift b a' h - quadTraceLift b a h) +
              2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * h))) *
            WeylHeisenberg.rootOfUnity
              (2 * zmodTwoLift (Algebra.trace (ZMod 2) K (((a' - a) * h) * y))) := fun y ↦ by
      rw [star_rootOfUnity_mul, ← WeylHeisenberg.rootOfUnity_add]
      congr 1
      have hqa' := quadTraceLift_add_sub b a' y h
      have hqa := quadTraceLift_add_sub b a y h
      have hlin :
          2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * (y + h))) -
            2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * y)) =
          2 * zmodTwoLift (Algebra.trace (ZMod 2) K ((m' - m) * h)) := by
        rw [← two_mul_zmodTwoLift_sub, ← map_sub]
        congr 3
        ring
      have hcross :
          2 * zmodTwoLift (Algebra.trace (ZMod 2) K (a' * y * h)) -
            2 * zmodTwoLift (Algebra.trace (ZMod 2) K (a * y * h)) =
          2 * zmodTwoLift (Algebra.trace (ZMod 2) K (((a' - a) * h) * y)) := by
        rw [← two_mul_zmodTwoLift_sub, ← map_sub]
        congr 3
        ring
      linear_combination hqa' - hqa + hlin + hcross
    simp_rw [hdiff, ← Finset.mul_sum]
    have hcoef : (a' - a) * h ≠ 0 := mul_ne_zero (sub_ne_zero.mpr haa'.symm) hh0
    rw [sum_rootOfUnity_two_zmodTwoLift_trace_eq_zero hcoef, mul_zero]

/-- **Existence of complete sets of mutually unbiased bases in prime-power dimensions**
(Wootters & Fields, 1989; Bandyopadhyay, Boykin, Roychowdhury & Vatan, 2002): for every prime power
`s`, `ℂˢ` admits `s + 1` mutually unbiased orthonormal bases. -/
theorem exists_complete_mub_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) :
    ∃ B : Fin (s + 1) → Fin s → EuclideanSpace ℂ (Fin s), IsMutuallyUnbiased B := by
  obtain ⟨p, k, hp, hk, hps⟩ := (isPrimePow_nat_iff s).mp hs
  by_cases hp2 : p = 2
  · subst hp2
    exact exists_complete_mub_two_pow hk hps
  · exact exists_complete_mub_odd_prime_pow hp hp2 hk hps

/-- Existence of `3` mutually unbiased bases in `ℂ²`. -/
theorem exists_complete_mub_two :
    ∃ B : Fin 3 → Fin 2 → EuclideanSpace ℂ (Fin 2), IsMutuallyUnbiased B :=
  exists_complete_mub_of_isPrimePow Nat.prime_two.isPrimePow

/-- Existence of `4` mutually unbiased bases in `ℂ³`. -/
theorem exists_complete_mub_three :
    ∃ B : Fin 4 → Fin 3 → EuclideanSpace ℂ (Fin 3), IsMutuallyUnbiased B :=
  exists_complete_mub_of_isPrimePow Nat.prime_three.isPrimePow

/-- Existence of `5` mutually unbiased bases in `ℂ⁴` (`4 = 2²`, exercising the even prime-power
extension case). -/
theorem exists_complete_mub_four :
    ∃ B : Fin 5 → Fin 4 → EuclideanSpace ℂ (Fin 4), IsMutuallyUnbiased B := by
  have h4 : IsPrimePow 4 := by
    rw [show 4 = 2 ^ 2 from by norm_num]
    exact Nat.prime_two.isPrimePow.pow (by decide)
  exact exists_complete_mub_of_isPrimePow h4

/-- Existence of `10` mutually unbiased bases in `ℂ⁹` (`9 = 3²`, exercising the odd prime-power
extension case). -/
theorem exists_complete_mub_nine :
    ∃ B : Fin 10 → Fin 9 → EuclideanSpace ℂ (Fin 9), IsMutuallyUnbiased B := by
  have h9 : IsPrimePow 9 := by
    rw [show 9 = 3 ^ 2 from by norm_num]
    exact Nat.prime_three.isPrimePow.pow (by decide)
  exact exists_complete_mub_of_isPrimePow h9

end PrimePowerMUB

/-! ### 3. Euclidean Realification Isometry and Real MUB Dictionaries -/

section Realification

/-- The real inner product under `TauCeti.complexEuclideanRealLinearIsometryEquiv s` equals the
real part of the complex inner product. -/
@[grind =]
theorem inner_complexEuclideanRealLinearIsometryEquiv (s : ℕ)
    (u v : EuclideanSpace ℂ (Fin s)) :
    inner ℝ (TauCeti.complexEuclideanRealLinearIsometryEquiv s u)
        (TauCeti.complexEuclideanRealLinearIsometryEquiv s v) =
      (inner ℂ u v).re := by
  have h1 := norm_add_sq_real (TauCeti.complexEuclideanRealLinearIsometryEquiv s u)
    (TauCeti.complexEuclideanRealLinearIsometryEquiv s v)
  have h2 := norm_add_sq (𝕜 := ℂ) u v
  rw [← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h1
  simp only [RCLike.re_to_complex] at h2
  linarith

/-- The real inner product magnitude under `TauCeti.complexEuclideanRealLinearIsometryEquiv s` is
bounded above by the complex inner product modulus. -/
theorem abs_inner_complexEuclideanRealLinearIsometryEquiv_le (s : ℕ)
    (u v : EuclideanSpace ℂ (Fin s)) :
    |inner ℝ (TauCeti.complexEuclideanRealLinearIsometryEquiv s u)
        (TauCeti.complexEuclideanRealLinearIsometryEquiv s v)| ≤
      ‖inner ℂ u v‖ := by
  rw [inner_complexEuclideanRealLinearIsometryEquiv]
  exact Complex.abs_re_le_norm _

/-- Real dictionary of `s * m` vectors in `ℝ^{2s}` obtained by applying
`TauCeti.complexEuclideanRealLinearIsometryEquiv s` to a family
`B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)` indexed via
`finProdFinEquiv : Fin s × Fin m ≃ Fin (s * m)`. -/
noncomputable def mubRealDictionary {m s : ℕ}
    (B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)) (p : Fin (s * m)) :
    EuclideanSpace ℝ (Fin (2 * s)) :=
  TauCeti.complexEuclideanRealLinearIsometryEquiv s
    (B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1)

/-- Definitional expansion of `InnerProductGeometry.mubRealDictionary`. -/
theorem mubRealDictionary_def {m s : ℕ} (B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)) :
    mubRealDictionary B = fun p ↦
      TauCeti.complexEuclideanRealLinearIsometryEquiv s
        (B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1) := rfl

/-- Evaluation of `InnerProductGeometry.mubRealDictionary` at `finProdFinEquiv (i, a)`. -/
@[simp, grind =]
theorem mubRealDictionary_finProdFinEquiv {m s : ℕ}
    (B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)) (i : Fin s) (a : Fin m) :
    mubRealDictionary B (finProdFinEquiv (i, a)) =
      TauCeti.complexEuclideanRealLinearIsometryEquiv s (B a i) := by
  simp [mubRealDictionary]

/-- Every vector in `mubRealDictionary B` has unit norm when `IsMutuallyUnbiased B`. -/
theorem IsMutuallyUnbiased.norm_mubRealDictionary {m s : ℕ}
    {B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)} (hB : IsMutuallyUnbiased B)
    (p : Fin (s * m)) :
    ‖mubRealDictionary B p‖ = 1 := by
  rw [mubRealDictionary, LinearIsometryEquiv.norm_map, hB.norm_eq_one]

/-- Distinct vectors in `mubRealDictionary B` have real inner product magnitude at most `1 / √s`. -/
theorem IsMutuallyUnbiased.abs_inner_mubRealDictionary_le {m s : ℕ}
    {B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)} (hB : IsMutuallyUnbiased B)
    {p q : Fin (s * m)} (hpq : p ≠ q) :
    |inner ℝ (mubRealDictionary B p) (mubRealDictionary B q)| ≤ 1 / √(s : ℝ) := by
  refine (abs_inner_complexEuclideanRealLinearIsometryEquiv_le s _ _).trans ?_
  set u := finProdFinEquiv.symm p
  set v := finProdFinEquiv.symm q
  have huv : u ≠ v := finProdFinEquiv.symm.injective.ne hpq
  by_cases hab : u.2 = v.2
  · have hij : u.1 ≠ v.1 := fun h1 ↦ huv (Prod.ext h1 hab)
    rw [hab, hB.inner_eq_zero_of_ne v.2 hij, norm_zero]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · rw [hB.norm_inner_of_ne hab u.1 v.1]

private lemma one_div_sqrt_eq_sqrt_two_div_two_mul (s : ℕ) :
    1 / √(s : ℝ) = √(2 / (2 * (s : ℝ))) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hdiv : (2 : ℝ) / (2 * (s : ℝ)) = 1 / (s : ℝ) := by field_simp
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Distinct vectors in `mubRealDictionary B` have real inner product magnitude at most
`√(2 / (2s))`. -/
theorem IsMutuallyUnbiased.abs_inner_mubRealDictionary_le_sqrt {m s : ℕ}
    {B : Fin m → Fin s → EuclideanSpace ℂ (Fin s)} (hB : IsMutuallyUnbiased B)
    {p q : Fin (s * m)} (hpq : p ≠ q) :
    |inner ℝ (mubRealDictionary B p) (mubRealDictionary B q)| ≤ √(2 / (2 * (s : ℝ))) :=
  one_div_sqrt_eq_sqrt_two_div_two_mul s ▸ hB.abs_inner_mubRealDictionary_le hpq

/-- **MUB-derived real low-coherence dictionary**: for every prime power `s`, there exist
`s(s + 1)` unit vectors in `ℝ^{2s}` whose pairwise inner products have absolute value at most
`1 / √s = √(2 / (2s))`. -/
theorem exists_mub_real_dictionary_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) :
    ∃ v : Fin (s * (s + 1)) → EuclideanSpace ℝ (Fin (2 * s)),
      (∀ i, ‖v i‖ = 1) ∧
        (∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ 1 / √(s : ℝ)) ∧
        1 / √(s : ℝ) = √(2 / (2 * (s : ℝ))) := by
  obtain ⟨B, hB⟩ := exists_complete_mub_of_isPrimePow hs
  exact ⟨mubRealDictionary B, hB.norm_mubRealDictionary,
    fun _ _ hne ↦ hB.abs_inner_mubRealDictionary_le hne,
    one_div_sqrt_eq_sqrt_two_div_two_mul s⟩

/-- Concrete overcomplete real MUB dictionary at `s = 4`: `20` unit vectors in `ℝ⁸` with pairwise
inner product magnitude at most `1 / 2`. -/
theorem exists_mub_real_dictionary_four :
    ∃ v : Fin 20 → EuclideanSpace ℝ (Fin 8),
      (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ 1 / 2 := by
  have hs4 : IsPrimePow 4 := by
    rw [show 4 = 2 ^ 2 from by norm_num]
    exact Nat.prime_two.isPrimePow.pow (by decide)
  obtain ⟨v, hnorm, hcoh, _⟩ := exists_mub_real_dictionary_of_isPrimePow hs4
  have hsqrt4 : (1 : ℝ) / √((4 : ℕ) : ℝ) = 1 / 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨v, hnorm, fun i j hij ↦ hsqrt4 ▸ hcoh i j hij⟩

end Realification

/-! ### 4. DeVore's Deterministic Sparse Polynomial Dictionary -/

section DeVoreDictionary

/-- Polynomial `P_a(X) = ∑_{m = 0}^r a_m X^m` over `R` attached to a coefficient tuple
`a : Fin (r + 1) → R`. -/
noncomputable def devorePoly {R : Type*} [Semiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    Polynomial R :=
  ∑ m : Fin (r + 1), Polynomial.monomial m.val (a m)

/-- Definitional expansion of `InnerProductGeometry.devorePoly`. -/
theorem devorePoly_def {R : Type*} [Semiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    devorePoly a = ∑ m : Fin (r + 1), Polynomial.monomial m.val (a m) := rfl

/-- Coefficient of `X^{m.val}` in `devorePoly a` recovers `a m`. -/
@[simp, grind =]
theorem coeff_devorePoly {R : Type*} [Semiring R] {r : ℕ} (a : Fin (r + 1) → R)
    (m : Fin (r + 1)) :
    (devorePoly a).coeff m.val = a m := by
  rw [devorePoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (Fin.val_ne_of_ne hjm.symm)]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

/-- Distinct coefficient tuples determine distinct polynomials `devorePoly a`. -/
theorem devorePoly_injective {R : Type*} [Semiring R] {r : ℕ} :
    Function.Injective (devorePoly (R := R) (r := r)) := by
  intro a b hab
  ext m
  have hc := congrArg (fun P : Polynomial R ↦ P.coeff m.val) hab
  simpa using hc

/-- Every polynomial `devorePoly a` has `natDegree ≤ r`. -/
theorem natDegree_devorePoly_le {R : Type*} [Semiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    (devorePoly a).natDegree ≤ r := by
  rw [devorePoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le r, fun m _ ↦ ?_⟩
  exact Polynomial.natDegree_monomial_le (a m) |>.trans (Nat.lt_succ_iff.mp m.isLt)

/-- Over an integral domain `K`, distinct coefficient tuples `a ≠ b` agree at most `r` evaluation
points `x : K`. -/
theorem card_filter_eval_devorePoly_eq_le {K : Type*} [CommRing K] [IsDomain K] [Fintype K]
    [DecidableEq K] {r : ℕ} {a b : Fin (r + 1) → K} (hab : a ≠ b) :
    (Finset.univ.filter fun x : K ↦ (devorePoly a).eval x = (devorePoly b).eval x).card ≤ r := by
  set Q : Polynomial K := devorePoly a - devorePoly b
  have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr (devorePoly_injective.ne hab)
  have hQ_deg : Q.natDegree ≤ r :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_devorePoly_le a)
      (natDegree_devorePoly_le b))
  have hsub :
      (Finset.univ.filter fun x : K ↦ (devorePoly a).eval x = (devorePoly b).eval x) ⊆
        Q.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hx.2, sub_self]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hQ_deg))

/-- DeVore's finite-field polynomial evaluation dictionary over a finite field `K`, assigning to
each `a : Fin (r + 1) → K` the unit graph indicator `(1 / √|K|) · 1_{y = P_a(x)}` in
`EuclideanSpace ℝ (K × K)`. -/
noncomputable def devoreFieldDictionary (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) : EuclideanSpace ℝ (K × K) :=
  WithLp.toLp 2 fun p : K × K ↦
    if p.2 = (devorePoly a).eval p.1 then 1 / √(Fintype.card K : ℝ) else 0

/-- Definitional expansion of `InnerProductGeometry.devoreFieldDictionary`. -/
theorem devoreFieldDictionary_def (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) :
    devoreFieldDictionary K r a =
      WithLp.toLp 2 fun p : K × K ↦
        if p.2 = (devorePoly a).eval p.1 then 1 / √(Fintype.card K : ℝ) else 0 := rfl

/-- Coordinate evaluation of `InnerProductGeometry.devoreFieldDictionary`. -/
@[simp, grind =]
theorem devoreFieldDictionary_apply (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) (p : K × K) :
    devoreFieldDictionary K r a p =
      if p.2 = (devorePoly a).eval p.1 then 1 / √(Fintype.card K : ℝ) else 0 := rfl

/-- Every coordinate of `devoreFieldDictionary K r a` takes values in `{0, 1 / √|K|}`. -/
theorem devoreFieldDictionary_eq_zero_or (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) (p : K × K) :
    devoreFieldDictionary K r a p = 0 ∨
      devoreFieldDictionary K r a p = 1 / √(Fintype.card K : ℝ) := by
  rw [devoreFieldDictionary_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every coordinate of `devoreFieldDictionary K r a` is nonnegative. -/
theorem devoreFieldDictionary_nonneg (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) (p : K × K) :
    0 ≤ devoreFieldDictionary K r a p := by
  rcases devoreFieldDictionary_eq_zero_or K r a p with h0 | h1
  · rw [h0]
  · rw [h1]; exact div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- Every vector `devoreFieldDictionary K r a` has exact support size `|K|`. -/
theorem card_support_devoreFieldDictionary (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) :
    (Finset.univ.filter fun p : K × K ↦ devoreFieldDictionary K r a p ≠ 0).card =
      Fintype.card K := by
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun x _ ↦ (x, (devorePoly a).eval x)) ?_ ?_ ?_
  · intro x _
    simp [devoreFieldDictionary_apply]
  · intro x₁ _ x₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    have hy : y = (devorePoly a).eval x := by
      by_contra hne
      exact hp.2 (by simp [devoreFieldDictionary_apply, hne])
    exact ⟨x, Finset.mem_univ x, Prod.ext rfl hy.symm⟩

/-- Every vector `devoreFieldDictionary K r a` has unit Euclidean norm. -/
theorem norm_devoreFieldDictionary (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a : Fin (r + 1) → K) :
    ‖devoreFieldDictionary K r a‖ = 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖devoreFieldDictionary K r a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow : ∀ x : K,
        (∑ y : K, ‖devoreFieldDictionary K r a (x, y)‖ ^ 2) = 1 / (Fintype.card K : ℝ) := by
      intro x
      rw [Finset.sum_eq_single ((devorePoly a).eval x)]
      · simp only [devoreFieldDictionary_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs, div_pow,
          one_pow, Real.sq_sqrt hcard_pos.le]
      · intro y _ hy
        simp [devoreFieldDictionary_apply, hy]
      · intro hx
        exact (hx (Finset.mem_univ _)).elim
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hcard_pos.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (devoreFieldDictionary K r a)])

/-- Exact coincidence-count formula for inner products in `devoreFieldDictionary`. -/
theorem inner_devoreFieldDictionary (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a b : Fin (r + 1) → K) :
    inner ℝ (devoreFieldDictionary K r a) (devoreFieldDictionary K r b) =
      ((Finset.univ.filter fun x : K ↦
        (devorePoly a).eval x = (devorePoly b).eval x).card : ℝ) / (Fintype.card K : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hrow : ∀ x : K,
      (∑ y : K, inner ℝ (devoreFieldDictionary K r a (x, y))
          (devoreFieldDictionary K r b (x, y))) =
        (if (devorePoly a).eval x = (devorePoly b).eval x then (1 : ℝ) else 0) *
          (1 / (Fintype.card K : ℝ)) := by
    intro x
    split_ifs with heq
    · rw [one_mul, Finset.sum_eq_single ((devorePoly a).eval x)]
      · simp only [devoreFieldDictionary_apply, heq, ↓reduceIte, RCLike.inner_apply,
          RCLike.conj_to_real]
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hcard_pos.le]
      · intro y _ hy
        rw [heq] at hy
        simp [devoreFieldDictionary_apply, hy]
      · intro hx
        exact (hx (Finset.mem_univ _)).elim
    · rw [zero_mul]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hya : y = (devorePoly a).eval x
      · subst hya
        simp [devoreFieldDictionary_apply, heq]
      · simp [devoreFieldDictionary_apply, hya]
  simp_rw [hrow]
  rw [← Finset.sum_mul, Finset.sum_boole]
  ring

/-- Pairwise inner products in `devoreFieldDictionary` are nonnegative. -/
theorem inner_devoreFieldDictionary_nonneg (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (a b : Fin (r + 1) → K) :
    0 ≤ inner ℝ (devoreFieldDictionary K r a) (devoreFieldDictionary K r b) := by
  rw [inner_devoreFieldDictionary]
  positivity

/-- Distinct vectors in `devoreFieldDictionary` have inner product at most `r / |K|`. -/
theorem inner_devoreFieldDictionary_le (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) {a b : Fin (r + 1) → K} (hab : a ≠ b) :
    inner ℝ (devoreFieldDictionary K r a) (devoreFieldDictionary K r b) ≤
      (r : ℝ) / (Fintype.card K : ℝ) := by
  rw [inner_devoreFieldDictionary]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_eval_devorePoly_eq_le hab)) (Nat.cast_nonneg _)

/-- Distinct vectors in `devoreFieldDictionary` have inner-product magnitude at most `r / |K|`. -/
theorem abs_inner_devoreFieldDictionary_le (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) {a b : Fin (r + 1) → K} (hab : a ≠ b) :
    |inner ℝ (devoreFieldDictionary K r a) (devoreFieldDictionary K r b)| ≤
      (r : ℝ) / (Fintype.card K : ℝ) := by
  rw [abs_of_nonneg (inner_devoreFieldDictionary_nonneg K r a b)]
  exact inner_devoreFieldDictionary_le K r hab

/-- **DeVore's sparse polynomial dictionary** (DeVore, 2007): for any prime power `s` and degree
bound `r : ℕ`, an explicit family of `s ^ (r + 1)` vectors in `ℝ^{s²}` obtained by transporting
`devoreFieldDictionary` over `GaloisField p k` (`p ^ k = s`). -/
noncomputable def devoreDictionary {s : ℕ} (hs : IsPrimePow s) (r : ℕ) :
    Fin (s ^ (r + 1)) → EuclideanSpace ℝ (Fin (s ^ 2)) :=
  let h := (isPrimePow_nat_iff s).mp hs
  let p := Classical.choose h
  let hp_spec := Classical.choose_spec h
  let k := Classical.choose hp_spec
  let hk_spec := Classical.choose_spec hp_spec
  let _ : Fact p.Prime := ⟨hk_spec.1⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  let hcard : Fintype.card K = s :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans
      ((GaloisField.card p k hk_spec.2.1.ne').trans hk_spec.2.2)
  let eIdx : Fin (s ^ (r + 1)) ≃ (Fin (r + 1) → K) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, hcard])).symm
  let eCoord : Fin (s ^ 2) ≃ K × K :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hcard, sq])).symm
  fun i ↦ WithLp.toLp 2 fun j ↦ devoreFieldDictionary K r (eIdx i) (eCoord j)

private lemma devoreDictionary_spec {s : ℕ} (hs : IsPrimePow s) (r : ℕ) :
    (∀ i, ‖devoreDictionary hs r i‖ = 1) ∧
      (∀ i k, devoreDictionary hs r i k = 0 ∨ devoreDictionary hs r i k = 1 / √(s : ℝ)) ∧
      (∀ i k, 0 ≤ devoreDictionary hs r i k) ∧
      (∀ i, (Finset.univ.filter fun k ↦ devoreDictionary hs r i k ≠ 0).card = s) ∧
      (∀ i j, 0 ≤ inner ℝ (devoreDictionary hs r i) (devoreDictionary hs r j)) ∧
      (∀ i j, i ≠ j →
        inner ℝ (devoreDictionary hs r i) (devoreDictionary hs r j) ≤ (r : ℝ) / (s : ℝ)) := by
  dsimp only [devoreDictionary]
  set h := (isPrimePow_nat_iff s).mp hs
  set p := Classical.choose h
  set hp_spec := Classical.choose_spec h
  set k := Classical.choose hp_spec
  set hk_spec := Classical.choose_spec hp_spec
  let _ : Fact p.Prime := ⟨hk_spec.1⟩
  set K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  have hcard : Fintype.card K = s :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans
      ((GaloisField.card p k hk_spec.2.1.ne').trans hk_spec.2.2)
  set eIdx : Fin (s ^ (r + 1)) ≃ (Fin (r + 1) → K) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, hcard])).symm
  set eCoord : Fin (s ^ 2) ≃ K × K :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hcard, sq])).symm
  let v : Fin (s ^ (r + 1)) → EuclideanSpace ℝ (Fin (s ^ 2)) :=
    fun i ↦ WithLp.toLp 2 fun j ↦ devoreFieldDictionary K r (eIdx i) (eCoord j)
  change (∀ i, ‖v i‖ = 1) ∧
      (∀ i k, v i k = 0 ∨ v i k = 1 / √(s : ℝ)) ∧
      (∀ i k, 0 ≤ v i k) ∧
      (∀ i, (Finset.univ.filter fun k ↦ v i k ≠ 0).card = s) ∧
      (∀ i j, 0 ≤ inner ℝ (v i) (v j)) ∧
      (∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ (r : ℝ) / (s : ℝ))
  have hinner_eq : ∀ i j,
      inner ℝ (v i) (v j) =
        inner ℝ (devoreFieldDictionary K r (eIdx i)) (devoreFieldDictionary K r (eIdx j)) := by
    intro i j
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Fintype.sum_equiv eCoord _ _ fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner_eq, real_inner_self_eq_norm_sq,
        norm_devoreFieldDictionary, one_pow]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v i)])
  · intro i j
    simpa only [v, hcard] using devoreFieldDictionary_eq_zero_or K r (eIdx i) (eCoord j)
  · intro i j
    exact devoreFieldDictionary_nonneg K r (eIdx i) (eCoord j)
  · intro i
    have hbij :
        (Finset.univ.filter fun j : Fin (s ^ 2) ↦ v i j ≠ 0).card =
          (Finset.univ.filter fun q : K × K ↦ devoreFieldDictionary K r (eIdx i) q ≠ 0).card := by
      refine Finset.card_bij (fun j _ ↦ eCoord j)
        (fun j hj ↦ by simpa [v] using hj)
        (fun j₁ _ j₂ _ h ↦ eCoord.injective h)
        (fun q hq ↦ ⟨eCoord.symm q, ?_, eCoord.apply_symm_apply q⟩)
      simpa [v] using hq
    rw [hbij, card_support_devoreFieldDictionary, hcard]
  · intro i j
    rw [hinner_eq]
    exact inner_devoreFieldDictionary_nonneg K r (eIdx i) (eIdx j)
  · intro i j hij
    rw [hinner_eq]
    simpa only [hcard] using inner_devoreFieldDictionary_le K r (eIdx.injective.ne hij)

/-- Every vector in `devoreDictionary hs r` has unit Euclidean norm. -/
theorem norm_devoreDictionary {s : ℕ} (hs : IsPrimePow s) (r : ℕ) (i : Fin (s ^ (r + 1))) :
    ‖devoreDictionary hs r i‖ = 1 :=
  (devoreDictionary_spec hs r).1 i

/-- Every coordinate of `devoreDictionary hs r` lies in `{0, 1 / √s}`. -/
theorem devoreDictionary_eq_zero_or {s : ℕ} (hs : IsPrimePow s) (r : ℕ)
    (i : Fin (s ^ (r + 1))) (k : Fin (s ^ 2)) :
    devoreDictionary hs r i k = 0 ∨ devoreDictionary hs r i k = 1 / √(s : ℝ) :=
  (devoreDictionary_spec hs r).2.1 i k

/-- Every coordinate of `devoreDictionary hs r` is nonnegative. -/
theorem devoreDictionary_nonneg {s : ℕ} (hs : IsPrimePow s) (r : ℕ)
    (i : Fin (s ^ (r + 1))) (k : Fin (s ^ 2)) :
    0 ≤ devoreDictionary hs r i k :=
  (devoreDictionary_spec hs r).2.2.1 i k

/-- Every vector in `devoreDictionary hs r` has exact support cardinality `s` (`s`-sparsity). -/
theorem card_support_devoreDictionary {s : ℕ} (hs : IsPrimePow s) (r : ℕ)
    (i : Fin (s ^ (r + 1))) :
    (Finset.univ.filter fun k ↦ devoreDictionary hs r i k ≠ 0).card = s :=
  (devoreDictionary_spec hs r).2.2.2.1 i

/-- Pairwise inner products in `devoreDictionary hs r` are nonnegative. -/
theorem inner_devoreDictionary_nonneg {s : ℕ} (hs : IsPrimePow s) (r : ℕ)
    (i j : Fin (s ^ (r + 1))) :
    0 ≤ inner ℝ (devoreDictionary hs r i) (devoreDictionary hs r j) :=
  (devoreDictionary_spec hs r).2.2.2.2.1 i j

/-- Distinct vectors in `devoreDictionary hs r` have inner product at most `r / s`. -/
theorem inner_devoreDictionary_le {s : ℕ} (hs : IsPrimePow s) (r : ℕ)
    {i j : Fin (s ^ (r + 1))} (hij : i ≠ j) :
    inner ℝ (devoreDictionary hs r i) (devoreDictionary hs r j) ≤ (r : ℝ) / (s : ℝ) :=
  (devoreDictionary_spec hs r).2.2.2.2.2 i j hij

/-- Distinct vectors in `devoreDictionary hs r` have inner-product magnitude at most `r / s`. -/
theorem abs_inner_devoreDictionary_le {s : ℕ} (hs : IsPrimePow s) (r : ℕ)
    {i j : Fin (s ^ (r + 1))} (hij : i ≠ j) :
    |inner ℝ (devoreDictionary hs r i) (devoreDictionary hs r j)| ≤ (r : ℝ) / (s : ℝ) := by
  rw [abs_of_nonneg (inner_devoreDictionary_nonneg hs r i j)]
  exact inner_devoreDictionary_le hs r hij

/-- **Existence of DeVore's sparse nonnegative polynomial dictionary** (DeVore, 2007): for every
prime power `s` and every `r < s`, there exist `s ^ (r + 1)` unit vectors in `ℝ^{s²}` with
`{0, 1 / √s}`-valued nonnegative coordinates, exact `s`-sparsity, and pairwise inner products in
`[0, r / s]` (hence strict coherence `|⟪v i, v j⟫| ≤ r / s < 1` for `i ≠ j`). -/
theorem exists_devore_dictionary_of_isPrimePow {s r : ℕ} (hs : IsPrimePow s) (hr : r < s) :
    ∃ v : Fin (s ^ (r + 1)) → EuclideanSpace ℝ (Fin (s ^ 2)),
      (∀ i, ‖v i‖ = 1) ∧
        (∀ i k, 0 ≤ v i k) ∧
        (∀ i, (Finset.univ.filter fun k ↦ v i k ≠ 0).card = s) ∧
        (∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ (r : ℝ) / (s : ℝ)) ∧
        (r : ℝ) / (s : ℝ) < 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  refine ⟨devoreDictionary hs r, norm_devoreDictionary hs r, devoreDictionary_nonneg hs r,
    card_support_devoreDictionary hs r, fun _ _ hij ↦ abs_inner_devoreDictionary_le hs r hij, ?_⟩
  exact (div_lt_one hs_pos).mpr (Nat.cast_lt.mpr hr)

/-- Concrete overcomplete DeVore dictionary at `s = 3, r = 2`: `27` unit nonnegative `3`-sparse
vectors in `ℝ⁹` with pairwise inner product magnitude at most `2 / 3`. -/
theorem exists_devore_dictionary_three_two :
    ∃ v : Fin 27 → EuclideanSpace ℝ (Fin 9),
      (∀ i, ‖v i‖ = 1) ∧
        (∀ i k, 0 ≤ v i k) ∧
        (∀ i, (Finset.univ.filter fun k ↦ v i k ≠ 0).card = 3) ∧
        ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ 2 / 3 := by
  obtain ⟨v, hnorm, hnn, hsp, hcoh, _⟩ :=
    exists_devore_dictionary_of_isPrimePow Nat.prime_three.isPrimePow (r := 2) (by decide)
  exact ⟨v, hnorm, hnn, hsp, fun i j hij ↦ by simpa using hcoh i j hij⟩

end DeVoreDictionary

end InnerProductGeometry
