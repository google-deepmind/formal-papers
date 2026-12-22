module

public import TauCeti.RepresentationTheory.SU2.Weyl.Integration

import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
import TauCeti.RepresentationTheory.Continuous.TensorProduct
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Chebyshev Character Star-Subalgebra, Quantum Triangle Selection, and Clebsch–Gordan Decomposition

This module develops the multiplicative, involution, and tensor-product structure of the
representation theory of $\mathrm{SU}(2)$ on top of the symmetric-power irreducibles
`TauCeti.SU2.symPower`, the Chebyshev evaluation formula, Weyl integration, and exhaustion of
finite-dimensional continuous irreducibles:

1. **Global reality, the Chebyshev character $*$-subalgebra, and polynomial isomorphism**:
   Every symmetric-power character $\chi_d$ is real-valued across all of $\mathrm{SU}(2)$
   (`TauCeti.SU2.conj_character_symPower`), making `TauCeti.SU2.symPowerCharacter` self-adjoint in
   $C(\mathrm{SU}(2), \mathbb{C})$ and stabilizing `TauCeti.SU2.characterSpan` under pointwise
   conjugation. Evaluating complex polynomials at the trace character $\chi_1$ defines the injective
   unital $\mathbb{C}$-algebra homomorphism `TauCeti.SU2.traceEvalAlgHom`, whose range coincides
   with `TauCeti.SU2.characterSpan` and equips it with the structure of a commutative unital
   $*$-subalgebra `TauCeti.SU2.characterStarSubalgebra` isomorphic to $\mathbb{C}[X]$ via
   `TauCeti.SU2.polyEquivCharacterStarSubalgebra`, with $\mathbb{C}$-basis
   `TauCeti.SU2.characterSpanBasis` given by $(\chi_d)_{d \in \mathbb{N}}$.
2. **Clebsch–Gordan character formula**:
   Pointwise and in $C(\mathrm{SU}(2), \mathbb{C})$, products of irreducible characters decompose
   with multiplicity one as
   $\chi_m \cdot \chi_n = \sum_{k=0}^{\min(m, n)} \chi_{m + n - 2k}$
   (`TauCeti.SU2.character_symPower_mul`, `TauCeti.SU2.symPowerCharacter_mul`).
3. **Quantum triangle admissibility and Haar trilinear selection rules**:
   `TauCeti.SU2.IsClebschGordanTriple` characterizes triples $(a, b, c) \in \mathbb{N}^3$ satisfying
   the triangle inequalities and even perimeter $2 \mid (a + b + c)$, enjoys full $\mathfrak{S}_3$
   permutation invariance, matches the Clebsch–Gordan summation range
   `TauCeti.SU2.isClebschGordanTriple_iff_exists_sub`, and governs both the Hermitian and symmetric
   trilinear Haar integrals (`TauCeti.SU2.integral_character_symPower_mul_mul_conj` and
   `TauCeti.SU2.integral_character_symPower_mul_mul`).
4. **Character rigidity and representation-level Clebsch–Gordan isomorphism**:
   Finite-dimensional continuous representations of $\mathrm{SU}(2)$ on normed $\mathbb{C}$-vector
   spaces are isomorphic as $\mathbb{C}[\mathrm{SU}(2)]$-representations if and only if their
   characters agree (`TauCeti.SU2.nonempty_equiv_iff_character_eq`), yielding the tensor-product
   decomposition
   $\mathrm{Sym}^m(\mathbb{C}^2) \otimes_{\mathbb{C}} \mathrm{Sym}^n(\mathbb{C}^2) \cong
   \bigoplus_{k=0}^{\min(m, n)} \mathrm{Sym}^{m + n - 2k}(\mathbb{C}^2)$
   (`TauCeti.SU2.nonempty_clebschGordanEquiv`).

## Main declarations

* `TauCeti.SU2.conj_character_symPower`, `TauCeti.SU2.star_symPowerCharacter`,
  `TauCeti.SU2.isSelfAdjoint_symPowerCharacter`, `TauCeti.SU2.star_mem_characterSpan`:
  global reality and $*$-stability of irreducible characters and their span.
* `TauCeti.SU2.traceEvalAlgHom`, `TauCeti.SU2.traceEvalAlgHom_chebyshevU_comp_half_X`,
  `TauCeti.SU2.traceEvalAlgHom_injective`: polynomial trace evaluation homomorphism
  $\Phi_{\mathrm{tr}} : \mathbb{C}[X] \to C(\mathrm{SU}(2), \mathbb{C})$.
* `TauCeti.SU2.characterStarSubalgebra`, `TauCeti.SU2.linearIndependent_symPowerCharacter`,
  `TauCeti.SU2.characterSpanBasis`, `TauCeti.SU2.polyEquivCharacterStarSubalgebra`:
  the Chebyshev character $*$-subalgebra $\mathcal{R}_{\mathrm{cl}}(\mathrm{SU}(2))$, its
  irreducible-character basis, and its $\mathbb{C}$-algebra isomorphism with $\mathbb{C}[X]$.
* `TauCeti.SU2.character_symPower_mul`, `TauCeti.SU2.symPowerCharacter_mul`:
  Clebsch–Gordan character product formula.
* `TauCeti.SU2.IsClebschGordanTriple`, `TauCeti.SU2.isClebschGordanTriple_iff_exists_sub`,
  `TauCeti.SU2.integral_character_symPower_mul_mul_conj`,
  `TauCeti.SU2.integral_character_symPower_mul_mul`:
  admissible Clebsch–Gordan triples and trilinear Haar selection rules.
* `TauCeti.SU2.nonempty_equiv_iff_character_eq`,
  `TauCeti.SU2.nonempty_equiv_iff_character_eq'`,
  `TauCeti.SU2.nonempty_clebschGordanEquiv`:
  character determination of equivalence and representation-level Clebsch–Gordan decomposition.

## References

* Hacène Belbachir, José Ricardo G. Mendonça, *Bounded compositions and products of chains, or
  bi(s)nomials everywhere from de Moivre's formula to spin multiplicities and constant-sum
  codes*, arXiv:2610.31865 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix MeasureTheory Polynomial
open scoped DirectSum TensorProduct

namespace TauCeti

namespace SU2

/-! ### 1. Global Reality, Character Star-Subalgebra, and Polynomial Isomorphism -/

section CharacterStarSubalgebra

/-- Every irreducible character $\chi_d$ of $\mathrm{SU}(2)$ is real-valued on all of
$\mathrm{SU}(2)$: conjugation invariance reduces $g \in \mathrm{SU}(2)$ to the maximal torus, where
the weight string is invariant under inversion. -/
@[simp, grind =]
theorem conj_character_symPower (d : ℕ) (g : SU2) :
    (starRingEnd ℂ) ((symPower d).character g) = (symPower d).character g := by
  obtain ⟨θ, hθ⟩ := exists_isConj_torusExp g
  obtain ⟨u, hu⟩ := isConj_iff.mp hθ
  have hchar : (symPower d).character g = (symPower d).character (torusExp θ) := by
    rw [← hu, Representation.char_conj]
  rw [hchar, conj_character_symPower_torusExp]

/-- Each bundled symmetric-power character $\chi_d \in C(\mathrm{SU}(2), \mathbb{C})$ is fixed by
the pointwise conjugation involution. -/
@[simp, grind =]
theorem star_symPowerCharacter (d : ℕ) :
    star (symPowerCharacter d) = symPowerCharacter d :=
  ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.star_apply, symPowerCharacter_apply, Complex.star_def,
      conj_character_symPower]

/-- **Real Haar orthonormality of irreducible characters of $\mathrm{SU}(2)$**:
$\int_{\mathrm{SU}(2)} \chi_m(g) \chi_n(g)\, d\mu(g) = \delta_{mn}$. -/
@[simp]
theorem integral_character_symPower_mul (m n : ℕ) :
    ∫ g, (symPower m).character g * (symPower n).character g ∂haarProb SU2 =
      if m = n then 1 else 0 := by
  simpa only [conj_character_symPower] using integral_character_symPower_mul_conj m n

/-- Each bundled symmetric-power character $\chi_d \in C(\mathrm{SU}(2), \mathbb{C})$ is
self-adjoint. -/
theorem isSelfAdjoint_symPowerCharacter (d : ℕ) :
    IsSelfAdjoint (symPowerCharacter d) :=
  star_symPowerCharacter d

/-- Pointwise complex conjugation stabilizes the $\mathbb{C}$-linear span `characterSpan` of the
irreducible characters of $\mathrm{SU}(2)$. -/
theorem star_mem_characterSpan {f : C(SU2, ℂ)} (hf : f ∈ characterSpan) :
    star f ∈ characterSpan := by
  have hle : characterSpan ≤ characterSpan.comap (starLinearEquiv ℂ).toLinearMap :=
    characterSpan_le_iff.mpr fun d ↦ by
      change star (symPowerCharacter d) ∈ characterSpan
      rw [star_symPowerCharacter]
      exact symPowerCharacter_mem_characterSpan d
  exact hle hf

/-- The polynomial trace evaluation homomorphism
$\Phi_{\mathrm{tr}} : \mathbb{C}[X] \to C(\mathrm{SU}(2), \mathbb{C})$ sending $P \in \mathbb{C}[X]$
to $g \mapsto P(\chi_1(g)) = P(\mathrm{tr}(g))$. -/
noncomputable def traceEvalAlgHom : Polynomial ℂ →ₐ[ℂ] C(SU2, ℂ) :=
  Polynomial.aeval (symPowerCharacter 1)

/-- Definitional unfolding of `TauCeti.SU2.traceEvalAlgHom`. -/
theorem traceEvalAlgHom_def :
    traceEvalAlgHom = Polynomial.aeval (symPowerCharacter 1) := by
  rfl

/-- Pointwise evaluation of `traceEvalAlgHom P` at `g : SU2` evaluates `P` at `Matrix.trace g`. -/
@[simp, grind =]
theorem traceEvalAlgHom_apply_apply (P : Polynomial ℂ) (g : SU2) :
    traceEvalAlgHom P g = P.eval (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [traceEvalAlgHom_def, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp

/-- Evaluating $X \in \mathbb{C}[X]$ along `traceEvalAlgHom` recovers $\chi_1$. -/
@[simp, grind =]
theorem traceEvalAlgHom_X :
    traceEvalAlgHom Polynomial.X = symPowerCharacter 1 := by
  rw [traceEvalAlgHom_def, Polynomial.aeval_X]

/-- Evaluating the scaled second-kind Chebyshev polynomial $U_d(X / 2) \in \mathbb{C}[X]$ along
`traceEvalAlgHom` recovers the $d$-th irreducible character $\chi_d$. -/
@[simp, grind =]
theorem traceEvalAlgHom_chebyshevU_comp_half_X (d : ℕ) :
    traceEvalAlgHom ((Polynomial.Chebyshev.U ℂ d).comp ((2 : ℂ)⁻¹ • Polynomial.X)) =
      symPowerCharacter d := by
  ext g
  rw [traceEvalAlgHom_apply_apply, Polynomial.eval_comp, Polynomial.eval_smul, Polynomial.eval_X,
    smul_eq_mul, symPowerCharacter_apply, character_symPower_eq_chebyshevU_eval]
  ring_nf

/-- The underlying $\mathbb{C}$-submodule of the range of `traceEvalAlgHom` is `characterSpan`. -/
theorem range_traceEvalAlgHom_toSubmodule :
    traceEvalAlgHom.range.toSubmodule = characterSpan := by
  apply le_antisymm
  · rintro _ ⟨P, rfl⟩
    change Polynomial.aeval (symPowerCharacter 1) P ∈ characterSpan
    rw [Polynomial.aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (pow_symPowerCharacter_one_mem_characterSpan i)
  · refine characterSpan_le_iff.mpr fun d ↦ ?_
    exact ⟨(Polynomial.Chebyshev.U ℂ d).comp ((2 : ℂ)⁻¹ • Polynomial.X),
      traceEvalAlgHom_chebyshevU_comp_half_X d⟩

/-- The unital $\mathbb{C}$-subalgebra generated by the standard trace character $\chi_1$ has
underlying $\mathbb{C}$-submodule `characterSpan`. -/
theorem adjoin_symPowerCharacter_one_toSubmodule :
    (Algebra.adjoin ℂ ({symPowerCharacter 1} : Set C(SU2, ℂ))).toSubmodule = characterSpan := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← traceEvalAlgHom_def,
    range_traceEvalAlgHom_toSubmodule]

/-- The Chebyshev character $*$-subalgebra $\mathcal{R}_{\mathrm{cl}}(\mathrm{SU}(2)) \subseteq
C(\mathrm{SU}(2), \mathbb{C})$ whose underlying $\mathbb{C}$-subspace is `characterSpan`. -/
noncomputable def characterStarSubalgebra : StarSubalgebra ℂ C(SU2, ℂ) :=
  { traceEvalAlgHom.range.copy (characterSpan : Set C(SU2, ℂ))
      (congrArg SetLike.coe range_traceEvalAlgHom_toSubmodule).symm with
    star_mem' := star_mem_characterSpan }

/-- Definitional unfolding of `TauCeti.SU2.characterStarSubalgebra`. -/
theorem characterStarSubalgebra_def :
    characterStarSubalgebra =
      { traceEvalAlgHom.range.copy (characterSpan : Set C(SU2, ℂ))
          (congrArg SetLike.coe range_traceEvalAlgHom_toSubmodule).symm with
        star_mem' := star_mem_characterSpan } := by
  rfl

/-- The underlying $\mathbb{C}$-submodule of `characterStarSubalgebra` is `characterSpan`. -/
@[simp, grind =]
theorem characterStarSubalgebra_toSubmodule :
    characterStarSubalgebra.toSubalgebra.toSubmodule = characterSpan := by
  ext f
  change f ∈ (characterSpan : Set C(SU2, ℂ)) ↔ f ∈ characterSpan
  rfl

/-- Membership in `characterStarSubalgebra` is equivalent to membership in `characterSpan`. -/
@[simp, grind =]
theorem mem_characterStarSubalgebra_iff {f : C(SU2, ℂ)} :
    f ∈ characterStarSubalgebra ↔ f ∈ characterSpan := Iff.rfl

/-- Every symmetric-power character $\chi_d$ belongs to `characterStarSubalgebra`. -/
theorem symPowerCharacter_mem_characterStarSubalgebra (d : ℕ) :
    symPowerCharacter d ∈ characterStarSubalgebra :=
  mem_characterStarSubalgebra_iff.mpr (symPowerCharacter_mem_characterSpan d)

/-- Non-vacuity witness: `characterStarSubalgebra` is nontrivial, containing the distinct
irreducible characters $\chi_0$ and $\chi_1$. -/
theorem nontrivial_characterStarSubalgebra : Nontrivial characterStarSubalgebra := by
  refine ⟨⟨symPowerCharacter 0, symPowerCharacter_mem_characterStarSubalgebra 0⟩,
    ⟨symPowerCharacter 1, symPowerCharacter_mem_characterStarSubalgebra 1⟩, ?_⟩
  intro h
  have h1 := DFunLike.congr_fun (congrArg Subtype.val h) 1
  simp only [symPowerCharacter_apply, character_symPower_one] at h1
  norm_num at h1

/-- The underlying $\mathbb{C}$-subalgebra of `characterStarSubalgebra` equals the range of
`traceEvalAlgHom`. -/
theorem characterStarSubalgebra_toSubalgebra :
    characterStarSubalgebra.toSubalgebra = traceEvalAlgHom.range := by
  ext f
  rw [StarSubalgebra.mem_toSubalgebra, mem_characterStarSubalgebra_iff,
    ← range_traceEvalAlgHom_toSubmodule, Subalgebra.mem_toSubmodule]

/-- The $\mathbb{C}$-linear span of the range of `symPowerCharacter` equals `characterSpan`. -/
theorem span_range_symPowerCharacter :
    Submodule.span ℂ (Set.range symPowerCharacter) = characterSpan := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact symPowerCharacter_mem_characterSpan
  · exact characterSpan_le_iff.mpr fun d ↦ Submodule.subset_span ⟨d, rfl⟩

/-- The family $(\chi_d)_{d \in \mathbb{N}}$ of irreducible characters of $\mathrm{SU}(2)$ is
$\mathbb{C}$-linearly independent in $C(\mathrm{SU}(2), \mathbb{C})$. -/
theorem linearIndependent_symPowerCharacter :
    LinearIndependent ℂ symPowerCharacter := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let Λ : C(SU2, ℂ) →L[ℂ] ℂ := haarAverage SU2
  have h0 : Λ ((∑ j ∈ s, c j • symPowerCharacter j) * star (symPowerCharacter i)) = 0 := by
    rw [hc, zero_mul, map_zero]
  rw [Finset.sum_mul, map_sum] at h0
  have hterm : ∀ j ∈ s,
      Λ ((c j • symPowerCharacter j) * star (symPowerCharacter i)) =
        if j = i then c j else 0 := by
    intro j _
    rw [smul_mul_assoc, map_smul, show Λ (symPowerCharacter j * star (symPowerCharacter i)) =
        ∫ g, (symPowerCharacter j * star (symPowerCharacter i)) g ∂haarProb SU2 from
      haarAverage_apply SU2 _]
    have hint : (∫ g, (symPowerCharacter j * star (symPowerCharacter i)) g ∂haarProb SU2) =
        if j = i then 1 else 0 := by
      simp
    rw [hint]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i c, ite_eq_left hi] at h0
  exact h0

/-- The canonical $\mathbb{C}$-basis $(\chi_d)_{d \in \mathbb{N}}$ of `characterSpan`. -/
noncomputable def characterSpanBasis : Module.Basis ℕ ℂ characterSpan :=
  (Module.Basis.span linearIndependent_symPowerCharacter).map
    (LinearEquiv.ofEq _ _ span_range_symPowerCharacter)

/-- Definitional unfolding of `TauCeti.SU2.characterSpanBasis`. -/
theorem characterSpanBasis_def :
    characterSpanBasis =
      (Module.Basis.span linearIndependent_symPowerCharacter).map
        (LinearEquiv.ofEq _ _ span_range_symPowerCharacter) := by
  rfl

/-- The $d$-th basis vector of `characterSpanBasis` coerces to `symPowerCharacter d`. -/
@[simp, grind =]
theorem characterSpanBasis_apply (d : ℕ) :
    (characterSpanBasis d : C(SU2, ℂ)) = symPowerCharacter d := by
  rw [characterSpanBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

/-- Polynomial trace evaluation
$\Phi_{\mathrm{tr}} : \mathbb{C}[X] \to C(\mathrm{SU}(2), \mathbb{C})$
is injective: every real number in $[-2, 2]$ occurs as a trace on $\mathrm{SU}(2)$, so any
polynomial in the kernel vanishes on an infinite set of complex numbers. -/
theorem traceEvalAlgHom_injective : Function.Injective traceEvalAlgHom := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  have hroot : ∀ k : ℕ, P.IsRoot ((2 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
    intro k
    have habs : |(2 / ((k : ℝ) + 1) : ℝ)| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨θ, _, htr⟩ := exists_trace_torusExp_eq_ofReal habs
    have heval := DFunLike.congr_fun hP (torusExp θ)
    rw [traceEvalAlgHom_apply_apply, htr, zero_apply] at heval
    exact heval
  have hinj : Function.Injective (fun k : ℕ ↦ ((2 / ((k : ℝ) + 1) : ℝ) : ℂ)) := by
    intro a b hab
    have hab' : (2 : ℝ) / ((a : ℝ) + 1) = 2 / ((b : ℝ) + 1) := Complex.ofReal_injective hab
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := by
      field_simp at hab'
      linarith
    exact Nat.cast_injective (by linarith : (a : ℝ) = b)
  have hmem : ∀ k : ℕ, ((2 / ((k : ℝ) + 1) : ℝ) : ℂ) ∈ P.roots.toFinset := fun k ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hroot k))
  exact Set.infinite_univ (Set.Finite.of_injOn (fun k _ ↦ hmem k)
    (fun a _ b _ hab ↦ hinj hab) (Finset.finite_toSet _))

/-- The canonical $\mathbb{C}$-algebra isomorphism $\mathbb{C}[X] \simeq_{\mathbb{C}}
\mathcal{R}_{\mathrm{cl}}(\mathrm{SU}(2))$ induced by evaluating polynomials at the trace character
$\chi_1$. -/
noncomputable def polyEquivCharacterStarSubalgebra :
    Polynomial ℂ ≃ₐ[ℂ] characterStarSubalgebra :=
  (AlgEquiv.ofInjective traceEvalAlgHom traceEvalAlgHom_injective).trans
    (Subalgebra.equivOfEq _ _ characterStarSubalgebra_toSubalgebra.symm)

/-- Definitional unfolding of `TauCeti.SU2.polyEquivCharacterStarSubalgebra`. -/
theorem polyEquivCharacterStarSubalgebra_def :
    polyEquivCharacterStarSubalgebra =
      (AlgEquiv.ofInjective traceEvalAlgHom traceEvalAlgHom_injective).trans
        (Subalgebra.equivOfEq _ _ characterStarSubalgebra_toSubalgebra.symm) := by
  rfl

/-- Coercing `polyEquivCharacterStarSubalgebra P` to $C(\mathrm{SU}(2), \mathbb{C})$ yields
`traceEvalAlgHom P`. -/
@[simp, grind =]
theorem coe_polyEquivCharacterStarSubalgebra_apply (P : Polynomial ℂ) :
    (polyEquivCharacterStarSubalgebra P : C(SU2, ℂ)) = traceEvalAlgHom P := by
  rfl

/-- The algebra isomorphism `polyEquivCharacterStarSubalgebra` sends $X$ to $\chi_1$. -/
@[simp, grind =]
theorem polyEquivCharacterStarSubalgebra_X :
    polyEquivCharacterStarSubalgebra Polynomial.X =
      ⟨symPowerCharacter 1, symPowerCharacter_mem_characterStarSubalgebra 1⟩ := by
  ext g
  simp

/-- The inverse of `polyEquivCharacterStarSubalgebra` sends $\chi_d$ to $U_d(X / 2)$. -/
@[simp, grind =]
theorem polyEquivCharacterStarSubalgebra_symm_symPowerCharacter (d : ℕ) :
    polyEquivCharacterStarSubalgebra.symm
        ⟨symPowerCharacter d, symPowerCharacter_mem_characterStarSubalgebra d⟩ =
      (Polynomial.Chebyshev.U ℂ d).comp ((2 : ℂ)⁻¹ • Polynomial.X) := by
  apply polyEquivCharacterStarSubalgebra.injective
  apply Subtype.ext
  rw [AlgEquiv.apply_symm_apply, coe_polyEquivCharacterStarSubalgebra_apply,
    traceEvalAlgHom_chebyshevU_comp_half_X]

end CharacterStarSubalgebra

/-! ### 2. Clebsch–Gordan Character Decomposition -/

section ClebschGordanCharacter

private theorem character_symPower_mul_of_le (m : ℕ) :
    ∀ {n : ℕ}, m ≤ n → ∀ g : SU2,
      (symPower m).character g * (symPower n).character g =
        ∑ k ∈ range (m + 1), (symPower (m + n - 2 * k)).character g := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro n _ g
    rw [character_symPower_zero, one_mul, sum_range_one, Nat.zero_add, mul_zero, Nat.sub_zero]
  | one =>
    intro n hn g
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [character_symPower_one_eq_trace, trace_mul_character_symPower, sum_range_succ,
      sum_range_one]
    have e0 : 1 + (d + 1) - 2 * 0 = d + 2 := by omega
    have e1 : 1 + (d + 1) - 2 * 1 = d := by omega
    rw [e0, e1]
  | more m ihm0 ihm1 =>
    intro n hn g
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hrec_m := trace_mul_character_symPower m g
    have hrec_d := trace_mul_character_symPower d g
    have hcalc : (symPower (m + 2)).character g * (symPower (d + 1)).character g =
        (symPower (m + 1)).character g * (symPower (d + 2)).character g +
          (symPower (m + 1)).character g * (symPower d).character g -
          (symPower m).character g * (symPower (d + 1)).character g := by
      linear_combination (symPower (m + 1)).character g * hrec_d -
        (symPower (d + 1)).character g * hrec_m
    rw [hcalc, ihm1 (by omega) g, ihm1 (by omega) g, ihm0 (by omega) g]
    have hsub : ∑ k ∈ range (m + 2), (symPower (m + 1 + d - 2 * k)).character g -
        ∑ k ∈ range (m + 1), (symPower (m + (d + 1) - 2 * k)).character g =
        (symPower (m + 1 + d - 2 * (m + 1))).character g := by
      rw [sum_range_succ]
      have hcongr : ∑ k ∈ range (m + 1), (symPower (m + 1 + d - 2 * k)).character g =
          ∑ k ∈ range (m + 1), (symPower (m + (d + 1) - 2 * k)).character g :=
        sum_congr rfl fun k _ ↦ congrArg (fun r ↦ (symPower r).character g) (by omega)
      rw [hcongr]
      ring
    have hfirst : ∑ k ∈ range (m + 2), (symPower (m + 1 + (d + 2) - 2 * k)).character g =
        ∑ k ∈ range (m + 2), (symPower (m + 2 + (d + 1) - 2 * k)).character g :=
      sum_congr rfl fun k _ ↦ congrArg (fun r ↦ (symPower r).character g) (by omega)
    have hlast : m + 1 + d - 2 * (m + 1) = m + 2 + (d + 1) - 2 * (m + 2) := by omega
    rw [add_sub_assoc, hsub, hfirst, hlast, ← sum_range_succ]

/-- **Clebsch–Gordan character decomposition** (pointwise form): for all $m, n \in \mathbb{N}$ and
$g \in \mathrm{SU}(2)$,
$\chi_m(g) \chi_n(g) = \sum_{k=0}^{\min(m, n)} \chi_{m + n - 2k}(g)$. -/
theorem character_symPower_mul (m n : ℕ) (g : SU2) :
    (symPower m).character g * (symPower n).character g =
      ∑ k ∈ range (min m n + 1), (symPower (m + n - 2 * k)).character g := by
  rcases le_total m n with hmn | hnm
  · rw [Nat.min_eq_left hmn]
    exact character_symPower_mul_of_le m hmn g
  · rw [Nat.min_eq_right hnm, mul_comm, character_symPower_mul_of_le n hnm g]
    exact sum_congr rfl fun k _ ↦ congrArg (fun r ↦ (symPower r).character g) (by omega)

/-- **Clebsch–Gordan character decomposition** in $C(\mathrm{SU}(2), \mathbb{C})$:
$\chi_m \cdot \chi_n = \sum_{k=0}^{\min(m, n)} \chi_{m + n - 2k}$. -/
theorem symPowerCharacter_mul (m n : ℕ) :
    symPowerCharacter m * symPowerCharacter n =
      ∑ k ∈ range (min m n + 1), symPowerCharacter (m + n - 2 * k) := by
  ext g
  simp [character_symPower_mul]

end ClebschGordanCharacter

/-! ### 3. Admissible Clebsch–Gordan Triples and Trilinear Haar Selection Rules -/

section TrilinearSelection

/-- A triple $(a, b, c) \in \mathbb{N}^3$ is an *admissible Clebsch–Gordan triple* if it satisfies
the quantum triangle inequalities $a \le b + c$, $b \le a + c$, $c \le a + b$ together with even
perimeter parity $2 \mid (a + b + c)$. -/
def IsClebschGordanTriple (a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ Even (a + b + c)

/-- Definitional unfolding of `TauCeti.SU2.IsClebschGordanTriple`. -/
theorem isClebschGordanTriple_def (a b c : ℕ) :
    IsClebschGordanTriple a b c =
      (a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ Even (a + b + c)) := by
  rfl

/-- Logical characterization of `TauCeti.SU2.IsClebschGordanTriple`. -/
@[simp, grind =]
theorem isClebschGordanTriple_iff {a b c : ℕ} :
    IsClebschGordanTriple a b c ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ Even (a + b + c) := Iff.rfl

/-- Admissibility of a Clebsch–Gordan triple $(a, b, c) \in \mathbb{N}^3$ is decidable. -/
instance instDecidableIsClebschGordanTriple (a b c : ℕ) :
    Decidable (IsClebschGordanTriple a b c) :=
  decidable_of_iff' _ isClebschGordanTriple_iff

/-- Transposing the first two entries preserves Clebsch–Gordan admissibility. -/
theorem IsClebschGordanTriple.symm_ab {a b c : ℕ} (h : IsClebschGordanTriple a b c) :
    IsClebschGordanTriple b a c := by
  rcases h with ⟨h1, h2, h3, k, hk⟩
  exact ⟨by omega, by omega, by omega, k, by omega⟩

/-- Transposing the last two entries preserves Clebsch–Gordan admissibility. -/
theorem IsClebschGordanTriple.symm_bc {a b c : ℕ} (h : IsClebschGordanTriple a b c) :
    IsClebschGordanTriple a c b := by
  rcases h with ⟨h1, h2, h3, k, hk⟩
  exact ⟨by omega, by omega, by omega, k, by omega⟩

/-- Transposing the first and third entries preserves Clebsch–Gordan admissibility. -/
theorem IsClebschGordanTriple.symm_ac {a b c : ℕ} (h : IsClebschGordanTriple a b c) :
    IsClebschGordanTriple c b a := by
  rcases h with ⟨h1, h2, h3, k, hk⟩
  exact ⟨by omega, by omega, by omega, k, by omega⟩

/-- Cyclic permutation of $(a, b, c)$ preserves Clebsch–Gordan admissibility. -/
theorem IsClebschGordanTriple.rotate {a b c : ℕ} (h : IsClebschGordanTriple a b c) :
    IsClebschGordanTriple b c a :=
  h.symm_ab.symm_bc

/-- Summation-index characterization of Clebsch–Gordan triples: $(a, b, c)$ is admissible if and
only if $c = a + b - 2k$ for some $k \le \min(a, b)$. -/
theorem isClebschGordanTriple_iff_exists_sub {a b c : ℕ} :
    IsClebschGordanTriple a b c ↔ ∃ k ≤ min a b, c = a + b - 2 * k := by
  rw [isClebschGordanTriple_iff]
  constructor
  · rintro ⟨h1, h2, h3, m, hm⟩
    refine ⟨(a + b - c) / 2, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, ?_, ?_, a + b - k, ?_⟩ <;> omega

/-- Positive witness: $(1, 1, 2)$ is an admissible Clebsch–Gordan triple. -/
theorem isClebschGordanTriple_one_one_two : IsClebschGordanTriple 1 1 2 := by
  decide

/-- Negative parity witness: $(1, 1, 1)$ satisfies the triangle bounds but fails even perimeter. -/
theorem not_isClebschGordanTriple_one_one_one : ¬ IsClebschGordanTriple 1 1 1 := by
  decide

/-- Negative triangle witness: $(1, 1, 4)$ has even perimeter $6$ but violates $4 \le 1 + 1$. -/
theorem not_isClebschGordanTriple_one_one_four : ¬ IsClebschGordanTriple 1 1 4 := by
  decide

/-- Existential non-vacuity witness: admissible Clebsch–Gordan triples exist in $\mathbb{N}^3$. -/
theorem exists_isClebschGordanTriple :
    ∃ t : ℕ × ℕ × ℕ, IsClebschGordanTriple t.1 t.2.1 t.2.2 :=
  ⟨(1, 1, 2), isClebschGordanTriple_one_one_two⟩

/-- Existential non-tautology witness: there exist non-admissible triples in $\mathbb{N}^3$. -/
theorem exists_not_isClebschGordanTriple :
    ∃ t : ℕ × ℕ × ℕ, ¬ IsClebschGordanTriple t.1 t.2.1 t.2.2 :=
  ⟨(1, 1, 1), not_isClebschGordanTriple_one_one_one⟩

/-- **Hermitian trilinear Haar selection rule**: the Haar integral
$\int_{\mathrm{SU}(2)} \chi_a(g) \chi_b(g) \overline{\chi_c(g)}\, d\mu(g)$ equals $1$ when
$(a, b, c)$ is an admissible Clebsch–Gordan triple and $0$ otherwise. -/
theorem integral_character_symPower_mul_mul_conj (a b c : ℕ) :
    ∫ g, (symPower a).character g * (symPower b).character g *
        (starRingEnd ℂ) ((symPower c).character g) ∂haarProb SU2 =
      if IsClebschGordanTriple a b c then 1 else 0 := by
  let Λ : C(SU2, ℂ) →L[ℂ] ℂ := haarAverage SU2
  have h1 : (∫ g, (symPower a).character g * (symPower b).character g *
      (starRingEnd ℂ) ((symPower c).character g) ∂haarProb SU2) =
      Λ ((symPowerCharacter a * symPowerCharacter b) * star (symPowerCharacter c)) := by
    rw [haarAverage_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp
  rw [h1, symPowerCharacter_mul, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ range (min a b + 1),
      Λ (symPowerCharacter (a + b - 2 * k) * star (symPowerCharacter c)) =
        if a + b - 2 * k = c then 1 else 0 := by
    intro k _
    rw [haarAverage_apply]
    simp
  rw [sum_congr rfl hterm]
  by_cases hcg : IsClebschGordanTriple a b c
  · rw [ite_eq_left hcg]
    obtain ⟨k, hk, rfl⟩ := isClebschGordanTriple_iff_exists_sub.mp hcg
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hj' : j ≤ min a b := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact ite_eq_right (by omega)
    · intro hk'
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  · rw [ite_eq_right hcg]
    refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun heq ↦ ?_
    exact hcg (isClebschGordanTriple_iff_exists_sub.mpr
      ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk), heq.symm⟩)

/-- **Symmetric trilinear Haar selection rule** (Wigner $3j$ selection law): the Haar integral
$\int_{\mathrm{SU}(2)} \chi_a(g) \chi_b(g) \chi_c(g)\, d\mu(g)$ equals $1$ when $(a, b, c)$ is an
admissible Clebsch–Gordan triple and $0$ otherwise. -/
theorem integral_character_symPower_mul_mul (a b c : ℕ) :
    ∫ g, (symPower a).character g * (symPower b).character g *
        (symPower c).character g ∂haarProb SU2 =
      if IsClebschGordanTriple a b c then 1 else 0 := by
  simpa only [conj_character_symPower] using integral_character_symPower_mul_mul_conj a b c

end TrilinearSelection

/-! ### 4. Character Rigidity and Representation-Level Clebsch–Gordan Isomorphism -/

section ClebschGordanRepresentation

private noncomputable def symPowerCastEquiv {a b : ℕ} (h : a = b) :
    (symPower a).Equiv (symPower b) :=
  h ▸ Representation.Equiv.refl (symPower a)

private noncomputable def equivDirectSumOfIsInternal
    {k G V ι : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    [DecidableEq ι] (ρ : Representation k G V) (U : ι → Subrepresentation ρ)
    (hint : DirectSum.IsInternal fun i ↦ (U i).toSubmodule) :
    (Representation.directSum fun i ↦ (U i).toRepresentation).Equiv ρ :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (U i).toSubmodule) hint)
    fun g ↦ DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
      change DirectSum.coeLinearMap (fun j ↦ (U j).toSubmodule)
          (Representation.directSum (fun j ↦ (U j).toRepresentation) g
            (DirectSum.lof k ι (fun j ↦ (U j).toSubmodule) i x)) =
        ρ g (DirectSum.coeLinearMap (fun j ↦ (U j).toSubmodule)
          (DirectSum.lof k ι (fun j ↦ (U j).toSubmodule) i x))
      simp [Representation.directSum_apply, Subrepresentation.toRepresentation_apply]

private noncomputable def directSumCongrEquiv
    {k G ι : Type*} [CommRing k] [Group G] [DecidableEq ι]
    {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (DirectSum.lmap fun i ↦ (e i).toLinearMap)
      (DirectSum.lmap fun i ↦ (e i).symm.toLinearMap)
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun w ↦ by simp)
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ by simp))
    fun g ↦ DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ by
      change DirectSum.lmap (fun j ↦ (e j).toLinearMap)
          (Representation.directSum ρ g (DirectSum.lof k ι V i v)) =
        Representation.directSum σ g
          (DirectSum.lmap (fun j ↦ (e j).toLinearMap) (DirectSum.lof k ι V i v))
      simp only [Representation.directSum_apply, DirectSum.lmap_lof,
        Representation.Equiv.coe_toLinearMap]
      exact congrArg (DirectSum.lof k ι W i)
        (Representation.IntertwiningMap.isIntertwining _ _ (e i).toIntertwiningMap g v)

private noncomputable def directSumReindexEquiv
    {k G ι κ : Type*} [CommRing k] [Group G] [DecidableEq ι] [DecidableEq κ]
    {W : κ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (σ : ι ≃ κ) (ρ : ∀ j, Representation k G (W j)) :
    (Representation.directSum fun i ↦ ρ (σ i)).Equiv (Representation.directSum ρ) :=
  let hlof : ∀ (a : ι) (x : W (σ a)),
      (DirectSum.lequivCongrLeft k (M := W) σ.symm).symm
        (DirectSum.lof k ι (fun b ↦ W (σ b)) a x) =
      DirectSum.lof k κ W (σ a) x := fun a x ↦
    (DirectSum.lequivCongrLeft k (M := W) σ.symm).symm_apply_eq.mpr
      (DirectSum.lequivCongrLeft_lof (R := k) (M := W) (e := σ.symm)
        (i := σ a) (k := a) rfl x x rfl).symm
  Representation.Equiv.mk (DirectSum.lequivCongrLeft k (M := W) σ.symm).symm
    fun g ↦ DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ by
      change (DirectSum.lequivCongrLeft k (M := W) σ.symm).symm
          ((Representation.directSum fun a ↦ ρ (σ a)) g
            (DirectSum.lof k ι (fun a ↦ W (σ a)) i v)) =
        Representation.directSum ρ g
          ((DirectSum.lequivCongrLeft k (M := W) σ.symm).symm
            (DirectSum.lof k ι (fun a ↦ W (σ a)) i v))
      simp [Representation.directSum_apply, hlof]

private theorem exists_equiv_directSum_symPower
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ SU2 V) (hπ : Continuous π) :
    ∃ (r : ℕ) (d : Fin r → ℕ),
      Nonempty (π.toRepresentation.Equiv
        (Representation.directSum fun i : Fin r ↦ symPower (d i))) := by
  let eEuc : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let πEuc := ContinuousLinearEquiv.congr eEuc π
  have hπEuc : Continuous πEuc := ContinuousLinearEquiv.continuous_congr eEuc hπ
  obtain ⟨eU, heU⟩ := πEuc.exists_isUnitary_congr hπEuc
  obtain ⟨r, U, hirr, _, hint, _⟩ :=
    ContRepresentation.IsUnitary.exists_orthogonal_irreducible_decomposition_of_congr heU
  have hsub : ∀ i : Fin r, ∃ d : ℕ,
      Nonempty ((symPower d).Equiv (U i).toRepresentation) := by
    intro i
    let πi := ContRepresentation.subrepresentation πEuc (U i).toSubmodule
      (fun g _ hv ↦ (U i).apply_mem_toSubmodule g hv)
    have hπi : Continuous πi := ContRepresentation.continuous_subrepresentation hπEuc
    have hirr_i : Representation.IsIrreducible πi.toRepresentation := by
      rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
      exact hirr i
    obtain ⟨d, hd⟩ := exists_nonempty_equiv_symPower πi hπi hirr_i
    rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule] at hd
    exact ⟨d, hd⟩
  choose d hd using hsub
  have e1 : π.toRepresentation.Equiv πEuc.toRepresentation :=
    Representation.Equiv.mk (eEuc : V ≃ₗ[ℂ] _) fun g ↦ LinearMap.ext fun v ↦ by
      simp [_root_.ContRepresentation.toMonoidHom_apply, πEuc]
  have e2 : πEuc.toRepresentation.Equiv
      (Representation.directSum fun i : Fin r ↦ (U i).toRepresentation) :=
    (equivDirectSumOfIsInternal πEuc.toRepresentation U hint).symm
  let _ (i : Fin r) : AddCommGroup (Sym[ℂ]^(d i)(Fin 2 → ℂ)) := inferInstance
  have e3 : (Representation.directSum fun i : Fin r ↦ (U i).toRepresentation).Equiv
      (Representation.directSum fun i : Fin r ↦ symPower (d i)) :=
    directSumCongrEquiv fun i ↦ (hd i).some.symm
  exact ⟨r, d, ⟨e1.trans (e2.trans e3)⟩⟩

private theorem integral_character_eq_card_filter
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ SU2 V} (hπ : Continuous π) {r : ℕ} {d : Fin r → ℕ}
    (eπ : π.toRepresentation.Equiv (Representation.directSum fun i : Fin r ↦ symPower (d i)))
    (k : ℕ) :
    ∫ g, ContRepresentation.character π hπ g *
        (starRingEnd ℂ) ((symPower k).character g) ∂haarProb SU2 =
      ((Finset.univ.filter fun i : Fin r ↦ d i = k).card : ℂ) := by
  let _ (i : Fin r) : AddCommGroup (Sym[ℂ]^(d i)(Fin 2 → ℂ)) := inferInstance
  have emod : (Representation.directSum fun i : Fin r ↦ symPower (d i)).Equiv
      (Representation.directSum fun i : Fin r ↦ (symPowerModel (d i)).toRepresentation) :=
    directSumCongrEquiv fun i ↦ symPowerModelEquiv (d i)
  have hch : ∀ g : SU2, ContRepresentation.character π hπ g =
      ∑ i : Fin r, (symPower (d i)).character g := by
    intro g
    refine (congrFun (ContRepresentation.coe_character π hπ) g).trans ?_
    rw [Representation.char_iso (eπ.trans emod), Representation.char_directSum]
    exact sum_congr rfl fun i _ ↦
      (congrFun (Representation.char_iso (symPowerModelEquiv (d i))) g).symm
  let Λ : C(SU2, ℂ) →L[ℂ] ℂ := haarAverage SU2
  have h1 : (∫ g, ContRepresentation.character π hπ g *
      (starRingEnd ℂ) ((symPower k).character g) ∂haarProb SU2) =
      Λ ((∑ i : Fin r, symPowerCharacter (d i)) * star (symPowerCharacter k)) := by
    rw [haarAverage_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp [hch g]
  rw [h1, Finset.sum_mul, map_sum]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      Λ (symPowerCharacter (d i) * star (symPowerCharacter k)) =
        if d i = k then 1 else 0 := by
    intro i _
    rw [haarAverage_apply]
    simp
  rw [sum_congr rfl hterm, Finset.sum_boole]

/-- **Character determination of equivalence for $\mathrm{SU}(2)$** (pointwise character equality):
two finite-dimensional continuous $\mathbb{C}$-linear representations of $\mathrm{SU}(2)$ on normed
spaces have isomorphic underlying $\mathbb{C}[\mathrm{SU}(2)]$-representations if and only if their
characters agree at every $g \in \mathrm{SU}(2)$. -/
theorem nonempty_equiv_iff_character_eq
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ SU2 V) (hπ : Continuous π)
    (ρ : ContRepresentation ℂ SU2 W) (hρ : Continuous ρ) :
    Nonempty (π.toRepresentation.Equiv ρ.toRepresentation) ↔
      ∀ g : SU2, ContRepresentation.character π hπ g = ContRepresentation.character ρ hρ g := by
  constructor
  · rintro ⟨φ⟩ g
    exact (congrFun (ContRepresentation.coe_character π hπ) g).trans
      ((congrFun (Representation.char_iso φ) g).trans
        (congrFun (ContRepresentation.coe_character ρ hρ) g).symm)
  · intro hchar
    obtain ⟨r, d, ⟨eπ⟩⟩ := exists_equiv_directSum_symPower π hπ
    obtain ⟨s, e, ⟨eρ⟩⟩ := exists_equiv_directSum_symPower ρ hρ
    have hcard : ∀ k : ℕ,
        (Finset.univ.filter fun i : Fin r ↦ d i = k).card =
          (Finset.univ.filter fun j : Fin s ↦ e j = k).card := by
      intro k
      have hc : ((Finset.univ.filter fun i : Fin r ↦ d i = k).card : ℂ) =
          ((Finset.univ.filter fun j : Fin s ↦ e j = k).card : ℂ) := by
        rw [← integral_character_eq_card_filter hπ eπ k,
          ← integral_character_eq_card_filter hρ eρ k]
        exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
          dsimp only
          rw [hchar g])
      exact Nat.cast_injective hc
    have hfib : ∀ k : ℕ, Nonempty ({i : Fin r // d i = k} ≃ {j : Fin s // e j = k}) := by
      intro k
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simpa [Fintype.card_subtype] using hcard k
    let σ : Fin r ≃ Fin s := Equiv.ofFiberEquiv fun k ↦ (hfib k).some
    have hcomp : ∀ i : Fin r, e (σ i) = d i := fun i ↦
      Equiv.ofFiberEquiv_map (fun k ↦ (hfib k).some) i
    let _ (i : Fin r) : AddCommGroup (Sym[ℂ]^(d i)(Fin 2 → ℂ)) := inferInstance
    let _ (j : Fin s) : AddCommGroup (Sym[ℂ]^(e j)(Fin 2 → ℂ)) := inferInstance
    let _ (i : Fin r) : AddCommGroup (Sym[ℂ]^(e (σ i))(Fin 2 → ℂ)) := inferInstance
    have ed : (Representation.directSum fun i : Fin r ↦ symPower (d i)).Equiv
        (Representation.directSum fun i : Fin r ↦ symPower (e (σ i))) :=
      directSumCongrEquiv fun i ↦ symPowerCastEquiv (hcomp i).symm
    have es : (Representation.directSum fun i : Fin r ↦ symPower (e (σ i))).Equiv
        (Representation.directSum fun j : Fin s ↦ symPower (e j)) :=
      directSumReindexEquiv σ (fun j ↦ symPower (e j))
    exact ⟨eπ.trans (ed.trans (es.trans eρ.symm))⟩

/-- **Character determination of equivalence for $\mathrm{SU}(2)$** (bundled continuous-character
form): two finite-dimensional continuous $\mathbb{C}$-linear representations of $\mathrm{SU}(2)$ are
isomorphic if and only if their bundled characters in $C(\mathrm{SU}(2), \mathbb{C})$ are equal. -/
theorem nonempty_equiv_iff_character_eq'
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ SU2 V) (hπ : Continuous π)
    (ρ : ContRepresentation ℂ SU2 W) (hρ : Continuous ρ) :
    Nonempty (π.toRepresentation.Equiv ρ.toRepresentation) ↔
      ContRepresentation.character π hπ = ContRepresentation.character ρ hρ := by
  rw [nonempty_equiv_iff_character_eq π hπ ρ hρ, DFunLike.ext_iff]

private theorem toRepresentation_tprod (m n : ℕ) :
    ((symPowerModel m).tprod (symPowerModel n)).toRepresentation =
      (symPowerModel m).toRepresentation.tprod (symPowerModel n).toRepresentation := by
  ext g : 1
  refine TensorProduct.ext' fun x y ↦ ?_
  change ContRepresentation.tprod (symPowerModel m) (symPowerModel n) g (x ⊗ₜ[ℂ] y) =
    symPowerModel m g x ⊗ₜ[ℂ] symPowerModel n g y
  simp

private noncomputable def tprodSymPowerModelEquiv (m n : ℕ) :
    ((symPower m).tprod (symPower n)).Equiv
      ((symPowerModel m).tprod (symPowerModel n)).toRepresentation :=
  Representation.Equiv.mk
    (TensorProduct.congr (weightEquiv m) (weightEquiv n))
    fun g ↦ TensorProduct.ext' fun x y ↦ by
      change TensorProduct.congr (weightEquiv m) (weightEquiv n)
          (symPower m g x ⊗ₜ[ℂ] symPower n g y) =
        ContRepresentation.tprod (symPowerModel m) (symPowerModel n) g
          (weightEquiv m x ⊗ₜ[ℂ] weightEquiv n y)
      simp

private noncomputable def contPiSymPowerModel {ι : Type*} (d : ι → ℕ) :
    ContRepresentation ℂ SU2 (∀ i, EuclideanSpace ℂ (Fin (d i + 1))) :=
  .ofMonoidHom
    { toFun g := ContinuousLinearMap.pi fun i ↦
        symPowerModel (d i) g ∘L ContinuousLinearMap.proj i
      map_one' := by ext x i; simp
      map_mul' g h := by ext x i; simp }

private theorem continuous_contPiSymPowerModel {ι : Type*} [Finite ι] (d : ι → ℕ) :
    Continuous (contPiSymPowerModel d) := by
  cases nonempty_fintype ι
  refine continuous_clm_apply.2 fun x ↦ continuous_pi fun i ↦ ?_
  exact (continuous_clm_apply.1 (continuous_symPowerModel (d i)) (x i)).congr fun g ↦ rfl

private noncomputable def directSumSymPowerModelEquivContPi {ι : Type*} [Fintype ι]
    (d : ι → ℕ) :
    (Representation.directSum fun i ↦ (symPowerModel (d i)).toRepresentation).Equiv
      (contPiSymPowerModel d).toRepresentation :=
  Representation.Equiv.mk
    (DirectSum.linearEquivFunOnFintype ℂ ι fun i ↦ EuclideanSpace ℂ (Fin (d i + 1)))
    fun g ↦ by
      apply LinearMap.ext
      intro x
      funext j
      have h := LinearMap.congr_fun
        (Representation.conj_directSum_linearEquivFunOnFintype
          (fun i ↦ (symPowerModel (d i)).toRepresentation) g)
        (DirectSum.linearEquivFunOnFintype ℂ ι (fun i ↦ EuclideanSpace ℂ (Fin (d i + 1))) x)
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h
      exact congrFun h j

/-- **Representation-level Clebsch–Gordan isomorphism for $\mathrm{SU}(2)$**: for all
$m, n \in \mathbb{N}$, the tensor product of symmetric powers decomposes as
$\mathrm{Sym}^m(\mathbb{C}^2) \otimes_{\mathbb{C}} \mathrm{Sym}^n(\mathbb{C}^2) \cong
\bigoplus_{k=0}^{\min(m, n)} \mathrm{Sym}^{m + n - 2k}(\mathbb{C}^2)$. -/
theorem nonempty_clebschGordanEquiv (m n : ℕ) :
    Nonempty (((symPower m).tprod (symPower n)).Equiv
      (Representation.directSum fun k : Fin (min m n + 1) ↦
        symPower (m + n - 2 * k.val))) := by
  let πL := (symPowerModel m).tprod (symPowerModel n)
  have hπL : Continuous πL :=
    ContRepresentation.continuous_tprod _ _ (continuous_symPowerModel m)
      (continuous_symPowerModel n)
  let d : Fin (min m n + 1) → ℕ := fun k ↦ m + n - 2 * k.val
  let πR := contPiSymPowerModel d
  have hπR : Continuous πR := continuous_contPiSymPowerModel d
  have hmid : Nonempty (πL.toRepresentation.Equiv πR.toRepresentation) := by
    refine (nonempty_equiv_iff_character_eq πL hπL πR hπR).mpr fun g ↦ ?_
    have hL : ContRepresentation.character πL hπL g =
        (symPower m).character g * (symPower n).character g := by
      refine (congrFun (ContRepresentation.coe_character πL hπL) g).trans ?_
      have ht : πL.toRepresentation.character g =
          ((symPowerModel m).toRepresentation.tprod
            (symPowerModel n).toRepresentation).character g := by
        rw [toRepresentation_tprod]
      rw [ht]
      let _ : AddCommGroup (EuclideanSpace ℂ (Fin (m + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :=
        TensorProduct.addCommGroup
      refine (congrFun (Representation.char_tensor
        (V := EuclideanSpace ℂ (Fin (m + 1))) (W := EuclideanSpace ℂ (Fin (n + 1)))
        (symPowerModel m).toRepresentation (symPowerModel n).toRepresentation) g).trans ?_
      rw [Pi.mul_apply, ← congrFun (Representation.char_iso (symPowerModelEquiv m)) g,
        ← congrFun (Representation.char_iso (symPowerModelEquiv n)) g]
    have hR : ContRepresentation.character πR hπR g =
        ∑ k ∈ range (min m n + 1), (symPower (m + n - 2 * k)).character g := by
      refine (congrFun (ContRepresentation.coe_character πR hπR) g).trans ?_
      rw [← congrFun (Representation.char_iso (directSumSymPowerModelEquivContPi d)) g,
        Representation.char_directSum]
      have hterm : ∑ i : Fin (min m n + 1), (symPowerModel (d i)).toRepresentation.character g =
          ∑ i : Fin (min m n + 1), (symPower (m + n - 2 * i.val)).character g :=
        sum_congr rfl fun i _ ↦
          (congrFun (Representation.char_iso (symPowerModelEquiv (d i))) g).symm
      rw [hterm,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (symPower (m + n - 2 * k)).character g)]
    rw [hL, hR, character_symPower_mul]
  obtain ⟨emid⟩ := hmid
  let _ (k : Fin (min m n + 1)) : AddCommGroup (Sym[ℂ]^(d k)(Fin 2 → ℂ)) := inferInstance
  let eR : πR.toRepresentation.Equiv
      (Representation.directSum fun k : Fin (min m n + 1) ↦ symPower (d k)) :=
    (directSumSymPowerModelEquivContPi d).symm.trans
      (directSumCongrEquiv fun k ↦ (symPowerModelEquiv (d k)).symm)
  exact ⟨(tprodSymPowerModelEquiv m n).trans (emid.trans eR)⟩

end ClebschGordanRepresentation

end SU2

end TauCeti
