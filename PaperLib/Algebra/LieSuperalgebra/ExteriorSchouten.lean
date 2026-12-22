module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.TransposedPoisson.SchoutenRinehart
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The Schouten–Nijenhuis Bracket and Exterior Lie Superalgebras

Given any Lie algebra `L` over an arbitrary commutative ring `R`, this module constructs and
characterizes the canonical Schouten–Nijenhuis bracket on the exterior algebra
`ExteriorAlgebra R L` under standard Lean axioms:

1. **Transport from the trivial-anchor Lie–Rinehart algebra**:
   `ExteriorAlgebra.trivialLieAlgEquiv` identifies `ExteriorAlgebra R L` with the exterior algebra
   of `LieRinehartAlgebra.Trivial R L`, transporting the Schouten–Rinehart bracket to the
   `R`-bilinear Schouten–Nijenhuis bracket `ExteriorAlgebra.schoutenBracket R L` together with
   generator evaluation rules on scalars and degree-`1` vectors.
2. **Gerstenhaber algebra, generator uniqueness, and shifted Lie superalgebra**:
   `ExteriorAlgebra.isGerstenhaberAlgebra_schoutenBracket` proves that
   `ExteriorAlgebra.schoutenBracket R L` equips `(ExteriorAlgebra R L, integerGrading R L)` with a
   Gerstenhaber algebra structure, `ExteriorAlgebra.eq_schoutenBracket` proves uniqueness among
   `R`-bilinear Gerstenhaber brackets extending the Lie bracket on `L`, and
   `ExteriorAlgebra.isGradedLieAlgebra_schoutenBracket` establishes the shifted degree-`0`
   `ℤ`-graded Lie superalgebra structure placing `⋀[R]^(i + 1) L` in degree `i`.
3. **Decomposable multivector wedge formulas and positive multivector grading**:
   `ExteriorAlgebra.schoutenBracket_ιMulti_ι` and
   `ExteriorAlgebra.schoutenBracket_ιMulti_mul_ιMulti` give the alternating Koszul expansion of the
   Schouten–Nijenhuis bracket on pure exterior products `ιMulti R (r + 1) X` and
   `ιMulti R (s + 1) Y`, while `ExteriorAlgebra.posGrading` and
   `ExteriorAlgebra.isGradedLieAlgebra_posGrading` construct the positive multivector Lie
   sub-superalgebra `⨁ j ≥ 1, ⋀[R]^j L`.
4. **Abelian vanishing characterization and non-abelian separation**:
   `ExteriorAlgebra.schoutenBracket_eq_zero_iff` proves that `schoutenBracket R L = 0` if and only
   if `L` is an abelian Lie algebra (`IsLieAbelian L`), illustrated by unconditional vanishing on
   `Derivation R R R` (`schoutenBracket_derivation_self_eq_zero`) and non-vanishing on the
   polynomial derivation Lie algebra `Derivation R (Polynomial R) (Polynomial R)` over any
   nontrivial commutative ring `R` (`schoutenBracket_derivation_polynomial_ne_zero`).

## Main declarations

- **Trivial-anchor identification and bracket**: `ExteriorAlgebra.trivialLieAlgEquiv`,
  `ExteriorAlgebra.trivialLieAlgEquiv_ι`, `ExteriorAlgebra.trivialLieAlgEquiv_symm_ι`,
  `ExteriorAlgebra.schoutenBracket`, `ExteriorAlgebra.schoutenBracket_def`,
  `ExteriorAlgebra.schoutenBracket_algebraMap_algebraMap`,
  `ExteriorAlgebra.schoutenBracket_ι_algebraMap`, `ExteriorAlgebra.schoutenBracket_algebraMap_ι`,
  `ExteriorAlgebra.schoutenBracket_ι_ι`, `ExteriorAlgebra.schoutenBracket_ι_self`.
- **Gerstenhaber structure, uniqueness, and superalgebra**:
  `ExteriorAlgebra.isGerstenhaberAlgebra_schoutenBracket`, `ExteriorAlgebra.eq_schoutenBracket`,
  `ExteriorAlgebra.isGradedLieAlgebra_schoutenBracket`.
- **Multivector formulas and positive grading**: `ExteriorAlgebra.schoutenBracket_ιMulti_ι`,
  `ExteriorAlgebra.schoutenBracket_ιMulti_mul_ιMulti`, `ExteriorAlgebra.posGrading`,
  `ExteriorAlgebra.posGrading_natCast`, `ExteriorAlgebra.posGrading_of_nonneg`,
  `ExteriorAlgebra.posGrading_of_neg`, `ExteriorAlgebra.isGradedLieAlgebra_posGrading`.
- **Abelian characterization and separation witnesses**:
  `ExteriorAlgebra.schoutenBracket_eq_zero_of_isLieAbelian`,
  `ExteriorAlgebra.schoutenBracket_eq_zero_iff`,
  `ExteriorAlgebra.schoutenBracket_derivation_self_eq_zero`,
  `ExteriorAlgebra.schoutenBracket_derivation_polynomial_ne_zero`.

## References

* Kentaro Mikami, Tadayoshi Mizutani, Hajime Sato, *Poisson-like cohomologies associated with
  some Lie superalgebras*, arXiv:2306.17409 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ExteriorAlgebra

section SchoutenBracket

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Canonical `R`-algebra isomorphism between `ExteriorAlgebra R L` and the exterior algebra of
the trivial-anchor Lie–Rinehart algebra `LieRinehartAlgebra.Trivial R L`. -/
def trivialLieAlgEquiv :
    ExteriorAlgebra R L ≃ₐ[R] ExteriorAlgebra R (LieRinehartAlgebra.Trivial R L) :=
  AlgEquiv.ofAlgHom
    (ExteriorAlgebra.lift R
      ⟨(ExteriorAlgebra.ι R).comp
          (LieRinehartAlgebra.Trivial.lieEquiv (R := R) (g := L)).toLinearMap,
        fun _ ↦ by simp⟩)
    (ExteriorAlgebra.lift R
      ⟨(ExteriorAlgebra.ι R).comp
          (LieRinehartAlgebra.Trivial.lieEquiv (R := R) (g := L)).symm.toLinearMap,
        fun _ ↦ by simp⟩)
    (by
      apply ExteriorAlgebra.hom_ext
      ext x
      simp)
    (by
      apply ExteriorAlgebra.hom_ext
      ext x
      simp)

/-- `trivialLieAlgEquiv` maps a degree-`1` generator `ι R x` to the corresponding generator of
`ExteriorAlgebra R (LieRinehartAlgebra.Trivial R L)`. -/
@[simp]
theorem trivialLieAlgEquiv_ι (x : L) :
    trivialLieAlgEquiv R L (ExteriorAlgebra.ι R x) =
      ExteriorAlgebra.ι R (LieRinehartAlgebra.Trivial.lieEquiv (R := R) x) := by
  simp [trivialLieAlgEquiv]

/-- The inverse of `trivialLieAlgEquiv` maps a degree-`1` generator `ι R y` back to `ι R` of the
underlying element in `L`. -/
@[simp]
theorem trivialLieAlgEquiv_symm_ι (y : LieRinehartAlgebra.Trivial R L) :
    (trivialLieAlgEquiv R L).symm (ExteriorAlgebra.ι R y) =
      ExteriorAlgebra.ι R ((LieRinehartAlgebra.Trivial.lieEquiv (R := R)).symm y) := by
  simp [trivialLieAlgEquiv]

private lemma trivialLieAlgEquiv_mem_integerGrading (p : ℤ) (u : ExteriorAlgebra R L)
    (hu : u ∈ TauCeti.ExteriorAlgebra.integerGrading R L p) :
    trivialLieAlgEquiv R L u ∈
      TauCeti.exteriorIntGradingR R R (LieRinehartAlgebra.Trivial R L) p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hu
    subst hu
    simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    clear hp
    induction n generalizing u with
    | zero =>
      rw [TauCeti.ExteriorAlgebra.integerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower,
        pow_zero, Submodule.mem_one] at hu
      obtain ⟨r, rfl⟩ := hu
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Submodule.smul_mem _ r (SetLike.one_mem_graded
        (TauCeti.exteriorIntGradingR R R (LieRinehartAlgebra.Trivial R L)))
    | succ n ih =>
      rw [TauCeti.ExteriorAlgebra.integerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower,
        pow_succ'] at hu
      rw [TauCeti.mem_exteriorIntGradingR_iff]
      refine Submodule.mul_induction_on
        (C := fun u ↦ trivialLieAlgEquiv R L u ∈
          TauCeti.ExteriorAlgebra.integerGrading R (LieRinehartAlgebra.Trivial R L)
            ((n + 1 : ℕ) : ℤ))
        hu (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      obtain ⟨v, rfl⟩ := hx
      rw [map_mul, trivialLieAlgEquiv_ι]
      have h1 : ExteriorAlgebra.ι R (LieRinehartAlgebra.Trivial.lieEquiv (R := R) v) ∈
          TauCeti.ExteriorAlgebra.integerGrading R (LieRinehartAlgebra.Trivial R L) 1 :=
        TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one _
      have hy' : y ∈ TauCeti.ExteriorAlgebra.integerGrading R L (n : ℤ) := by
        rw [TauCeti.ExteriorAlgebra.integerGrading_natCast]
        exact hy
      have h2 : trivialLieAlgEquiv R L y ∈
          TauCeti.ExteriorAlgebra.integerGrading R (LieRinehartAlgebra.Trivial R L) (n : ℤ) :=
        TauCeti.mem_exteriorIntGradingR_iff.mp (ih y hy')
      have hm := SetLike.mul_mem_graded h1 h2
      rwa [show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at hm

private lemma trivialLieAlgEquiv_symm_mem_integerGrading (p : ℤ)
    (v : ExteriorAlgebra R (LieRinehartAlgebra.Trivial R L))
    (hv : v ∈ TauCeti.exteriorIntGradingR R R (LieRinehartAlgebra.Trivial R L) p) :
    (trivialLieAlgEquiv R L).symm v ∈ TauCeti.ExteriorAlgebra.integerGrading R L p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.exteriorIntGradingR_of_neg hp, Submodule.mem_bot] at hv
    subst hv
    simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    clear hp
    induction n generalizing v with
    | zero =>
      rw [TauCeti.mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_natCast,
        _root_.ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at hv
      obtain ⟨r, rfl⟩ := hv
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Submodule.smul_mem _ r
        (SetLike.one_mem_graded (TauCeti.ExteriorAlgebra.integerGrading R L))
    | succ n ih =>
      rw [TauCeti.mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_natCast,
        _root_.ExteriorAlgebra.exteriorPower, pow_succ'] at hv
      refine Submodule.mul_induction_on
        (C := fun v ↦ (trivialLieAlgEquiv R L).symm v ∈
          TauCeti.ExteriorAlgebra.integerGrading R L ((n + 1 : ℕ) : ℤ))
        hv (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      obtain ⟨w, rfl⟩ := hx
      rw [map_mul, trivialLieAlgEquiv_symm_ι]
      have h1 : ExteriorAlgebra.ι R ((LieRinehartAlgebra.Trivial.lieEquiv (R := R)).symm w) ∈
          TauCeti.ExteriorAlgebra.integerGrading R L 1 :=
        TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one _
      have hy' : y ∈ TauCeti.exteriorIntGradingR R R (LieRinehartAlgebra.Trivial R L) (n : ℤ) := by
        rw [TauCeti.mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_natCast]
        exact hy
      have h2 := ih y hy'
      have hm := SetLike.mul_mem_graded h1 h2
      rwa [show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at hm

private noncomputable def transportGerstenhaberBracket
    (B : ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L) :
    ExteriorAlgebra R (LieRinehartAlgebra.Trivial R L) →ₗ[R]
      ExteriorAlgebra R (LieRinehartAlgebra.Trivial R L) →ₗ[R]
        ExteriorAlgebra R (LieRinehartAlgebra.Trivial R L) :=
  LinearMap.mk₂ R
    (fun u v ↦
      trivialLieAlgEquiv R L
        (B ((trivialLieAlgEquiv R L).symm u) ((trivialLieAlgEquiv R L).symm v)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

/-- The **Schouten–Nijenhuis Gerstenhaber bracket** on `ExteriorAlgebra R L` for a Lie `R`-algebra
`L` over an arbitrary commutative ring `R`. -/
noncomputable def schoutenBracket :
    ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L :=
  LinearMap.mk₂ R
    (fun u v : ExteriorAlgebra R L ↦
      (trivialLieAlgEquiv R L).symm
        (LieRinehartAlgebra.schoutenRinehartBracket R R (LieRinehartAlgebra.Trivial R L)
          (trivialLieAlgEquiv R L u) (trivialLieAlgEquiv R L v)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

/-- Evaluation of `ExteriorAlgebra.schoutenBracket` via transport along `trivialLieAlgEquiv`. -/
theorem schoutenBracket_def (u v : ExteriorAlgebra R L) :
    schoutenBracket R L u v =
      (trivialLieAlgEquiv R L).symm
        (LieRinehartAlgebra.schoutenRinehartBracket R R (LieRinehartAlgebra.Trivial R L)
          (trivialLieAlgEquiv R L u) (trivialLieAlgEquiv R L v)) := by
  rfl

/-- The Schouten–Nijenhuis bracket vanishes on pairs of degree-`0` scalars. -/
@[simp, grind =]
theorem schoutenBracket_algebraMap_algebraMap (a b : R) :
    schoutenBracket R L (algebraMap R (ExteriorAlgebra R L) a)
      (algebraMap R (ExteriorAlgebra R L) b) = 0 := by
  simp only [schoutenBracket_def, AlgEquiv.commutes,
    LieRinehartAlgebra.schoutenRinehartBracket_algebraMap_algebraMap, map_zero]

/-- The Schouten–Nijenhuis bracket of a degree-`1` vector with a scalar vanishes. -/
@[simp, grind =]
theorem schoutenBracket_ι_algebraMap (x : L) (a : R) :
    schoutenBracket R L (ExteriorAlgebra.ι R x) (algebraMap R (ExteriorAlgebra R L) a) = 0 := by
  simp only [schoutenBracket_def, trivialLieAlgEquiv_ι, AlgEquiv.commutes,
    LieRinehartAlgebra.schoutenRinehartBracket_ι_algebraMap]
  change (algebraMap R (ExteriorAlgebra R L)) 0 = 0
  exact map_zero _

/-- The Schouten–Nijenhuis bracket of a scalar with a degree-`1` vector vanishes. -/
@[simp, grind =]
theorem schoutenBracket_algebraMap_ι (a : R) (x : L) :
    schoutenBracket R L (algebraMap R (ExteriorAlgebra R L) a) (ExteriorAlgebra.ι R x) = 0 := by
  simp only [schoutenBracket_def, AlgEquiv.commutes, trivialLieAlgEquiv_ι,
    LieRinehartAlgebra.schoutenRinehartBracket_algebraMap_ι, map_neg]
  change -(algebraMap R (ExteriorAlgebra R L)) 0 = 0
  rw [map_zero, neg_zero]

/-- On degree-`1` generators, the Schouten–Nijenhuis bracket reproduces the Lie bracket of `L`. -/
@[simp, grind =]
theorem schoutenBracket_ι_ι (x y : L) :
    schoutenBracket R L (ExteriorAlgebra.ι R x) (ExteriorAlgebra.ι R y) =
      ExteriorAlgebra.ι R ⁅x, y⁆ := by
  simp only [schoutenBracket_def, trivialLieAlgEquiv_ι,
    LieRinehartAlgebra.schoutenRinehartBracket_ι_ι, trivialLieAlgEquiv_symm_ι]
  rfl

/-- Self-bracket vanishing of degree-`1` generators in every characteristic. -/
@[grind =]
theorem schoutenBracket_ι_self (x : L) :
    schoutenBracket R L (ExteriorAlgebra.ι R x) (ExteriorAlgebra.ι R x) = 0 := by
  rw [schoutenBracket_ι_ι, lie_self, map_zero]

/-- **Schouten–Nijenhuis Gerstenhaber algebra**: `ExteriorAlgebra.schoutenBracket R L` equips
`(ExteriorAlgebra R L, TauCeti.ExteriorAlgebra.integerGrading R L)` with a Gerstenhaber algebra
structure. -/
theorem isGerstenhaberAlgebra_schoutenBracket :
    TauCeti.IsGerstenhaberAlgebra (TauCeti.ExteriorAlgebra.integerGrading R L)
      (schoutenBracket R L) := by
  have hG := LieRinehartAlgebra.isGerstenhaberAlgebra_schoutenRinehartBracket
    R R (LieRinehartAlgebra.Trivial R L)
  refine TauCeti.isGerstenhaberAlgebra_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p q u v hu hv
    rw [schoutenBracket_def]
    exact trivialLieAlgEquiv_symm_mem_integerGrading R L _ _
      (hG.bracket_mem (trivialLieAlgEquiv_mem_integerGrading R L p u hu)
        (trivialLieAlgEquiv_mem_integerGrading R L q v hv))
  · intro p q u v hu hv
    have hs := hG.skew (trivialLieAlgEquiv_mem_integerGrading R L p u hu)
      (trivialLieAlgEquiv_mem_integerGrading R L q v hv)
    rw [schoutenBracket_def, schoutenBracket_def, hs, map_neg]
    congr 1
    rcases Int.units_eq_one_or ((p + -1) * (q + -1)).negOnePow with h | h <;> simp [h]
  · intro p q r u v w hu hv hw
    have hj := hG.jacobi (trivialLieAlgEquiv_mem_integerGrading R L p u hu)
      (trivialLieAlgEquiv_mem_integerGrading R L q v hv)
      (trivialLieAlgEquiv_mem_integerGrading R L r w hw)
    simp only [schoutenBracket_def, AlgEquiv.apply_symm_apply] at hj ⊢
    rw [hj, map_add]
    congr 1
    rcases Int.units_eq_one_or ((p + -1) * (q + -1)).negOnePow with h | h <;> simp [h]
  · intro p q u v w hu hv
    have hl := hG.leibniz_right (trivialLieAlgEquiv R L w)
      (trivialLieAlgEquiv_mem_integerGrading R L p u hu)
      (trivialLieAlgEquiv_mem_integerGrading R L q v hv)
    simp only [schoutenBracket_def] at hl ⊢
    rw [map_mul, hl, map_add, map_mul, AlgEquiv.symm_apply_apply]
    congr 1
    simp [show (p + -1 : ℤ) = p - 1 by ring]

private lemma isGerstenhaberAlgebra_transportGerstenhaberBracket
    {B : ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L}
    (hB : TauCeti.IsGerstenhaberAlgebra (TauCeti.ExteriorAlgebra.integerGrading R L) B) :
    TauCeti.IsGerstenhaberAlgebra
      (TauCeti.exteriorIntGradingR R R (LieRinehartAlgebra.Trivial R L))
      (transportGerstenhaberBracket R L B) := by
  refine TauCeti.isGerstenhaberAlgebra_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p q u v hu hv
    exact trivialLieAlgEquiv_mem_integerGrading R L _ _
      (hB.bracket_mem (trivialLieAlgEquiv_symm_mem_integerGrading R L p u hu)
        (trivialLieAlgEquiv_symm_mem_integerGrading R L q v hv))
  · intro p q u v hu hv
    have hs := hB.skew (trivialLieAlgEquiv_symm_mem_integerGrading R L p u hu)
      (trivialLieAlgEquiv_symm_mem_integerGrading R L q v hv)
    simp only [transportGerstenhaberBracket, LinearMap.mk₂_apply]
    rw [hs, map_neg]
    congr 1
    rcases Int.units_eq_one_or ((p + -1) * (q + -1)).negOnePow with h | h <;> simp [h]
  · intro p q r u v w hu hv hw
    have hj := hB.jacobi (trivialLieAlgEquiv_symm_mem_integerGrading R L p u hu)
      (trivialLieAlgEquiv_symm_mem_integerGrading R L q v hv)
      (trivialLieAlgEquiv_symm_mem_integerGrading R L r w hw)
    simp only [transportGerstenhaberBracket, LinearMap.mk₂_apply, AlgEquiv.symm_apply_apply]
    rw [hj, map_add]
    congr 1
    rcases Int.units_eq_one_or ((p + -1) * (q + -1)).negOnePow with h | h <;> simp [h]
  · intro p q u v w hu hv
    have hl := hB.leibniz_right ((trivialLieAlgEquiv R L).symm w)
      (trivialLieAlgEquiv_symm_mem_integerGrading R L p u hu)
      (trivialLieAlgEquiv_symm_mem_integerGrading R L q v hv)
    simp only [transportGerstenhaberBracket, LinearMap.mk₂_apply]
    rw [map_mul, hl, map_add, map_mul, AlgEquiv.apply_symm_apply]
    congr 1
    simp [show (p + -1 : ℤ) = p - 1 by ring]

variable {R L} in
/-- **Uniqueness of the Schouten–Nijenhuis bracket**: any `R`-bilinear Gerstenhaber bracket `B` on
`(ExteriorAlgebra R L, integerGrading R L)` satisfying `B (ι R x) (ι R y) = ι R ⁅x, y⁆` on
degree-`1` generators coincides with `schoutenBracket R L`. -/
theorem eq_schoutenBracket
    {B : ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L}
    (hB : TauCeti.IsGerstenhaberAlgebra (TauCeti.ExteriorAlgebra.integerGrading R L) B)
    (hLL : ∀ x y : L,
      B (ExteriorAlgebra.ι R x) (ExteriorAlgebra.ι R y) = ExteriorAlgebra.ι R ⁅x, y⁆) :
    B = schoutenBracket R L := by
  have hB1 : ∀ y : L, B (ExteriorAlgebra.ι R y) 1 = 0 := fun y ↦ by
    have hy : ExteriorAlgebra.ι R y ∈ TauCeti.ExteriorAlgebra.integerGrading R L 1 :=
      TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one y
    have h1 : (1 : ExteriorAlgebra R L) ∈ TauCeti.ExteriorAlgebra.integerGrading R L 0 :=
      SetLike.one_mem_graded (TauCeti.ExteriorAlgebra.integerGrading R L)
    have hl := hB.leibniz_right 1 hy h1
    simp only [mul_one, one_mul, add_neg_cancel, zero_mul, Int.negOnePow_zero, one_smul] at hl
    have h0 : B (ExteriorAlgebra.ι R y) 1 + B (ExteriorAlgebra.ι R y) 1 =
        B (ExteriorAlgebra.ι R y) 1 + 0 := by
      rw [← hl, add_zero]
    exact add_left_cancel h0
  have htr : transportGerstenhaberBracket R L B =
      LieRinehartAlgebra.schoutenRinehartBracket R R (LieRinehartAlgebra.Trivial R L) := by
    refine LieRinehartAlgebra.eq_schoutenRinehartBracket
      (isGerstenhaberAlgebra_transportGerstenhaberBracket R L hB) (fun x a ↦ ?_) (fun x y ↦ ?_)
    · simp only [transportGerstenhaberBracket, LinearMap.mk₂_apply, trivialLieAlgEquiv_symm_ι,
        AlgEquiv.commutes]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hB1, smul_zero, map_zero]
      have hxa : ⁅x, a⁆ = (0 : R) := rfl
      rw [hxa, map_zero]
    · simp only [transportGerstenhaberBracket, LinearMap.mk₂_apply, trivialLieAlgEquiv_symm_ι,
        hLL, trivialLieAlgEquiv_ι]
      rfl
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [schoutenBracket_def, ← htr]
  simp [transportGerstenhaberBracket]

private lemma isGradedLieAlgebra_shift_one {M : Type*} [AddCommGroup M] [Module R M]
    {𝒜 : ℤ → Submodule R M} {bracket : M →ₗ[R] M →ₗ[R] M}
    (h : TauCeti.IsGradedLieAlgebra 𝒜 (-1) bracket) :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ 𝒜 (i + 1)) 0 bracket where
  bracket_mem {p q X Y} hX hY := by
    have hm := h.bracket_mem hX hY
    rwa [show p + 1 + (q + 1) + -1 = p + q + 0 + 1 by ring] at hm
  skew {p q X Y} hX hY := by
    have hs := h.skew hX hY
    simpa only [add_neg_cancel_right, add_zero] using hs
  jacobi {p q r X Y Z} hX hY hZ := by
    have hj := h.jacobi hX hY hZ
    simpa only [add_neg_cancel_right, add_zero] using hj

/-- **Schouten–Nijenhuis Lie superalgebra**: shifting `TauCeti.ExteriorAlgebra.integerGrading R L`
by `+1` (so `⋀[R]^(i + 1) L` sits in superalgebra degree `i`) makes
`ExteriorAlgebra.schoutenBracket R L` a degree-`0` `ℤ`-graded Lie superalgebra. -/
theorem isGradedLieAlgebra_schoutenBracket :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R L (i + 1)) 0
      (schoutenBracket R L) :=
  isGradedLieAlgebra_shift_one R (isGerstenhaberAlgebra_schoutenBracket R L).toIsGradedLieAlgebra

private lemma ιMulti_mem_exteriorPower (r : ℕ) (X : Fin r → L) :
    ιMulti R r X ∈ ⋀[R]^r L :=
  ExteriorAlgebra.ιMulti_range R r ⟨X, rfl⟩

private lemma ι_mul_ιMulti_succAbove {m : ℕ} (X : Fin (m + 2) → L) (i : Fin (m + 1)) :
    ExteriorAlgebra.ι R (X 0) * ιMulti R m (Matrix.vecTail X ∘ i.succAbove) =
      ιMulti R (m + 1) (X ∘ i.succ.succAbove) := by
  rw [ιMulti_succ_apply]
  refine congrArg₂ (· * ·) (congrArg (ExteriorAlgebra.ι R) ?_) (congrArg (ιMulti R m) ?_)
  · simp [Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)]
  · ext k
    simp [Matrix.vecTail, Fin.succ_succAbove_succ]

private lemma neg_one_pow_two_mul {B : Type*} [Ring B] (k : ℕ) :
    (-1 : B) ^ (2 * k) = 1 := by
  rw [pow_mul]
  norm_num

variable {R L}

/-- **Multivector–vector Schouten–Nijenhuis formula**: for `X : Fin (r + 1) → L` and `y : L`, the
bracket of the decomposable `(r + 1)`-vector `ιMulti R (r + 1) X` with `ι R y` expands as the
alternating sum `∑ i : Fin (r + 1), (-1)^i • (ι R ⁅X i, y⁆ * ιMulti R r (X ∘ i.succAbove))`. -/
theorem schoutenBracket_ιMulti_ι {r : ℕ} (X : Fin (r + 1) → L) (y : L) :
    schoutenBracket R L (ιMulti R (r + 1) X) (ExteriorAlgebra.ι R y) =
      ∑ i : Fin (r + 1), (-1 : R) ^ (i : ℕ) •
        (ExteriorAlgebra.ι R ⁅X i, y⁆ * ιMulti R r (X ∘ i.succAbove)) := by
  induction r with
  | zero =>
    simp [ιMulti_succ_apply]
  | succ r ih =>
    have hG := isGerstenhaberAlgebra_schoutenBracket R L
    have hu : ιMulti R (r + 1 + 1) X ∈
        TauCeti.ExteriorAlgebra.integerGrading R L ((r + 1 + 1 : ℕ) : ℤ) := by
      rw [TauCeti.ExteriorAlgebra.integerGrading_natCast]
      exact ιMulti_mem_exteriorPower R L (r + 1 + 1) X
    have hy : ExteriorAlgebra.ι R y ∈ TauCeti.ExteriorAlgebra.integerGrading R L 1 :=
      TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one y
    have hskew := hG.skew hy hu
    simp only [add_neg_cancel, zero_mul, Int.negOnePow_zero, one_smul] at hskew
    rw [hskew, ιMulti_succ_apply]
    have hX0 : ExteriorAlgebra.ι R (X 0) ∈ TauCeti.ExteriorAlgebra.integerGrading R L 1 :=
      TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (X 0)
    have hleib := hG.leibniz_right (ιMulti R (r + 1) (Matrix.vecTail X)) hy hX0
    simp only [add_neg_cancel, zero_mul, Int.negOnePow_zero, one_smul, schoutenBracket_ι_ι] at hleib
    rw [hleib, neg_add, ← neg_mul, ← map_neg (ExteriorAlgebra.ι R)]
    simp only [lie_skew]
    have htail : ιMulti R (r + 1) (Matrix.vecTail X) ∈
        TauCeti.ExteriorAlgebra.integerGrading R L ((r + 1 : ℕ) : ℤ) := by
      rw [TauCeti.ExteriorAlgebra.integerGrading_natCast]
      exact ιMulti_mem_exteriorPower R L (r + 1) (Matrix.vecTail X)
    have hskew2 := hG.skew htail hy
    simp only [add_neg_cancel, mul_zero, Int.negOnePow_zero, one_smul] at hskew2
    rw [hskew2, mul_neg, neg_neg, ih (Matrix.vecTail X), Finset.mul_sum]
    symm
    rw [Fin.sum_univ_succ]
    symm
    congr 1
    · simp [Matrix.vecTail]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc]
      have hcomm : ExteriorAlgebra.ι R (X 0) * ExteriorAlgebra.ι R ⁅Matrix.vecTail X i, y⁆ =
          -(ExteriorAlgebra.ι R ⁅Matrix.vecTail X i, y⁆ *
            ExteriorAlgebra.ι R (X 0)) :=
        eq_neg_of_add_eq_zero_left
          (ExteriorAlgebra.ι_add_mul_swap (X 0) ⁅Matrix.vecTail X i, y⁆)
      rw [hcomm, neg_mul, mul_assoc, ι_mul_ιMulti_succAbove R L X i, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul, smul_neg]
      rfl

/-- **Decomposable multivector wedge expansion**: for any `r, s : ℕ` and families
`X : Fin (r + 1) → L`, `Y : Fin (s + 1) → L`, the Schouten–Nijenhuis bracket of `ιMulti R (r + 1) X`
and `ιMulti R (s + 1) Y` expands as the double alternating sum over all deleted index pairs
`(i, j)`. -/
theorem schoutenBracket_ιMulti_mul_ιMulti {r s : ℕ} (X : Fin (r + 1) → L) (Y : Fin (s + 1) → L) :
    schoutenBracket R L (ιMulti R (r + 1) X) (ιMulti R (s + 1) Y) =
      ∑ j : Fin (s + 1), ∑ i : Fin (r + 1), (-1 : R) ^ ((i : ℕ) + (j : ℕ)) •
        (ExteriorAlgebra.ι R ⁅X i, Y j⁆ *
          ιMulti R r (X ∘ i.succAbove) *
          ιMulti R s (Y ∘ j.succAbove)) := by
  induction s with
  | zero =>
    have hY : ιMulti R (0 + 1) Y = ExteriorAlgebra.ι R (Y 0) := by
      simp [ιMulti_succ_apply]
    rw [hY, schoutenBracket_ιMulti_ι]
    simp
  | succ s ih =>
    have hG := isGerstenhaberAlgebra_schoutenBracket R L
    have hu : ιMulti R (r + 1) X ∈
        TauCeti.ExteriorAlgebra.integerGrading R L ((r + 1 : ℕ) : ℤ) := by
      rw [TauCeti.ExteriorAlgebra.integerGrading_natCast]
      exact ιMulti_mem_exteriorPower R L (r + 1) X
    have hY0 : ExteriorAlgebra.ι R (Y 0) ∈ TauCeti.ExteriorAlgebra.integerGrading R L 1 :=
      TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (Y 0)
    nth_rw 2 [ιMulti_succ_apply]
    rw [hG.leibniz_right (ιMulti R (s + 1) (Matrix.vecTail Y)) hu hY0,
      schoutenBracket_ιMulti_ι, Finset.sum_mul]
    symm
    rw [Fin.sum_univ_succ]
    symm
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc]
      simp only [Fin.val_zero, add_zero]
      rfl
    · rw [ih (Matrix.vecTail Y), Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc _ _ (ιMulti R s (Matrix.vecTail Y ∘ j.succAbove))]
      have hcomm : ExteriorAlgebra.ι R (Y 0) *
          (ExteriorAlgebra.ι R ⁅X i, Matrix.vecTail Y j⁆ * ιMulti R r (X ∘ i.succAbove)) =
          (-1 : R) ^ (1 * (r + 1)) •
            ((ExteriorAlgebra.ι R ⁅X i, Matrix.vecTail Y j⁆ * ιMulti R r (X ∘ i.succAbove)) *
              ExteriorAlgebra.ι R (Y 0)) := by
        have h1 : ExteriorAlgebra.ι R (Y 0) * ExteriorAlgebra.ι R ⁅X i, Matrix.vecTail Y j⁆ =
            -(ExteriorAlgebra.ι R ⁅X i, Matrix.vecTail Y j⁆ * ExteriorAlgebra.ι R (Y 0)) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
        rw [← mul_assoc, h1, neg_mul, mul_assoc,
          ExteriorAlgebra.ι_mul_ιMulti_anticomm R (Y 0) (X ∘ i.succAbove), Units.smul_def,
          ← Int.cast_smul_eq_zsmul R, mul_smul_comm, ← neg_smul, ← mul_assoc]
        congr 1
        simp [one_mul, pow_succ]
      rw [hcomm, smul_mul_assoc, mul_assoc _ (ExteriorAlgebra.ι R (Y 0)),
        ι_mul_ιMulti_succAbove R L Y j, smul_smul, Units.smul_def,
        ← Int.cast_smul_eq_zsmul R, smul_smul]
      have hsign : ((((((r + 1 : ℕ) : ℤ) + -1) * 1).negOnePow : ℤ) : R) *
          ((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (-1 : R) ^ (1 * (r + 1))) =
          (-1 : R) ^ ((i : ℕ) + (j.succ : ℕ)) := by
        have hp : ((((((r + 1 : ℕ) : ℤ) + -1) * 1).negOnePow : ℤ) : R) *
            (-1 : R) ^ (1 * (r + 1)) = -1 := by
          rw [show (((r + 1 : ℕ) : ℤ) + -1) * 1 = (r : ℤ) by push_cast; ring,
            Int.negOnePow_def, zpow_natCast]
          push_cast
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [one_mul, ← two_mul k, pow_succ, neg_one_pow_two_mul, one_mul, mul_neg_one]
          · rw [one_mul, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, neg_one_pow_two_mul, mul_one,
              pow_succ, neg_one_pow_two_mul, one_mul]
        calc
          ((((((r + 1 : ℕ) : ℤ) + -1) * 1).negOnePow : ℤ) : R) *
              ((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (-1 : R) ^ (1 * (r + 1)))
            = ((((((r + 1 : ℕ) : ℤ) + -1) * 1).negOnePow : ℤ) : R) *
                (-1 : R) ^ (1 * (r + 1)) * (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by ring
          _ = -1 * (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by rw [hp]
          _ = (-1 : R) ^ ((i : ℕ) + (j.succ : ℕ)) := by
              rw [Fin.val_succ, ← add_assoc, pow_succ]; ring
      rw [hsign]
      rfl

variable (R L) in
/-- The positive multivector grading `⨁ j ≥ 1, ⋀[R]^j L`, placing `⋀[R]^(i + 1) L` in
superalgebra degree `i ≥ 0` and `⊥` in negative degrees `i < 0`. -/
def posGrading : ℤ → Submodule R (ExteriorAlgebra R L)
  | Int.ofNat i => TauCeti.ExteriorAlgebra.integerGrading R L (i + 1)
  | Int.negSucc _ => ⊥

/-- In nonnegative natural degrees `i : ℕ`, `posGrading R L i` is `integerGrading R L (i + 1)`. -/
@[simp, grind =]
theorem posGrading_natCast (i : ℕ) :
    posGrading R L i = TauCeti.ExteriorAlgebra.integerGrading R L (i + 1) := by
  rfl

/-- For any nonnegative integer `i ≥ 0`, `posGrading R L i` equals `integerGrading R L (i + 1)`. -/
theorem posGrading_of_nonneg {i : ℤ} (hi : 0 ≤ i) :
    posGrading R L i = TauCeti.ExteriorAlgebra.integerGrading R L (i + 1) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rfl

/-- In negative degrees `i < 0`, `posGrading R L i` vanishes. -/
@[simp, grind =]
theorem posGrading_of_neg {i : ℤ} (hi : i < 0) : posGrading R L i = ⊥ := by
  cases i with
  | ofNat n => exact absurd hi (Int.natCast_nonneg n).not_gt
  | negSucc _ => rfl

variable (R L) in
/-- The positive multivector grading `posGrading R L` is closed under `schoutenBracket R L` and
forms a `ℤ`-graded Lie superalgebra of degree `0`. -/
theorem isGradedLieAlgebra_posGrading :
    TauCeti.IsGradedLieAlgebra (posGrading R L) 0 (schoutenBracket R L) := by
  have hS := isGradedLieAlgebra_schoutenBracket R L
  have hle : ∀ i : ℤ, posGrading R L i ≤ TauCeti.ExteriorAlgebra.integerGrading R L (i + 1) := by
    intro i
    cases i with
    | ofNat n => exact le_rfl
    | negSucc n => exact bot_le
  refine
    { bracket_mem := fun {p q u v} hu hv ↦ ?_
      skew := fun {p q u v} hu hv ↦ hS.skew (hle p hu) (hle q hv)
      jacobi := fun {p q r u v w} hu hv hw ↦ hS.jacobi (hle p hu) (hle q hv) (hle r hw) }
  have hm := hS.bracket_mem (hle p hu) (hle q hv)
  cases p with
  | ofNat a =>
    cases q with
    | ofNat b =>
      change schoutenBracket R L u v ∈ posGrading R L ((a + b : ℕ) : ℤ)
      rw [posGrading_natCast]
      simpa only [Int.ofNat_eq_natCast, Nat.cast_add, add_assoc, add_zero] using hm
    | negSucc b =>
      rw [posGrading_of_neg (Int.negSucc_lt_zero b), Submodule.mem_bot] at hv
      simp [hv]
  | negSucc a =>
    rw [posGrading_of_neg (Int.negSucc_lt_zero a), Submodule.mem_bot] at hu
    simp [hu]

end SchoutenBracket

section AbelianAndSharpness

/-- For an abelian Lie `R`-algebra `L`, the Schouten–Nijenhuis bracket on `ExteriorAlgebra R L`
vanishes identically. -/
@[simp, grind =]
theorem schoutenBracket_eq_zero_of_isLieAbelian (R L : Type*) [CommRing R] [LieRing L]
    [IsLieAbelian L] [LieAlgebra R L] :
    schoutenBracket R L = 0 := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  simp [schoutenBracket_def, LieRinehartAlgebra.schoutenRinehartBracket_trivial_eq_zero]

/-- **Abelian vanishing criterion**: the Schouten–Nijenhuis bracket on `ExteriorAlgebra R L`
vanishes identically if and only if `L` is an abelian Lie algebra. -/
theorem schoutenBracket_eq_zero_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    schoutenBracket R L = 0 ↔ IsLieAbelian L := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ schoutenBracket_eq_zero_of_isLieAbelian R L⟩
  have hxy := LinearMap.congr_fun
    (LinearMap.congr_fun h (ExteriorAlgebra.ι R x)) (ExteriorAlgebra.ι R y)
  rw [schoutenBracket_ι_ι, LinearMap.zero_apply, LinearMap.zero_apply] at hxy
  exact (ExteriorAlgebra.ι_eq_zero_iff _).mp hxy

/-- On the trivial self-derivation Lie algebra `Derivation R R R`, the Schouten–Nijenhuis bracket
vanishes unconditionally for every commutative ring `R`. -/
theorem schoutenBracket_derivation_self_eq_zero (R : Type*) [CommRing R] :
    schoutenBracket R (Derivation R R R) = 0 := by
  rw [schoutenBracket_eq_zero_iff]
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  ext r
  have h1 : d₂ r = 0 := d₂.map_algebraMap r
  have h2 : d₁ r = 0 := d₁.map_algebraMap r
  simp [Derivation.commutator_apply, h1, h2]

/-- **Non-abelian separation witness**: over any nontrivial commutative ring `R`, the polynomial
derivation Lie algebra `Derivation R (Polynomial R) (Polynomial R)` (containing the affine
subalgebra spanned by `∂/∂X` and `X ∂/∂X`) has nonzero Schouten–Nijenhuis bracket on its exterior
algebra. -/
theorem schoutenBracket_derivation_polynomial_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    schoutenBracket R (Derivation R (Polynomial R) (Polynomial R)) ≠ 0 := by
  rw [Ne, schoutenBracket_eq_zero_iff]
  intro hAb
  let d₁ : Derivation R (Polynomial R) (Polynomial R) := Polynomial.derivative'
  let d₂ : Derivation R (Polynomial R) (Polynomial R) :=
    (Polynomial.X : Polynomial R) • Polynomial.derivative'
  have hcomm : ⁅d₁, d₂⁆ = 0 := trivial_lie_zero _ _ d₁ d₂
  have heval : (⁅d₁, d₂⁆ : Derivation R (Polynomial R) (Polynomial R)) Polynomial.X = 0 := by
    rw [hcomm]; rfl
  simp only [d₁, d₂, Derivation.commutator_apply, smul_apply,
    Polynomial.derivative'_apply, smul_eq_mul, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_one, mul_zero, sub_zero] at heval
  exact one_ne_zero heval

end AbelianAndSharpness

end ExteriorAlgebra
