module

public import PaperLib.Algebra.LieRinehartAlgebra.Bott
public import PaperLib.Algebra.TransposedPoisson.Graded

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior Atiyah Derivations, Degree-Zero/One Projections, and Non-Positive Transposed Rigidity

This module develops the exterior-algebra lifting of Atiyah derivations and the classification of
degree-`≤ 0` graded transposed Poisson brackets on exterior algebras `ExteriorAlgebra A E` over an
`R`-algebra `A`, for arbitrary commutative rings `R` and `A` and `(R, A)`-modules `E`:

1. **`R`-restricted integer grading on `ExteriorAlgebra A E`**:
   `TauCeti.exteriorIntGradingR R A E`, obtained by restricting scalars from
   `TauCeti.ExteriorAlgebra.integerGrading A E` to `R`, inheriting `GradedAlgebra` and
   `IsGradedCommutative`, together with membership and boundary lemmas.
2. **Degree-`0` and degree-`1` projections and the exterior annihilator**:
   `ExteriorAlgebra.degreeOneProj A E` (`ExteriorAlgebra.ιInv`), unconditional injectivity
   `ExteriorAlgebra.ι_injective`, degree-`0` and degree-`1` reconstruction lemmas, homogeneous
   induction `ExteriorAlgebra.hom_induction`, the exterior annihilator submodule
   `ExteriorAlgebra.exteriorAnnihilator A L`, the exterior nondegeneracy predicate
   `ExteriorAlgebra.IsExteriorlyNondegenerate A L`, field criteria, and `[Nontrivial R]` witnesses.
3. **Exterior Atiyah derivation equivalence and degree-`≤ 0` transposed Poisson classification**:
   `AtiyahDerivation.toExteriorDerivation` lifting `D : AtiyahDerivation R A E` to a degree-`0`
   `R`-linear graded derivation on `ExteriorAlgebra A E` via a square-zero derivation algebra,
   `A`-linearity and Lie-bracket preservation, the `R`-linear isomorphism
   `AtiyahDerivation.exteriorGradedDerivationEquiv`, negative-degree transposed vanishing
   `TauCeti.isGradedTransposedPoisson_exterior_iff_eq_zero_of_neg`, the degree-`0` transposed
   Poisson isomorphism `AtiyahDerivation.exteriorDegreeZeroTransposedEquiv`, and a `[Nontrivial R]`
   positive witness.

## Main declarations

- `TauCeti.exteriorIntGradingR`, `TauCeti.instGradedAlgebraExteriorIntGradingR`,
  `TauCeti.mem_exteriorIntGradingR_iff`, `TauCeti.exteriorIntGradingR_of_neg`,
  `TauCeti.algebraMap_mem_exteriorIntGradingR_zero`, `TauCeti.ι_mem_exteriorIntGradingR_one`,
  `TauCeti.instIsGradedCommutativeExteriorIntGradingR`.
- `ExteriorAlgebra.degreeOneProj`, `ExteriorAlgebra.degreeOneProj_def`,
  `ExteriorAlgebra.degreeOneProj_algebraMap`, `ExteriorAlgebra.degreeOneProj_ι`,
  `ExteriorAlgebra.ι_injective`,
  `ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero`,
  `ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one`,
  `ExteriorAlgebra.degreeOneProj_eq_zero_of_mem_integerGrading`,
  `ExteriorAlgebra.hom_induction`.
- `ExteriorAlgebra.exteriorAnnihilator`, `ExteriorAlgebra.exteriorAnnihilator_def`,
  `ExteriorAlgebra.mem_exteriorAnnihilator_iff`, `ExteriorAlgebra.IsExteriorlyNondegenerate`,
  `ExteriorAlgebra.isExteriorlyNondegenerate_def`, `ExteriorAlgebra.isExteriorlyNondegenerate_iff`,
  `ExteriorAlgebra.ι_mul_ι_ne_zero_of_linearIndependent`,
  `ExteriorAlgebra.isExteriorlyNondegenerate_of_linearIndependent`,
  `ExteriorAlgebra.isExteriorlyNondegenerate_fin_two`,
  `ExteriorAlgebra.not_isExteriorlyNondegenerate_self`.
- `AtiyahDerivation.exteriorGradedDerivation_ext`, `AtiyahDerivation.toExteriorDerivation`,
  `AtiyahDerivation.toExteriorDerivation_algebraMap`, `AtiyahDerivation.toExteriorDerivation_ι`,
  `AtiyahDerivation.toExteriorDerivation_mul`, `AtiyahDerivation.toExteriorDerivation_mem_grading`,
  `AtiyahDerivation.isGradedDerivation_toExteriorDerivation`,
  `AtiyahDerivation.toExteriorDerivation_add`, `AtiyahDerivation.toExteriorDerivation_smul`,
  `AtiyahDerivation.toExteriorDerivation_a_smul`, `AtiyahDerivation.toExteriorDerivation_lie`,
  `AtiyahDerivation.exteriorGradedDerivationEquiv`,
  `TauCeti.isGradedTransposedPoisson_exterior_iff_eq_zero_of_neg`,
  `TauCeti.gradedTransposedPoisson_exterior_eq_bot_of_neg`,
  `AtiyahDerivation.exteriorDegreeZeroTransposedEquiv`,
  `AtiyahDerivation.exteriorDegreeZeroTransposedEquiv_id_ne_zero`.
-/

@[expose] public section

open scoped DirectSum

/-! ### 1. `R`-restricted integer grading on `ExteriorAlgebra A E` -/

namespace TauCeti

section ExteriorIntGradingR

variable (R A E : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

/-- The cohomological `ℤ`-grading of `ExteriorAlgebra A E` over a sub-base ring `R`, obtained by
restricting scalars of `TauCeti.ExteriorAlgebra.integerGrading A E` to `R`. -/
abbrev exteriorIntGradingR : ℤ → Submodule R (ExteriorAlgebra A E) :=
  fun p ↦ (TauCeti.ExteriorAlgebra.integerGrading A E p).restrictScalars R

/-- `ExteriorAlgebra A E` is a `ℤ`-graded `R`-algebra for `exteriorIntGradingR R A E`. -/
@[instance_reducible]
noncomputable def instGradedAlgebraExteriorIntGradingR :
    GradedAlgebra (exteriorIntGradingR R A E) :=
  inferInstance

attribute [instance] instGradedAlgebraExteriorIntGradingR

variable {R A E}

/-- Membership in `exteriorIntGradingR R A E p` coincides with membership in
`TauCeti.ExteriorAlgebra.integerGrading A E p`. -/
@[grind =] theorem mem_exteriorIntGradingR_iff {p : ℤ} {x : ExteriorAlgebra A E} :
    x ∈ exteriorIntGradingR R A E p ↔ x ∈ TauCeti.ExteriorAlgebra.integerGrading A E p :=
  Iff.rfl

/-- `exteriorIntGradingR R A E p` vanishes in negative degrees `p < 0`. -/
theorem exteriorIntGradingR_of_neg {p : ℤ} (hp : p < 0) :
    exteriorIntGradingR R A E p = ⊥ := by
  ext x; rw [mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_of_neg hp,
    Submodule.mem_bot, Submodule.mem_bot]

/-- Every scalar `algebraMap A (ExteriorAlgebra A E) a` lies in degree `0`. -/
theorem algebraMap_mem_exteriorIntGradingR_zero (a : A) :
    algebraMap A (ExteriorAlgebra A E) a ∈ exteriorIntGradingR R A E 0 := by
  rw [mem_exteriorIntGradingR_iff, ← Nat.cast_zero,
    TauCeti.ExteriorAlgebra.integerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.mem_one.mpr ⟨a, rfl⟩

/-- Every generator `ExteriorAlgebra.ι A e` lies in degree `1`. -/
theorem ι_mem_exteriorIntGradingR_one (e : E) :
    ExteriorAlgebra.ι A e ∈ exteriorIntGradingR R A E 1 :=
  TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one e

/-- Koszul graded commutativity of `ExteriorAlgebra A E` over `R` for `exteriorIntGradingR`. -/
instance instIsGradedCommutativeExteriorIntGradingR :
    IsGradedCommutative (exteriorIntGradingR R A E) where
  mul_comm_koszul {_ _ _ _} ha hb :=
    IsGradedCommutative.mul_comm_koszul
      ((mem_exteriorIntGradingR_iff).mp ha) ((mem_exteriorIntGradingR_iff).mp hb)

end ExteriorIntGradingR
end TauCeti

/-! ### 2. Degree-`0` & degree-`1` projections and the exterior annihilator -/

namespace ExteriorAlgebra
section Projections
variable (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E]

/-- The canonical `A`-linear projection `ExteriorAlgebra A E →ₗ[A] E` onto degree `1`,
defined as `ExteriorAlgebra.ιInv`. -/
def degreeOneProj : ExteriorAlgebra A E →ₗ[A] E := ιInv

variable {A E}

/-- Definitional characterization of `ExteriorAlgebra.degreeOneProj` as `ExteriorAlgebra.ιInv`. -/
theorem degreeOneProj_def : degreeOneProj A E = (ιInv : ExteriorAlgebra A E →ₗ[A] E) := rfl

/-- `degreeOneProj` vanishes on scalars `algebraMap A (ExteriorAlgebra A E) a`. -/
@[simp, grind =] theorem degreeOneProj_algebraMap (a : A) :
    degreeOneProj A E (algebraMap A (ExteriorAlgebra A E) a) = 0 := by
  change ιInv (algebraMap A (ExteriorAlgebra A E) a) = 0; unfold ιInv
  let _ : Module Aᵐᵒᵖ E := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
  have _ : IsCentralScalar A E := ⟨fun _ _ ↦ rfl⟩
  change TrivSqZeroExt.snd (toTrivSqZeroExt (algebraMap A (ExteriorAlgebra A E) a)) = 0
  rw [AlgHom.commutes]; rfl

/-- `degreeOneProj` is a left inverse to `ExteriorAlgebra.ι A`. -/
@[simp, grind =] theorem degreeOneProj_ι (e : E) :
    degreeOneProj A E (ι A e) = e := ι_leftInverse e

/-- Unconditional injectivity of `ExteriorAlgebra.ι A : E →ₗ[A] ExteriorAlgebra A E` over any
commutative ring `A` and `A`-module `E`. -/
theorem ι_injective : Function.Injective (ι A : E → ExteriorAlgebra A E) :=
  ι_leftInverse.injective

/-- Any degree-`0` element `x ∈ integerGrading A E 0` equals
`algebraMap A _ (algebraMapInv x)`. -/
theorem algebraMap_algebraMapInv_of_mem_integerGrading_zero {x : ExteriorAlgebra A E}
    (hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading A E 0) :
    algebraMap A (ExteriorAlgebra A E) (algebraMapInv x) = x := by
  rw [← Nat.cast_zero, TauCeti.ExteriorAlgebra.integerGrading_natCast, exteriorPower, pow_zero]
    at hx
  obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hx; rw [algebraMap_leftInverse E a]

/-- Any degree-`1` element `x ∈ integerGrading A E 1` equals `ι A (degreeOneProj A E x)`. -/
theorem ι_degreeOneProj_of_mem_integerGrading_one {x : ExteriorAlgebra A E}
    (hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading A E 1) :
    ι A (degreeOneProj A E x) = x := by
  rw [← Nat.cast_one, TauCeti.ExteriorAlgebra.integerGrading_natCast, exteriorPower, pow_one]
    at hx
  obtain ⟨e, rfl⟩ := hx; rw [degreeOneProj_ι]

/-- `degreeOneProj` vanishes on any homogeneous element of degree `p ≠ 1`. -/
theorem degreeOneProj_eq_zero_of_mem_integerGrading {p : ℤ} (hp : p ≠ 1)
    {x : ExteriorAlgebra A E} (hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading A E p) :
    degreeOneProj A E x = 0 := by
  rcases lt_or_ge p 0 with hneg | hnonneg
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hneg, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hx
    rcases n with _ | _ | n
    · rw [exteriorPower, pow_zero, Submodule.mem_one] at hx
      obtain ⟨a, rfl⟩ := hx; exact degreeOneProj_algebraMap a
    · exact absurd rfl hp
    · rw [← ιMulti_span_fixedDegree] at hx
      induction hx using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨v, rfl⟩ := hu
        rw [ιMulti_succ_apply, ιMulti_succ_apply, ← mul_assoc]
        change ιInv ((ι A (v 0) * ι A (Matrix.vecTail v 0)) *
          ιMulti A n (Matrix.vecTail (Matrix.vecTail v))) = 0
        unfold ιInv
        let _ : Module Aᵐᵒᵖ E := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
        have _ : IsCentralScalar A E := ⟨fun _ _ ↦ rfl⟩
        change TrivSqZeroExt.snd (toTrivSqZeroExt ((ι A (v 0) * ι A (Matrix.vecTail v 0)) *
          ιMulti A n (Matrix.vecTail (Matrix.vecTail v)))) = 0
        rw [map_mul, map_mul, toTrivSqZeroExt_ι, toTrivSqZeroExt_ι, TrivSqZeroExt.inr_mul_inr,
          zero_mul]; rfl
      | zero => exact map_zero _
      | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
      | smul a u _ ih => rw [map_smul, ih, smul_zero]

end Projections

section HomInduction

/-- Homogeneous induction on `TauCeti.exteriorIntGradingR R A E p`: any predicate closed under
`0`, `+`, `algebraMap A _ a`, and left multiplication `ι A e * x` holds on all homogeneous
elements. -/
theorem hom_induction {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
    (P : ℤ → ExteriorAlgebra A E → Prop)
    (hzero : ∀ p, P p 0)
    (hadd : ∀ p x y, P p x → P p y → P p (x + y))
    (hA : ∀ a : A, P 0 (algebraMap A _ a))
    (hmul : ∀ (k : ℕ) (e : E) (x : ExteriorAlgebra A E),
      x ∈ TauCeti.exteriorIntGradingR R A E k → P k x →
      P (k + 1) (ι A e * x))
    {p : ℤ} {u : ExteriorAlgebra A E} (hu : u ∈ TauCeti.exteriorIntGradingR R A E p) :
    P p u := by
  rw [TauCeti.mem_exteriorIntGradingR_iff] at hu
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hu
    subst hu; exact hzero p
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  clear hp
  rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hu
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap a => exact hA a
  | add x y k _ _ ihx ihy => exact hadd k x y ihx ihy
  | mem_mul m hm k x hx ih =>
    obtain ⟨e, rfl⟩ := hm
    have hx' : x ∈ TauCeti.exteriorIntGradingR R A E k := by
      rw [TauCeti.mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_natCast]
      exact hx
    rw [Nat.cast_succ]
    exact hmul k e x hx' ih

end HomInduction

section ExteriorAnnihilator
variable (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]

/-- The **exterior annihilator** of an `A`-module `L`: the `A`-submodule of elements `ω : L`
satisfying `ι A ω * ι A u = 0` in `ExteriorAlgebra A L` for every `u : L`. -/
def exteriorAnnihilator : Submodule A L where
  carrier := {ω : L | ∀ u : L, ι A ω * ι A u = 0}
  add_mem' {ω₁ ω₂} h₁ h₂ u := by rw [map_add, add_mul, h₁ u, h₂ u, add_zero]
  zero_mem' u := by rw [map_zero, zero_mul]
  smul_mem' a {ω} h u := by rw [map_smul, smul_mul_assoc, h u, smul_zero]

/-- Definitional carrier equality for `ExteriorAlgebra.exteriorAnnihilator`. -/
theorem exteriorAnnihilator_def :
    (exteriorAnnihilator A L : Set L) = {ω : L | ∀ u : L, ι A ω * ι A u = 0} := rfl

variable {A L}

/-- Membership in `exteriorAnnihilator A L` is equivalent to wedging to zero with every vector
`u : L`. -/
@[simp, grind =] theorem mem_exteriorAnnihilator_iff {ω : L} :
    ω ∈ exteriorAnnihilator A L ↔ ∀ u : L, ι A ω * ι A u = 0 := Iff.rfl

variable (A L)

/-- An `A`-module `L` is **exteriorly nondegenerate** if `exteriorAnnihilator A L = ⊥`. -/
def IsExteriorlyNondegenerate : Prop := exteriorAnnihilator A L = ⊥

/-- Definitional equality for `ExteriorAlgebra.IsExteriorlyNondegenerate`. -/
theorem isExteriorlyNondegenerate_def :
    IsExteriorlyNondegenerate A L = (exteriorAnnihilator A L = ⊥) := rfl

/-- Characterization of `ExteriorAlgebra.IsExteriorlyNondegenerate` in terms of elements. -/
@[simp, grind =] theorem isExteriorlyNondegenerate_iff :
    IsExteriorlyNondegenerate A L ↔ ∀ ω : L, (∀ u : L, ι A ω * ι A u = 0) → ω = 0 := by
  rw [isExteriorlyNondegenerate_def, Submodule.eq_bot_iff]; rfl

end ExteriorAnnihilator

section ExteriorNondegenerateWitnesses

/-- Over a field `K`, any two `K`-linearly independent vectors `u, v : L` have nonzero exterior
product `ι K u * ι K v ≠ 0`. -/
theorem ι_mul_ι_ne_zero_of_linearIndependent {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {u v : L} (hli : LinearIndependent K ![u, v]) :
    ι K u * ι K v ≠ 0 := by
  have hv : LinearIndependent K (fun _ : Fin 1 ↦ v) :=
    hli.comp (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun a b _ ↦ Subsingleton.elim a b)
  have hu_notin : u ∉ Submodule.span K (Set.range (fun _ : Fin 1 ↦ v)) := by
    intro hmem
    have hcons : LinearIndependent K (Fin.cons u (fun _ : Fin 1 ↦ v)) := by
      have heq : Fin.cons u (fun _ : Fin 1 ↦ v) = ![u, v] := by ext i; fin_cases i <;> rfl
      simpa only [heq] using hli
    exact (linearIndependent_finCons.mp hcons).2 hmem
  have hne := (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv u).not.mp hu_notin
  simpa [exteriorPower.ιMulti_apply_coe, ιMulti_succ_apply] using hne

/-- Over a field `K`, if `L` contains two `K`-linearly independent vectors `u, v`, then `L` is
exteriorly nondegenerate. -/
theorem isExteriorlyNondegenerate_of_linearIndependent {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] {u v : L} (hli : LinearIndependent K ![u, v]) :
    IsExteriorlyNondegenerate K L := by
  rw [isExteriorlyNondegenerate_iff]
  intro ω hω
  have hu_li : LinearIndependent K (fun _ : Fin 1 ↦ u) :=
    hli.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun a b _ ↦ Subsingleton.elim a b)
  have hv_li : LinearIndependent K (fun _ : Fin 1 ↦ v) :=
    hli.comp (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun a b _ ↦ Subsingleton.elim a b)
  have hωu : ω ∈ Submodule.span K (Set.range (fun _ : Fin 1 ↦ u)) := by
    rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hu_li ω]
    simpa [exteriorPower.ιMulti_apply_coe, ιMulti_succ_apply] using hω u
  have hωv : ω ∈ Submodule.span K (Set.range (fun _ : Fin 1 ↦ v)) := by
    rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv_li ω]
    simpa [exteriorPower.ιMulti_apply_coe, ιMulti_succ_apply] using hω v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by simpa [Set.range_const] using hωu)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by simpa [Set.range_const] using hωv)
  have hcomb : c • u + (-d) • v = 0 := by rw [hc, neg_smul, hd, add_neg_cancel]
  have hc0 : c = 0 := (Fintype.linearIndependent_iff.mp hli) ![c, -d]
    (by simpa [Fin.sum_univ_two] using hcomb) 0
  rw [← hc, hc0, zero_smul]

/-- **Positive separation witness**: for any commutative ring `R`, `Fin 2 → R` is exteriorly
nondegenerate. -/
theorem isExteriorlyNondegenerate_fin_two (R : Type*) [CommRing R] :
    IsExteriorlyNondegenerate R (Fin 2 → R) := by
  rw [isExteriorlyNondegenerate_iff]; intro ω hω
  let b := Pi.basisFun R (Fin 2)
  have h1 := hω (Pi.single 1 1); have h0 := hω (Pi.single 0 1)
  have hdec : ω = ω 0 • Pi.single 0 (1 : R) + ω 1 • Pi.single 1 (1 : R) := by
    ext i; fin_cases i <;> simp
  have hpair :
      b.ExteriorAlgebra {0, 1} = ι R (Pi.single 0 (1 : R)) * ι R (Pi.single 1 (1 : R)) := by
    rw [TauCeti.ExteriorAlgebra.basis_pair b (i := (0 : Fin 2)) (j := 1) (by decide)]; simp [b]
  have hc0 : ω 0 • b.ExteriorAlgebra {0, 1} = 0 := by
    rw [hdec, map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
      ι_sq_zero, smul_zero, add_zero, ← hpair] at h1; exact h1
  have hc1 : ω 1 • b.ExteriorAlgebra {0, 1} = 0 := by
    rw [hdec, map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
      ι_sq_zero, smul_zero, zero_add] at h0
    have hswap : ι R (Pi.single 1 (1 : R)) * ι R (Pi.single 0 (1 : R)) =
        -b.ExteriorAlgebra {0, 1} := by
      rw [hpair]; exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    rw [hswap, smul_neg, neg_eq_zero] at h0; exact h0
  have hcoord : ∀ c : R, c • b.ExteriorAlgebra {0, 1} = 0 → c = 0 := fun c hc ↦ by
    simpa using congrArg (fun x ↦ b.ExteriorAlgebra.repr x {0, 1}) hc
  ext i; fin_cases i <;> [exact hcoord (ω 0) hc0; exact hcoord (ω 1) hc1]

/-- **Negative separation witness**: over any nontrivial commutative ring `R`, the rank-`1` free
module `R` fails `IsExteriorlyNondegenerate R R`. -/
theorem not_isExteriorlyNondegenerate_self (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsExteriorlyNondegenerate R R := by
  rw [isExteriorlyNondegenerate_iff]; push Not; refine ⟨1, fun u ↦ ?_, one_ne_zero⟩
  rw [show u = u • (1 : R) by simp, map_smul, mul_smul_comm, ι_sq_zero, smul_zero]

end ExteriorNondegenerateWitnesses
end ExteriorAlgebra

/-! ### 3. Exterior Atiyah derivation equivalence and degree-`≤ 0` transposed brackets -/

end

public section

namespace AtiyahDerivation
section Lift

@[ext]
private structure ExtDerivJet (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E] where
  fst : ExteriorAlgebra A E
  snd : ExteriorAlgebra A E

private def extDerivJetEquiv (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E] :
    ExtDerivJet A E ≃ ExteriorAlgebra A E × ExteriorAlgebra A E :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E] :
    AddCommGroup (ExtDerivJet A E) := (extDerivJetEquiv A E).addCommGroup

private instance (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E] :
    One (ExtDerivJet A E) := ⟨⟨1, 0⟩⟩

private instance (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E] :
    Mul (ExtDerivJet A E) := ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩⟩

private lemma extDerivJet_add_snd {A E : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    (x y : ExtDerivJet A E) : (x + y).snd = x.snd + y.snd := rfl

private lemma extDerivJet_mul_snd {A E : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    (x y : ExtDerivJet A E) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

private instance (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E] :
    Ring (ExtDerivJet A E) where
  left_distrib x y z := ExtDerivJet.ext (mul_add _ _ _) (by
    change x.fst * (y.snd + z.snd) + x.snd * (y.fst + z.fst) =
      (x.fst * y.snd + x.snd * y.fst) + (x.fst * z.snd + x.snd * z.fst)
    simp only [mul_add]; abel)
  right_distrib x y z := ExtDerivJet.ext (add_mul _ _ _) (by
    change (x.fst + y.fst) * z.snd + (x.snd + y.snd) * z.fst =
      (x.fst * z.snd + x.snd * z.fst) + (y.fst * z.snd + y.snd * z.fst)
    simp only [add_mul]; abel)
  zero_mul x := ExtDerivJet.ext (zero_mul _)
    (by change (0 : ExteriorAlgebra A E) * x.snd + 0 * x.fst = 0; simp)
  mul_zero x := ExtDerivJet.ext (mul_zero _)
    (by change x.fst * (0 : ExteriorAlgebra A E) + x.snd * 0 = 0; simp)
  mul_assoc x y z := ExtDerivJet.ext (mul_assoc _ _ _) (by
    change (x.fst * y.fst) * z.snd + (x.fst * y.snd + x.snd * y.fst) * z.fst =
      x.fst * (y.fst * z.snd + y.snd * z.fst) + x.snd * (y.fst * z.fst)
    simp only [mul_add, add_mul, mul_assoc]; abel)
  one_mul x := ExtDerivJet.ext (one_mul _)
    (by change (1 : ExteriorAlgebra A E) * x.snd + 0 * x.fst = x.snd; simp)
  mul_one x := ExtDerivJet.ext (mul_one _)
    (by change x.fst * (0 : ExteriorAlgebra A E) + x.snd * 1 = x.snd; simp)
  npow := npowRec

section JetAlgebra
variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E]

@[instance_reducible]
private def jetAlgebraA (D : AtiyahDerivation R A E) : Algebra A (ExtDerivJet A E) :=
  let φ : A →+* ExtDerivJet A E :=
    { toFun := fun a ↦ ⟨algebraMap A _ a, algebraMap A _ (D.symbol a)⟩
      map_one' := ExtDerivJet.ext (_root_.map_one _)
        (by change algebraMap A (ExteriorAlgebra A E) (D.symbol 1) = 0; simp)
      map_mul' := fun a b ↦ ExtDerivJet.ext (_root_.map_mul _ a b) (by
        rw [extDerivJet_mul_snd]
        change algebraMap A (ExteriorAlgebra A E) (D.symbol (a * b)) =
          algebraMap A _ a * algebraMap A _ (D.symbol b) +
            algebraMap A _ (D.symbol a) * algebraMap A _ b
        rw [D.symbol.leibniz, smul_eq_mul, smul_eq_mul, _root_.map_add, _root_.map_mul,
          mul_comm b (D.symbol a), _root_.map_mul])
      map_zero' := ExtDerivJet.ext (_root_.map_zero _)
        (by change algebraMap A (ExteriorAlgebra A E) (D.symbol 0) = 0; simp)
      map_add' := fun a b ↦ ExtDerivJet.ext (_root_.map_add _ a b) (by
        rw [extDerivJet_add_snd]
        change algebraMap A (ExteriorAlgebra A E) (D.symbol (a + b)) =
          algebraMap A _ (D.symbol a) + algebraMap A _ (D.symbol b)
        rw [D.symbol.map_add, _root_.map_add]) }
  RingHom.toAlgebra' φ fun a x ↦ ExtDerivJet.ext (Algebra.commutes a x.fst) (by
    rw [extDerivJet_mul_snd, extDerivJet_mul_snd]
    change algebraMap A _ a * x.snd + algebraMap A _ (D.symbol a) * x.fst =
      x.fst * algebraMap A _ (D.symbol a) + x.snd * algebraMap A _ a
    rw [Algebra.commutes a x.snd, Algebra.commutes (D.symbol a) x.fst, add_comm])

private lemma jetAlgebraA_apply (D : AtiyahDerivation R A E) (a : A) :
    let _ := jetAlgebraA D
    algebraMap A (ExtDerivJet A E) a = ⟨algebraMap A _ a, algebraMap A _ (D.symbol a)⟩ := rfl

private lemma jetAlgebraA_smul_snd (D : AtiyahDerivation R A E) (a : A) (x : ExtDerivJet A E) :
    let _ := jetAlgebraA D
    (a • x).snd = algebraMap A _ a * x.snd + algebraMap A _ (D.symbol a) * x.fst := by
  let _ := jetAlgebraA D; change (algebraMap A (ExtDerivJet A E) a * x).snd = _
  rw [extDerivJet_mul_snd, jetAlgebraA_apply]

private def liftToJet (D : AtiyahDerivation R A E) :
    let _ := jetAlgebraA D
    ExteriorAlgebra A E →ₐ[A] ExtDerivJet A E := by
  let _ := jetAlgebraA D
  refine ExteriorAlgebra.lift A ⟨?_, ?_⟩
  · refine
      { toFun := fun e ↦ ⟨ExteriorAlgebra.ι A e, ExteriorAlgebra.ι A (D e)⟩
        map_add' := fun e₁ e₂ ↦ ExtDerivJet.ext (_root_.map_add _ e₁ e₂) (by
          rw [extDerivJet_add_snd]
          change ExteriorAlgebra.ι A (D (e₁ + e₂)) =
            ExteriorAlgebra.ι A (D e₁) + ExteriorAlgebra.ι A (D e₂)
          rw [D.map_add, _root_.map_add])
        map_smul' := fun a e ↦ by
          rw [RingHom.id_apply, Algebra.smul_def]; apply ExtDerivJet.ext
          · change ExteriorAlgebra.ι A (a • e) = (algebraMap A (ExtDerivJet A E) a).fst *
              ExteriorAlgebra.ι A e
            rw [jetAlgebraA_apply, _root_.map_smul, Algebra.smul_def]
          · change ExteriorAlgebra.ι A (D (a • e)) =
              (algebraMap A (ExtDerivJet A E) a).fst * ExteriorAlgebra.ι A (D e) +
                (algebraMap A (ExtDerivJet A E) a).snd * ExteriorAlgebra.ι A e
            rw [jetAlgebraA_apply, D.leibniz, _root_.map_add, _root_.map_smul, _root_.map_smul,
              Algebra.smul_def, Algebra.smul_def] }
  · exact fun e ↦ ExtDerivJet.ext (ExteriorAlgebra.ι_sq_zero e)
      (ExteriorAlgebra.ι_add_mul_swap e (D e))

private lemma liftToJet_fst (D : AtiyahDerivation R A E) (x : ExteriorAlgebra A E) :
    (liftToJet D x).fst = x := by
  let _ := jetAlgebraA D
  let fstAlg : ExtDerivJet A E →ₐ[A] ExteriorAlgebra A E :=
    { toFun := fun u ↦ u.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun a ↦ by rw [jetAlgebraA_apply] }
  have hcomp : fstAlg.comp (liftToJet D) = AlgHom.id A (ExteriorAlgebra A E) := by
    ext e; change (liftToJet D (ExteriorAlgebra.ι A e)).fst = ExteriorAlgebra.ι A e
    rw [liftToJet, ExteriorAlgebra.lift_ι_apply]; rfl
  exact AlgHom.congr_fun hcomp x
end JetAlgebra

variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

/-- Canonical extension of an Atiyah derivation `D : AtiyahDerivation R A E` to a degree-`0`
`R`-linear graded derivation `ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E`, sending
`algebraMap A _ a ↦ algebraMap A _ (D.symbol a)` and `ι A e ↦ ι A (D e)`. -/
def toExteriorDerivation (D : AtiyahDerivation R A E) :
    ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E := by
  let _ := jetAlgebraA D
  exact
    { toFun := fun x ↦ (liftToJet D x).snd
      map_add' := fun x y ↦ by rw [_root_.map_add, extDerivJet_add_snd]
      map_smul' := fun r x ↦ by
        change (liftToJet D (r • x)).snd = r • (liftToJet D x).snd
        rw [← algebraMap_smul A r x, _root_.map_smul, jetAlgebraA_smul_snd,
          D.symbol.map_algebraMap, _root_.map_zero, zero_mul, add_zero,
          IsScalarTower.algebraMap_apply R A, ← Algebra.smul_def, Algebra.algebraMap_self,
          RingHom.id_apply, algebraMap_smul] }

/-- Action of `D.toExteriorDerivation` on scalars `algebraMap A (ExteriorAlgebra A E) a`. -/
@[simp, grind =] theorem toExteriorDerivation_algebraMap (D : AtiyahDerivation R A E) (a : A) :
    D.toExteriorDerivation (algebraMap A (ExteriorAlgebra A E) a) =
      algebraMap A (ExteriorAlgebra A E) (D.symbol a) := by
  let _ := jetAlgebraA D
  change (liftToJet D (algebraMap A (ExteriorAlgebra A E) a)).snd = _
  rw [AlgHom.commutes, jetAlgebraA_apply]

/-- Action of `D.toExteriorDerivation` on exterior generators `ExteriorAlgebra.ι A e`. -/
@[simp, grind =] theorem toExteriorDerivation_ι (D : AtiyahDerivation R A E) (e : E) :
    D.toExteriorDerivation (ExteriorAlgebra.ι A e) = ExteriorAlgebra.ι A (D e) := by
  let _ := jetAlgebraA D
  change (liftToJet D (ExteriorAlgebra.ι A e)).snd = _
  rw [liftToJet, ExteriorAlgebra.lift_ι_apply]; rfl

/-- Action of `D.toExteriorDerivation` on `1 : ExteriorAlgebra A E`. -/
@[simp, grind =] theorem toExteriorDerivation_one (D : AtiyahDerivation R A E) :
    D.toExteriorDerivation (1 : ExteriorAlgebra A E) = 0 := by
  rw [← (algebraMap A (ExteriorAlgebra A E)).map_one, toExteriorDerivation_algebraMap,
    D.symbol.map_one_eq_zero, _root_.map_zero]

/-- `D.toExteriorDerivation` satisfies the ordinary unsigned Leibniz rule on `ExteriorAlgebra A E`.
-/
theorem toExteriorDerivation_mul (D : AtiyahDerivation R A E) (x y : ExteriorAlgebra A E) :
    D.toExteriorDerivation (x * y) =
      D.toExteriorDerivation x * y + x * D.toExteriorDerivation y := by
  change (liftToJet D (x * y)).snd = _
  rw [_root_.map_mul, extDerivJet_mul_snd, liftToJet_fst, liftToJet_fst, add_comm]; rfl

end Lift
end AtiyahDerivation
end

@[expose] public section

namespace AtiyahDerivation
section Lift
variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

/-- Uniqueness on generators: any two `R`-linear graded derivations of even degree `k` on
`(ExteriorAlgebra A E, TauCeti.exteriorIntGradingR R A E)` agreeing on `algebraMap A _` and
`ExteriorAlgebra.ι A` are equal. -/
theorem exteriorGradedDerivation_ext {k : ℤ} (hk : Even k)
    {D₁ D₂ : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E}
    (hD₁ : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) k D₁)
    (hD₂ : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) k D₂)
    (hA : ∀ a : A, D₁ (algebraMap A (ExteriorAlgebra A E) a) =
      D₂ (algebraMap A (ExteriorAlgebra A E) a))
    (hE : ∀ e : E, D₁ (ExteriorAlgebra.ι A e) = D₂ (ExteriorAlgebra.ι A e)) :
    D₁ = D₂ := by
  apply LinearMap.ext; intro x
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact hA a
  | ι e => exact hE e
  | mul u v ihu ihv => rw [hD₁.mul_of_even hk, hD₂.mul_of_even hk, ihu, ihv]
  | add u v ihu ihv => rw [_root_.map_add, _root_.map_add, ihu, ihv]

/-- `D.toExteriorDerivation` preserves each homogeneous piece
`TauCeti.exteriorIntGradingR R A E p`. -/
theorem toExteriorDerivation_mem_grading (D : AtiyahDerivation R A E) {p : ℤ}
    {x : ExteriorAlgebra A E} (hx : x ∈ TauCeti.exteriorIntGradingR R A E p) :
    D.toExteriorDerivation x ∈ TauCeti.exteriorIntGradingR R A E p := by
  refine ExteriorAlgebra.hom_induction
    (fun q y ↦ D.toExteriorDerivation y ∈ TauCeti.exteriorIntGradingR R A E q)
    (fun q ↦ by rw [_root_.map_zero]; exact zero_mem _)
    (fun _ _ _ hx hy ↦ by rw [_root_.map_add]; exact add_mem hx hy)
    (fun a ↦ by
      rw [D.toExteriorDerivation_algebraMap]
      exact TauCeti.algebraMap_mem_exteriorIntGradingR_zero (D.symbol a))
    (fun k e x hx ih ↦ by
      rw [D.toExteriorDerivation_mul, D.toExteriorDerivation_ι]
      refine add_mem ?_ ?_
      · rw [add_comm (k : ℤ) 1]
        exact SetLike.mul_mem_graded (TauCeti.ι_mem_exteriorIntGradingR_one (D e)) hx
      · rw [add_comm (k : ℤ) 1]
        exact SetLike.mul_mem_graded (TauCeti.ι_mem_exteriorIntGradingR_one e) ih)
    hx

/-- `D.toExteriorDerivation` is a degree-`0` `R`-linear graded derivation on
`(ExteriorAlgebra A E, TauCeti.exteriorIntGradingR R A E)`. -/
theorem isGradedDerivation_toExteriorDerivation (D : AtiyahDerivation R A E) :
    TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) 0 D.toExteriorDerivation where
  map_mem {_ _} hx := by rw [add_zero]; exact D.toExteriorDerivation_mem_grading hx
  leibniz {_ _} _ b := by
    rw [zero_mul, Int.negOnePow_zero, one_smul]; exact D.toExteriorDerivation_mul _ b

/-- `toExteriorDerivation` preserves `0 : AtiyahDerivation R A E`. -/
@[simp] theorem toExteriorDerivation_zero :
    (0 : AtiyahDerivation R A E).toExteriorDerivation = 0 :=
  exteriorGradedDerivation_ext Even.zero
    (0 : AtiyahDerivation R A E).isGradedDerivation_toExteriorDerivation
    (TauCeti.isGradedDerivation_zero _ 0) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `toExteriorDerivation` is additive in `D`. -/
@[simp, grind =] theorem toExteriorDerivation_add (D₁ D₂ : AtiyahDerivation R A E) :
    (D₁ + D₂).toExteriorDerivation = D₁.toExteriorDerivation + D₂.toExteriorDerivation :=
  exteriorGradedDerivation_ext Even.zero (D₁ + D₂).isGradedDerivation_toExteriorDerivation
    (D₁.isGradedDerivation_toExteriorDerivation.add D₂.isGradedDerivation_toExteriorDerivation)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `A`-linearity of `toExteriorDerivation`:
`(a • D).toExteriorDerivation x = algebraMap A _ a * D.toExteriorDerivation x`. -/
@[simp, grind =] theorem toExteriorDerivation_a_smul (a : A) (D : AtiyahDerivation R A E)
    (x : ExteriorAlgebra A E) :
    (a • D).toExteriorDerivation x =
      algebraMap A (ExteriorAlgebra A E) a * D.toExteriorDerivation x := by
  have hmul : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) 0
      ((LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A E) a)).comp
        D.toExteriorDerivation) :=
    { map_mem := fun {p y} hy ↦ by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, add_zero, ← zero_add p]
        exact SetLike.mul_mem_graded (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
          (D.toExteriorDerivation_mem_grading hy)
      leibniz := fun {p y} _ z ↦ by
        simp only [zero_mul, Int.negOnePow_zero, one_smul, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, D.toExteriorDerivation_mul, mul_add, ← mul_assoc]
        congr 1
        rw [mul_assoc y, Algebra.commutes a y, ← mul_assoc] }
  exact LinearMap.congr_fun (exteriorGradedDerivation_ext Even.zero
    (a • D).isGradedDerivation_toExteriorDerivation hmul
    (fun _ ↦ by simp [_root_.map_mul]) (fun _ ↦ by simp [Algebra.smul_def])) x

/-- `toExteriorDerivation` is `R`-linear in `D`. -/
@[simp, grind =] theorem toExteriorDerivation_smul (r : R) (D : AtiyahDerivation R A E) :
    (r • D).toExteriorDerivation = r • D.toExteriorDerivation := by
  ext x
  rw [LinearMap.smul_apply, ← algebraMap_smul A r D, toExteriorDerivation_a_smul,
    ← IsScalarTower.algebraMap_apply R A, Algebra.smul_def]

/-- `toExteriorDerivation` preserves the Lie bracket into `TauCeti.gradedEndBracket 0 0`. -/
@[simp, grind =] theorem toExteriorDerivation_lie (D₁ D₂ : AtiyahDerivation R A E) :
    ⁅D₁, D₂⁆.toExteriorDerivation =
      TauCeti.gradedEndBracket 0 0 D₁.toExteriorDerivation D₂.toExteriorDerivation :=
  exteriorGradedDerivation_ext Even.zero ⁅D₁, D₂⁆.isGradedDerivation_toExteriorDerivation
    (by
      simpa only [add_zero] using
        D₁.isGradedDerivation_toExteriorDerivation.gradedEndBracket
          D₂.isGradedDerivation_toExteriorDerivation)
    (fun _ ↦ by simp [TauCeti.gradedEndBracket_apply, Derivation.commutator_apply])
    (fun _ ↦ by simp [TauCeti.gradedEndBracket_apply])

/-- Recover an `AtiyahDerivation R A E` from a degree-`0` `R`-linear graded derivation on
`ExteriorAlgebra A E` by restricting to degree `0` (`algebraMapInv`) and degree `1`
(`degreeOneProj`). -/
def ofExteriorGradedDerivation (F : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E)
    (hF : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) 0 F) :
    AtiyahDerivation R A E where
  toLinearMap :=
    { toFun := fun e ↦ ExteriorAlgebra.degreeOneProj A E (F (ExteriorAlgebra.ι A e))
      map_add' := fun e₁ e₂ ↦ by rw [_root_.map_add, _root_.map_add, _root_.map_add]
      map_smul' := fun r e ↦ by
        rw [← algebraMap_smul A r e,
          show ExteriorAlgebra.ι A (algebraMap R A r • e) = r • ExteriorAlgebra.ι A e by
            rw [_root_.map_smul, algebraMap_smul],
          _root_.map_smul, RingHom.id_apply, ← algebraMap_smul A r (F _),
          LinearMap.map_smul, algebraMap_smul] }
  symbol :=
    { toFun := fun a ↦ ExteriorAlgebra.algebraMapInv (F (algebraMap A (ExteriorAlgebra A E) a))
      map_add' := fun a₁ a₂ ↦ by simp only [_root_.map_add]
      map_one_eq_zero' := by simp [hF.map_one]
      map_smul' := fun r a ↦ by
        change ExteriorAlgebra.algebraMapInv (F (algebraMap A _ (r • a))) = _
        rw [Algebra.smul_def, _root_.map_mul, ← IsScalarTower.algebraMap_apply R A,
          ← Algebra.smul_def r (algebraMap A (ExteriorAlgebra A E) a), _root_.map_smul,
          RingHom.id_apply, ← algebraMap_smul A r (F _), Algebra.smul_def, _root_.map_mul,
          ExteriorAlgebra.algebraMap_leftInverse, ← Algebra.smul_def]
      leibniz' := fun a b ↦ by
        change ExteriorAlgebra.algebraMapInv (F (algebraMap A _ (a * b))) =
          a * ExteriorAlgebra.algebraMapInv (F (algebraMap A _ b)) +
            b * ExteriorAlgebra.algebraMapInv (F (algebraMap A _ a))
        rw [_root_.map_mul, hF.leibniz (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a),
          zero_mul, Int.negOnePow_zero, one_smul, _root_.map_add, _root_.map_mul, _root_.map_mul,
          ExteriorAlgebra.algebraMap_leftInverse, ExteriorAlgebra.algebraMap_leftInverse,
          mul_comm (ExteriorAlgebra.algebraMapInv _), add_comm] }
  leibniz' := fun a e ↦ by
    have ha : F (algebraMap A (ExteriorAlgebra A E) a) ∈
        TauCeti.ExteriorAlgebra.integerGrading A E 0 := by
      simpa only [add_zero, TauCeti.mem_exteriorIntGradingR_iff] using
        hF.map_mem (TauCeti.algebraMap_mem_exteriorIntGradingR_zero (R := R) (E := E) a)
    have ha_eq : algebraMap A (ExteriorAlgebra A E)
        (ExteriorAlgebra.algebraMapInv (F (algebraMap A (ExteriorAlgebra A E) a))) =
        F (algebraMap A (ExteriorAlgebra A E) a) :=
      ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero ha
    change ExteriorAlgebra.degreeOneProj A E (F (ExteriorAlgebra.ι A (a • e))) =
      a • ExteriorAlgebra.degreeOneProj A E (F (ExteriorAlgebra.ι A e)) +
        ExteriorAlgebra.algebraMapInv (F (algebraMap A (ExteriorAlgebra A E) a)) • e
    rw [_root_.map_smul, Algebra.smul_def,
      hF.leibniz (TauCeti.algebraMap_mem_exteriorIntGradingR_zero (R := R) a),
      zero_mul, Int.negOnePow_zero, one_smul, _root_.map_add, ← ha_eq,
      ← Algebra.smul_def, ← Algebra.smul_def, _root_.map_smul, _root_.map_smul,
      ExteriorAlgebra.degreeOneProj_ι, ExteriorAlgebra.algebraMap_leftInverse, add_comm]

/-- Evaluation of `ofExteriorGradedDerivation F hF` on `e : E`. -/
@[simp, grind =] theorem ofExteriorGradedDerivation_apply
    (F : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E)
    (hF : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) 0 F) (e : E) :
    ofExteriorGradedDerivation F hF e =
      ExteriorAlgebra.degreeOneProj A E (F (ExteriorAlgebra.ι A e)) := rfl

/-- Symbol of `ofExteriorGradedDerivation F hF` at `a : A`. -/
@[simp, grind =] theorem ofExteriorGradedDerivation_symbol
    (F : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E)
    (hF : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) 0 F) (a : A) :
    (ofExteriorGradedDerivation F hF).symbol a =
      ExteriorAlgebra.algebraMapInv (F (algebraMap A (ExteriorAlgebra A E) a)) := rfl

/-- Uniqueness of degree-`0` `R`-linear graded derivations on `ExteriorAlgebra A E` determined on
`algebraMap A _` and `ι A`. -/
theorem eq_toExteriorDerivation_of_isGradedDerivation
    {F : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E}
    (hF : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A E) 0 F) :
    F = (ofExteriorGradedDerivation F hF).toExteriorDerivation := by
  refine exteriorGradedDerivation_ext Even.zero hF
    (ofExteriorGradedDerivation F hF).isGradedDerivation_toExteriorDerivation ?_ ?_
  · intro a
    have ha : F (algebraMap A (ExteriorAlgebra A E) a) ∈
        TauCeti.ExteriorAlgebra.integerGrading A E 0 := by
      simpa only [add_zero, TauCeti.mem_exteriorIntGradingR_iff] using
        hF.map_mem (TauCeti.algebraMap_mem_exteriorIntGradingR_zero (R := R) (E := E) a)
    rw [toExteriorDerivation_algebraMap]
    exact (ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero ha).symm
  · intro e
    have he : F (ExteriorAlgebra.ι A e) ∈ TauCeti.ExteriorAlgebra.integerGrading A E 1 := by
      simpa only [add_zero, TauCeti.mem_exteriorIntGradingR_iff] using
        hF.map_mem (TauCeti.ι_mem_exteriorIntGradingR_one (R := R) (A := A) e)
    rw [toExteriorDerivation_ι]
    exact (ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one he).symm

variable (R A E)

/-- **Exterior Atiyah derivation equivalence**: `D ↦ D.toExteriorDerivation` is a canonical
`R`-linear isomorphism between `AtiyahDerivation R A E` and
`TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0`. -/
def exteriorGradedDerivationEquiv :
    AtiyahDerivation R A E ≃ₗ[R]
      TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0 where
  toFun D := ⟨D.toExteriorDerivation, isGradedDerivation_toExteriorDerivation D⟩
  map_add' D₁ D₂ := Subtype.ext (toExteriorDerivation_add D₁ D₂)
  map_smul' r D := Subtype.ext (toExteriorDerivation_smul r D)
  invFun F := ofExteriorGradedDerivation F.val F.property
  left_inv D := by
    apply AtiyahDerivation.ext
    · intro e
      change ExteriorAlgebra.degreeOneProj A E
        (D.toExteriorDerivation (ExteriorAlgebra.ι A e)) = D e
      rw [toExteriorDerivation_ι, ExteriorAlgebra.degreeOneProj_ι]
    · intro a
      change ExteriorAlgebra.algebraMapInv
        (D.toExteriorDerivation (algebraMap A (ExteriorAlgebra A E) a)) = D.symbol a
      rw [toExteriorDerivation_algebraMap, ExteriorAlgebra.algebraMap_leftInverse]
  right_inv F := Subtype.ext (eq_toExteriorDerivation_of_isGradedDerivation F.property).symm

variable {R A E}

/-- Coercion of `exteriorGradedDerivationEquiv R A E D` equals `D.toExteriorDerivation`. -/
@[simp, grind =] theorem coe_exteriorGradedDerivationEquiv_apply (D : AtiyahDerivation R A E) :
    ((exteriorGradedDerivationEquiv R A E D :
      TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0) :
        ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) = D.toExteriorDerivation := rfl

/-- Evaluation of `(exteriorGradedDerivationEquiv R A E).symm F` on `e : E`. -/
@[simp, grind =] theorem exteriorGradedDerivationEquiv_symm_apply
    (F : TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0) (e : E) :
    ((exteriorGradedDerivationEquiv R A E).symm F) e =
      ExteriorAlgebra.degreeOneProj A E ((F : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E)
        (ExteriorAlgebra.ι A e)) := rfl

/-- Symbol of `(exteriorGradedDerivationEquiv R A E).symm F` at `a : A`. -/
@[simp, grind =] theorem exteriorGradedDerivationEquiv_symm_symbol
    (F : TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0) (a : A) :
    ((exteriorGradedDerivationEquiv R A E).symm F).symbol a =
      ExteriorAlgebra.algebraMapInv ((F : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E)
        (algebraMap A (ExteriorAlgebra A E) a)) := rfl

/-- `A`-scalar compatibility of `exteriorGradedDerivationEquiv`. -/
theorem coe_exteriorGradedDerivationEquiv_a_smul (a : A) (D : AtiyahDerivation R A E) :
    ((exteriorGradedDerivationEquiv R A E (a • D) :
      TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0) :
        ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) =
      (LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A E) a)).comp
        (exteriorGradedDerivationEquiv R A E D :
          ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) := by
  ext x; exact toExteriorDerivation_a_smul a D x

/-- Lie bracket compatibility of `exteriorGradedDerivationEquiv`. -/
theorem coe_exteriorGradedDerivationEquiv_lie (D₁ D₂ : AtiyahDerivation R A E) :
    ((exteriorGradedDerivationEquiv R A E ⁅D₁, D₂⁆ :
      TauCeti.gradedDerivationSubmodule (TauCeti.exteriorIntGradingR R A E) 0) :
        ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) =
      TauCeti.gradedEndBracket 0 0
        (exteriorGradedDerivationEquiv R A E D₁ :
          ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E)
        (exteriorGradedDerivationEquiv R A E D₂ :
          ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) :=
  toExteriorDerivation_lie D₁ D₂

end Lift
end AtiyahDerivation
end

@[expose] public section

/-! ### 4. Negative-degree vanishing and degree-`0` transposed Poisson classification -/

namespace TauCeti
section TransposedClassification
variable {R A E : Type*} [CommRing R] [Invertible (2 : R)] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

/-- **Negative-degree graded transposed Poisson vanishing on `ExteriorAlgebra A E`**: when `2` is
invertible in `R`, every graded transposed Poisson bracket of negative integer degree `k < 0` on
`(ExteriorAlgebra A E, exteriorIntGradingR R A E)` vanishes identically. -/
theorem isGradedTransposedPoisson_exterior_iff_eq_zero_of_neg {k : ℤ} (hk : k < 0)
    (B : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) :
    IsGradedTransposedPoisson (exteriorIntGradingR R A E) k B ↔ B = 0 := by
  rcases Int.even_or_odd k with heven | hodd
  · refine ⟨fun hB ↦ ?_, fun h ↦ h ▸ isGradedTransposedPoisson_zero _ _⟩
    let D : gradedDerivationSubmodule (exteriorIntGradingR R A E) k :=
      (gradedEvenTransposedEquiv (exteriorIntGradingR R A E) heven).symm ⟨B, hB⟩
    have hD0 : (D : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) = 0 := by
      apply LinearMap.ext; intro x
      induction x using ExteriorAlgebra.induction with
      | algebraMap a =>
        have hmem : D.val (algebraMap A (ExteriorAlgebra A E) a) ∈
            exteriorIntGradingR R A E (0 + k) :=
          D.property.map_mem (algebraMap_mem_exteriorIntGradingR_zero a)
        rw [zero_add, exteriorIntGradingR_of_neg hk, Submodule.mem_bot] at hmem; exact hmem
      | ι e =>
        have hmem : D.val (ExteriorAlgebra.ι A e) ∈ exteriorIntGradingR R A E (1 + k) :=
          D.property.map_mem (ι_mem_exteriorIntGradingR_one e)
        rcases lt_or_eq_of_le (by omega : 1 + k ≤ 0) with hneg | hzero
        · rw [exteriorIntGradingR_of_neg hneg, Submodule.mem_bot] at hmem; exact hmem
        · have hk1 : k = -1 := by omega
          exact absurd (hk1 ▸ heven) (by decide)
      | mul u v ihu ihv => simp [D.property.mul_of_even heven u v, ihu, ihv]
      | add u v ihu ihv => simp [_root_.map_add, ihu, ihv]
    have hBeq : B = evenDerivationBracket (D : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) :=
      (congrArg Subtype.val
        ((gradedEvenTransposedEquiv (exteriorIntGradingR R A E) heven).apply_symm_apply
          ⟨B, hB⟩)).symm
    rw [hBeq, hD0]; ext x y; simp
  · exact isGradedTransposedPoisson_iff_eq_zero_of_odd_of_neg (exteriorIntGradingR R A E)
      (fun _ hp ↦ exteriorIntGradingR_of_neg hp) hodd hk B

variable (R A E) in
/-- Submodule form of negative-degree vanishing: `gradedTransposedPoissonSubmodule` on
`(ExteriorAlgebra A E, exteriorIntGradingR R A E)` is `⊥` for all `k < 0`. -/
theorem gradedTransposedPoisson_exterior_eq_bot_of_neg {k : ℤ} (hk : k < 0) :
    gradedTransposedPoissonSubmodule (exteriorIntGradingR R A E) k = ⊥ := by
  ext B; rw [mem_gradedTransposedPoissonSubmodule, Submodule.mem_bot,
    isGradedTransposedPoisson_exterior_iff_eq_zero_of_neg hk]

end TransposedClassification
end TauCeti

namespace AtiyahDerivation
section DegreeZeroTransposed
variable (R A E : Type*) [CommRing R] [Invertible (2 : R)] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

/-- **Degree-`0` exterior transposed Poisson classification**: when `2` is invertible in `R`,
`D ↦ evenDerivationBracket D.toExteriorDerivation` is a canonical `R`-linear isomorphism between
`AtiyahDerivation R A E` and
`TauCeti.gradedTransposedPoissonSubmodule (TauCeti.exteriorIntGradingR R A E) 0`. -/
noncomputable def exteriorDegreeZeroTransposedEquiv :
    AtiyahDerivation R A E ≃ₗ[R]
      TauCeti.gradedTransposedPoissonSubmodule (TauCeti.exteriorIntGradingR R A E) 0 :=
  (exteriorGradedDerivationEquiv R A E).trans
    (TauCeti.gradedEvenTransposedEquiv (TauCeti.exteriorIntGradingR R A E) Even.zero)

variable {R A E}

/-- Coercion of `exteriorDegreeZeroTransposedEquiv R A E D` equals
`TauCeti.evenDerivationBracket D.toExteriorDerivation`. -/
@[simp, grind =] theorem coe_exteriorDegreeZeroTransposedEquiv_apply (D : AtiyahDerivation R A E) :
    ((exteriorDegreeZeroTransposedEquiv R A E D :
      TauCeti.gradedTransposedPoissonSubmodule (TauCeti.exteriorIntGradingR R A E) 0) :
        ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) =
      TauCeti.evenDerivationBracket D.toExteriorDerivation := rfl

/-- Evaluation of `(exteriorDegreeZeroTransposedEquiv R A E).symm B` on `e : E`. -/
@[simp, grind =] theorem exteriorDegreeZeroTransposedEquiv_symm_apply
    (B : TauCeti.gradedTransposedPoissonSubmodule (TauCeti.exteriorIntGradingR R A E) 0) (e : E) :
    ((exteriorDegreeZeroTransposedEquiv R A E).symm B) e =
      ExteriorAlgebra.degreeOneProj A E
        ((B : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) 1
          (ExteriorAlgebra.ι A e)) := rfl

/-- Symbol of `(exteriorDegreeZeroTransposedEquiv R A E).symm B` at `a : A`. -/
@[simp, grind =] theorem exteriorDegreeZeroTransposedEquiv_symm_symbol
    (B : TauCeti.gradedTransposedPoissonSubmodule (TauCeti.exteriorIntGradingR R A E) 0) (a : A) :
    ((exteriorDegreeZeroTransposedEquiv R A E).symm B).symbol a =
      ExteriorAlgebra.algebraMapInv
        ((B : ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E →ₗ[R] ExteriorAlgebra A E) 1
          (algebraMap A (ExteriorAlgebra A E) a)) := rfl

end DegreeZeroTransposed

section Witness

/-- **Positive separation witness (`k = 0`)**: over any nontrivial commutative ring `R` with `2`
invertible, `ofEndA LinearMap.id : AtiyahDerivation R R R` induces a nonzero degree-`0` graded
transposed Poisson bracket on `ExteriorAlgebra R R`. -/
theorem exteriorDegreeZeroTransposedEquiv_id_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    ((exteriorDegreeZeroTransposedEquiv R R R
        (ofEndA (R := R) (LinearMap.id : Module.End R R)) :
        TauCeti.gradedTransposedPoissonSubmodule (TauCeti.exteriorIntGradingR R R R) 0) :
      ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R) ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 1) (ExteriorAlgebra.ι R (1 : R))
  simp only [coe_exteriorDegreeZeroTransposedEquiv_apply, TauCeti.evenDerivationBracket_apply,
    one_mul, LinearMap.zero_apply, toExteriorDerivation_one, zero_mul, sub_zero,
    toExteriorDerivation_ι, ofEndA_apply, LinearMap.id_apply] at h1
  exact one_ne_zero ((ExteriorAlgebra.ι_eq_zero_iff (R := R) (1 : R)).mp h1)

end Witness
end AtiyahDerivation
