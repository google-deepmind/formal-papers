/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.Action.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Graded and Real `G`-`C*`-Algebras, `σ`-Unitality, and `ℤ/2ℤ`-Graded Clifford Tensoring

Foundations (under standard Lean axioms) for `ℤ/2ℤ`-graded and Real `G`-`C*`-algebras, `σ`-unital
`C*`-algebras,
the universe-polymorphic complex `C*`-algebra `PUnitComplex`, and the genuine noncommutative
`ℤ/2ℤ`-graded Clifford tensor product `A ⊗̂ ℂℓ_1` (realized as a closed `NonUnitalStarSubalgebra`
inside `CStarMatrix (Fin 2) (Fin 2) A`) together with its iterated complex (`A ⊗̂ ℂℓ_n`) and
Real (`A ⊗̂ ℂℓ_{p, q}`) towers.

## Mathematical construction of `A ⊗̂ ℂℓ_1`

Let `(A, γ)` be a `ℤ/2ℤ`-graded `C*`-algebra. Writing `a = a₀ + a₁` for the decomposition into
`γ`-even and `γ`-odd parts, the genuine `ℤ/2ℤ`-graded tensor product `A ⊗̂ ℂℓ_1` embeds
isometrically as the closed `⋆`-subalgebra of `2 × 2` matrices over `A`:
```
  { [[a, c], [d, b]] ∈ M₂(A) | γ(a) = a, γ(b) = b, γ(c) = -c, γ(d) = -d }
```
under `(a₀ + a₁) ⊗̂ 1 ↦ [[a₀, a₁], [a₁, a₀]]` and `(a₀ + a₁) ⊗̂ e ↦ [[a₀, -a₁], [a₁, -a₀]]`
(where `e = e^*`, `e^2 = 1` is odd). The grading on `A ⊗̂ ℂℓ_1` is conjugation by the unitary
`J = [[0, -1], [1, 0]]`, i.e., `Γ([[a, c], [d, b]]) = [[b, -d], [-c, a]]`.

In particular:
* When `γ = id` (trivial grading), `A ⊗̂ ℂℓ_1` consists of diagonal matrices `[[a, 0], [0, b]]`
  (`≅ A × A` with factor-swapping grading `[[a, 0], [0, b]] ↦ [[b, 0], [0, a]]`).
* On the second step `(A ⊗̂ ℂℓ_1) ⊗̂ ℂℓ_1 = A ⊗̂ ℂℓ_2`, the off-diagonal entries are non-zero,
  making `ℂ ⊗̂ ℂℓ_2 ≃⋆ₐ[ℂ] M₂(ℂ)` genuinely noncommutative (`NonCommutative` proved in Lean with
  standard axioms).
* On Real `ℤ/2ℤ`-graded `G`-`C*`-algebras, `A ⊗̂ ℂℓ_{1, 0}` carries entrywise conjugation
  `[[a, c], [d, b]] ↦ [[ā, c̄], [d̄, b̄]]`, while `A ⊗̂ ℂℓ_{0, 1}` carries swapped conjugation
  `[[a, c], [d, b]] ↦ [[b̄, d̄], [c̄, ā]]` (fixing the odd anti-self-adjoint generator `i e` with
  `(i e)^2 = -1`, `(i e)^* = -(i e)`).

## Main declarations

* `PaperLib.GradedCStarAction`, `PaperLib.IsEquivariantDegreeZeroStarHom`,
  `PaperLib.RealGradedCStarAction`, `PaperLib.complexConjStarRingEquiv`.
* `PaperLib.IsSigmaUnitalCStarAlgebra`, `PaperLib.isSigmaUnitalCStarAlgebra_of_unital`,
  `PaperLib.isSigmaUnitalCStarAlgebra_of_separableSpace`,
  `PaperLib.DiscreteReal`, `PaperLib.not_isSigmaUnitalCStarAlgebra_zeroAtInfty_discreteReal`.
* `PaperLib.CliffordOneSubalgebra`, `PaperLib.CliffordOneTensor`,
  `PaperLib.GradedCStarObj`, `PaperLib.RealGradedCStarObj`,
  `PaperLib.cliffordPowObj`, `PaperLib.CliffordPowTensor`, `PaperLib.cliffordPowAction`,
  `PaperLib.realCliffordPowObj`, `PaperLib.RealCliffordPowTensor`,
  `PaperLib.realCliffordPowAction`.
* `PaperLib.cliffordTwoComplexEquivMatrix`, `PaperLib.not_commutative_cliffordTwoComplex`.
* `PaperLib.PUnitComplex`, `PaperLib.punitComplexEquivComplex`.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder ZeroAtInfty

open TauCeti

namespace PaperLib

universe u v

/-! ### 1. Graded and Real `G`-`C*`-Algebras -/

section GradedAndRealActions

/-- A `ℤ/2ℤ`-graded `G`-`C*`-algebra: a `CStarAction G A` with an involutive `⋆`-automorphism
`grading` commuting with `G`. -/
structure GradedCStarAction (G : Type v) (A : Type u) [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] extends CStarAction G A where
  /-- The `ℤ/2ℤ`-grading `⋆`-automorphism `γ_A : A ≃⋆ₐ[ℂ] A`. -/
  grading : A ≃⋆ₐ[ℂ] A
  /-- `grading` is involutive (`γ_A² = id`). -/
  grading_involutive : ∀ a : A, grading (grading a) = a
  /-- The `G`-action commutes with `grading`. -/
  grading_comm : ∀ (g : G) (a : A), toCStarAction g (grading a) = grading (toCStarAction g a)

namespace GradedCStarAction

/-- Equip any `CStarAction G A` with the trivial grading `id`. -/
def ofCStarAction {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : CStarAction G A) : GradedCStarAction G A :=
  ⟨α, .refl ℂ A, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The trivial `ℤ/2ℤ`-graded `G`-`C*`-algebra structure on `A`. -/
def trivial (G : Type v) (A : Type u) [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] :
    GradedCStarAction G A := ofCStarAction (CStarAction.trivial (G := G) (A := A))

/-- The ungraded, trivial-group (`G = PUnit.{1}`) `GradedCStarAction` on `A`. -/
def trivialGroup (A : Type u) [NonUnitalCStarAlgebra A] : GradedCStarAction PUnit.{1} A :=
  trivial PUnit.{1} A

section Ops

variable {G : Type v} {A : Type u} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]

@[ext] theorem ext {α β : GradedCStarAction G A}
    (hact : α.toCStarAction = β.toCStarAction) (hgr : α.grading = β.grading) : α = β := by
  cases α; cases β; simp only [mk.injEq]; exact ⟨hact, hgr⟩

/-- The grading involution as a continuous `ℂ`-linear map. -/
def gradingCLM (α : GradedCStarAction G A) : A →L[ℂ] A :=
  ⟨⟨⟨α.grading, map_add α.grading⟩, map_smul α.grading⟩,
    (StarAlgEquiv.isometry α.grading).continuous⟩

@[simp] lemma ofCStarAction_toCStarAction (α : CStarAction G A) :
    (ofCStarAction α).toCStarAction = α := rfl

@[simp] lemma ofCStarAction_grading (α : CStarAction G A) (a : A) :
    (ofCStarAction α).grading a = a := rfl

@[simp] lemma trivial_toCStarAction : (trivial G A).toCStarAction = CStarAction.trivial := rfl

@[simp] lemma trivial_grading (a : A) : (trivial G A).grading a = a := rfl

@[simp] lemma trivialGroup_grading (a : A) : (trivialGroup A).grading a = a := rfl

@[simp] lemma gradingCLM_apply (α : GradedCStarAction G A) (a : A) :
    α.gradingCLM a = α.grading a := rfl

end Ops

end GradedCStarAction

section EquivHom

variable {G : Type v} {A B C : Type u} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Predicate that `f : A →⋆ₙₐ[ℂ] B` is a `G`-equivariant, degree-`0` `⋆`-homomorphism. -/
def IsEquivariantDegreeZeroStarHom (α : GradedCStarAction G A) (β : GradedCStarAction G B)
    (f : A →⋆ₙₐ[ℂ] B) : Prop :=
  (∀ a : A, f (α.grading a) = β.grading (f a)) ∧
    (∀ (g : G) (a : A), f (α.toCStarAction g a) = β.toCStarAction g (f a))

@[simp, grind =] lemma isEquivariantDegreeZeroStarHom_iff (α : GradedCStarAction G A)
    (β : GradedCStarAction G B) (f : A →⋆ₙₐ[ℂ] B) : IsEquivariantDegreeZeroStarHom α β f ↔
      (∀ a : A, f (α.grading a) = β.grading (f a)) ∧
        (∀ (g : G) (a : A), f (α.toCStarAction g a) = β.toCStarAction g (f a)) := Iff.rfl

/-- The identity `⋆`-homomorphism is equivariant and degree `0`. -/
theorem isEquivariantDegreeZeroStarHom_id (α : GradedCStarAction G A) :
    IsEquivariantDegreeZeroStarHom α α (NonUnitalStarAlgHom.id ℂ A) := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of equivariant degree-`0` `⋆`-homomorphisms is equivariant and degree `0`. -/
theorem IsEquivariantDegreeZeroStarHom.comp {α : GradedCStarAction G A} {β : GradedCStarAction G B}
    {γ : GradedCStarAction G C} {g : B →⋆ₙₐ[ℂ] C} {f : A →⋆ₙₐ[ℂ] B}
    (hg : IsEquivariantDegreeZeroStarHom β γ g) (hf : IsEquivariantDegreeZeroStarHom α β f) :
    IsEquivariantDegreeZeroStarHom α γ (g.comp f) :=
  ⟨fun a ↦ by simp [hf.1 a, hg.1 (f a)], fun x a ↦ by simp [hf.2 x a, hg.2 x (f a)]⟩

end EquivHom

/-- A Real `ℤ/2ℤ`-graded `G`-`C*`-algebra: a `GradedCStarAction G A` with a conjugate-linear
involutive `⋆`-ring automorphism `conjAut` commuting with `G` and `grading`. -/
structure RealGradedCStarAction (G : Type v) (A : Type u) [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] extends GradedCStarAction G A where
  /-- The conjugate-linear involutive `⋆`-ring automorphism defining the Real structure. -/
  conjAut : A ≃⋆+* A
  /-- `conjAut` is conjugate-linear over `ℂ`. -/
  conjAut_smul : ∀ (c : ℂ) (a : A), conjAut (c • a) = star c • conjAut a
  /-- `conjAut` is involutive. -/
  conjAut_involutive : ∀ a : A, conjAut (conjAut a) = a
  /-- `conjAut` preserves the `ℤ/2ℤ`-grading. -/
  conjAut_grading : ∀ a : A, conjAut (grading a) = grading (conjAut a)
  /-- `conjAut` commutes with the `G`-action. -/
  conjAut_comm : ∀ (g : G) (a : A), toCStarAction g (conjAut a) = conjAut (toCStarAction g a)

/-- Standard complex conjugation as a `⋆`-ring automorphism `ℂ ≃⋆+* ℂ`. -/
def complexConjStarRingEquiv : ℂ ≃⋆+* ℂ where
  toFun := starRingEnd ℂ; invFun := starRingEnd ℂ; left_inv := star_star; right_inv := star_star
  map_mul' := map_mul (starRingEnd ℂ); map_add' := map_add (starRingEnd ℂ); map_star' _ := rfl

/-- Standard Real `ℤ/2ℤ`-graded `G`-`C*`-algebra structure on `ℂ` with complex conjugation. -/
noncomputable def RealGradedCStarAction.complex (G : Type v) [Group G] [TopologicalSpace G] :
    RealGradedCStarAction G ℂ :=
  ⟨GradedCStarAction.trivial G ℂ, complexConjStarRingEquiv,
   fun c z ↦ by change star (c * z) = star c * star z; rw [star_mul, mul_comm],
   star_star, fun _ ↦ rfl, fun _ _ ↦ by simp [GradedCStarAction.trivial]⟩

/-- Sharpness witness: the identity map on `ℂ` is not conjugate-linear. -/
theorem not_isRealConjLinear_id_complex :
    ¬ (∀ (c z : ℂ), (id : ℂ → ℂ) (c • z) = star c • id z) := fun h ↦ by
  have hI := h Complex.I 1
  simp only [id_eq, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_I] at hI
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination hI)

/-! ### 2. `σ`-Unital `C*`-Algebras and `PUnitComplex` -/

/-- A possibly non-unital `C*`-algebra `B` is `σ`-unital if it admits a countable increasing
positive contractive two-sided sequential approximate unit `(u_n)_{n ∈ ℕ}`. -/
def IsSigmaUnitalCStarAlgebra (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] : Prop :=
  ∃ u : ℕ → B, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ (∀ n, u n ≤ u (n + 1)) ∧
    (∀ b : B, Tendsto (fun n ↦ u n * b) atTop (𝓝 b)) ∧
    (∀ b : B, Tendsto (fun n ↦ b * u n) atTop (𝓝 b))

@[simp, grind =] lemma isSigmaUnitalCStarAlgebra_iff (B : Type*) [NonUnitalCStarAlgebra B]
    [PartialOrder B] : IsSigmaUnitalCStarAlgebra B ↔
      ∃ u : ℕ → B, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ (∀ n, u n ≤ u (n + 1)) ∧
        (∀ b : B, Tendsto (fun n ↦ u n * b) atTop (𝓝 b)) ∧
        (∀ b : B, Tendsto (fun n ↦ b * u n) atTop (𝓝 b)) := Iff.rfl

/-- Every unital `C*`-algebra is `σ`-unital via `u n = 1`. -/
theorem isSigmaUnitalCStarAlgebra_of_unital (B : Type*) [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : IsSigmaUnitalCStarAlgebra B :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun _ ↦ by
    rcases subsingleton_or_nontrivial B with h | _
    · rw [Subsingleton.elim (1 : B) 0]; simp
    · simp, fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma tendsto_of_contractive_dense_approx {B : Type*} [SeminormedAddCommGroup B]
    {d : ℕ → B} (hd : DenseRange d) {T : ℕ → B → B}
    (hlin : ∀ n x y, T n (x - y) = T n x - T n y) (hnorm : ∀ n x, ‖T n x‖ ≤ ‖x‖)
    (happrox : ∀ n k, k ≤ n → ‖T n (d k) - d k‖ < (1 : ℝ) / (n + 1)) (b : B) :
    Tendsto (fun n ↦ T n b) atTop (𝓝 b) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd b) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
    refine ⟨max k N, fun n hn ↦ ?_⟩
    have hNn : (N : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_succ_of_le (le_of_max_le_right hn)
    have hinv : (1 : ℝ) / (n + 1) < ε / 3 := (div_lt_iff₀ (by positivity)).mpr <| by
      linarith [(div_lt_iff₀ hε).mp hN, mul_le_mul_of_nonneg_right hNn hε.le]
    have hbd : ‖b - d k‖ < ε / 3 := by simpa [dist_eq_norm] using hk
    calc dist (T n b) b = ‖T n (b - d k) + (T n (d k) - d k) + (d k - b)‖ := by
          rw [dist_eq_norm, hlin]; congr 1; abel
      _ ≤ ‖b - d k‖ + ‖T n (d k) - d k‖ + ‖d k - b‖ :=
          norm_add₃_le.trans (by gcongr; exact hnorm n _)
      _ < ε := by rw [norm_sub_rev (d k) b]; linarith [happrox n k (le_of_max_le_left hn)]

/-- Every separable `C*`-algebra is `σ`-unital, admitting an increasing positive strictly
sub-contractive sequential approximate unit. -/
theorem isSigmaUnitalCStarAlgebra_of_separableSpace (B : Type*) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [TopologicalSpace.SeparableSpace B] :
    IsSigmaUnitalCStarAlgebra B := by
  let d := TopologicalSpace.denseSeq B
  have hstep : ∀ (n : ℕ) (a : B), 0 ≤ a → ‖a‖ < 1 → ∃ b : B, 0 ≤ b ∧ ‖b‖ < 1 ∧ a ≤ b ∧
      ∀ k ≤ n, ‖b * d k - d k‖ < (1 : ℝ) / (n + 1) ∧ ‖d k * b - d k‖ < (1 : ℝ) / (n + 1) := by
    intro n a ha0 ha1
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have ha_ev : ∀ᶠ x in CStarAlgebra.approximateUnit B, a ≤ x :=
      (CStarAlgebra.hasBasis_approximateUnit B).eventually_iff.mpr ⟨a, ⟨ha0, ha1⟩, fun _ hx ↦ hx.1⟩
    have hfin : ∀ᶠ x in CStarAlgebra.approximateUnit B, ∀ k ∈ Finset.range (n + 1),
        ‖x * d k - d k‖ < 1 / (n + 1) ∧ ‖d k * x - d k‖ < 1 / (n + 1) := by
      rw [eventually_all_finset]; intro k _
      exact ((((CStarAlgebra.increasingApproximateUnit B).tendsto_mul_right (d k)).eventually
        (Metric.ball_mem_nhds (d k) hpos)).and
        (((CStarAlgebra.increasingApproximateUnit B).tendsto_mul_left (d k)).eventually
          (Metric.ball_mem_nhds (d k) hpos))).mono fun x hx ↦
        ⟨by simpa [dist_eq_norm] using hx.1, by simpa [dist_eq_norm] using hx.2⟩
    obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ :=
      (CStarAlgebra.hasBasis_approximateUnit B).eventually_iff.mp (ha_ev.and hfin)
    have hself := hb ⟨le_rfl, by simpa [Metric.mem_closedBall] using hb1.le⟩
    exact ⟨b, hb0, hb1, hself.1, fun k hk ↦ hself.2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  let seq : (n : ℕ) → { b : B // 0 ≤ b ∧ ‖b‖ < 1 ∧
      ∀ k ≤ n, ‖b * d k - d k‖ < (1 : ℝ) / (n + 1) ∧ ‖d k * b - d k‖ < (1 : ℝ) / (n + 1) } :=
    Nat.rec (let h0 := hstep 0 0 le_rfl (by simp)
      ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1, h0.choose_spec.2.2.2⟩)
      (fun n prev ↦ let h := hstep (n + 1) prev.val prev.property.1 prev.property.2.1
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2⟩)
  have hd := TopologicalSpace.denseRange_denseSeq B
  refine ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property.1, fun n ↦ (seq n).property.2.1.le,
    fun n ↦ (hstep (n + 1) (seq n).val (seq n).property.1 (seq n).property.2.1).choose_spec.2.2.1,
    tendsto_of_contractive_dense_approx hd (fun _ _ _ ↦ mul_sub _ _ _)
      (fun n x ↦
        (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg x) (seq n).property.2.1.le))
      (fun n k hk ↦ ((seq n).property.2.2 k hk).1),
    tendsto_of_contractive_dense_approx hd (fun _ _ _ ↦ sub_mul _ _ _)
      (fun n x ↦
        (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg x) (seq n).property.2.1.le))
      (fun n k hk ↦ ((seq n).property.2.2 k hk).2)⟩

/-- Discrete copy of `ℝ` serving as the spectrum of `C₀(DiscreteReal, ℂ)`. -/
@[ext] structure DiscreteReal where
  /-- Underlying real coordinate. -/
  val : ℝ

/-- Discrete topology on `DiscreteReal`. -/
instance instTopologicalSpaceDiscreteReal : TopologicalSpace DiscreteReal := ⊥

/-- Discrete topology witness on `DiscreteReal`. -/
instance instDiscreteTopologyDiscreteReal : DiscreteTopology DiscreteReal := ⟨rfl⟩

/-- Spectral partial order on `C₀(DiscreteReal, ℂ)`. -/
noncomputable instance instPartialOrderZeroAtInftyDiscreteReal :
    PartialOrder C₀(DiscreteReal, ℂ) := CStarAlgebra.spectralOrder C₀(DiscreteReal, ℂ)

/-- Sharpness witness: `C₀(DiscreteReal, ℂ)` is not `σ`-unital. -/
theorem not_isSigmaUnitalCStarAlgebra_zeroAtInfty_discreteReal :
    ¬ IsSigmaUnitalCStarAlgebra C₀(DiscreteReal, ℂ) := by
  rintro ⟨u, -, -, -, huL, -⟩
  have hcnt : ∀ n : ℕ, {x : DiscreteReal | u n x ≠ 0}.Countable := fun n ↦ by
    have hsub : {x : DiscreteReal | u n x ≠ 0} ⊆
        ⋃ m : ℕ, {x : DiscreteReal | (1 : ℝ) / (m + 1) ≤ ‖u n x‖} := fun x hx ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖u n x‖)
      have hm' : 1 < (m : ℝ) * ‖u n x‖ := (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hm
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_ofPred.mpr <|
        (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr (by nlinarith)⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun m ↦ ?_)
    obtain ⟨K, hK, hsubK⟩ := Filter.mem_cocompact.mp <| (zero_at_infty (u n)).eventually
      (Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / (m + 1)))
    refine (hK.finite_of_discrete.subset fun x hx ↦ ?_).countable
    by_contra hxK; have hlt : ‖u n x‖ < 1 / (m + 1) := by simpa using hsubK hxK
    linarith [Set.mem_ofPred.mp hx]
  have hne : ((⋃ n : ℕ, {x : DiscreteReal | u n x ≠ 0})ᶜ : Set DiscreteReal).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    exact not_countable_iff.mpr
      (Function.Injective.uncountable (f := DiscreteReal.mk) fun _ _ h ↦
        congrArg DiscreteReal.val h) (Set.countable_univ_iff.mp (hemp ▸ Set.countable_iUnion hcnt))
  obtain ⟨x₀, hx₀⟩ := hne; classical
  let δ : C₀(DiscreteReal, ℂ) :=
    ⟨⟨fun x ↦ if x = x₀ then 1 else 0, continuous_of_discreteTopology⟩,
      Filter.tendsto_iff_forall_eventually_mem.mpr fun V hV ↦
        Filter.mem_cocompact.mpr ⟨{x₀}, (Set.finite_singleton x₀).isCompact, fun x hx ↦ by
          have hne' : x ≠ x₀ := fun h ↦ hx h; simpa [hne'] using mem_of_mem_nhds hV⟩⟩
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (huL δ) 1 zero_lt_one
  have hlt1 : dist ((u n * δ).toBCF) δ.toBCF < 1 := hn n le_rfl
  have hun0 : u n x₀ = 0 := by by_contra hne0; exact hx₀ (Set.mem_iUnion.mpr ⟨n, hne0⟩)
  have hle : dist ((u n * δ).toBCF x₀) (δ.toBCF x₀) ≤ dist ((u n * δ).toBCF) δ.toBCF :=
    BoundedContinuousFunction.dist_coe_le_dist x₀
  have hval : dist ((u n * δ).toBCF x₀) (δ.toBCF x₀) = 1 := by
    change dist (u n x₀ * δ x₀) (δ x₀) = 1; simp [hun0, δ]
  linarith

/-- Universe-polymorphic copy `ULift.{u} ℂ` of the complex `C*`-algebra `ℂ`. -/
abbrev PUnitComplex.{u'} : Type u' := ULift.{u'} ℂ

/-- Star involution on `PUnitComplex.{u}` lifted from `ℂ`. -/
instance instStarPUnitComplex : Star PUnitComplex.{u} where star z := ULift.up (star z.down)

/-- Star-ring structure on `PUnitComplex.{u}` lifted from `ℂ`. -/
instance instStarRingPUnitComplex : StarRing PUnitComplex.{u} where
  star_involutive z := ULift.ext (star_star z.down)
  star_mul x y := ULift.ext (star_mul x.down y.down)
  star_add x y := ULift.ext (star_add x.down y.down)

/-- Star-module structure on `PUnitComplex.{u}` over `ℂ`. -/
instance instStarModulePUnitComplex : StarModule ℂ PUnitComplex.{u} where
  star_smul c z := ULift.ext (star_smul c z.down)

/-- `C*`-ring norm identity on `PUnitComplex.{u}`. -/
instance instCStarRingPUnitComplex : CStarRing PUnitComplex.{u} where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.down

/-- Completeness of `PUnitComplex.{u}` lifted from `ℂ`. -/
instance instCompleteSpacePUnitComplex : CompleteSpace PUnitComplex.{u} :=
  (UniformEquiv.ulift (α := ℂ)).completeSpace_iff.mpr inferInstance

/-- Unital `C*`-algebra structure on `PUnitComplex.{u}`. -/
noncomputable instance instCStarAlgebraPUnitComplex : CStarAlgebra PUnitComplex.{u} where
  star_smul c z := ULift.ext (star_smul c z.down)

/-- Partial order on `PUnitComplex.{u}` lifted from `ℂ`. -/
instance instPartialOrderPUnitComplex : PartialOrder PUnitComplex.{u} :=
  PartialOrder.lift ULift.down ULift.down_injective

/-- Star-ordered ring structure on `PUnitComplex.{u}` lifted from `ℂ`. -/
instance instStarOrderedRingPUnitComplex : StarOrderedRing PUnitComplex.{u} :=
  StarOrderedRing.of_nonneg_iff
    (fun {x y} h z ↦ show z.down + x.down ≤ z.down + y.down from
      add_le_add le_rfl (show x.down ≤ y.down from h))
    fun x ↦ ⟨fun hx ↦ by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (show 0 ≤ x.down from hx)
      exact AddSubmonoid.subset_closure ⟨ULift.up s, ULift.ext hs.symm⟩,
      fun hx ↦ AddSubmonoid.closure_induction
        (by rintro _ ⟨s, rfl⟩; exact star_mul_self_nonneg s.down) le_rfl
        (fun _ _ _ _ h₁ h₂ ↦ show (0 : ℂ) ≤ _ + _ from add_nonneg h₁ h₂) hx⟩

/-- Separability of `PUnitComplex.{u}` lifted from `ℂ`. -/
instance instSeparableSpacePUnitComplex : TopologicalSpace.SeparableSpace PUnitComplex.{u} :=
  ⟨⟨ULift.up '' Set.range (TopologicalSpace.denseSeq ℂ), (Set.countable_range _).image _, fun x ↦ by
    simpa using mem_closure_image continuous_uliftUp.continuousAt
      (TopologicalSpace.denseRange_denseSeq ℂ x.down)⟩⟩

/-- Canonical `⋆`-algebra equivalence `PUnitComplex.{u} ≃⋆ₐ[ℂ] ℂ`. -/
def punitComplexEquivComplex : PUnitComplex.{u} ≃⋆ₐ[ℂ] ℂ where
  toFun := ULift.down; invFun := ULift.up; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_star' _ := rfl

end GradedAndRealActions

/-! ### 3. Genuine `ℤ/2ℤ`-Graded Clifford Tensor Product `A ⊗̂ ℂℓ_1` inside `M₂(A)` -/

section CliffordAlgebra

/-- Parity sign `+1` for diagonal (`i = j`) and `-1` for off-diagonal (`i ≠ j`) in `Fin 2`. -/
def cliffordDiagSign (i j : Fin 2) : ℂ := if i = j then 1 else -1

/-- Swap `0 ↔ 1` in `Fin 2`. -/
def cliffordSwapFin2 (i : Fin 2) : Fin 2 := i + 1

@[simp] lemma cliffordSwapFin2_swap (i : Fin 2) : cliffordSwapFin2 (cliffordSwapFin2 i) = i := by
  fin_cases i <;> decide

private lemma cliffordDiagSign_mul (i k j : Fin 2) :
    cliffordDiagSign i k * cliffordDiagSign k j = cliffordDiagSign i j := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [cliffordDiagSign]

private lemma cliffordDiagSign_swap (i j : Fin 2) :
    cliffordDiagSign (cliffordSwapFin2 i) (cliffordSwapFin2 j) = cliffordDiagSign i j := by
  fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign, cliffordSwapFin2]

private lemma cliffordDiagSign_symm (i j : Fin 2) :
    cliffordDiagSign j i = cliffordDiagSign i j := by
  fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign]

private lemma star_cliffordDiagSign (i j : Fin 2) :
    star (cliffordDiagSign i j) = cliffordDiagSign i j := by
  fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign]

private lemma cliffordGrading_mul_entry {A : Type u} [NonUnitalCStarAlgebra A]
    (M N : CStarMatrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    ∑ k : Fin 2, (cliffordDiagSign i k • M (cliffordSwapFin2 i) (cliffordSwapFin2 k)) *
        (cliffordDiagSign k j • N (cliffordSwapFin2 k) (cliffordSwapFin2 j)) =
      cliffordDiagSign i j • (M * N) (cliffordSwapFin2 i) (cliffordSwapFin2 j) := by
  simp only [smul_mul_smul_comm, cliffordDiagSign_mul, ← Finset.smul_sum, CStarMatrix.mul_apply]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, cliffordSwapFin2, add_comm]

/-- Entrywise coordinate projection `M ↦ M i j` on `CStarMatrix (Fin 2) (Fin 2) A` is continuous
in the `C*`-algebra operator-norm topology. -/
private lemma continuous_cstarMatrix_entry {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (i j : Fin 2) :
    @Continuous (CStarMatrix (Fin 2) (Fin 2) A) A
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) _
      (fun M : CStarMatrix (Fin 2) (Fin 2) A ↦ M i j) := by
  have hcont_inv : Continuous (CStarMatrix.ofMatrixL (m := Fin 2) (n := Fin 2) (A := A)).symm :=
    (CStarMatrix.ofMatrixL (m := Fin 2) (n := Fin 2) (A := A)).symm.continuous
  exact ((continuous_apply j).comp (continuous_apply i)).comp hcont_inv

/-- The genuine `ℤ/2ℤ`-graded tensor product `A ⊗̂ ℂℓ_1` realized as the closed
`NonUnitalStarSubalgebra` of `CStarMatrix (Fin 2) (Fin 2) A` consisting of matrices
`[[a, c], [d, b]]` with `γ(a) = a`, `γ(b) = b`, `γ(c) = -c`, `γ(d) = -d`. -/
def CliffordOneSubalgebra {A : Type u} [NonUnitalCStarAlgebra A] (γ : A ≃⋆ₐ[ℂ] A) :
    NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) A) where
  carrier := { M | ∀ i j : Fin 2, γ (M i j) = cliffordDiagSign i j • M i j }
  zero_mem' i j := by simp
  add_mem' {M N} hM hN i j := by simp [CStarMatrix.add_apply, map_add, hM i j, hN i j, smul_add]
  smul_mem' c {M} hM i j := by
    rw [CStarMatrix.smul_apply, map_smul, hM i j, smul_comm]
  mul_mem' {M N} hM hN i j := by
    rw [CStarMatrix.mul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hM i k, hN k j, smul_mul_smul_comm, cliffordDiagSign_mul]
  star_mem' {M} hM i j := by
    simp only [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply, map_star,
      hM j i, star_smul, star_cliffordDiagSign, cliffordDiagSign_symm]

/-- Membership characterization for `CliffordOneSubalgebra γ`. -/
@[simp] lemma mem_cliffordOneSubalgebra_iff {A : Type u} [NonUnitalCStarAlgebra A]
    (γ : A ≃⋆ₐ[ℂ] A) {M : CStarMatrix (Fin 2) (Fin 2) A} :
    M ∈ CliffordOneSubalgebra γ ↔ ∀ i j : Fin 2, γ (M i j) = cliffordDiagSign i j • M i j :=
  Iff.rfl

/-- `CliffordOneSubalgebra γ` is closed in `CStarMatrix (Fin 2) (Fin 2) A`. -/
lemma isClosed_cliffordOneSubalgebra {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (γ : A ≃⋆ₐ[ℂ] A) :
    @IsClosed (CStarMatrix (Fin 2) (Fin 2) A)
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      ((CliffordOneSubalgebra γ : NonUnitalStarSubalgebra ℂ _) :
        Set (CStarMatrix (Fin 2) (Fin 2) A)) := by
  have hEq : ((CliffordOneSubalgebra γ : NonUnitalStarSubalgebra ℂ _) :
      Set (CStarMatrix (Fin 2) (Fin 2) A)) =
      ⋂ i : Fin 2, ⋂ j : Fin 2,
        { M : CStarMatrix (Fin 2) (Fin 2) A | γ (M i j) = cliffordDiagSign i j • M i j } := by
    ext M; simp [mem_cliffordOneSubalgebra_iff]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_eq
    ((StarAlgEquiv.isometry γ).continuous.comp (continuous_cstarMatrix_entry i j))
    (continuous_const.smul (continuous_cstarMatrix_entry i j))

/-- Carrier type of the genuine `ℤ/2ℤ`-graded tensor product `A ⊗̂ ℂℓ_1`. -/
abbrev CliffordOneTensor {A : Type u} [NonUnitalCStarAlgebra A] (γ : A ≃⋆ₐ[ℂ] A) : Type u :=
  CliffordOneSubalgebra γ

/-- Non-unital `C*`-algebra structure on the closed subalgebra `CliffordOneTensor γ`. -/
noncomputable instance instNonUnitalCStarAlgebraCliffordOneTensor {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (γ : A ≃⋆ₐ[ℂ] A) :
    NonUnitalCStarAlgebra (CliffordOneTensor γ) :=
  @NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (CStarMatrix (Fin 2) (Fin 2) A)
    (CStarMatrix.instNonUnitalCStarAlgebra) _ _ _ _ (CliffordOneSubalgebra γ)
    (isClosed_cliffordOneSubalgebra γ)

/-- Spectral partial order on `CliffordOneTensor γ`. -/
noncomputable instance instPartialOrderCliffordOneTensor {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (γ : A ≃⋆ₐ[ℂ] A) :
    PartialOrder (CliffordOneTensor γ) :=
  CStarAlgebra.spectralOrder (CliffordOneTensor γ)

/-- Star-ordered ring structure on `CliffordOneTensor γ`. -/
instance instStarOrderedRingCliffordOneTensor {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (γ : A ≃⋆ₐ[ℂ] A) :
    StarOrderedRing (CliffordOneTensor γ) :=
  CStarAlgebra.spectralOrderedRing (CliffordOneTensor γ)

/-- Entrywise `⋆`-automorphism on `CliffordOneTensor γ` induced by any `e : A ≃⋆ₐ[ℂ] A`
commuting with `γ`. -/
def cliffordOneEntryEquiv {A : Type u} [NonUnitalCStarAlgebra A] {γ : A ≃⋆ₐ[ℂ] A}
    (e : A ≃⋆ₐ[ℂ] A) (hcomm : ∀ a, e (γ a) = γ (e a)) :
    CliffordOneTensor γ ≃⋆ₐ[ℂ] CliffordOneTensor γ where
  toFun M := ⟨M.val.map e, (mem_cliffordOneSubalgebra_iff γ).mpr fun i j ↦ by
    rw [CStarMatrix.map_apply, ← hcomm, (mem_cliffordOneSubalgebra_iff γ).mp M.property i j,
      map_smul]⟩
  invFun M := ⟨M.val.map e.symm, (mem_cliffordOneSubalgebra_iff γ).mpr fun i j ↦ by
    have hsymm : ∀ a, e.symm (γ a) = γ (e.symm a) := fun a ↦ by
      apply e.injective
      change e (e.symm (γ a)) = e (γ (e.symm a))
      rw [e.apply_symm_apply, hcomm, e.apply_symm_apply]
    rw [CStarMatrix.map_apply, ← hsymm, (mem_cliffordOneSubalgebra_iff γ).mp M.property i j,
      map_smul]⟩
  left_inv M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    simp [CStarMatrix.map_apply]
  right_inv M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    simp [CStarMatrix.map_apply]
  map_mul' M N := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change e ((M.val * N.val) i j) = (M.val.map e * N.val.map e) i j
    simp [CStarMatrix.mul_apply, map_mul, CStarMatrix.map_apply]
  map_add' M N := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change e (M.val i j + N.val i j) = e (M.val i j) + e (N.val i j); exact map_add e _ _
  map_smul' c M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change e (c • M.val i j) = c • e (M.val i j); exact map_smul e c _
  map_star' M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change e (star (M.val j i)) = star (e (M.val j i)); exact map_star e _

@[simp] lemma cliffordOneEntryEquiv_apply {A : Type u} [NonUnitalCStarAlgebra A] {γ : A ≃⋆ₐ[ℂ] A}
    (e : A ≃⋆ₐ[ℂ] A) (hcomm : ∀ a, e (γ a) = γ (e a)) (M : CliffordOneTensor γ) (i j : Fin 2) :
    (cliffordOneEntryEquiv e hcomm M).val i j = e (M.val i j) := rfl

/-- Helper matrix for the canonical `ℤ/2ℤ`-grading `Γ([[a, c], [d, b]]) = [[b, -d], [-c, a]]`. -/
def cliffordOneGradingMat {A : Type u} [NonUnitalCStarAlgebra A]
    (M : CStarMatrix (Fin 2) (Fin 2) A) : CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.ofMatrix (fun i j ↦
    cliffordDiagSign i j • M (cliffordSwapFin2 i) (cliffordSwapFin2 j))

@[simp] lemma cliffordOneGradingMat_apply {A : Type u} [NonUnitalCStarAlgebra A]
    (M : CStarMatrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    cliffordOneGradingMat M i j =
      cliffordDiagSign i j • M (cliffordSwapFin2 i) (cliffordSwapFin2 j) := rfl

/-- Canonical `ℤ/2ℤ`-grading `Γ([[a, c], [d, b]]) = [[b, -d], [-c, a]]` on `A ⊗̂ ℂℓ_1`. -/
def cliffordOneGradingEquiv {A : Type u} [NonUnitalCStarAlgebra A] (γ : A ≃⋆ₐ[ℂ] A) :
    CliffordOneTensor γ ≃⋆ₐ[ℂ] CliffordOneTensor γ where
  toFun M := ⟨cliffordOneGradingMat M.val, (mem_cliffordOneSubalgebra_iff γ).mpr fun i j ↦ by
    rw [cliffordOneGradingMat_apply, map_smul,
      (mem_cliffordOneSubalgebra_iff γ).mp M.property (cliffordSwapFin2 i) (cliffordSwapFin2 j),
      cliffordDiagSign_swap, smul_comm]⟩
  invFun M := ⟨cliffordOneGradingMat M.val, (mem_cliffordOneSubalgebra_iff γ).mpr fun i j ↦ by
    rw [cliffordOneGradingMat_apply, map_smul,
      (mem_cliffordOneSubalgebra_iff γ).mp M.property (cliffordSwapFin2 i) (cliffordSwapFin2 j),
      cliffordDiagSign_swap, smul_comm]⟩
  left_inv M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change cliffordOneGradingMat (cliffordOneGradingMat M.val) i j = M.val i j
    rw [cliffordOneGradingMat_apply, cliffordOneGradingMat_apply, cliffordSwapFin2_swap,
      cliffordSwapFin2_swap, cliffordDiagSign_swap, smul_smul]
    have hsq : cliffordDiagSign i j * cliffordDiagSign i j = 1 := by
      fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign]
    rw [hsq, one_smul]
  right_inv M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change cliffordOneGradingMat (cliffordOneGradingMat M.val) i j = M.val i j
    rw [cliffordOneGradingMat_apply, cliffordOneGradingMat_apply, cliffordSwapFin2_swap,
      cliffordSwapFin2_swap, cliffordDiagSign_swap, smul_smul]
    have hsq : cliffordDiagSign i j * cliffordDiagSign i j = 1 := by
      fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign]
    rw [hsq, one_smul]
  map_mul' M N := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change cliffordDiagSign i j • (M.val * N.val) (cliffordSwapFin2 i) (cliffordSwapFin2 j) =
      ∑ k : Fin 2, (cliffordDiagSign i k • M.val (cliffordSwapFin2 i) (cliffordSwapFin2 k)) *
        (cliffordDiagSign k j • N.val (cliffordSwapFin2 k) (cliffordSwapFin2 j))
    exact (cliffordGrading_mul_entry M.val N.val i j).symm
  map_add' M N := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change cliffordDiagSign i j •
        (M.val (cliffordSwapFin2 i) (cliffordSwapFin2 j) +
          N.val (cliffordSwapFin2 i) (cliffordSwapFin2 j)) = _
    rw [smul_add]; rfl
  map_smul' c M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change cliffordDiagSign i j • (c • M.val (cliffordSwapFin2 i) (cliffordSwapFin2 j)) =
      c • (cliffordDiagSign i j • M.val (cliffordSwapFin2 i) (cliffordSwapFin2 j))
    exact smul_comm _ _ _
  map_star' M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change cliffordDiagSign i j • star (M.val (cliffordSwapFin2 j) (cliffordSwapFin2 i)) =
      star (cliffordDiagSign j i • M.val (cliffordSwapFin2 j) (cliffordSwapFin2 i))
    rw [star_smul, star_cliffordDiagSign, cliffordDiagSign_symm]

@[simp] lemma cliffordOneGradingEquiv_apply {A : Type u} [NonUnitalCStarAlgebra A]
    (γ : A ≃⋆ₐ[ℂ] A) (M : CliffordOneTensor γ) (i j : Fin 2) :
    (cliffordOneGradingEquiv γ M).val i j =
      cliffordDiagSign i j • M.val (cliffordSwapFin2 i) (cliffordSwapFin2 j) := rfl

/-- Genuine `ℤ/2ℤ`-graded `G`-`C*`-algebra action on `A ⊗̂ ℂℓ_1 = CliffordOneTensor α.grading`. -/
noncomputable def cliffordOneAction {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : GradedCStarAction G A) : GradedCStarAction G (CliffordOneTensor α.grading) where
  toMonoidHom :=
    { toFun g := cliffordOneEntryEquiv (α.toCStarAction g) (α.grading_comm g)
      map_one' := StarAlgEquiv.ext fun M ↦ Subtype.ext <| CStarMatrix.ext fun i j ↦ by
        rw [cliffordOneEntryEquiv_apply]; exact CStarAction.one_apply α.toCStarAction (M.val i j)
      map_mul' g h := StarAlgEquiv.ext fun M ↦ Subtype.ext <| CStarMatrix.ext fun i j ↦ by
        simp only [StarAlgEquiv.mul_apply, cliffordOneEntryEquiv_apply, CStarAction.mul_apply] }
  continuous_orbit M := by
    let _ : NonUnitalCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) A) :=
      CStarMatrix.instNonUnitalCStarAlgebra
    have hcont : Continuous (fun g : G ↦
        CStarMatrix.ofMatrixL (m := Fin 2) (n := Fin 2) (A := A)
          (fun i j ↦ α.toCStarAction g (M.val i j))) :=
      (CStarMatrix.ofMatrixL (m := Fin 2) (n := Fin 2) (A := A)).continuous.comp
        (continuous_pi fun i ↦ continuous_pi fun j ↦ α.toCStarAction.continuous_orbit (M.val i j))
    exact Continuous.subtype_mk hcont _
  grading := cliffordOneGradingEquiv α.grading
  grading_involutive M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    rw [cliffordOneGradingEquiv_apply, cliffordOneGradingEquiv_apply, cliffordSwapFin2_swap,
      cliffordSwapFin2_swap, cliffordDiagSign_swap, smul_smul]
    have hsq : cliffordDiagSign i j * cliffordDiagSign i j = 1 := by
      fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign]
    rw [hsq, one_smul]
  grading_comm g M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change (cliffordOneEntryEquiv (α.toCStarAction g) (α.grading_comm g)
        (cliffordOneGradingEquiv α.grading M)).val i j =
      (cliffordOneGradingEquiv α.grading
        (cliffordOneEntryEquiv (α.toCStarAction g) (α.grading_comm g) M)).val i j
    rw [cliffordOneEntryEquiv_apply, cliffordOneGradingEquiv_apply, cliffordOneGradingEquiv_apply,
      cliffordOneEntryEquiv_apply, map_smul]

/-- Bundled `ℤ/2ℤ`-graded `G`-`C*`-algebra object, supporting iterated genuine Clifford tensor
products `A ⊗̂ ℂℓ_n` without dependent-instance recursion issues. -/
structure GradedCStarObj (G : Type v) [Group G] [TopologicalSpace G] where
  /-- Underlying `C*`-algebra carrier. -/
  carrier : Type u
  /-- Non-unital `C*`-algebra structure on `carrier`. -/
  instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra carrier
  /-- Partial order on `carrier`. -/
  instPartialOrder : PartialOrder carrier
  /-- Star-ordered ring structure on `carrier`. -/
  instStarOrderedRing : StarOrderedRing carrier
  /-- The `ℤ/2ℤ`-graded `G`-action on `carrier`. -/
  action : GradedCStarAction G carrier

attribute [instance] GradedCStarObj.instNonUnitalCStarAlgebra GradedCStarObj.instPartialOrder
  GradedCStarObj.instStarOrderedRing

/-- Package a `GradedCStarAction G A` as a `GradedCStarObj G`. -/
def GradedCStarAction.toObj {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : GradedCStarAction G A) : GradedCStarObj.{u, v} G :=
  ⟨A, inferInstance, inferInstance, inferInstance, α⟩

/-- Single genuine Clifford tensor step `X ↦ X ⊗̂ ℂℓ_1` on bundled graded `G`-`C*`-algebras. -/
noncomputable def GradedCStarObj.cliffordOne {G : Type v} [Group G] [TopologicalSpace G]
    (X : GradedCStarObj.{u, v} G) : GradedCStarObj.{u, v} G :=
  ⟨CliffordOneTensor X.action.grading, inferInstance, inferInstance, inferInstance,
    cliffordOneAction X.action⟩

/-- Iterated genuine Clifford tensor tower `X ⊗̂ ℂℓ_n` on bundled graded `G`-`C*`-algebras. -/
noncomputable def cliffordPowObj {G : Type v} [Group G] [TopologicalSpace G] :
    ℕ → GradedCStarObj.{u, v} G → GradedCStarObj.{u, v} G
  | 0, X => X
  | n + 1, X => (cliffordPowObj n X).cliffordOne

/-- Carrier type of the iterated genuine `ℤ/2ℤ`-graded Clifford tensor product `A ⊗̂ ℂℓ_n`. -/
abbrev CliffordPowTensor {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) (α : GradedCStarAction G A) : Type u :=
  (cliffordPowObj n α.toObj).carrier

/-- Iterated `ℤ/2ℤ`-graded `G`-`C*`-algebra action on `A ⊗̂ ℂℓ_n`. -/
noncomputable def cliffordPowAction {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) (α : GradedCStarAction G A) : GradedCStarAction G (CliffordPowTensor n α) :=
  (cliffordPowObj n α.toObj).action

@[simp] lemma cliffordPowAction_zero {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : GradedCStarAction G A) : cliffordPowAction 0 α = α := rfl

/-- Helper matrix for Real conjugation on `A ⊗̂ ℂℓ_{1, 0}` (`neg = false`) or `A ⊗̂ ℂℓ_{0, 1}`
(`neg = true`). -/
def cliffordOneConjMat {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : RealGradedCStarAction G A) (neg : Bool)
    (M : CStarMatrix (Fin 2) (Fin 2) A) : CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.ofMatrix (fun i j ↦
    if neg then α.conjAut (M (cliffordSwapFin2 i) (cliffordSwapFin2 j)) else α.conjAut (M i j))

@[simp] lemma cliffordOneConjMat_apply {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : RealGradedCStarAction G A) (neg : Bool)
    (M : CStarMatrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    cliffordOneConjMat α neg M i j =
      if neg then α.conjAut (M (cliffordSwapFin2 i) (cliffordSwapFin2 j)) else α.conjAut (M i j) :=
  rfl

/-- Real conjugation automorphism on `A ⊗̂ ℂℓ_{1, 0}` (entrywise `conjAut`) or `A ⊗̂ ℂℓ_{0, 1}`
(swapped `conjAut`, conjugating by `[[0, 1], [1, 0]]` to fix the odd anti-self-adjoint generator
`i e` with `(i e)^2 = -1`). -/
def cliffordOneConjEquiv {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : RealGradedCStarAction G A) (neg : Bool) :
    CliffordOneTensor α.grading ≃⋆+* CliffordOneTensor α.grading where
  toFun M := ⟨cliffordOneConjMat α neg M.val,
    (mem_cliffordOneSubalgebra_iff α.grading).mpr fun i j ↦
    by
      cases neg
      · simp only [cliffordOneConjMat_apply, Bool.false_eq_true, ↓reduceIte]
        rw [← α.conjAut_grading, (mem_cliffordOneSubalgebra_iff α.grading).mp M.property i j,
          α.conjAut_smul, star_cliffordDiagSign]
      · simp only [cliffordOneConjMat_apply, ↓reduceIte]
        rw [← α.conjAut_grading,
          (mem_cliffordOneSubalgebra_iff α.grading).mp M.property
            (cliffordSwapFin2 i) (cliffordSwapFin2 j),
          α.conjAut_smul, star_cliffordDiagSign, cliffordDiagSign_swap]⟩
  invFun M := ⟨cliffordOneConjMat α neg M.val,
    (mem_cliffordOneSubalgebra_iff α.grading).mpr fun i j ↦
    by
      cases neg
      · simp only [cliffordOneConjMat_apply, Bool.false_eq_true, ↓reduceIte]
        rw [← α.conjAut_grading, (mem_cliffordOneSubalgebra_iff α.grading).mp M.property i j,
          α.conjAut_smul, star_cliffordDiagSign]
      · simp only [cliffordOneConjMat_apply, ↓reduceIte]
        rw [← α.conjAut_grading,
          (mem_cliffordOneSubalgebra_iff α.grading).mp M.property
            (cliffordSwapFin2 i) (cliffordSwapFin2 j),
          α.conjAut_smul, star_cliffordDiagSign, cliffordDiagSign_swap]⟩
  left_inv M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    cases neg
    · change α.conjAut (α.conjAut (M.val i j)) = M.val i j
      exact α.conjAut_involutive _
    · change α.conjAut (α.conjAut
          (M.val (cliffordSwapFin2 (cliffordSwapFin2 i))
               (cliffordSwapFin2 (cliffordSwapFin2 j)))) = M.val i j
      rw [cliffordSwapFin2_swap, cliffordSwapFin2_swap, α.conjAut_involutive]
  right_inv M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    cases neg
    · change α.conjAut (α.conjAut (M.val i j)) = M.val i j
      exact α.conjAut_involutive _
    · change α.conjAut (α.conjAut
          (M.val (cliffordSwapFin2 (cliffordSwapFin2 i))
               (cliffordSwapFin2 (cliffordSwapFin2 j)))) = M.val i j
      rw [cliffordSwapFin2_swap, cliffordSwapFin2_swap, α.conjAut_involutive]
  map_mul' M N := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    cases neg
    · change α.conjAut ((M.val * N.val) i j) =
      ∑ k : Fin 2, α.conjAut (M.val i k) * α.conjAut (N.val k j)
      simp [CStarMatrix.mul_apply, map_mul]
    · change α.conjAut ((M.val * N.val) (cliffordSwapFin2 i) (cliffordSwapFin2 j)) =
        ∑ k : Fin 2, α.conjAut (M.val (cliffordSwapFin2 i) (cliffordSwapFin2 k)) *
          α.conjAut (N.val (cliffordSwapFin2 k) (cliffordSwapFin2 j))
      simp only [CStarMatrix.mul_apply, map_sum, map_mul]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, cliffordSwapFin2, add_comm]
  map_add' M N := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    cases neg
    · change α.conjAut (M.val i j + N.val i j) = _; exact map_add α.conjAut _ _
    · change α.conjAut (M.val (cliffordSwapFin2 i) (cliffordSwapFin2 j) +
        N.val (cliffordSwapFin2 i) (cliffordSwapFin2 j)) = _
      exact map_add α.conjAut _ _
  map_star' M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    cases neg
    · change α.conjAut (star (M.val j i)) = star (α.conjAut (M.val j i)); exact map_star α.conjAut _
    · change α.conjAut (star (M.val (cliffordSwapFin2 j) (cliffordSwapFin2 i))) =
        star (α.conjAut (M.val (cliffordSwapFin2 j) (cliffordSwapFin2 i)))
      exact map_star α.conjAut _

@[simp] lemma cliffordOneConjEquiv_apply {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : RealGradedCStarAction G A) (neg : Bool)
    (M : CliffordOneTensor α.grading) (i j : Fin 2) :
    (cliffordOneConjEquiv α neg M).val i j =
      if neg then α.conjAut (M.val (cliffordSwapFin2 i) (cliffordSwapFin2 j))
      else α.conjAut (M.val i j) := rfl

/-- Real `ℤ/2ℤ`-graded tensor product `A ⊗̂ ℂℓ_{1, 0}` (`neg = false`) or `A ⊗̂ ℂℓ_{0, 1}`
(`neg = true`). -/
noncomputable def realCliffordStepAction {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : RealGradedCStarAction G A) (neg : Bool) :
    RealGradedCStarAction G (CliffordOneTensor α.grading) where
  toGradedCStarAction := cliffordOneAction α.toGradedCStarAction
  conjAut := cliffordOneConjEquiv α neg
  conjAut_smul c M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    rw [cliffordOneConjEquiv_apply]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, NonUnitalStarSubalgebra.coe_smul,
        CStarMatrix.smul_apply, cliffordOneConjEquiv_apply, α.conjAut_smul]
    · simp only [↓reduceIte, NonUnitalStarSubalgebra.coe_smul, CStarMatrix.smul_apply,
        cliffordOneConjEquiv_apply, α.conjAut_smul]
  conjAut_involutive M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    rw [cliffordOneConjEquiv_apply]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, cliffordOneConjEquiv_apply, α.conjAut_involutive]
    · simp only [↓reduceIte, cliffordOneConjEquiv_apply, cliffordSwapFin2_swap,
        α.conjAut_involutive]
  conjAut_grading M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change (cliffordOneConjEquiv α neg (cliffordOneGradingEquiv α.grading M)).val i j =
      (cliffordOneGradingEquiv α.grading (cliffordOneConjEquiv α neg M)).val i j
    rw [cliffordOneConjEquiv_apply, cliffordOneGradingEquiv_apply]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, cliffordOneGradingEquiv_apply,
        cliffordOneConjEquiv_apply, α.conjAut_smul, star_cliffordDiagSign]
    · simp only [↓reduceIte, cliffordOneGradingEquiv_apply, cliffordOneConjEquiv_apply,
        α.conjAut_smul, star_cliffordDiagSign, cliffordDiagSign_swap]
  conjAut_comm g M := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    change (cliffordOneEntryEquiv (α.toCStarAction g) (α.grading_comm g)
        (cliffordOneConjEquiv α neg M)).val i j =
      (cliffordOneConjEquiv α neg
        (cliffordOneEntryEquiv (α.toCStarAction g) (α.grading_comm g) M)).val i j
    rw [cliffordOneEntryEquiv_apply, cliffordOneConjEquiv_apply, cliffordOneConjEquiv_apply]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, cliffordOneEntryEquiv_apply, α.conjAut_comm]
    · simp only [↓reduceIte, cliffordOneEntryEquiv_apply, α.conjAut_comm]

/-- Bundled Real `ℤ/2ℤ`-graded `G`-`C*`-algebra object for iterated Real Clifford tensoring
`A ⊗̂ ℂℓ_{p, q}`. -/
structure RealGradedCStarObj (G : Type v) [Group G] [TopologicalSpace G] where
  /-- Underlying `C*`-algebra carrier. -/
  carrier : Type u
  /-- Non-unital `C*`-algebra structure on `carrier`. -/
  instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra carrier
  /-- Partial order on `carrier`. -/
  instPartialOrder : PartialOrder carrier
  /-- Star-ordered ring structure on `carrier`. -/
  instStarOrderedRing : StarOrderedRing carrier
  /-- The Real `ℤ/2ℤ`-graded `G`-action on `carrier`. -/
  action : RealGradedCStarAction G carrier

attribute [instance] RealGradedCStarObj.instNonUnitalCStarAlgebra
  RealGradedCStarObj.instPartialOrder RealGradedCStarObj.instStarOrderedRing

/-- Package a `RealGradedCStarAction G A` as a `RealGradedCStarObj G`. -/
def RealGradedCStarAction.toObj {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : RealGradedCStarAction G A) : RealGradedCStarObj.{u, v} G :=
  ⟨A, inferInstance, inferInstance, inferInstance, α⟩

/-- Single positive (`ℂℓ_{1, 0}`) or negative (`ℂℓ_{0, 1}`) Real Clifford step. -/
noncomputable def RealGradedCStarObj.cliffordStep {G : Type v} [Group G] [TopologicalSpace G]
    (X : RealGradedCStarObj.{u, v} G) (neg : Bool) : RealGradedCStarObj.{u, v} G :=
  ⟨CliffordOneTensor X.action.grading, inferInstance, inferInstance, inferInstance,
    realCliffordStepAction X.action neg⟩

/-- Iterated positive Real Clifford tower `X ⊗̂ ℂℓ_{p, 0}`. -/
noncomputable def realCliffordPosPowObj {G : Type v} [Group G] [TopologicalSpace G] :
    ℕ → RealGradedCStarObj.{u, v} G → RealGradedCStarObj.{u, v} G
  | 0, X => X
  | p + 1, X => (realCliffordPosPowObj p X).cliffordStep false

/-- Iterated Real Clifford tower `X ⊗̂ ℂℓ_{p, q}`. -/
noncomputable def realCliffordPowObj {G : Type v} [Group G] [TopologicalSpace G] (p : ℕ) :
    ℕ → RealGradedCStarObj.{u, v} G → RealGradedCStarObj.{u, v} G
  | 0, X => realCliffordPosPowObj p X
  | q + 1, X => (realCliffordPowObj p q X).cliffordStep true

/-- Carrier type of the iterated genuine Real Clifford tensor product `A ⊗̂ ℂℓ_{p, q}`. -/
abbrev RealCliffordPowTensor {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p q : ℕ) (α : RealGradedCStarAction G A) : Type u :=
  (realCliffordPowObj p q α.toObj).carrier

/-- Iterated Real `ℤ/2ℤ`-graded `G`-`C*`-algebra action on `A ⊗̂ ℂℓ_{p, q}`. -/
noncomputable def realCliffordPowAction {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p q : ℕ) (α : RealGradedCStarAction G A) :
    RealGradedCStarAction G (RealCliffordPowTensor p q α) :=
  (realCliffordPowObj p q α.toObj).action

/-! ### 4. standard Lean axioms Structural Verification: `ℂ ⊗̂ ℂℓ_2 ≃⋆ₐ[ℂ] M₂(ℂ)` and
Noncommutativity -/

/-- Upper-left entry `⋆`-homomorphism `CliffordOneTensor γ →⋆ₙₐ[ℂ] A` when `γ = id`. -/
def cliffordOneTopLeftHom {A : Type u} [NonUnitalCStarAlgebra A] :
    CliffordOneTensor (GradedCStarAction.trivialGroup A).grading →⋆ₙₐ[ℂ] A where
  toFun M := M.val 0 0
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' M N := by
    have h01 : M.val 0 1 = 0 := by
      have h := (mem_cliffordOneSubalgebra_iff _).mp M.property 0 1
      simp only [GradedCStarAction.trivialGroup_grading, cliffordDiagSign, Fin.isValue,
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, neg_smul, one_smul] at h
      have h2 : M.val 0 1 + M.val 0 1 = 0 := by rw [← eq_neg_iff_add_eq_zero]; exact h
      have h2' : ((2 : ℂ) • M.val 0 1) = 0 := by simpa [two_smul] using h2
      have := congrArg ((2 : ℂ)⁻¹ • ·) h2'
      simpa [smul_smul] using this
    change (M.val * N.val) 0 0 = M.val 0 0 * N.val 0 0
    simp [CStarMatrix.mul_apply, Fin.sum_univ_two, h01]
  map_star' _ := rfl

/-- Sharpness witness: the top-left projection `ℂ ⊗̂ ℂℓ_1 → ℂ` fails to preserve the `ℤ/2ℤ`-grading
on `ℂ ⊗̂ ℂℓ_1` (since `Γ` swaps the two diagonal entries). -/
theorem not_isEquivariantDegreeZeroStarHom_cliffordOneTopLeftHom :
    ¬ IsEquivariantDegreeZeroStarHom
        (cliffordOneAction (GradedCStarAction.trivialGroup ℂ))
        (GradedCStarAction.trivialGroup ℂ)
        (cliffordOneTopLeftHom (A := ℂ)) := by
  rintro ⟨hgr, -⟩
  let e0Mat : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
  have he0 : e0Mat ∈ CliffordOneSubalgebra (GradedCStarAction.trivialGroup ℂ).grading :=
    (mem_cliffordOneSubalgebra_iff _).mpr fun i j ↦ by
      change (if i = 0 ∧ j = 0 then (1 : ℂ) else 0) =
        cliffordDiagSign i j • (if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
      fin_cases i <;> fin_cases j <;> simp [cliffordDiagSign]
  let e0 : CliffordOneTensor (GradedCStarAction.trivialGroup ℂ).grading := ⟨e0Mat, he0⟩
  have h := hgr e0
  have hL : cliffordOneTopLeftHom
      ((cliffordOneAction (GradedCStarAction.trivialGroup ℂ)).grading e0) = 0 := by
    change (cliffordOneGradingEquiv _ e0).val 0 0 = 0
    rw [cliffordOneGradingEquiv_apply]
    simp only [cliffordDiagSign, ↓reduceIte, one_smul]
    rfl
  have hR : (GradedCStarAction.trivialGroup ℂ).grading (cliffordOneTopLeftHom e0) = 1 := rfl
  rw [hL, hR] at h
  exact zero_ne_one h

/-- Under standard Lean axioms, witness that the second Clifford step `ℂ ⊗̂ ℂℓ_2` is canonically
`⋆`-isomorphic to the
full `2 × 2` matrix algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def cliffordTwoComplexEquivMatrix :
    CliffordPowTensor 2 (GradedCStarAction.trivialGroup ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin 2) (Fin 2) ℂ := by
  let γ0 : ℂ ≃⋆ₐ[ℂ] ℂ := (GradedCStarAction.trivialGroup ℂ).grading
  let γ1 : CliffordOneTensor γ0 ≃⋆ₐ[ℂ] CliffordOneTensor γ0 := cliffordOneGradingEquiv γ0
  let mkInner (i j : Fin 2) (z : ℂ) : CliffordOneTensor γ0 :=
    ⟨CStarMatrix.ofMatrix (fun r s ↦
        if r = 0 ∧ s = 0 then z
        else if r = 1 ∧ s = 1 then cliffordDiagSign i j * z
        else 0),
      (mem_cliffordOneSubalgebra_iff γ0).mpr fun r s ↦ by
        change (if r = 0 ∧ s = 0 then z
            else if r = 1 ∧ s = 1 then cliffordDiagSign i j * z else 0) =
          cliffordDiagSign r s •
            (if r = 0 ∧ s = 0 then z
              else if r = 1 ∧ s = 1 then cliffordDiagSign i j * z else 0)
        fin_cases r <;> fin_cases s <;> simp [cliffordDiagSign]⟩
  have hmem : ∀ (X : CStarMatrix (Fin 2) (Fin 2) ℂ),
      CStarMatrix.ofMatrix (fun i j ↦ mkInner i j (X i j)) ∈ CliffordOneSubalgebra γ1 :=
    fun X ↦ (mem_cliffordOneSubalgebra_iff γ1).mpr fun i j ↦
      Subtype.ext <| CStarMatrix.ext fun r s ↦ by
        change (cliffordOneGradingEquiv γ0 (mkInner i j (X i j))).val r s =
          (cliffordDiagSign i j • mkInner i j (X i j)).val r s
        rw [cliffordOneGradingEquiv_apply]
        change cliffordDiagSign r s •
            (if cliffordSwapFin2 r = 0 ∧ cliffordSwapFin2 s = 0 then X i j
              else if cliffordSwapFin2 r = 1 ∧ cliffordSwapFin2 s = 1 then
                cliffordDiagSign i j * X i j
              else 0) =
          cliffordDiagSign i j •
            (if r = 0 ∧ s = 0 then X i j
              else if r = 1 ∧ s = 1 then cliffordDiagSign i j * X i j
              else 0)
        fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
          simp [cliffordDiagSign, cliffordSwapFin2]
  let entry (M : CliffordPowTensor 2 (GradedCStarAction.trivialGroup ℂ))
      (i j r s : Fin 2) : ℂ := (M.val i j).val r s
  have hoff : ∀ (M : CliffordPowTensor 2 (GradedCStarAction.trivialGroup ℂ)) (k l : Fin 2),
      entry M k l 0 1 = 0 ∧ entry M k l 1 0 = 0 := fun M k l ↦ by
    have h01 : entry M k l 0 1 = -(entry M k l 0 1) := by
      have h := (mem_cliffordOneSubalgebra_iff γ0).mp (M.val k l).property 0 1
      change entry M k l 0 1 = cliffordDiagSign 0 1 • entry M k l 0 1 at h
      simpa [cliffordDiagSign] using h
    have h10 : entry M k l 1 0 = -(entry M k l 1 0) := by
      have h := (mem_cliffordOneSubalgebra_iff γ0).mp (M.val k l).property 1 0
      change entry M k l 1 0 = cliffordDiagSign 1 0 • entry M k l 1 0 at h
      simpa [cliffordDiagSign] using h
    exact ⟨by linear_combination h01 / 2, by linear_combination h10 / 2⟩
  exact
    { toFun := fun M ↦ CStarMatrix.ofMatrix (fun i j ↦ entry M i j 0 0)
      invFun := fun X ↦ ⟨CStarMatrix.ofMatrix (fun i j ↦ mkInner i j (X i j)), hmem X⟩
      left_inv := fun M ↦ by
        refine Subtype.ext <| CStarMatrix.ext fun i j ↦ Subtype.ext <| CStarMatrix.ext fun r s ↦ ?_
        have h11 : entry M i j 1 1 = cliffordDiagSign i j * entry M i j 0 0 := by
          have hM := (mem_cliffordOneSubalgebra_iff γ1).mp M.property i j
          let N : CliffordOneTensor γ0 := M.val i j
          have h00 : (cliffordOneGradingEquiv γ0 N).val 0 0 =
              cliffordDiagSign i j • (N.val 0 0 : ℂ) :=
            congrArg (fun K : CliffordOneTensor γ0 ↦ (K.val 0 0 : ℂ)) hM
          rw [cliffordOneGradingEquiv_apply] at h00
          change (1 : ℂ) • entry M i j 1 1 = cliffordDiagSign i j • entry M i j 0 0 at h00
          simpa [smul_eq_mul] using h00
        fin_cases r <;> fin_cases s
        · rfl
        · exact (hoff M i j).1.symm
        · exact (hoff M i j).2.symm
        · exact h11.symm
      right_inv := fun X ↦ CStarMatrix.ext fun _ _ ↦ rfl
      map_mul' := fun M N ↦ CStarMatrix.ext fun i j ↦ by
        have h01 : ∀ k l : Fin 2, entry M k l 0 1 = 0 := fun k l ↦ (hoff M k l).1
        change ((((M.val * N.val) i j).val : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0) =
          (CStarMatrix.ofMatrix (fun a b ↦ entry M a b 0 0) *
            CStarMatrix.ofMatrix (fun a b ↦ entry N a b 0 0)) i j
        rw [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.mul_apply, Fin.sum_univ_two]
        change ((M.val i 0).val * (N.val 0 j).val + (M.val i 1).val * (N.val 1 j).val) 0 0 =
          entry M i 0 0 0 * entry N 0 j 0 0 + entry M i 1 0 0 * entry N 1 j 0 0
        simp only [CStarMatrix.add_apply, CStarMatrix.mul_apply, Fin.sum_univ_two]
        change (entry M i 0 0 0 * entry N 0 j 0 0 + entry M i 0 0 1 * entry N 0 j 1 0) +
          (entry M i 1 0 0 * entry N 1 j 0 0 + entry M i 1 0 1 * entry N 1 j 1 0) = _
        rw [h01 i 0, h01 i 1, zero_mul, zero_mul, add_zero, add_zero]
      map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
      map_star' := fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl }

/-- Under standard Lean axioms, noncommutativity witness: `ℂ ⊗̂ ℂℓ_2` is noncommutative
(confirming the `ℤ/2ℤ`-graded
Clifford tensor product is genuinely `M₂(ℂ)`, not the commutative algebra `ℂ⁴`). -/
theorem not_commutative_cliffordTwoComplex :
    ∃ x y : CliffordPowTensor 2 (GradedCStarAction.trivialGroup ℂ), x * y ≠ y * x := by
  let e := cliffordTwoComplexEquivMatrix
  let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0)
  let E10 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0)
  refine ⟨e.symm E01, e.symm E10, fun h ↦ ?_⟩
  have hM := congrArg (fun z ↦ (e z) 0 0) h
  rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, CStarMatrix.mul_apply,
    CStarMatrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hM
  have hE01 : E01 0 0 = 0 ∧ E01 0 1 = 1 ∧ E01 1 0 = 0 := ⟨rfl, rfl, rfl⟩
  have hE10 : E10 0 0 = 0 ∧ E10 0 1 = 0 ∧ E10 1 0 = 1 := ⟨rfl, rfl, rfl⟩
  rw [hE01.1, hE01.2.1, hE01.2.2, hE10.1, hE10.2.1, hE10.2.2] at hM
  norm_num at hM

end CliffordAlgebra

end PaperLib
