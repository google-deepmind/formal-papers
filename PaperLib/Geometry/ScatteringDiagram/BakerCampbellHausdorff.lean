module

public import PaperLib.Geometry.ScatteringDiagram.TruncatedEnveloping
public import TauCeti.RingTheory.Nilpotent.Log

import TauCeti.Algebra.Lie.Free.Grading
import TauCeti.Algebra.Lie.Rat
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Dynkin
import TauCeti.Algebra.Lie.UniversalEnveloping.Grading

/-!
# Universal Lie Closure and Enveloping Baker--Campbell--Hausdorff Multiplication

Working in the $\mathbb{N}$-graded universal enveloping algebra of the free Lie algebra
$\mathfrak{f}_2 = \mathfrak{L}_{\mathbb{Q}}(\{X, Y\})$ on two generators, this module proves
that every homogeneous component in degree $< N$ of the truncated Baker--Campbell--Hausdorff
logarithm series is primitive, hence lies in the canonical Lie image $\iota(\mathfrak{f}_2)$ by
Dynkin's primitive eigenvector theorem applied to the Euler derivation. Pushing forward along
generator specialization establishes universal Lie closure of
$\log(\exp(\pi_N(\iota(x)))\, \exp(\pi_N(\iota(y))))$ in $A_N(L)$ over any commutative
$\mathbb{Q}$-algebra $R$, defines the cutoff-independent Baker--Campbell--Hausdorff product
`TauCeti.bchMul`, and proves naturality under Lie homomorphisms.

## Main declarations

* `TauCeti.log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom`: universal Lie closure of
  $\log(\exp(\pi_N(\iota(x)))\, \exp(\pi_N(\iota(y))))$ in `TruncatedEnveloping R L N`.
* `TauCeti.lieAlgebraRatOfModule`, `TauCeti.exists_nilpotency_cutoff_rat`, `TauCeti.bchMul`,
  `TauCeti.truncatedEnvelopingLieHom_rat_bchMul`,
  `TauCeti.truncatedEnvelopingLieHom_bchMul`,
  `TauCeti.eq_bchMul_iff_truncatedEnvelopingLieHom_eq`: the Baker--Campbell--Hausdorff product on a
  nilpotent `ℚ`-Lie ring and its cutoff-independent characterization across enveloping truncations.
* `TauCeti.map_bchMul`: naturality $f(x \ast_{\mathrm{BCH}} y) = f(x) \ast_{\mathrm{BCH}} f(y)$
  along any Lie homomorphism.
-/

@[expose] public section

open scoped Pointwise DirectSum TensorProduct

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section UniversalFreeBCH

private abbrev FreeTwo := FreeLieAlgebra ℚ Bool

private noncomputable abbrev FreeTwoHomog : ℕ → Submodule ℚ FreeTwo :=
  FreeLieAlgebra.homogeneousSubmodule ℚ Bool

private abbrev EnvelFreeTwo := UniversalEnvelopingAlgebra ℚ FreeTwo

private noncomputable abbrev EnvelFreeTwoHomog : ℕ → Submodule ℚ EnvelFreeTwo :=
  UniversalEnvelopingAlgebra.homogeneousSubmodule FreeTwoHomog

private noncomputable def freeTwoEulerDerivation : LieDerivation ℚ FreeTwo FreeTwo where
  toLinearMap :=
    (DirectSum.toModule ℚ ℕ FreeTwo fun n : ℕ ↦ (n : ℚ) • (FreeTwoHomog n).subtype).comp
      (DirectSum.decomposeLinearEquiv FreeTwoHomog).toLinearMap
  leibniz' x y := by
    have hmem : ∀ {n : ℕ} {z : FreeTwo}, z ∈ FreeTwoHomog n →
        ((DirectSum.toModule ℚ ℕ FreeTwo fun n : ℕ ↦ (n : ℚ) • (FreeTwoHomog n).subtype).comp
          (DirectSum.decomposeLinearEquiv FreeTwoHomog).toLinearMap) z = (n : ℚ) • z := fun hz ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem FreeTwoHomog hz,
        ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]; rfl
    induction x using DirectSum.Decomposition.inductionOn FreeTwoHomog with
    | zero => simp
    | add _ _ hx₁ hx₂ => simp only [add_lie, lie_add, map_add, hx₁, hx₂]; abel
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn FreeTwoHomog with
      | zero => simp
      | add _ _ hy₁ hy₂ => simp only [add_lie, lie_add, map_add, hy₁, hy₂]; abel
      | @homogeneous j y =>
        have hxy : ⁅x.val, y.val⁆ ∈ FreeTwoHomog (i + j) :=
          SetLike.GradedBracket.bracket_mem x.property y.property
        rw [hmem x.property, hmem y.property, hmem hxy, Nat.cast_add, add_smul, lie_smul, lie_smul,
          ← lie_skew y.val x.val, smul_neg, sub_neg_eq_add, add_comm]

private theorem envelopingEuler_of_mem {n : ℕ} {u : EnvelFreeTwo} (hu : u ∈ EnvelFreeTwoHomog n) :
    (UniversalEnvelopingAlgebra.envelopingDerivation ℚ FreeTwo freeTwoEulerDerivation :
        Module.End ℚ EnvelFreeTwo) u = (n : ℚ) • u := by
  let D := (UniversalEnvelopingAlgebra.envelopingDerivation ℚ FreeTwo freeTwoEulerDerivation :
    Module.End ℚ EnvelFreeTwo)
  have hmem : ∀ {k : ℕ} {z : FreeTwo}, z ∈ FreeTwoHomog k →
      freeTwoEulerDerivation z = (k : ℚ) • z := fun hz ↦ by
    change ((DirectSum.toModule ℚ ℕ FreeTwo fun k : ℕ ↦ (k : ℚ) • (FreeTwoHomog k).subtype)
      (DirectSum.decompose FreeTwoHomog _)) = _
    rw [DirectSum.decompose_of_mem FreeTwoHomog hz, ← DirectSum.lof_eq_of ℚ,
      DirectSum.toModule_lof]; rfl
  have hword : ∀ l : List (Σ i, FreeTwoHomog i),
      D ((l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : FreeTwo)).prod) =
        ((l.map Sigma.fst).sum : ℚ) •
          (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : FreeTwo)).prod := fun l ↦ by
    induction l with
    | nil => simp [D, derivationLieAlgebra.apply_one_eq_zero]
    | cons h t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add, add_smul]
      rw [UniversalEnvelopingAlgebra.envelopingDerivation_mul,
        UniversalEnvelopingAlgebra.envelopingDerivation_ι]
      change UniversalEnvelopingAlgebra.ι ℚ (freeTwoEulerDerivation (h.2 : FreeTwo)) * _ +
        UniversalEnvelopingAlgebra.ι ℚ (h.2 : FreeTwo) * D _ = _
      rw [hmem h.2.property, map_smul, smul_mul_assoc, ih, mul_smul_comm]
  change u ∈ UniversalEnvelopingAlgebra.homogeneousSubmodule FreeTwoHomog n at hu
  rw [UniversalEnvelopingAlgebra.homogeneousSubmodule_def, GradedAlgebra.wordSpan_def] at hu
  exact Submodule.span_induction (by rintro _ ⟨l, rfl, rfl⟩; exact hword l) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, smul_add])
    (fun r _ _ ha ↦ by rw [map_smul, ha, smul_comm]) hu

private noncomputable def envelProj (r : ℕ) : EnvelFreeTwo →ₗ[ℚ] EnvelFreeTwo :=
  (EnvelFreeTwoHomog r).subtype.comp
    ((DirectSum.component ℚ ℕ (fun k ↦ ↥(EnvelFreeTwoHomog k)) r).comp
      (DirectSum.decomposeLinearEquiv EnvelFreeTwoHomog).toLinearMap)

private theorem envelProj_of_mem {r n : ℕ} {u : EnvelFreeTwo} (hu : u ∈ EnvelFreeTwoHomog n) :
    envelProj r u = if n = r then u else 0 := by
  dsimp only [envelProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply]
  split_ifs with hnr
  · subst hnr; exact DirectSum.decompose_of_mem_same EnvelFreeTwoHomog hu
  · exact DirectSum.decompose_of_mem_ne EnvelFreeTwoHomog hu hnr

private theorem envelProj_mul (r : ℕ) (a b : EnvelFreeTwo) :
    envelProj r (a * b) = ∑ ij ∈ Finset.antidiagonal r, envelProj ij.1 a * envelProj ij.2 b := by
  induction a using DirectSum.Decomposition.inductionOn EnvelFreeTwoHomog with
  | zero => simp
  | add _ _ ha₁ ha₂ => simp only [add_mul, map_add, ha₁, ha₂, ← Finset.sum_add_distrib]
  | @homogeneous i a =>
    induction b using DirectSum.Decomposition.inductionOn EnvelFreeTwoHomog with
    | zero => simp
    | add _ _ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂, ← Finset.sum_add_distrib]
    | @homogeneous j b =>
      rw [envelProj_of_mem (SetLike.mul_mem_graded a.property b.property)]
      by_cases hij : i + j = r
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hij), Finset.sum_eq_single (i, j)]
        · simp [envelProj_of_mem a.property, envelProj_of_mem b.property]
        · intro kl _ hne
          by_cases h1 : i = kl.1
          · have h2 : j ≠ kl.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
            simp [envelProj_of_mem b.property, h2]
          · simp [envelProj_of_mem a.property, h1]
        · exact fun h ↦ False.elim (h (Finset.mem_antidiagonal.mpr hij))
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
        refine (Finset.sum_eq_zero fun kl hkl ↦ ?_).symm
        rw [Finset.mem_antidiagonal] at hkl
        by_cases h1 : i = kl.1
        · have h2 : j ≠ kl.2 := by omega
          simp [envelProj_of_mem b.property, h2]
        · simp [envelProj_of_mem a.property, h1]

private noncomputable def envelTailIdeal (N : ℕ) : Ideal EnvelFreeTwo where
  carrier := { u | ∀ r < N, envelProj r u = 0 }
  add_mem' ha hb r hr := by rw [map_add, ha r hr, hb r hr, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' a x hx r hr := by
    rw [smul_eq_mul, envelProj_mul]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      rw [Finset.mem_antidiagonal] at hij; rw [hx ij.2 (by omega), mul_zero]

private instance instIsTwoSidedEnvelTailIdeal (N : ℕ) : (envelTailIdeal N).IsTwoSided :=
  ⟨fun {x} a hx r hr ↦ by
    rw [envelProj_mul]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      rw [Finset.mem_antidiagonal] at hij; rw [hx ij.1 (by omega), zero_mul]⟩

private theorem pow_mem_envelTailIdeal_of_mem_tailOne {u : EnvelFreeTwo}
    (hu : u ∈ envelTailIdeal 1) (N : ℕ) : u ^ N ∈ envelTailIdeal N := by
  induction N with
  | zero => intro _ hr; omega
  | succ N ih =>
    intro r hr; rw [pow_succ', envelProj_mul]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      rw [Finset.mem_antidiagonal] at hij
      by_cases h1 : ij.1 = 0
      · rw [hu ij.1 (by omega), zero_mul]
      · rw [ih ij.2 (by omega), mul_zero]

private noncomputable def tensorProjBi (p q : ℕ) :
    (EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) →ₗ[ℚ] (EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) :=
  TensorProduct.map (envelProj p) (envelProj q)

private theorem tensorProjBi_mul (p q : ℕ) (x y : EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) :
    tensorProjBi p q (x * y) =
      ∑ ab ∈ Finset.antidiagonal p ×ˢ Finset.antidiagonal q,
        tensorProjBi ab.1.1 ab.2.1 x * tensorProjBi ab.1.2 ab.2.2 y := by
  refine TensorProduct.inductionOn x (fun u₁ v₁ ↦ TensorProduct.inductionOn y (fun u₂ v₂ ↦ ?_)
    fun _ _ hy₁ hy₂ ↦ by simp only [mul_add, map_add, hy₁, hy₂, ← Finset.sum_add_distrib])
    fun _ _ hx₁ hx₂ ↦ by simp only [add_mul, map_add, hx₁, hx₂, ← Finset.sum_add_distrib]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorProjBi, TensorProduct.map_tmul,
    envelProj_mul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_product]
  exact Finset.sum_comm

private noncomputable def tensorTailIdeal (N : ℕ) : Ideal (EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) where
  carrier := { z | ∀ p q : ℕ, p + q < N → tensorProjBi p q z = 0 }
  add_mem' hx hy p q hpq := by rw [map_add, hx p q hpq, hy p q hpq, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' a x hx p q hpq := by
    rw [smul_eq_mul, tensorProjBi_mul]
    exact Finset.sum_eq_zero fun ab hab ↦ by
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hab
      rw [hx ab.1.2 ab.2.2 (by omega), mul_zero]

private instance instIsTwoSidedTensorTailIdeal (N : ℕ) : (tensorTailIdeal N).IsTwoSided :=
  ⟨fun {x} a hx p q hpq ↦ by
    rw [tensorProjBi_mul]
    exact Finset.sum_eq_zero fun ab hab ↦ by
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hab
      rw [hx ab.1.1 ab.2.1 (by omega), zero_mul]⟩

private theorem pow_mem_tensorTailIdeal_of_mem_tailOne {z : EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo}
    (hz : z ∈ tensorTailIdeal 1) (N : ℕ) : z ^ N ∈ tensorTailIdeal N := by
  induction N with
  | zero => intro _ _ hpq; omega
  | succ N ih =>
    intro p q hpq; rw [pow_succ', tensorProjBi_mul]
    exact Finset.sum_eq_zero fun ab hab ↦ by
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hab
      by_cases h0 : ab.1.1 + ab.2.1 = 0
      · rw [hz ab.1.1 ab.2.1 (by omega), zero_mul]
      · rw [ih ab.1.2 ab.2.2 (by omega), mul_zero]

private theorem tensorProjBi_idem (p q : ℕ) (z : EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) :
    ∑ ij ∈ Finset.antidiagonal (p + q), tensorProjBi ij.1 ij.2 (tensorProjBi p q z) =
      tensorProjBi p q z := by
  refine TensorProduct.inductionOn z (fun a b ↦ ?_)
    fun _ _ hx hy ↦ by simp only [map_add]; rw [Finset.sum_add_distrib, hx, hy]
  have hp : ∀ r : ℕ, envelProj r (envelProj p a) = if p = r then envelProj p a else 0 :=
    fun _ ↦ envelProj_of_mem (DirectSum.decompose EnvelFreeTwoHomog a p).property
  have hq : ∀ r : ℕ, envelProj r (envelProj q b) = if q = r then envelProj q b else 0 :=
    fun _ ↦ envelProj_of_mem (DirectSum.decompose EnvelFreeTwoHomog b q).property
  rw [Finset.sum_eq_single (p, q)]
  · simp [tensorProjBi, hp, hq]
  · intro kl _ hne
    simp only [tensorProjBi, TensorProduct.map_tmul, hp, hq]
    by_cases h1 : p = kl.1
    · have h2 : q ≠ kl.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
      simp [h2]
    · simp [h1]
  · exact fun h ↦ False.elim (h (Finset.mem_antidiagonal.mpr rfl))

private def IsTensorTotalHomog (m : ℕ) (z : EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) : Prop :=
  (∀ p q : ℕ, p + q ≠ m → tensorProjBi p q z = 0) ∧
    ∑ ij ∈ Finset.antidiagonal m, tensorProjBi ij.1 ij.2 z = z

private theorem isTensorTotalHomog_tmul {i j : ℕ} {a b : EnvelFreeTwo}
    (ha : a ∈ EnvelFreeTwoHomog i) (hb : b ∈ EnvelFreeTwoHomog j) :
    IsTensorTotalHomog (i + j) (a ⊗ₜ[ℚ] b) := by
  have heq : a ⊗ₜ[ℚ] b = tensorProjBi i j (a ⊗ₜ[ℚ] b) := by
    simp [tensorProjBi, envelProj_of_mem ha, envelProj_of_mem hb]
  refine ⟨fun p q hpq ↦ ?_, by rw [heq, tensorProjBi_idem]⟩
  simp only [tensorProjBi, TensorProduct.map_tmul, envelProj_of_mem ha, envelProj_of_mem hb]
  by_cases h1 : i = p
  · have h2 : j ≠ q := by omega
    simp [h2]
  · simp [h1]

private theorem isTensorTotalHomog_mul {m₁ m₂ : ℕ} {x y : EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo}
    (hx : IsTensorTotalHomog m₁ x) (hy : IsTensorTotalHomog m₂ y) :
    IsTensorTotalHomog (m₁ + m₂) (x * y) := by
  refine ⟨fun p q hpq ↦ ?_, ?_⟩
  · rw [tensorProjBi_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    simp only [Finset.mem_product, Finset.mem_antidiagonal] at hab
    by_cases h1 : ab.1.1 + ab.2.1 = m₁
    · rw [hy.1 ab.1.2 ab.2.2 (by omega), mul_zero]
    · rw [hx.1 ab.1.1 ab.2.1 h1, zero_mul]
  · have hxy : x * y = ∑ ij₁ ∈ Finset.antidiagonal m₁, ∑ ij₂ ∈ Finset.antidiagonal m₂,
        tensorProjBi ij₁.1 ij₁.2 x * tensorProjBi ij₂.1 ij₂.2 y := by
      conv_lhs => rw [← hx.2, ← hy.2]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hxy]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ij₁ hij₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ij₂ hij₂ ↦ ?_
    have h1 := Finset.mem_antidiagonal.mp hij₁
    have h2 := Finset.mem_antidiagonal.mp hij₂
    have hsub : ∀ z₁ z₂ : EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo,
        ∑ kl ∈ Finset.antidiagonal (m₁ + m₂),
          tensorProjBi kl.1 kl.2 (tensorProjBi ij₁.1 ij₁.2 z₁ * tensorProjBi ij₂.1 ij₂.2 z₂) =
          tensorProjBi ij₁.1 ij₁.2 z₁ * tensorProjBi ij₂.1 ij₂.2 z₂ := fun z₁ z₂ ↦ by
      refine TensorProduct.inductionOn z₁ (fun a₁ b₁ ↦ TensorProduct.inductionOn z₂ (fun a₂ b₂ ↦ ?_)
        fun _ _ hw₁ hw₂ ↦ by simp only [map_add, mul_add]; rw [Finset.sum_add_distrib, hw₁, hw₂])
        fun _ _ hu₁ hu₂ ↦ by simp only [map_add, add_mul]; rw [Finset.sum_add_distrib, hu₁, hu₂]
      simp only [tensorProjBi, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [show m₁ + m₂ = (ij₁.1 + ij₂.1) + (ij₁.2 + ij₂.2) by omega]
      exact (isTensorTotalHomog_tmul
        (SetLike.mul_mem_graded (DirectSum.decompose EnvelFreeTwoHomog a₁ ij₁.1).property
          (DirectSum.decompose EnvelFreeTwoHomog a₂ ij₂.1).property)
        (SetLike.mul_mem_graded (DirectSum.decompose EnvelFreeTwoHomog b₁ ij₁.2).property
          (DirectSum.decompose EnvelFreeTwoHomog b₂ ij₂.2).property)).2
    exact hsub x y

private theorem isTensorTotalHomog_comul {m : ℕ} {u : EnvelFreeTwo} (hu : u ∈ EnvelFreeTwoHomog m) :
    IsTensorTotalHomog m (Coalgebra.comul (R := ℚ) u) := by
  have hword : ∀ l : List (Σ i, FreeTwoHomog i),
      IsTensorTotalHomog (l.map Sigma.fst).sum
        (Coalgebra.comul (R := ℚ)
          ((l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : FreeTwo)).prod)) := fun l ↦ by
    induction l with
    | nil =>
      simpa [Bialgebra.comul_one, Algebra.TensorProduct.one_def] using
        isTensorTotalHomog_tmul (SetLike.one_mem_graded EnvelFreeTwoHomog)
          (SetLike.one_mem_graded EnvelFreeTwoHomog)
    | cons h t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Bialgebra.comul_mul,
        UniversalEnvelopingAlgebra.comul_ι, add_mul]
      have hx1 : IsTensorTotalHomog h.1
          (UniversalEnvelopingAlgebra.ι ℚ (h.2 : FreeTwo) ⊗ₜ[ℚ] (1 : EnvelFreeTwo)) := by
        simpa using isTensorTotalHomog_tmul
          (UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule _ h.2.property)
          (SetLike.one_mem_graded EnvelFreeTwoHomog)
      have h1x : IsTensorTotalHomog h.1
          ((1 : EnvelFreeTwo) ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ (h.2 : FreeTwo)) := by
        simpa using isTensorTotalHomog_tmul (SetLike.one_mem_graded EnvelFreeTwoHomog)
          (UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule _ h.2.property)
      have h1 := isTensorTotalHomog_mul hx1 ih
      have h2 := isTensorTotalHomog_mul h1x ih
      exact ⟨fun p q hpq ↦ by rw [map_add, h1.1 p q hpq, h2.1 p q hpq, add_zero],
        by simp only [map_add, Finset.sum_add_distrib, h1.2, h2.2]⟩
  change u ∈ UniversalEnvelopingAlgebra.homogeneousSubmodule FreeTwoHomog m at hu
  rw [UniversalEnvelopingAlgebra.homogeneousSubmodule_def, GradedAlgebra.wordSpan_def] at hu
  refine Submodule.span_induction (by rintro _ ⟨l, rfl, rfl⟩; exact hword l)
    ⟨fun _ _ _ ↦ by simp, by simp⟩
    (fun _ _ _ _ ha hb ↦ ⟨fun p q hpq ↦ by
        rw [map_add, map_add, ha.1 p q hpq, hb.1 p q hpq, add_zero],
      by simp only [map_add, Finset.sum_add_distrib, ha.2, hb.2]⟩)
    (fun r _ _ ha ↦ ⟨fun p q hpq ↦ by rw [map_smul, map_smul, ha.1 p q hpq, smul_zero],
      by simp only [map_smul, ← Finset.smul_sum, ha.2]⟩) hu

private theorem biProj_comul_eq_comul_envelProj (u : EnvelFreeTwo) (p q : ℕ) :
    tensorProjBi p q (Coalgebra.comul (R := ℚ) u) =
      tensorProjBi p q (Coalgebra.comul (R := ℚ) (envelProj (p + q) u)) := by
  induction u using DirectSum.Decomposition.inductionOn EnvelFreeTwoHomog with
  | zero => simp
  | add _ _ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
  | @homogeneous n u =>
    rw [envelProj_of_mem u.property]
    split_ifs with hnpq
    · rfl
    · rw [map_zero, map_zero]
      exact (isTensorTotalHomog_comul u.property).1 p q (Ne.symm hnpq)

private theorem comul_mem_tensorTail_of_mem_envelTail {N : ℕ} {u : EnvelFreeTwo}
    (hu : u ∈ envelTailIdeal N) : Coalgebra.comul (R := ℚ) u ∈ tensorTailIdeal N := fun p q hpq ↦ by
  rw [biProj_comul_eq_comul_envelProj, hu (p + q) hpq, map_zero, map_zero]

private noncomputable def freeTruncExp (N : ℕ) (x : FreeTwo) : EnvelFreeTwo :=
  ∑ r ∈ Finset.range N, Associative.dividedPower r (UniversalEnvelopingAlgebra.ι ℚ x)

private theorem dividedPower_ι_mem_homog {x : FreeTwo} (hx : x ∈ FreeTwoHomog 1) (r : ℕ) :
    Associative.dividedPower r (UniversalEnvelopingAlgebra.ι ℚ x) ∈ EnvelFreeTwoHomog r := by
  rw [Associative.dividedPower_def]
  refine Submodule.smul_mem _ _ ?_
  induction r with
  | zero => simpa using SetLike.one_mem_graded EnvelFreeTwoHomog
  | succ r ih =>
    rw [pow_succ']
    simpa [Nat.add_comm 1 r] using
      SetLike.mul_mem_graded (UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule _ hx) ih

private theorem comul_freeTruncExp_sub_tmul_mem (N : ℕ) {x : FreeTwo} (hx : x ∈ FreeTwoHomog 1) :
    Coalgebra.comul (R := ℚ) (freeTruncExp N x) -
      freeTruncExp N x ⊗ₜ[ℚ] freeTruncExp N x ∈ tensorTailIdeal N := by
  let d : ℕ → EnvelFreeTwo := fun r ↦ Associative.dividedPower r (UniversalEnvelopingAlgebra.ι ℚ x)
  have hcomul : Coalgebra.comul (R := ℚ) (freeTruncExp N x) =
      ∑ r ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal r, d ij.1 ⊗ₜ[ℚ] d ij.2 := by
    simp only [freeTruncExp, map_sum, UniversalEnvelopingAlgebra.comul_ι_dividedPower, d]
  have hprod : freeTruncExp N x ⊗ₜ[ℚ] freeTruncExp N x =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N, d ij.1 ⊗ₜ[ℚ] d ij.2 := by
    simp only [freeTruncExp, d, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_product]
    exact Finset.sum_comm
  let S₁ : Finset (ℕ × ℕ) := (Finset.range N).biUnion Finset.antidiagonal
  let S₂ : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  have hdisj : ∀ r₁ ∈ Finset.range N, ∀ r₂ ∈ Finset.range N, r₁ ≠ r₂ →
      Disjoint (Finset.antidiagonal r₁) (Finset.antidiagonal r₂) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
  have hS₁_sub : S₁ ⊆ S₂ := fun ij hij ↦ by
    simp only [S₁, S₂, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
      Finset.mem_product] at hij ⊢
    obtain ⟨r, _, _⟩ := hij; omega
  intro p q hpq
  have hdiff : Coalgebra.comul (R := ℚ) (freeTruncExp N x) -
      freeTruncExp N x ⊗ₜ[ℚ] freeTruncExp N x = -(∑ ij ∈ S₂ \ S₁, d ij.1 ⊗ₜ[ℚ] d ij.2) := by
    rw [hcomul, ← Finset.sum_biUnion hdisj, hprod, Finset.sum_sdiff_eq_sub hS₁_sub, neg_sub]
  rw [hdiff, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_antidiagonal, not_exists, not_and] at hij
  exact (isTensorTotalHomog_tmul (dividedPower_ι_mem_homog hx ij.1)
    (dividedPower_ι_mem_homog hx ij.2)).1 p q
      (by intro heq; exact hij.2 (p + q) hpq heq.symm)

private noncomputable def freeBCHSeries (N : ℕ) : EnvelFreeTwo :=
  let u := freeTruncExp N (FreeLieAlgebra.of ℚ false) *
      freeTruncExp N (FreeLieAlgebra.of ℚ true) - 1
  ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ (j + 1) / j) • u ^ j

private theorem comul_freeBCHSeries_sub_mem_tensorTailIdeal (N' : ℕ) :
    Coalgebra.comul (R := ℚ) (freeBCHSeries (N' + 1)) -
      (freeBCHSeries (N' + 1) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] freeBCHSeries (N' + 1)) ∈
        tensorTailIdeal (N' + 1) := by
  have hx_mem : FreeLieAlgebra.of ℚ false ∈ FreeTwoHomog 1 := by
    change FreeLieAlgebra.of ℚ false ∈ FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1
    rw [FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨false, rfl⟩
  have hy_mem : FreeLieAlgebra.of ℚ true ∈ FreeTwoHomog 1 := by
    change FreeLieAlgebra.of ℚ true ∈ FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1
    rw [FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨true, rfl⟩
  let E₁ := freeTruncExp (N' + 1) (FreeLieAlgebra.of ℚ false)
  let E₂ := freeTruncExp (N' + 1) (FreeLieAlgebra.of ℚ true)
  let u := E₁ * E₂ - 1
  have hE_sub : ∀ {z : FreeTwo}, z ∈ FreeTwoHomog 1 →
      freeTruncExp (N' + 1) z - 1 ∈ envelTailIdeal 1 := fun hz r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0; rw [freeTruncExp, Finset.sum_range_succ']
    simp only [Associative.dividedPower_zero, add_sub_cancel_right, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [envelProj_of_mem (dividedPower_ι_mem_homog hz (k + 1))]; simp
  have hu_tail1 : u ∈ envelTailIdeal 1 := by
    rw [show u = E₁ * (E₂ - 1) + (E₁ - 1) by dsimp only [u]; noncomm_ring]
    exact (envelTailIdeal 1).add_mem
      ((envelTailIdeal 1).mul_mem_left E₁ (hE_sub hy_mem)) (hE_sub hx_mem)
  let Q := (EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) ⧸ tensorTailIdeal (N' + 1)
  let mkQ : (EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo) →ₐ[ℚ] Q :=
    Ideal.Quotient.mkₐ ℚ (tensorTailIdeal (N' + 1))
  let aQ : Q := mkQ ((1 + u) ⊗ₜ[ℚ] 1)
  let bQ : Q := mkQ (1 ⊗ₜ[ℚ] (1 + u))
  have huN := pow_mem_envelTailIdeal_of_mem_tailOne hu_tail1 (N' + 1)
  have hpow_left : ∀ k : ℕ, (u ⊗ₜ[ℚ] (1 : EnvelFreeTwo)) ^ k = (u ^ k) ⊗ₜ[ℚ] 1 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Algebra.TensorProduct.one_def]
    | succ k ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ, one_mul]
  have hpow_right : ∀ k : ℕ, ((1 : EnvelFreeTwo) ⊗ₜ[ℚ] u) ^ k = 1 ⊗ₜ[ℚ] (u ^ k) := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Algebra.TensorProduct.one_def]
    | succ k ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ, one_mul]
  have haQ_sub : aQ - 1 = mkQ (u ⊗ₜ[ℚ] 1) := by
    dsimp only [aQ]
    rw [TensorProduct.add_tmul, ← Algebra.TensorProduct.one_def, map_add, map_one,
      add_sub_cancel_left]
  have hbQ_sub : bQ - 1 = mkQ (1 ⊗ₜ[ℚ] u) := by
    dsimp only [bQ]
    rw [TensorProduct.tmul_add, ← Algebra.TensorProduct.one_def, map_add, map_one,
      add_sub_cancel_left]
  have haQ_nil : (aQ - 1) ^ (N' + 1) = 0 := by
    rw [haQ_sub, ← map_pow, hpow_left, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    intro p q hpq; simp [tensorProjBi, huN p (by omega)]
  have hbQ_nil : (bQ - 1) ^ (N' + 1) = 0 := by
    rw [hbQ_sub, ← map_pow, hpow_right, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    intro p q hpq; simp [tensorProjBi, huN q (by omega)]
  have hab_comm : Commute aQ bQ := by
    dsimp only [aQ, bQ]
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hcomul_prod : mkQ (Coalgebra.comul (R := ℚ) (1 + u)) = aQ * bQ := by
    have h1u : 1 + u = E₁ * E₂ := by dsimp only [u]; abel
    rw [h1u, Bialgebra.comul_mul, map_mul,
      show aQ * bQ = mkQ ((E₁ * E₂) ⊗ₜ[ℚ] (E₁ * E₂)) by
        dsimp only [aQ, bQ]
        rw [← map_mul, h1u, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      show mkQ (Coalgebra.comul (R := ℚ) E₁) = mkQ (E₁ ⊗ₜ[ℚ] E₁) by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact comul_freeTruncExp_sub_tmul_mem (N' + 1) hx_mem,
      show mkQ (Coalgebra.comul (R := ℚ) E₂) = mkQ (E₂ ⊗ₜ[ℚ] E₂) by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact comul_freeTruncExp_sub_tmul_mem (N' + 1) hy_mem,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  have hcomul_u_nil : (aQ * bQ - 1) ^ (N' + 1) = 0 := by
    rw [← hcomul_prod,
      show mkQ (Coalgebra.comul (R := ℚ) (1 + u)) - 1 = mkQ (Coalgebra.comul (R := ℚ) u) by
        rw [map_add, Bialgebra.comul_one, map_add, map_one, add_sub_cancel_left],
      ← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_mem_tensorTailIdeal_of_mem_tailOne
      (comul_mem_tensorTail_of_mem_envelTail hu_tail1) (N' + 1)
  have hlogQ : mkQ (Coalgebra.comul (R := ℚ) (freeBCHSeries (N' + 1))) =
      mkQ (freeBCHSeries (N' + 1) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] freeBCHSeries (N' + 1)) := by
    let incL : EnvelFreeTwo →ₐ[ℚ] EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo :=
      Algebra.TensorProduct.includeLeft
    let incR : EnvelFreeTwo →ₐ[ℚ] EnvelFreeTwo ⊗[ℚ] EnvelFreeTwo :=
      Algebra.TensorProduct.includeRight
    have hlhs : mkQ (Coalgebra.comul (R := ℚ) (freeBCHSeries (N' + 1))) =
        IsNilpotent.log (aQ * bQ) := by
      rw [IsNilpotent.log_eq_sum hcomul_u_nil, ← hcomul_prod,
        show mkQ (Coalgebra.comul (R := ℚ) (1 + u)) - 1 =
            mkQ (Bialgebra.comulAlgHom ℚ EnvelFreeTwo u) by
          rw [map_add, Bialgebra.comul_one, map_add, map_one, add_sub_cancel_left,
            Bialgebra.comulAlgHom_apply]]
      change mkQ (Bialgebra.comulAlgHom ℚ EnvelFreeTwo (freeBCHSeries (N' + 1))) = _
      dsimp only [freeBCHSeries]; simp only [map_sum, map_smul, map_pow]; rfl
    have hrhs1 : mkQ (freeBCHSeries (N' + 1) ⊗ₜ[ℚ] 1) = IsNilpotent.log aQ := by
      rw [IsNilpotent.log_eq_sum haQ_nil, haQ_sub]
      change mkQ (incL (freeBCHSeries (N' + 1))) = _
      dsimp only [freeBCHSeries]; rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, map_pow, map_pow]; rfl
    have hrhs2 : mkQ (1 ⊗ₜ[ℚ] freeBCHSeries (N' + 1)) = IsNilpotent.log bQ := by
      rw [IsNilpotent.log_eq_sum hbQ_nil, hbQ_sub]
      change mkQ (incR (freeBCHSeries (N' + 1))) = _
      dsimp only [freeBCHSeries]; rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, map_pow, map_pow]; rfl
    rw [hlhs, map_add, hrhs1, hrhs2]
    exact IsNilpotent.log_mul_of_commute hab_comm ⟨N' + 1, haQ_nil⟩ ⟨N' + 1, hbQ_nil⟩
  have hq : mkQ (Coalgebra.comul (R := ℚ) (freeBCHSeries (N' + 1)) -
      (freeBCHSeries (N' + 1) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] freeBCHSeries (N' + 1))) = 0 := by
    rw [map_sub, hlogQ, sub_self]
  rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hq

private theorem envelProj_freeBCHSeries_mem_range_ι {N m : ℕ} (hm : m < N) :
    envelProj m (freeBCHSeries N) ∈
      LinearMap.range (UniversalEnvelopingAlgebra.ι ℚ (L := FreeTwo)).toLinearMap := by
  have hx_mem : FreeLieAlgebra.of ℚ false ∈ FreeTwoHomog 1 := by
    change FreeLieAlgebra.of ℚ false ∈ FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1
    rw [FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨false, rfl⟩
  have hy_mem : FreeLieAlgebra.of ℚ true ∈ FreeTwoHomog 1 := by
    change FreeLieAlgebra.of ℚ true ∈ FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1
    rw [FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨true, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  let E₁ := freeTruncExp (N' + 1) (FreeLieAlgebra.of ℚ false)
  let E₂ := freeTruncExp (N' + 1) (FreeLieAlgebra.of ℚ true)
  let u := E₁ * E₂ - 1
  have hE_sub : ∀ {z : FreeTwo}, z ∈ FreeTwoHomog 1 →
      freeTruncExp (N' + 1) z - 1 ∈ envelTailIdeal 1 := fun hz r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0; rw [freeTruncExp, Finset.sum_range_succ']
    simp only [Associative.dividedPower_zero, add_sub_cancel_right, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [envelProj_of_mem (dividedPower_ι_mem_homog hz (k + 1))]; simp
  have hu_tail1 : u ∈ envelTailIdeal 1 := by
    rw [show u = E₁ * (E₂ - 1) + (E₁ - 1) by dsimp only [u]; noncomm_ring]
    exact (envelTailIdeal 1).add_mem
      ((envelTailIdeal 1).mul_mem_left E₁ (hE_sub hy_mem)) (hE_sub hx_mem)
  have hW_tail1 : freeBCHSeries (N' + 1) ∈ envelTailIdeal 1 := by
    change (∑ j ∈ Finset.range (N' + 1), ((-1 : ℚ) ^ (j + 1) / j) • u ^ j) ∈ envelTailIdeal 1
    refine sum_mem fun j _ ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [Algebra.smul_def]
      exact (envelTailIdeal 1).mul_mem_left _
        ((envelTailIdeal 1).pow_mem_of_mem hu_tail1 j (Nat.pos_of_ne_zero hj0))
  by_cases hm0 : m = 0
  · subst hm0; rw [hW_tail1 0 Nat.zero_lt_one]; exact Submodule.zero_mem _
  · have hdiff_tail := comul_freeBCHSeries_sub_mem_tensorTailIdeal N'
    let Wm := envelProj m (freeBCHSeries (N' + 1))
    have hWm_mem : Wm ∈ EnvelFreeTwoHomog m :=
      (DirectSum.decompose EnvelFreeTwoHomog (freeBCHSeries (N' + 1)) m).property
    have hWm_prim : Bialgebra.IsPrimitiveElem ℚ Wm := by
      refine ⟨?_, ?_⟩
      · have h0 : (DirectSum.decompose EnvelFreeTwoHomog Wm 0 : EnvelFreeTwo) = 0 :=
          DirectSum.decompose_of_mem_ne EnvelFreeTwoHomog hWm_mem hm0
        have hc0 := UniversalEnvelopingAlgebra.component_zero_eq_counit FreeTwoHomog
          (FreeLieAlgebra.homogeneousSubmodule_zero ℚ Bool) Wm
        rw [h0] at hc0
        simpa using congrArg (Coalgebra.counit (R := ℚ)) hc0.symm
      · rw [← (isTensorTotalHomog_comul hWm_mem).2]
        have hterm : ∀ ij ∈ Finset.antidiagonal m,
            tensorProjBi ij.1 ij.2 (Coalgebra.comul (R := ℚ) Wm) =
              tensorProjBi ij.1 ij.2
                (freeBCHSeries (N' + 1) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] freeBCHSeries (N' + 1)) := by
          intro ij hij
          rw [Finset.mem_antidiagonal] at hij
          have h1 := biProj_comul_eq_comul_envelProj (freeBCHSeries (N' + 1)) ij.1 ij.2
          rw [hij] at h1; rw [← h1]
          exact sub_eq_zero.mp (by rw [← map_sub]; exact hdiff_tail ij.1 ij.2 (by omega))
        rw [Finset.sum_congr rfl hterm]
        have hsum1 : ∑ ij ∈ Finset.antidiagonal m,
            tensorProjBi ij.1 ij.2 (freeBCHSeries (N' + 1) ⊗ₜ[ℚ] 1) = Wm ⊗ₜ[ℚ] 1 := by
          rw [Finset.sum_eq_single (m, 0)]
          · simp [tensorProjBi, envelProj_of_mem (SetLike.one_mem_graded EnvelFreeTwoHomog), Wm]
          · intro ij hij hne; rw [Finset.mem_antidiagonal] at hij
            have hj0 : 0 ≠ ij.2 := fun hj ↦ hne (by ext <;> omega)
            simp [tensorProjBi, envelProj_of_mem (SetLike.one_mem_graded EnvelFreeTwoHomog), hj0]
          · exact fun h ↦ False.elim (h (Finset.mem_antidiagonal.mpr (add_zero m)))
        have hsum2 : ∑ ij ∈ Finset.antidiagonal m,
            tensorProjBi ij.1 ij.2 (1 ⊗ₜ[ℚ] freeBCHSeries (N' + 1)) = 1 ⊗ₜ[ℚ] Wm := by
          rw [Finset.sum_eq_single (0, m)]
          · simp [tensorProjBi, envelProj_of_mem (SetLike.one_mem_graded EnvelFreeTwoHomog), Wm]
          · intro ij hij hne; rw [Finset.mem_antidiagonal] at hij
            have hi0 : 0 ≠ ij.1 := fun hi ↦ hne (by ext <;> omega)
            simp [tensorProjBi, envelProj_of_mem (SetLike.one_mem_graded EnvelFreeTwoHomog), hi0]
          · exact fun h ↦ False.elim (h (Finset.mem_antidiagonal.mpr (zero_add m)))
        simp only [map_add, Finset.sum_add_distrib, hsum1, hsum2]
        exact add_comm _ _
    exact freeTwoEulerDerivation.mem_range_ι_of_isPrimitiveElem_of_envelopingDerivation_eq_smul
      hWm_prim (IsUnit.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm0)) (envelopingEuler_of_mem hWm_mem)

private theorem exists_universalFreeBCH (N : ℕ) :
    ∃ Z : FreeTwo, freeBCHSeries N - UniversalEnvelopingAlgebra.ι ℚ Z ∈
      ⨆ (n : ℕ) (_ : N ≤ n), EnvelFreeTwoHomog n := by
  choose z hz using fun m : Fin N ↦ envelProj_freeBCHSeries_mem_range_ι m.isLt
  refine ⟨∑ m : Fin N, z m, ?_⟩
  have hsum_ι : UniversalEnvelopingAlgebra.ι ℚ (∑ m : Fin N, z m) =
      ∑ m ∈ Finset.range N, envelProj m (freeBCHSeries N) := by
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ hz m
  rw [hsum_ι]
  have htail : ∀ u : EnvelFreeTwo, u - ∑ m ∈ Finset.range N, envelProj m u ∈
      ⨆ (n : ℕ) (_ : N ≤ n), EnvelFreeTwoHomog n := fun u ↦ by
    induction u using DirectSum.Decomposition.inductionOn EnvelFreeTwoHomog with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm]; exact add_mem hu₁ hu₂
    | @homogeneous n u =>
      by_cases hn : n < N
      · rw [Finset.sum_eq_single n
          (fun m _ hmn ↦ by rw [envelProj_of_mem u.property]; simp [Ne.symm hmn])
          (fun h ↦ False.elim (h (Finset.mem_range.mpr hn))), envelProj_of_mem u.property]
        simp
      · rw [Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_range] at hm; rw [envelProj_of_mem u.property]; simp [show n ≠ m by omega],
          sub_zero]
        exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem
            (Nat.le_of_not_lt hn) u.property)
  exact htail (freeBCHSeries N)

end UniversalFreeBCH

/-- Canonical `LieAlgebra ℚ L` structure on any `LieRing L` equipped with `[Module ℚ L]`. -/
@[instance_reducible]
def lieAlgebraRatOfModule (L : Type v) [LieRing L] [Module ℚ L] : LieAlgebra ℚ L :=
  ⟨by exact lie_rat_smul⟩

/-- Existence of a positive lower-central nilpotency cutoff over `ℚ`. -/
theorem exists_nilpotency_cutoff_rat (L : Type v) [LieRing L] [LieAlgebra ℚ L]
    [LieRing.IsNilpotent L] :
    ∃ N : ℕ, 1 ≤ N ∧ LieModule.lowerCentralSeries ℚ L L (N - 1) = ⊥ := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℚ L L).mp inferInstance
  exact ⟨k + 1, Nat.le_add_left 1 k, hk⟩

section BCHMul

/-- **Universal Lie closure**: over any commutative `ℚ`-algebra `R` and Lie `R`-algebra `L`,
$\log(\exp(\pi_N(\iota(x)))\exp(\pi_N(\iota(y))))$ belongs to the canonical Lie image in
`TruncatedEnveloping R L N`. -/
theorem log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom (R : Type u) [CommRing R]
    [Algebra ℚ R] (L : Type v) [LieRing L] [LieAlgebra R L] (N : ℕ) (x y : L) :
    IsNilpotent.log
        (IsNilpotent.exp (truncatedEnvelopingLieHom R L N x) *
          IsNilpotent.exp (truncatedEnvelopingLieHom R L N y)) ∈
      Set.range (truncatedEnvelopingLieHom R L N) := by
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  have hsmul_compat : ∀ (q : ℚ) (z : L), q • z = algebraMap ℚ R q • z := fun _ _ ↦ rfl
  let φ : FreeLieAlgebra ℚ Bool →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun b : Bool ↦ cond b y x
  let ψ : UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) →ₐ[ℚ]
      TruncatedEnveloping R L N :=
    UniversalEnvelopingAlgebra.lift ℚ
      { toFun := fun w ↦ truncatedEnvelopingLieHom R L N (φ w)
        map_add' := fun a b ↦ by rw [map_add, map_add]
        map_smul' := fun q a ↦ by
          rw [RingHom.id_apply, map_smul, hsmul_compat, map_smul,
            ← IsScalarTower.algebraMap_smul R]; rfl
        map_lie' := fun {a b} ↦ by rw [LieHom.map_lie, LieHom.map_lie] }
  have hψ_ι : ∀ w : FreeLieAlgebra ℚ Bool,
      ψ (UniversalEnvelopingAlgebra.ι ℚ w) = truncatedEnvelopingLieHom R L N (φ w) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℚ _
  have hmul_pow : ∀ {i j : ℕ} {a b : TruncatedEnveloping R L N},
      a ∈ (truncatedAugIdeal R L N) ^ i → b ∈ (truncatedAugIdeal R L N) ^ j →
      a * b ∈ (truncatedAugIdeal R L N) ^ (i + j) := by
    intro i
    induction i with
    | zero =>
      intro j a b _ hb; rw [zero_add]; exact (truncatedAugIdeal R L N ^ j).mul_mem_left a hb
    | succ i ihi =>
      intro j a b ha hb
      rw [Nat.succ_add, Ideal.IsTwoSided.pow_succ]
      rw [Ideal.IsTwoSided.pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun r hr s hs ↦ ?_)
        (fun x y hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
      rw [mul_assoc]; exact Ideal.mul_mem_mul hr (ihi hs hb)
  have hword_aug : ∀ u : FreeMagma Bool,
      truncatedEnvelopingLieHom R L N (φ (FreeLieAlgebra.word ℚ u)) ∈
        (truncatedAugIdeal R L N) ^ u.length := fun u ↦ by
    induction u with
    | ih1 _ =>
      simp only [FreeMagma.length, FreeLieAlgebra.word_of, Submodule.pow_one]
      exact truncatedEnvelopingLieHom_mem_truncatedAugIdeal R L N _
    | ih2 u₁ u₂ hu₁ hu₂ =>
      simp only [FreeMagma.length, FreeLieAlgebra.word_mul, LieHom.map_lie,
        LieRing.of_associative_ring_bracket]
      exact sub_mem (hmul_pow hu₁ hu₂) (Nat.add_comm u₁.length u₂.length ▸ hmul_pow hu₂ hu₁)
  have hhomog_aug : ∀ (i : ℕ) {w : FreeLieAlgebra ℚ Bool},
      w ∈ FreeLieAlgebra.homogeneousSubmodule ℚ Bool i →
      ψ (UniversalEnvelopingAlgebra.ι ℚ w) ∈ (truncatedAugIdeal R L N) ^ i := fun i w hw ↦ by
    rw [hψ_ι]
    rw [FreeLieAlgebra.homogeneousSubmodule_def] at hw
    refine Submodule.span_induction (by rintro _ ⟨u, rfl, rfl⟩; exact hword_aug u) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add]; exact add_mem ha hb)
      (fun q a _ ha ↦ ?_) hw
    rw [map_smul, hsmul_compat, map_smul, ← IsScalarTower.algebraMap_smul R]
    exact (((truncatedAugIdeal R L N) ^ i).restrictScalars ℚ).smul_mem q ha
  have hlist_aug : ∀ l : List (Σ i, FreeLieAlgebra.homogeneousSubmodule ℚ Bool i),
      ψ ((l.map fun p ↦ UniversalEnvelopingAlgebra.ι ℚ (p.2 : FreeLieAlgebra ℚ Bool)).prod) ∈
        (truncatedAugIdeal R L N) ^ (l.map Sigma.fst).sum := fun l ↦ by
    induction l with
    | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | cons p t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      exact hmul_pow (hhomog_aug p.1 p.2.property) ih
  have htail_zero :
      (⨆ (n : ℕ) (_ : N ≤ n),
          UniversalEnvelopingAlgebra.homogeneousSubmodule
            (FreeLieAlgebra.homogeneousSubmodule ℚ Bool) n) ≤
        LinearMap.ker ψ.toLinearMap := by
    refine iSup_le fun n ↦ iSup_le fun hn ↦ ?_
    rw [UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
    intro l hl
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    have hmem := Ideal.pow_le_pow_right (hl ▸ hn) (hlist_aug l)
    rwa [truncatedAugIdeal_pow_eq_bot R L N, Ideal.mem_bot] at hmem
  obtain ⟨Z, hZ⟩ := exists_universalFreeBCH N
  refine ⟨φ Z, ?_⟩
  have hsub : ψ (freeBCHSeries N) - ψ (UniversalEnvelopingAlgebra.ι ℚ Z) = 0 := by
    rw [← map_sub]; exact htail_zero hZ
  rw [← hψ_ι, ← sub_eq_zero.mp hsub]
  have hE₁ : ψ (freeTruncExp N (FreeLieAlgebra.of ℚ false)) =
      IsNilpotent.exp (truncatedEnvelopingLieHom R L N x) := by
    rw [IsNilpotent.exp_eq_sum (pow_truncatedEnvelopingLieHom_eq_zero R L N x), freeTruncExp,
      map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Associative.dividedPower_def, map_smul, map_pow, hψ_ι]; simp [φ]
  have hE₂ : ψ (freeTruncExp N (FreeLieAlgebra.of ℚ true)) =
      IsNilpotent.exp (truncatedEnvelopingLieHom R L N y) := by
    rw [IsNilpotent.exp_eq_sum (pow_truncatedEnvelopingLieHom_eq_zero R L N y), freeTruncExp,
      map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Associative.dividedPower_def, map_smul, map_pow, hψ_ι]; simp [φ]
  rw [IsNilpotent.log_eq_sum (pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L N x y),
    freeBCHSeries, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_pow, map_sub, map_mul, map_one, hE₁, hE₂]

/-- The Baker--Campbell--Hausdorff product $x \ast_{\mathrm{BCH}} y \in L$ on a nilpotent Lie
ring with a `ℚ`-module structure. -/
noncomputable def bchMul {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L]
    (x y : L) : L :=
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  let N := Classical.choose (exists_nilpotency_cutoff_rat L)
  Classical.choose (log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom ℚ L N x y)

/-- In any `ℚ`-enveloping truncation $A_N(L)$ ($N \in \mathbb{N}$), the canonical Lie image of
`bchMul x y` equals $\log(\exp(\bar{x})\exp(\bar{y}))$. -/
private theorem truncatedEnvelopingLieHom_rat_bchMul_aux {L : Type v} [LieRing L] [Module ℚ L]
    [LieRing.IsNilpotent L] (N : ℕ) (x y : L) :
    let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
    truncatedEnvelopingLieHom ℚ L N (bchMul x y) =
      IsNilpotent.log
        (IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N x) *
          IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N y)) := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  let N₀ := Classical.choose (exists_nilpotency_cutoff_rat L)
  have hN₀_spec := Classical.choose_spec (exists_nilpotency_cutoff_rat L)
  have hN₀_eq :
      truncatedEnvelopingLieHom ℚ L N₀ (bchMul x y) =
        IsNilpotent.log
          (IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N₀ x) *
            IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N₀ y)) :=
    Classical.choose_spec (log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom ℚ L N₀ x y)
  let M := max N N₀
  obtain ⟨z, hz⟩ := log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom ℚ L M x y
  have hz_N₀ : z = bchMul x y := by
    apply truncatedEnvelopingLieHom_injective ℚ L hN₀_spec.1 hN₀_spec.2
    have hf := congrArg (truncatedEnvelopingFactor ℚ L (le_max_right N N₀)) hz
    rw [truncatedEnvelopingFactor_lieHom,
      IsNilpotent.map_log (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L M x y),
      map_mul, IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L M x),
      IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L M y),
      truncatedEnvelopingFactor_lieHom, truncatedEnvelopingFactor_lieHom, ← hN₀_eq] at hf
    exact hf
  subst hz_N₀
  have hf := congrArg (truncatedEnvelopingFactor ℚ L (le_max_left N N₀)) hz
  rwa [truncatedEnvelopingFactor_lieHom,
    IsNilpotent.map_log (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L M x y),
    map_mul, IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L M x),
    IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L M y),
    truncatedEnvelopingFactor_lieHom, truncatedEnvelopingFactor_lieHom] at hf

/-- In any `ℚ`-enveloping truncation $A_N(L)$, the canonical Lie image of `bchMul x y` equals
$\log(\exp(\bar{x})\exp(\bar{y}))$. -/
theorem truncatedEnvelopingLieHom_rat_bchMul {L : Type v} [LieRing L] [instLA : LieAlgebra ℚ L]
    [LieRing.IsNilpotent L] (N : ℕ) (x y : L) :
    truncatedEnvelopingLieHom ℚ L N (bchMul x y) =
      IsNilpotent.log
        (IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N x) *
          IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N y)) := by
  cases instLA with | mk _ =>
  exact @truncatedEnvelopingLieHom_rat_bchMul_aux L _ _ _ N x y

/-- Over any commutative `ℚ`-algebra `R` with `[LieAlgebra R L]`, the canonical Lie image of
`bchMul x y` in `TruncatedEnveloping R L N` equals $\log(\exp(\bar{x})\exp(\bar{y}))$. -/
theorem truncatedEnvelopingLieHom_bchMul (R : Type u) [CommRing R] [Algebra ℚ R]
    {L : Type v} [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] (N : ℕ) (x y : L) :
    let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
    truncatedEnvelopingLieHom R L N (bchMul x y) =
      IsNilpotent.log
        (IsNilpotent.exp (truncatedEnvelopingLieHom R L N x) *
          IsNilpotent.exp (truncatedEnvelopingLieHom R L N y)) := by
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  have hsmul_compat : ∀ (q : ℚ) (z : L), q • z = algebraMap ℚ R q • z := fun _ _ ↦ rfl
  let θ_top : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] TruncatedEnveloping R L N :=
    UniversalEnvelopingAlgebra.lift ℚ
      { toFun := truncatedEnvelopingLieHom R L N
        map_add' := map_add _
        map_smul' := fun q z ↦ by
          rw [RingHom.id_apply, hsmul_compat, map_smul, ← IsScalarTower.algebraMap_smul R]; rfl
        map_lie' := fun {a b} ↦ LieHom.map_lie _ a b }
  have hker : (envelopingAugIdeal ℚ L) ^ N ≤ RingHom.ker θ_top.toRingHom := by
    rw [envelopingAugIdeal_def,
      UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow, Ideal.span_le]
    intro u hu
    obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
    choose g hg using fun i : Fin N ↦ (f i).property
    have hprod : θ_top ((List.ofFn fun i : Fin N ↦ (f i : UniversalEnvelopingAlgebra ℚ L)).prod) =
        truncatedEnvelopingMk R L N
          ((List.ofFn fun i : Fin N ↦ UniversalEnvelopingAlgebra.ι R (g i)).prod) := by
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      change θ_top (f i : UniversalEnvelopingAlgebra ℚ L) = truncatedEnvelopingLieHom R L N (g i)
      rw [← hg i]; exact UniversalEnvelopingAlgebra.lift_ι_apply ℚ _ (g i)
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hprod,
      truncatedEnvelopingMk_eq_zero_iff, envelopingAugIdeal_def,
      UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow]
    exact Ideal.subset_span (Set.mem_pow.mpr
      ⟨fun i ↦ ⟨UniversalEnvelopingAlgebra.ι R (g i), ⟨g i, rfl⟩⟩, rfl⟩)
  let θ : TruncatedEnveloping ℚ L N →ₐ[ℚ] TruncatedEnveloping R L N :=
    truncatedEnvelopingLift ℚ L θ_top hker
  have hθ_lie : ∀ z : L, θ (truncatedEnvelopingLieHom ℚ L N z) =
      truncatedEnvelopingLieHom R L N z := fun z ↦ by
    rw [truncatedEnvelopingLift_lieHom]
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℚ _ z
  have h := congrArg θ (truncatedEnvelopingLieHom_rat_bchMul N x y)
  rwa [hθ_lie,
    IsNilpotent.map_log (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L N x y),
    map_mul, IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N x),
    IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N y),
    hθ_lie, hθ_lie] at h

/-- **Cutoff independence**: for any $1 \le N$ with $\gamma_{N - 1}(L) = 0$ over a commutative
`ℚ`-algebra `R` (in `Type`), `z = bchMul x y` if and only if
$\pi_N(\iota(z)) = \log(\exp(\pi_N(\iota(x)))\exp(\pi_N(\iota(y))))$. -/
theorem eq_bchMul_iff_truncatedEnvelopingLieHom_eq (R : Type) [CommRing R] [Algebra ℚ R]
    {L : Type v} [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] {N : ℕ} (hN : 1 ≤ N)
    (hL : LieModule.lowerCentralSeries R L L (N - 1) = ⊥) {x y z : L} :
    let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
    z = bchMul x y ↔
      truncatedEnvelopingLieHom R L N z =
        IsNilpotent.log
          (IsNilpotent.exp (truncatedEnvelopingLieHom R L N x) *
            IsNilpotent.exp (truncatedEnvelopingLieHom R L N y)) := by
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
  exact ⟨by rintro rfl; exact truncatedEnvelopingLieHom_bchMul R N x y, fun hz ↦
    truncatedEnvelopingLieHom_injective R L hN hL
      (hz.trans (truncatedEnvelopingLieHom_bchMul R N x y).symm)⟩

/-- Any Lie homomorphism (over any commutative ring `R`, including `ℚ` and `ℤ`) between nilpotent
`ℚ`-Lie rings commutes with `bchMul`. -/
theorem map_bchMul {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (x y : L₁) :
    f (bchMul x y) = bchMul (f x) (f y) := by
  let _ : LieAlgebra ℚ L₁ := lieAlgebraRatOfModule L₁
  let _ : LieAlgebra ℚ L₂ := lieAlgebraRatOfModule L₂
  let fℚ : L₁ →ₗ⁅ℚ⁆ L₂ :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun q z ↦ by rw [RingHom.id_apply]; exact map_rat_smul f.toAddMonoidHom q z
      map_lie' := fun {a b} ↦ f.map_lie a b }
  obtain ⟨N, hN_pos, hN_lcs₂⟩ := exists_nilpotency_cutoff_rat L₂
  let F_top : UniversalEnvelopingAlgebra ℚ L₁ →ₐ[ℚ] TruncatedEnveloping ℚ L₂ N :=
    (truncatedEnvelopingMk ℚ L₂ N).comp (UniversalEnvelopingAlgebra.map ℚ fℚ)
  have hker : (envelopingAugIdeal ℚ L₁) ^ N ≤ RingHom.ker F_top.toRingHom := by
    rw [envelopingAugIdeal_def,
      UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow, Ideal.span_le]
    intro u hu
    obtain ⟨g, rfl⟩ := Set.mem_pow.mp hu
    choose h hh using fun i : Fin N ↦ (g i).property
    have hprod : F_top ((List.ofFn fun i : Fin N ↦ (g i : UniversalEnvelopingAlgebra ℚ L₁)).prod) =
        truncatedEnvelopingMk ℚ L₂ N
          ((List.ofFn fun i : Fin N ↦ UniversalEnvelopingAlgebra.ι ℚ (fℚ (h i))).prod) := by
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      change F_top (g i : UniversalEnvelopingAlgebra ℚ L₁) =
        truncatedEnvelopingMk ℚ L₂ N (UniversalEnvelopingAlgebra.ι ℚ (fℚ (h i)))
      rw [← hh i]; simp [F_top]
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hprod,
      truncatedEnvelopingMk_eq_zero_iff, envelopingAugIdeal_def,
      UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow]
    exact Ideal.subset_span (Set.mem_pow.mpr
      ⟨fun i ↦ ⟨UniversalEnvelopingAlgebra.ι ℚ (fℚ (h i)), ⟨fℚ (h i), rfl⟩⟩, rfl⟩)
  let F : TruncatedEnveloping ℚ L₁ N →ₐ[ℚ] TruncatedEnveloping ℚ L₂ N :=
    truncatedEnvelopingLift ℚ L₁ F_top hker
  have hF_lie : ∀ z : L₁, F (truncatedEnvelopingLieHom ℚ L₁ N z) =
      truncatedEnvelopingLieHom ℚ L₂ N (f z) := fun z ↦ by
    rw [truncatedEnvelopingLift_lieHom]
    simp [F_top, fℚ, truncatedEnvelopingLieHom_apply]
  apply truncatedEnvelopingLieHom_injective ℚ L₂ hN_pos hN_lcs₂
  have h := congrArg F (truncatedEnvelopingLieHom_rat_bchMul N x y)
  rwa [hF_lie,
    IsNilpotent.map_log (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L₁ N x y),
    map_mul, IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L₁ N x),
    IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L₁ N y),
    hF_lie, hF_lie, ← truncatedEnvelopingLieHom_rat_bchMul N (f x) (f y)] at h

end BCHMul

end TauCeti
