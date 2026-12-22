/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import Mathlib.Topology.Algebra.UniformRing

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic

/-!
# Arens–Michael Algebras, Local Banach Completions, and Envelopes
Submultiplicative seminorms, local Banach completions (`LocalAlgebraCompletion`), Arens–Michael
algebras (`IsArensMichaelAlgebra`), envelopes (`IsEnvelope`, `Envelope`), Banach-algebra
reduction, character space invariance (`characterSpaceEquiv`), and `CharacterModule`.

## References

* Anar Dosi, *Taylor spectrum of a Banach module over the quantum plane*, arXiv:2412.04824
  (2024) (source licensed under CC BY 4.0).
-/

public section
open Filter Topology UniformSpace
open scoped NNReal

/-! ### Submultiplicative seminorms -/
namespace Seminorm
section
variable {𝕜 A : Type*} [SeminormedRing 𝕜] [NonUnitalNonAssocRing A] [Module 𝕜 A]
/-- A `𝕜`-seminorm `p` on `A` is **submultiplicative** if `p (x * y) ≤ p x * p y`. -/
@[expose] def IsSubmultiplicative (p : Seminorm 𝕜 A) : Prop := ∀ x y : A, p (x * y) ≤ p x * p y

theorem isSubmultiplicative_def (p : Seminorm 𝕜 A) :
    p.IsSubmultiplicative = (∀ x y : A, p (x * y) ≤ p x * p y) := rfl

@[simp, grind =] theorem isSubmultiplicative_iff {p : Seminorm 𝕜 A} :
    p.IsSubmultiplicative ↔ ∀ x y : A, p (x * y) ≤ p x * p y := Iff.rfl

theorem IsSubmultiplicative.mul_le {p : Seminorm 𝕜 A} (hp : p.IsSubmultiplicative) (x y : A) :
    p (x * y) ≤ p x * p y := hp x y

/-- Reinterpret a submultiplicative `𝕜`-seminorm `p` on `A` as a `RingSeminorm A`. -/
def toRingSeminorm (p : Seminorm 𝕜 A) (hp : p.IsSubmultiplicative) : RingSeminorm A :=
  { toAddGroupSeminorm := p.toAddGroupSeminorm, mul_le' := hp }

theorem isSubmultiplicative_zero : (0 : Seminorm 𝕜 A).IsSubmultiplicative := fun _ _ ↦ by simp

theorem isSubmultiplicative_sup {p q : Seminorm 𝕜 A} (hp : p.IsSubmultiplicative)
    (hq : q.IsSubmultiplicative) : (p ⊔ q).IsSubmultiplicative := fun x y ↦ sup_le
  ((hp x y).trans <| mul_le_mul le_sup_left le_sup_left (apply_nonneg _ _)
    (le_sup_of_le_left (apply_nonneg _ _))) ((hq x y).trans <| mul_le_mul le_sup_right
    le_sup_right (apply_nonneg _ _) (le_sup_of_le_right (apply_nonneg _ _)))

theorem isSubmultiplicative_finsetSup {ι : Type*} {p : ι → Seminorm 𝕜 A} {s : Finset ι}
    (hp : ∀ i ∈ s, (p i).IsSubmultiplicative) : (s.sup p).IsSubmultiplicative := fun x y ↦
  finset_sup_apply_le (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) fun i hi ↦ (hp i hi x y
    ).trans <| mul_le_mul (le_finset_sup_apply hi) (le_finset_sup_apply hi) (apply_nonneg _ _)
    (apply_nonneg _ _)
end
@[simp, grind =] theorem toRingSeminorm_apply {𝕜 A : Type*} [SeminormedRing 𝕜] [NonUnitalRing A]
    [Module 𝕜 A] (p : Seminorm 𝕜 A) (hp : p.IsSubmultiplicative) (x : A) :
    p.toRingSeminorm hp x = p x := by rfl

theorem isSubmultiplicative_normSeminorm {𝕜 A : Type*} [NormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] : (normSeminorm 𝕜 A).IsSubmultiplicative :=
  fun _ _ ↦ by simpa only [coe_normSeminorm] using norm_mul_le _ _

theorem isSubmultiplicative_comp_algHom {𝕜 A B : Type*} [SeminormedCommRing 𝕜] [Ring A] [Ring B]
    [Algebra 𝕜 A] [Algebra 𝕜 B] {p : Seminorm 𝕜 B} (hp : p.IsSubmultiplicative)
    (f : A →ₐ[𝕜] B) : (p.comp f.toLinearMap).IsSubmultiplicative := fun x y ↦ by
  simpa only [comp_apply, AlgHom.toLinearMap_apply, map_mul] using hp (f x) (f y)

theorem isSubmultiplicative_completion {𝕜 A : Type*} [SeminormedRing 𝕜] [Ring A] [Module 𝕜 A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [UniformContinuousConstSMul 𝕜 A]
    {p : Seminorm 𝕜 A} (hpc : Continuous p) (hp : p.IsSubmultiplicative) :
    (p.completion hpc).IsSubmultiplicative := fun x y ↦ Completion.induction_on₂ x y
  (isClosed_le ((p.continuous_completion hpc).comp continuous_mul) (((p.continuous_completion hpc
    ).comp continuous_fst).mul ((p.continuous_completion hpc).comp continuous_snd)))
  fun a b ↦ by simpa only [← Completion.coe_mul, completion_coe] using hp a b
end Seminorm

/-! ### Local Banach algebra completions -/
namespace ArensMichael
/-- The local Banach algebra completion `A_{(p)}` associated to a submultiplicative seminorm
`p : Seminorm 𝕜 A`, wrapping `p.LocalCompletion` with its Banach algebra structure. -/
@[ext] structure LocalAlgebraCompletion {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [Ring A]
    [Algebra 𝕜 A] (p : Seminorm 𝕜 A) (_hp : p.IsSubmultiplicative) where
  /-- The underlying vector in `p.LocalCompletion`. -/
  toLocalCompletion : p.LocalCompletion
namespace LocalAlgebraCompletion
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A]
section
variable (p : Seminorm 𝕜 A) (hp : p.IsSubmultiplicative)
/-- Continuous left multiplication by `a : A` on `p.LocalCompletion`. -/
noncomputable def leftMul (a : A) : p.LocalCompletion →L[𝕜] p.LocalCompletion :=
  p.localCompletionLift
    { toFun := fun x ↦ p.toLocalCompletion (a * x)
      map_add' := fun _ _ ↦ by rw [mul_add, map_add]
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, mul_smul_comm, map_smul] }
    (p a) fun x ↦ by simpa [p.norm_toLocalCompletion] using hp a x

theorem leftMul_coe (a b : A) :
    leftMul p hp a (p.toLocalCompletion b) = p.toLocalCompletion (a * b) :=
  p.localCompletionLift_apply_toLocalCompletion _ (p a) _ b

theorem norm_leftMul_le (a : A) : ‖leftMul p hp a‖ ≤ p a :=
  p.norm_localCompletionLift_le _ (p a) (apply_nonneg p a) _

/-- Linear map sending `a : A` to `leftMul p hp a`. -/
noncomputable def leftMulLM : A →ₗ[𝕜] (p.LocalCompletion →L[𝕜] p.LocalCompletion) where
  toFun := leftMul p hp
  map_add' a b := ContinuousLinearMap.ext fun x ↦ p.localCompletionInduction x (isClosed_eq
    (leftMul p hp (a + b)).continuous ((leftMul p hp a).continuous.add
      (leftMul p hp b).continuous)) fun _ ↦ by simp [leftMul_coe, add_mul]
  map_smul' c a := ContinuousLinearMap.ext fun x ↦ p.localCompletionInduction x (isClosed_eq
    (leftMul p hp (c • a)).continuous ((continuous_const_smul c).comp
      (leftMul p hp a).continuous)) fun _ ↦ by simp [leftMul_coe]

private theorem leftMulLM_apply (a : A) : leftMulLM p hp a = leftMul p hp a := rfl

/-- Continuous bilinear multiplication operator on `p.LocalCompletion`. -/
noncomputable def mulCLM : p.LocalCompletion →L[𝕜] p.LocalCompletion →L[𝕜] p.LocalCompletion :=
  p.localCompletionLift (F := p.LocalCompletion →L[𝕜] p.LocalCompletion) (leftMulLM p hp) 1
    fun a ↦ by rw [one_mul, leftMulLM_apply]; exact norm_leftMul_le p hp a

theorem mulCLM_coe (a b : A) :
    mulCLM p hp (p.toLocalCompletion a) (p.toLocalCompletion b) =
      p.toLocalCompletion (a * b) := by
  rw [show mulCLM p hp (p.toLocalCompletion a) = leftMul p hp a from
    p.localCompletionLift_apply_toLocalCompletion _ 1 _ a, leftMul_coe]

theorem norm_mulCLM_le (x y : p.LocalCompletion) : ‖mulCLM p hp x y‖ ≤ ‖x‖ * ‖y‖ :=
  (ContinuousLinearMap.le_opNorm _ y).trans <| mul_le_mul_of_nonneg_right
    (by dsimp only [mulCLM]; simpa using p.norm_localCompletionLift_apply_le _ 1 _ x)
    (norm_nonneg y)

theorem continuous_mulCLM :
    Continuous fun z : p.LocalCompletion × p.LocalCompletion ↦ mulCLM p hp z.1 z.2 :=
  IsBoundedBilinearMap.continuous (𝕜 := 𝕜)
    { add_left := fun _ _ _ ↦ by simp, smul_left := fun _ _ _ ↦ by rw [map_smul, smul_apply]
      add_right := fun _ _ _ ↦ by simp, smul_right := fun _ _ _ ↦ by rw [map_smul]
      bound := ⟨1, zero_lt_one, fun x y ↦ by simpa using norm_mulCLM_le p hp x y⟩ }

theorem mulCLM_assoc (x y z : p.LocalCompletion) :
    mulCLM p hp (mulCLM p hp x y) z = mulCLM p hp x (mulCLM p hp y z) :=
  let L := mulCLM p hp
  have hl (w : p.LocalCompletion) : Continuous (fun u ↦ L u w) :=
    (continuous_mulCLM p hp).comp (continuous_id.prodMk continuous_const)
  p.localCompletionInduction x (isClosed_eq ((hl z).comp (hl y)) (hl (L y z))) fun a ↦
    p.localCompletionInduction y (isClosed_eq ((hl z).comp (L _).continuous)
      ((L (p.toLocalCompletion a)).continuous.comp (hl z))) fun b ↦
      p.localCompletionInduction z (isClosed_eq (L _).continuous
        ((L (p.toLocalCompletion a)).continuous.comp (L (p.toLocalCompletion b)).continuous))
        fun _ ↦ by simp [mulCLM_coe, mul_assoc]

theorem mulCLM_one_left (x : p.LocalCompletion) : mulCLM p hp (p.toLocalCompletion 1) x = x :=
  p.localCompletionInduction x (isClosed_eq (mulCLM p hp (p.toLocalCompletion 1)).continuous
    continuous_id) fun _ ↦ by simp only [mulCLM_coe, one_mul]

theorem mulCLM_one_right (x : p.LocalCompletion) : mulCLM p hp x (p.toLocalCompletion 1) = x :=
  p.localCompletionInduction x (isClosed_eq ((continuous_mulCLM p hp).comp
    (continuous_id.prodMk continuous_const)) continuous_id) fun _ ↦ by simp [mulCLM_coe]
end
variable {p : Seminorm 𝕜 A} {hp : p.IsSubmultiplicative}
/-- Normed ring structure on `LocalAlgebraCompletion p hp`. -/
noncomputable instance instNormedRing : NormedRing (LocalAlgebraCompletion p hp) where
  __ := Equiv.addCommGroup (show LocalAlgebraCompletion p hp ≃ p.LocalCompletion from
    ⟨toLocalCompletion, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  mul x y := ⟨mulCLM p hp x.toLocalCompletion y.toLocalCompletion⟩; one := ⟨p.toLocalCompletion 1⟩
  left_distrib x y z :=
      LocalAlgebraCompletion.ext (map_add
          (mulCLM p hp x.toLocalCompletion) y.toLocalCompletion z.toLocalCompletion)
  right_distrib x y z :=
    LocalAlgebraCompletion.ext (DFunLike.congr_fun (map_add
        (mulCLM p hp) x.toLocalCompletion y.toLocalCompletion) z.toLocalCompletion)
  zero_mul x := LocalAlgebraCompletion.ext (DFunLike.congr_fun (map_zero
      (mulCLM p hp)) x.toLocalCompletion)
  mul_zero x := LocalAlgebraCompletion.ext (map_zero (mulCLM p hp x.toLocalCompletion))
  mul_assoc x y z :=
      LocalAlgebraCompletion.ext
          (mulCLM_assoc p hp x.toLocalCompletion y.toLocalCompletion z.toLocalCompletion)
  one_mul _ := LocalAlgebraCompletion.ext (mulCLM_one_left _ _ _)
  mul_one _ := LocalAlgebraCompletion.ext (mulCLM_one_right _ _ _)
  norm x := ‖x.toLocalCompletion‖; norm_mul_le x y :=
      norm_mulCLM_le p hp x.toLocalCompletion y.toLocalCompletion
  toMetricSpace := MetricSpace.induced toLocalCompletion
    (fun _ _ ↦ LocalAlgebraCompletion.ext) inferInstance
  dist_eq x y := dist_eq_norm_neg_add x.toLocalCompletion y.toLocalCompletion

private theorem edistLC (x y : LocalAlgebraCompletion p hp) : edist x y =
    edist x.toLocalCompletion y.toLocalCompletion := rfl

/-- Normed `𝕜`-algebra structure on `LocalAlgebraCompletion p hp`. -/
noncomputable instance instNormedAlgebra : NormedAlgebra 𝕜 (LocalAlgebraCompletion p hp) where
  smul c x := ⟨c • x.toLocalCompletion⟩
  algebraMap :=
    { toFun c := ⟨p.toLocalCompletion (algebraMap 𝕜 A c)⟩
      map_one' := LocalAlgebraCompletion.ext (by rw [map_one]; rfl)
      map_zero' := LocalAlgebraCompletion.ext (by rw [map_zero, map_zero]; rfl)
      map_mul' _ _ := LocalAlgebraCompletion.ext (by rw [map_mul, ← mulCLM_coe]; rfl)
      map_add' _ _ := LocalAlgebraCompletion.ext (by rw [map_add, map_add]; rfl) }
  commutes' c x := LocalAlgebraCompletion.ext <| by
    change mulCLM p hp (p.toLocalCompletion (algebraMap 𝕜 A c)) x.toLocalCompletion =
      mulCLM p hp x.toLocalCompletion (p.toLocalCompletion (algebraMap 𝕜 A c))
    exact p.localCompletionInduction x.toLocalCompletion (isClosed_eq (mulCLM p hp _).continuous
      ((continuous_mulCLM p hp).comp (continuous_id.prodMk continuous_const)))
      fun _ ↦ by simp only [mulCLM_coe, Algebra.commutes]
  smul_def' c x := LocalAlgebraCompletion.ext <| by
    change c • x.toLocalCompletion =
        mulCLM p hp (p.toLocalCompletion (algebraMap 𝕜 A c)) x.toLocalCompletion
    exact p.localCompletionInduction x.toLocalCompletion (isClosed_eq (continuous_const_smul c)
      (mulCLM p hp _).continuous) fun _ ↦ by simp [mulCLM_coe, ← Algebra.smul_def]
  norm_smul_le c x := norm_smul_le c x.toLocalCompletion

/-- Linear isometric equivalence `LocalAlgebraCompletion p hp ≃ₗᵢ[𝕜] p.LocalCompletion`. -/
noncomputable def equivLocalCompletion :
    LocalAlgebraCompletion p hp ≃ₗᵢ[𝕜] p.LocalCompletion where
  toFun := toLocalCompletion; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp, grind =] theorem equivLocalCompletion_apply (x : LocalAlgebraCompletion p hp) :
    equivLocalCompletion x = x.toLocalCompletion := by rfl

@[simp, grind =] theorem equivLocalCompletion_symm_apply (x : p.LocalCompletion) :
    (equivLocalCompletion (p := p) (hp := hp)).symm x = ⟨x⟩ := by rfl

instance instCompleteSpace : CompleteSpace (LocalAlgebraCompletion p hp) :=
  (equivLocalCompletion (p := p) (hp := hp)).toIsometryEquiv.completeSpace

@[simp, grind =] theorem norm_toLocalCompletion (x : LocalAlgebraCompletion p hp) :
    ‖x.toLocalCompletion‖ = ‖x‖ := by rfl
end LocalAlgebraCompletion

section
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A]
section
variable (p : Seminorm 𝕜 A) (hp : p.IsSubmultiplicative)
/-- Canonical `𝕜`-algebra homomorphism `A →ₐ[𝕜] LocalAlgebraCompletion p hp`. -/
noncomputable def toLocalAlgebraCompletion : A →ₐ[𝕜] LocalAlgebraCompletion p hp where
  toFun a := ⟨p.toLocalCompletion a⟩; map_one' := LocalAlgebraCompletion.ext rfl
  map_mul' _ _ := LocalAlgebraCompletion.ext (by rw [← LocalAlgebraCompletion.mulCLM_coe]; rfl)
  map_zero' := LocalAlgebraCompletion.ext (by rw [map_zero]; rfl)
  map_add' _ _ := LocalAlgebraCompletion.ext (by rw [map_add]; rfl)
  commutes' _ := LocalAlgebraCompletion.ext rfl

theorem toLocalAlgebraCompletion_def (x : A) :
    toLocalAlgebraCompletion p hp x = ⟨p.toLocalCompletion x⟩ := by rfl

@[simp, grind =] theorem toLocalCompletion_toLocalAlgebraCompletion (x : A) :
    (toLocalAlgebraCompletion p hp x).toLocalCompletion = p.toLocalCompletion x := by rfl

@[simp, grind =] theorem norm_toLocalAlgebraCompletion (x : A) :
    ‖toLocalAlgebraCompletion p hp x‖ = p x := p.norm_toLocalCompletion x

private theorem toLocalAlgebra_eq_comp :
    (LocalAlgebraCompletion.equivLocalCompletion (p := p) (hp := hp)).symm ∘ p.toLocalCompletion =
      toLocalAlgebraCompletion p hp := funext fun _ ↦ LocalAlgebraCompletion.ext rfl

theorem denseRange_toLocalAlgebraCompletion : DenseRange (toLocalAlgebraCompletion p hp) :=
  let he := (LocalAlgebraCompletion.equivLocalCompletion (p := p) (hp := hp)).symm
  toLocalAlgebra_eq_comp p hp ▸ he.surjective.denseRange.comp p.denseRange_toLocalCompletion
    he.continuous
end
@[fun_prop] theorem continuous_toLocalAlgebraCompletion [TopologicalSpace A]
    [IsTopologicalAddGroup A] {p : Seminorm 𝕜 A} (hp : p.IsSubmultiplicative)
    (hpc : Continuous p) : Continuous (toLocalAlgebraCompletion p hp) :=
  toLocalAlgebra_eq_comp p hp ▸
    (LocalAlgebraCompletion.equivLocalCompletion (p := p) (hp := hp)).symm.continuous.comp
      (p.continuous_toLocalCompletion hpc)

theorem localAlgebraCompletionInduction {p : Seminorm 𝕜 A}
    {hp : p.IsSubmultiplicative} {motive : LocalAlgebraCompletion p hp → Prop}
    (x : LocalAlgebraCompletion p hp) (hclosed : IsClosed {y | motive y})
    (ih : ∀ a : A, motive (toLocalAlgebraCompletion p hp a)) : motive x :=
  (denseRange_toLocalAlgebraCompletion p hp).induction_on x hclosed ih
section
variable {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
  (p : Seminorm 𝕜 A) (hp : p.IsSubmultiplicative) (f : A →ₐ[𝕜] B) (C : ℝ)
  (hf : ∀ x : A, ‖f x‖ ≤ C * p x)
/-- Universal lift of a `p`-bounded `𝕜`-algebra map `f : A →ₐ[𝕜] B` into a Banach algebra `B`. -/
noncomputable def localAlgebraCompletionLift : LocalAlgebraCompletion p hp →A[𝕜] B :=
  let L0 := p.localCompletionLift f.toLinearMap C hf
  let L : LocalAlgebraCompletion p hp →L[𝕜] B :=
    { toFun x := L0 x.toLocalCompletion, map_add' x y :=
        L0.map_add x.toLocalCompletion y.toLocalCompletion, map_smul' c x :=
            L0.map_smul c x.toLocalCompletion
      cont := L0.continuous.comp
        (Isometry.continuous fun _ _ ↦ LocalAlgebraCompletion.edistLC _ _) }
  have hL (z : A) : L (toLocalAlgebraCompletion p hp z) = f z :=
    p.localCompletionLift_apply_toLocalCompletion f.toLinearMap C hf z
  { toFun := L, map_one' := by simpa only [map_one] using hL 1
    map_zero' := L.map_zero, map_add' := L.map_add
    map_mul' x y := localAlgebraCompletionInduction x (isClosed_eq (L.continuous.comp
      (continuous_mul_const y)) (L.continuous.mul continuous_const)) fun _ ↦
      localAlgebraCompletionInduction y (isClosed_eq (L.continuous.comp
        (continuous_const_mul _)) (continuous_const.mul L.continuous)) fun _ ↦ by
        change L (_ * _) = L _ * L _; rw [← map_mul, hL, hL, hL, map_mul]
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change L (c • 1) = c • 1; rw [L.map_smul, show L 1 = 1 by simpa using hL 1]
    cont := L.continuous }

@[simp, grind =] theorem localAlgebraCompletionLift_apply_toLocalAlgebraCompletion (x : A) :
    localAlgebraCompletionLift p hp f C hf (toLocalAlgebraCompletion p hp x) = f x :=
  p.localCompletionLift_apply_toLocalCompletion f.toLinearMap C hf x

theorem norm_localAlgebraCompletionLift_apply_le (x : LocalAlgebraCompletion p hp) :
    ‖localAlgebraCompletionLift p hp f C hf x‖ ≤ C * ‖x‖ :=
  p.norm_localCompletionLift_apply_le f.toLinearMap C hf x.toLocalCompletion

theorem localAlgebraCompletionLift_unique {g : LocalAlgebraCompletion p hp →A[𝕜] B}
    (hg : ∀ x : A, g (toLocalAlgebraCompletion p hp x) = f x) :
    g = localAlgebraCompletionLift p hp f C hf :=
  ContinuousAlgHom.ext fun x ↦ localAlgebraCompletionInduction x (isClosed_eq g.continuous
    (localAlgebraCompletionLift p hp f C hf).continuous) fun a ↦ by
      rw [hg, localAlgebraCompletionLift_apply_toLocalAlgebraCompletion]
end
section
variable {p q : Seminorm 𝕜 A} (hp : p.IsSubmultiplicative) (hq : q.IsSubmultiplicative)
  (hpq : p ≤ q)
/-- Contractive `𝕜`-algebra linking map
`LocalAlgebraCompletion q hq →A[𝕜] LocalAlgebraCompletion p hp` induced by `p ≤ q`. -/
noncomputable def localAlgebraLinkingOfLe :
    LocalAlgebraCompletion q hq →A[𝕜] LocalAlgebraCompletion p hp :=
  localAlgebraCompletionLift q hq (toLocalAlgebraCompletion p hp) 1 fun x ↦ by
    rw [one_mul, norm_toLocalAlgebraCompletion]; exact hpq x

@[simp, grind =] theorem localAlgebraLinkingOfLe_apply_toLocalAlgebraCompletion (x : A) :
    localAlgebraLinkingOfLe hp hq hpq (toLocalAlgebraCompletion q hq x) =
      toLocalAlgebraCompletion p hp x :=
  localAlgebraCompletionLift_apply_toLocalAlgebraCompletion q hq _ 1 _ x

theorem norm_localAlgebraLinkingOfLe_apply_le (x : LocalAlgebraCompletion q hq) :
    ‖localAlgebraLinkingOfLe hp hq hpq x‖ ≤ ‖x‖ := by
  dsimp only [localAlgebraLinkingOfLe]; simpa only [one_mul] using
    norm_localAlgebraCompletionLift_apply_le q hq (toLocalAlgebraCompletion p hp) 1 _ x
end
end
end ArensMichael

/-! ### Arens–Michael algebras -/
/-- Joint continuity of multiplication from a generating family of submultiplicative seminorms. -/
theorem WithSeminorms.continuousMul_of_isSubmultiplicative {𝕜 A ι : Type*}
    [NontriviallyNormedField 𝕜] [Ring A] [Module 𝕜 A] [TopologicalSpace A]
    {p : SeminormFamily 𝕜 A ι} (hp : WithSeminorms p)
    (hsub : ∀ i, (p i).IsSubmultiplicative) : ContinuousMul A where
  continuous_mul := by
    have := hp.isTopologicalAddGroup; rw [continuous_iff_continuousAt]; rintro ⟨a, b⟩ U hU
    obtain ⟨s, r, hr, hsr⟩ := (hp.mem_nhds_iff (a * b) U).mp hU; let q := s.sup p
    have hq := Seminorm.isSubmultiplicative_finsetSup (p := p) (s := s) fun i _ ↦ hsub i
    have ha := apply_nonneg q a; have hb := apply_nonneg q b
    let δ : ℝ := min 1 (r / (3 * (q a + q b + 1)))
    have hδ : 0 < δ := lt_min one_pos (div_pos hr (by linarith))
    rw [nhds_prod_eq, Filter.mem_map]
    refine Filter.mem_of_superset (Filter.prod_mem_prod (hp.hasBasis_ball.mem_of_mem
      (i := (s, δ)) hδ) (hp.hasBasis_ball.mem_of_mem (i := (s, δ)) hδ))
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hsr ?_
    rw [Seminorm.mem_ball] at hx hy ⊢
    rw [show x * y - a * b = (x - a) * (y - b) + (x - a) * b + a * (y - b) by noncomm_ring]
    calc q ((x - a) * (y - b) + (x - a) * b + a * (y - b))
      _ ≤ q ((x - a) * (y - b)) + q ((x - a) * b) + q (a * (y - b)) :=
          (map_add_le_add q _ _).trans (by gcongr; exact map_add_le_add q _ _)
      _ ≤ q (x - a) * q (y - b) + q (x - a) * q b + q a * q (y - b) := by gcongr <;> exact hq _ _
      _ ≤ δ * 1 + δ * q b + q a * δ := by gcongr; exact (le_of_lt hy).trans (min_le_left _ _)
      _ = δ * (q a + q b + 1) := by ring
      _ ≤ (r / (3 * (q a + q b + 1))) * (q a + q b + 1) := by gcongr; exact min_le_right _ _
      _ = r / 3 := by field_simp
      _ < r := by linarith

/-- An **Arens–Michael algebra** over a nontrivially normed field `𝕜` is a complete, Hausdorff,
uniform topological `𝕜`-algebra generated by its continuous submultiplicative `𝕜`-seminorms. -/
@[mk_iff] class IsArensMichaelAlgebra (𝕜 A : Type*)
  [NontriviallyNormedField 𝕜] [Ring A]
    [Algebra 𝕜 A] [UniformSpace A] : Prop where
  isUniformAddGroup : IsUniformAddGroup A
  t2Space : T2Space A
  completeSpace : CompleteSpace A
  continuousMul : ContinuousMul A
  withSeminorms_submultiplicative : WithSeminorms
    (fun p : {p : Seminorm 𝕜 A // Continuous p ∧ p.IsSubmultiplicative} ↦ (p : Seminorm 𝕜 A))

namespace IsArensMichaelAlgebra
instance (priority := 100) toPolynormableSpace {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [UniformSpace A] [h : IsArensMichaelAlgebra 𝕜 A] :
    PolynormableSpace 𝕜 A := h.withSeminorms_submultiplicative.toPolynormableSpace
section
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A] [UniformSpace A]
theorem isTopologicalRing [h : IsArensMichaelAlgebra 𝕜 A] : IsTopologicalRing A :=
  have := h.isUniformAddGroup; have := h.continuousMul
  { continuous_add, continuous_mul, continuous_neg }

theorem continuousSMul [h : IsArensMichaelAlgebra 𝕜 A] : ContinuousSMul 𝕜 A :=
  h.withSeminorms_submultiplicative.continuousSMul

/-- Construct an `IsArensMichaelAlgebra` from a complete Hausdorff family of submultiplicative
seminorms. -/
theorem of_withSeminorms {ι : Type*} {p : SeminormFamily 𝕜 A ι} (hp : WithSeminorms p)
    (hsub : ∀ i, (p i).IsSubmultiplicative) [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] :
    IsArensMichaelAlgebra 𝕜 A where
  isUniformAddGroup := inferInstance; t2Space := inferInstance; completeSpace := inferInstance
  continuousMul := hp.continuousMul_of_isSubmultiplicative hsub
  withSeminorms_submultiplicative := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]; refine le_antisymm ?_ ?_
    · simp_rw [le_iInf_iff, ← Filter.tendsto_iff_comap]
      exact fun ⟨q, hqc, _⟩ ↦ hqc.tendsto' 0 0 (map_zero _)
    · rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf p).mp hp]; simp_rw [le_iInf_iff]
      exact fun i ↦ iInf_le (ι := {q : Seminorm 𝕜 A // Continuous q ∧ q.IsSubmultiplicative}) _
        ⟨p i, hp.continuous_seminorm i, hsub i⟩
end
theorem of_normed {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    [CompleteSpace A] : IsArensMichaelAlgebra 𝕜 A :=
  of_withSeminorms (norm_withSeminorms 𝕜 A) fun _ ↦ Seminorm.isSubmultiplicative_normSeminorm
end IsArensMichaelAlgebra

/-! ### Arens–Michael envelopes and Banach-algebra reduction -/
namespace ArensMichael
section
universe u₁ u₂ u₃ v
variable {𝕜 : Type u₁} {A : Type u₂} {Atilde : Type u₃} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [Ring Atilde] [Algebra 𝕜 Atilde]
  [UniformSpace Atilde]
/-- `IsEnvelope.{u₁, u₂, u₃, v} ω` asserts that `Atilde` is an Arens–Michael `𝕜`-algebra and
`(Atilde, ω)` satisfies the Arens–Michael envelope universal property for `B : Type v`. -/
@[expose] def IsEnvelope (ω : A →ₐ[𝕜] Atilde) : Prop :=
  IsArensMichaelAlgebra 𝕜 Atilde ∧ Continuous ω ∧
    ∀ (B : Type v) [Ring B] [Algebra 𝕜 B] [UniformSpace B] [IsArensMichaelAlgebra 𝕜 B]
      (f : A →ₐ[𝕜] B), Continuous f → ∃! g : Atilde →ₐ[𝕜] B, Continuous g ∧ g.comp ω = f

theorem isEnvelope_def (ω : A →ₐ[𝕜] Atilde) : IsEnvelope.{u₁, u₂, u₃, v} ω =
    (IsArensMichaelAlgebra 𝕜 Atilde ∧ Continuous ω ∧ ∀ (B : Type v) [Ring B] [Algebra 𝕜 B]
      [UniformSpace B] [IsArensMichaelAlgebra 𝕜 B] (f : A →ₐ[𝕜] B), Continuous f →
        ∃! g : Atilde →ₐ[𝕜] B, Continuous g ∧ g.comp ω = f) := rfl

@[simp, grind =] theorem isEnvelope_iff {ω : A →ₐ[𝕜] Atilde} : IsEnvelope.{u₁, u₂, u₃, v} ω ↔
    IsArensMichaelAlgebra 𝕜 Atilde ∧ Continuous ω ∧ ∀ (B : Type v) [Ring B] [Algebra 𝕜 B]
      [UniformSpace B] [IsArensMichaelAlgebra 𝕜 B] (f : A →ₐ[𝕜] B), Continuous f →
        ∃! g : Atilde →ₐ[𝕜] B, Continuous g ∧ g.comp ω = f := Iff.rfl
variable {ω : A →ₐ[𝕜] Atilde}
theorem IsEnvelope.isArensMichaelAlgebra (hω : IsEnvelope.{u₁, u₂, u₃, v} ω) :
    IsArensMichaelAlgebra 𝕜 Atilde := hω.1

theorem IsEnvelope.continuous (hω : IsEnvelope.{u₁, u₂, u₃, v} ω) : Continuous ω := hω.2.1
section
variable (hω : IsEnvelope.{u₁, u₂, u₃, v} ω) (B : Type v) [Ring B] [Algebra 𝕜 B]
  [UniformSpace B] [IsArensMichaelAlgebra 𝕜 B] (f : A →ₐ[𝕜] B) (hf : Continuous f)
/-- Extract the unique continuous `𝕜`-algebra extension `Atilde →A[𝕜] B` of `f : A →ₐ[𝕜] B`. -/
noncomputable def IsEnvelope.extend : Atilde →A[𝕜] B :=
  let ex := hω.2.2 B f hf; { toAlgHom := ex.choose, cont := ex.choose_spec.1.1 }

theorem IsEnvelope.extend_comp :
    (hω.extend B f hf : Atilde →ₐ[𝕜] B).comp ω = f := (hω.2.2 B f hf).choose_spec.1.2

@[simp, grind =] theorem IsEnvelope.extend_apply (a : A) :
    hω.extend B f hf (ω a) = f a := AlgHom.congr_fun (hω.extend_comp B f hf) a

theorem IsEnvelope.extend_unique {g : Atilde →A[𝕜] B}
    (hg : (g : Atilde →ₐ[𝕜] B).comp ω = f) : g = hω.extend B f hf :=
  ContinuousAlgHom.coe_inj.mp ((hω.2.2 B f hf).choose_spec.2 g ⟨g.continuous, hg⟩)
end
theorem IsEnvelope.algHom_ext (hω : IsEnvelope.{u₁, u₂, u₃, v} ω) {B : Type v} [Ring B]
    [Algebra 𝕜 B] [UniformSpace B] [IsArensMichaelAlgebra 𝕜 B] {g₁ g₂ : Atilde →A[𝕜] B}
    (h : (g₁ : Atilde →ₐ[𝕜] B).comp ω = (g₂ : Atilde →ₐ[𝕜] B).comp ω) : g₁ = g₂ :=
  let f := (g₂ : Atilde →ₐ[𝕜] B).comp ω; have hc := g₂.continuous.comp hω.continuous
  (hω.extend_unique B f hc h).trans (hω.extend_unique B f hc rfl).symm

/-- **Banach-algebra reduction (Helemskii)**: to verify `IsEnvelope.{u₁, u₂, u₃, v} ω`, it
suffices to check `IsArensMichaelAlgebra 𝕜 Atilde`, `Continuous ω`, and the universal property for
Banach `𝕜`-algebras `B : Type v`. -/
theorem IsEnvelope.of_banach [IsArensMichaelAlgebra 𝕜 Atilde] (hω_cont : Continuous ω)
    (hbanach : ∀ (B : Type v) [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
      (f : A →ₐ[𝕜] B), Continuous f → ∃! g : Atilde →ₐ[𝕜] B, Continuous g ∧ g.comp ω = f) :
    IsEnvelope.{u₁, u₂, u₃, v} ω := by
  refine ⟨inferInstance, hω_cont, fun B _ _ _ hB f hf ↦ ?_⟩
  have := hB.isUniformAddGroup; have := hB.t2Space; have := hB.completeSpace
  have hB_ws := hB.withSeminorms_submultiplicative
  let S_B := {q : Seminorm 𝕜 B // Continuous q ∧ q.IsSubmultiplicative}
  let πq (q : S_B) := toLocalAlgebraCompletion q.val q.property.2
  have hπq (q : S_B) : Continuous (πq q) :=
      continuous_toLocalAlgebraCompletion q.property.2 q.property.1
  have hloc (q : S_B) := hbanach _ ((πq q).comp f) ((hπq q).comp hf)
  let gq (q : S_B) := (hloc q).choose
  have hlink {q₁ q₂ : S_B} (hle : q₁.val ≤ q₂.val) (x : Atilde) :
      localAlgebraLinkingOfLe q₁.property.2 q₂.property.2 hle (gq q₂ x) = gq q₁ x :=
    let J := localAlgebraLinkingOfLe q₁.property.2 q₂.property.2 hle
    AlgHom.congr_fun ((hloc q₁).choose_spec.2 (J.toAlgHom.comp (gq q₂))
      ⟨J.continuous.comp (hloc q₂).choose_spec.1.1, AlgHom.ext fun a ↦ by
        change J (((gq q₂).comp ω) a) = ((πq q₁).comp f) a; rw [(hloc q₂).choose_spec.1.2]
        exact localAlgebraLinkingOfLe_apply_toLocalAlgebraCompletion _ _ hle (f a)⟩) x
  let U (x : Atilde) (p : S_B × {ε : ℝ // 0 < ε}) := {b | ‖πq p.1 b - gq p.1 x‖ < p.2.val}
  let ℱ (x : Atilde) := ⨅ p : S_B × {ε : ℝ // 0 < ε}, 𝓟 (U x p)
  have hbr (x : Atilde) {q₀ q' : S_B} (hle : q₀.val ≤ q'.val) {ε₀ ε' : ℝ} (hε : ε' ≤ ε₀)
      (h₀ : 0 < ε₀) (h' : 0 < ε') : 𝓟 (U x (q', ⟨ε', h'⟩)) ≤ 𝓟 (U x (q₀, ⟨ε₀, h₀⟩)) :=
    Filter.principal_mono.mpr fun b hb ↦ by
      change ‖πq q₀ b - gq q₀ x‖ < ε₀
      rw [show πq q₀ b - gq q₀ x =
          localAlgebraLinkingOfLe q₀.property.2 q'.property.2 hle (πq q' b - gq q' x)
        by rw [map_sub, hlink hle x, localAlgebraLinkingOfLe_apply_toLocalAlgebraCompletion]]
      exact (norm_localAlgebraLinkingOfLe_apply_le _ _ _ _).trans_lt (hb.trans_le hε)
  have : Nonempty (S_B × {ε : ℝ // 0 < ε}) :=
    ⟨⟨⟨0, continuous_const, Seminorm.isSubmultiplicative_zero⟩, ⟨1, one_pos⟩⟩⟩
  have hℱ_ne (x : Atilde) : (ℱ x).NeBot := Filter.iInf_neBot_of_directed'
    (fun ⟨q₁, ε₁, hε₁⟩ ⟨q₂, ε₂, hε₂⟩ ↦ ⟨⟨⟨q₁.val ⊔ q₂.val, q₁.property.1.sup q₂.property.1,
      Seminorm.isSubmultiplicative_sup q₁.property.2 q₂.property.2⟩, ⟨min ε₁ ε₂, lt_min hε₁ hε₂⟩⟩,
      hbr x le_sup_left (min_le_left _ _) hε₁ _, hbr x le_sup_right (min_le_right _ _) hε₂ _⟩)
    fun p ↦ Filter.principal_neBot_iff.mpr <| by
      obtain ⟨b, hb⟩ := (denseRange_toLocalAlgebraCompletion p.1.val p.1.property.2).mem_nhds
        (Metric.ball_mem_nhds (gq p.1 x) p.2.property)
      exact ⟨b, by simpa [U, Metric.mem_ball, dist_eq_norm] using hb⟩
  have hconv (x : Atilde) : ∃ y : B, ℱ x ≤ 𝓝 y := CompleteSpace.complete <| by
    rw [IsUniformAddGroup.cauchy_iff_tendsto]
    refine ⟨hℱ_ne x, (hB_ws.tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_⟩
    have hmem := Filter.mem_iInf_of_mem (f := fun p ↦ 𝓟 (U x p))
      (q, ⟨ε / 2, half_pos hε⟩) (Filter.mem_principal_self _)
    refine Filter.mem_of_superset (Filter.prod_mem_prod hmem hmem) fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_
    change q.val (u - v - 0) < ε
    rw [sub_zero, ← norm_toLocalAlgebraCompletion q.val q.property.2, show πq q (u - v) =
      (πq q u - gq q x) - (πq q v - gq q x) by rw [map_sub, sub_sub_sub_cancel_right]]
    exact (norm_sub_le _ _).trans_lt (add_halves ε ▸ add_lt_add hu hv)
  let gFun (x : Atilde) := (hconv x).choose
  have hgFun (x : Atilde) (q : S_B) : πq q (gFun x) = gq q x := have := hℱ_ne x
    tendsto_nhds_unique ((hπq q).continuousAt.tendsto.mono_left (hconv x).choose_spec)
      (Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.mem_of_superset (Filter.mem_iInf_of_mem
        (q, ⟨ε, hε⟩) (Filter.mem_principal_self _)) fun _ hb ↦ by
        simpa [U, dist_eq_norm] using hb)
  have hB_sep : ∀ {y₁ y₂ : B}, (∀ q : S_B, πq q y₁ = πq q y₂) → y₁ = y₂ := fun {y₁ y₂} h ↦ by
    by_contra hne; obtain ⟨q, hq⟩ := hB_ws.separating_of_T1 (y₁ - y₂) (sub_ne_zero.mpr hne)
    exact hq <| by
      rw [← norm_toLocalAlgebraCompletion q.val q.property.2, map_sub, h q, sub_self, norm_zero]
  let g : Atilde →ₐ[𝕜] B :=
    { toFun := gFun, map_one' := hB_sep fun q ↦ by simp [hgFun], map_zero' := hB_sep fun q ↦ by
        simp [hgFun]
      map_add' _ _ := hB_sep fun q ↦ by simp [hgFun]
      map_mul' _ _ := hB_sep fun q ↦ by simp [hgFun]
      commutes' _ := hB_sep fun q ↦ by simp [hgFun, AlgHom.commutes] }
  have hg_cont : Continuous g :=
    have := IsArensMichaelAlgebra.isUniformAddGroup (𝕜 := 𝕜) (A := Atilde)
    hB_ws.continuous_of_continuous_comp g.toLinearMap fun q ↦ by
      rw [show ((q.val.comp g.toLinearMap : Seminorm 𝕜 Atilde) : Atilde → ℝ) = fun x ↦ ‖gq q x‖ from
        funext fun x ↦ by
          change q.val (gFun x) =
              ‖gq q x‖; rw [← norm_toLocalAlgebraCompletion q.val q.property.2, hgFun]]
      exact (hloc q).choose_spec.1.1.norm
  refine ⟨g, ⟨hg_cont, AlgHom.ext fun a ↦ hB_sep fun q ↦ by
    change πq q (gFun (ω a)) = πq q (f a); rw [hgFun]
    exact AlgHom.congr_fun (hloc q).choose_spec.1.2 a⟩,
    fun g' ⟨hg'_cont, hg'_comp⟩ ↦ AlgHom.ext fun x ↦ hB_sep fun q ↦ ?_⟩
  have hq_eq : (πq q).comp g' = gq q :=
    (hloc q).choose_spec.2 _ ⟨(hπq q).comp hg'_cont, by rw [AlgHom.comp_assoc, hg'_comp]⟩
  change πq q (g' x) = πq q (gFun x); rw [hgFun, ← AlgHom.comp_apply (πq q) g' x, hq_eq]
end

section
universe u₁ u₂ u₃ v
variable {𝕜 : Type u₁} {A : Type u₂} {Atilde₁ : Type u₃} {Atilde₂ : Type v}
  [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A] [TopologicalSpace A]
  [Ring Atilde₁] [Algebra 𝕜 Atilde₁] [UniformSpace Atilde₁]
  [Ring Atilde₂] [Algebra 𝕜 Atilde₂] [UniformSpace Atilde₂]
  {ω₁ : A →ₐ[𝕜] Atilde₁} {ω₂ : A →ₐ[𝕜] Atilde₂}
  (h₁₁ : IsEnvelope.{u₁, u₂, u₃, u₃} ω₁) (h₁₂ : IsEnvelope.{u₁, u₂, u₃, v} ω₁)
  (h₂₂ : IsEnvelope.{u₁, u₂, v, v} ω₂) (h₂₁ : IsEnvelope.{u₁, u₂, v, u₃} ω₂)
/-- Canonical continuous `𝕜`-algebra isomorphism between any two Arens–Michael envelopes. -/
noncomputable def IsEnvelope.equiv : Atilde₁ ≃A[𝕜] Atilde₂ :=
  have := h₁₁.isArensMichaelAlgebra; have := h₂₂.isArensMichaelAlgebra
  let f₁₂ := h₁₂.extend Atilde₂ ω₂ h₂₂.continuous
  let f₂₁ := h₂₁.extend Atilde₁ ω₁ h₁₁.continuous
  { toAlgEquiv := AlgEquiv.ofAlgHom f₁₂ f₂₁
      (congrArg ContinuousAlgHom.toAlgHom (h₂₂.algHom_ext (g₁ := f₁₂.comp f₂₁)
        (g₂ := ContinuousAlgHom.id 𝕜 Atilde₂) (AlgHom.ext fun a ↦ by simp [f₁₂, f₂₁])))
      (congrArg ContinuousAlgHom.toAlgHom (h₁₁.algHom_ext (g₁ := f₂₁.comp f₁₂)
        (g₂ := ContinuousAlgHom.id 𝕜 Atilde₁) (AlgHom.ext fun a ↦ by simp [f₁₂, f₂₁])))
    continuous_toFun := f₁₂.continuous, continuous_invFun := f₂₁.continuous }

@[simp, grind =] theorem IsEnvelope.equiv_apply_comp (a : A) :
    IsEnvelope.equiv h₁₁ h₁₂ h₂₂ h₂₁ (ω₁ a) = ω₂ a :=
  have := h₂₂.isArensMichaelAlgebra; h₁₂.extend_apply Atilde₂ ω₂ h₂₂.continuous a

@[simp, grind =] theorem IsEnvelope.equiv_symm_apply_comp (a : A) :
    (IsEnvelope.equiv h₁₁ h₁₂ h₂₂ h₂₁).symm (ω₂ a) = ω₁ a :=
  have := h₁₁.isArensMichaelAlgebra; h₂₁.extend_apply Atilde₁ ω₁ h₁₁.continuous a

include h₁₁ h₁₂ h₂₂ h₂₁ in
/-- Uniqueness up to unique continuous `𝕜`-algebra isomorphism of the Arens–Michael envelope. -/
theorem IsEnvelope.unique :
    ∃! e : Atilde₁ ≃A[𝕜] Atilde₂, (e : Atilde₁ →ₐ[𝕜] Atilde₂).comp ω₁ = ω₂ := by
  have := h₂₂.isArensMichaelAlgebra
  refine ⟨IsEnvelope.equiv h₁₁ h₁₂ h₂₂ h₂₁, AlgHom.ext fun a ↦
    IsEnvelope.equiv_apply_comp h₁₁ h₁₂ h₂₂ h₂₁ a, fun e he ↦ ?_⟩
  ext x; exact DFunLike.congr_fun (h₁₂.extend_unique Atilde₂ ω₂ h₂₂.continuous he) x
end

/-! ### General construction of the Arens–Michael envelope -/
section
universe u₁ u₂ v
/-- Underlying algebra `A` equipped with the locally `m`-convex uniformity generated by all
continuous submultiplicative `𝕜`-seminorms on `A`. -/
@[ext] structure PreEnvelope (𝕜 : Type u₁) (A : Type u₂) [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] where
  /-- The underlying element of `A`. -/
  toAlgebra : A
namespace PreEnvelope
section
variable {𝕜 : Type u₁} {A : Type u₂} [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A]
instance instRing : Ring (PreEnvelope 𝕜 A) :=
  Equiv.ring (show PreEnvelope 𝕜 A ≃ A from ⟨toAlgebra, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

@[simp] private theorem mul_toAlg (x y : PreEnvelope 𝕜 A) : (x * y).toAlgebra =
    x.toAlgebra * y.toAlgebra := rfl

instance instAlgebra : Algebra 𝕜 (PreEnvelope 𝕜 A) where
  smul c x := ⟨c • x.toAlgebra⟩
  algebraMap :=
    { toFun c := ⟨algebraMap 𝕜 A c⟩, map_one' := congrArg mk (by simp)
      map_mul' _ _ := congrArg mk (by simp), map_zero' := congrArg mk (by simp)
      map_add' _ _ := congrArg mk (by simp) }
  commutes' c x := congrArg mk <| by dsimp; exact Algebra.commutes c x.toAlgebra
  smul_def' c x := congrArg mk <| by dsimp; exact Algebra.smul_def c x.toAlgebra

/-- Canonical `𝕜`-algebra isomorphism `PreEnvelope 𝕜 A →ₐ[𝕜] A`. -/
def ofAlgHom : PreEnvelope 𝕜 A →ₐ[𝕜] A where
  toFun := toAlgebra; map_one' := rfl; map_mul' _ _ := rfl
  map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
end
/-- Family of all continuous submultiplicative `𝕜`-seminorms viewed on `PreEnvelope 𝕜 A`. -/
def mConvexFamily (𝕜 : Type u₁) (A : Type u₂) [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A]
    [TopologicalSpace A] : SeminormFamily 𝕜 (PreEnvelope 𝕜 A)
    {p : Seminorm 𝕜 A // Continuous p ∧ p.IsSubmultiplicative} :=
  fun q ↦ q.val.comp (ofAlgHom (𝕜 := 𝕜) (A := A)).toLinearMap
section
variable {𝕜 : Type u₁} {A : Type u₂} [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A]
instance instUniformSpace : UniformSpace (PreEnvelope 𝕜 A) :=
  ⨅ q, (mConvexFamily 𝕜 A q).toSeminormedAddCommGroup.toUniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (PreEnvelope 𝕜 A) :=
  isUniformAddGroup_iInf fun _ ↦ inferInstance

theorem mConvexFamily_withSeminorms : WithSeminorms (mConvexFamily 𝕜 A) :=
  (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf (mConvexFamily 𝕜 A)).mpr rfl

theorem mConvexFamily_submultiplicative (q) : (mConvexFamily 𝕜 A q).IsSubmultiplicative :=
  Seminorm.isSubmultiplicative_comp_algHom q.property.2 ofAlgHom

instance instContinuousMul : ContinuousMul (PreEnvelope 𝕜 A) :=
  (mConvexFamily_withSeminorms (𝕜 := 𝕜) (A := A)).continuousMul_of_isSubmultiplicative
    mConvexFamily_submultiplicative

instance instIsTopologicalRing : IsTopologicalRing (PreEnvelope 𝕜 A) :=
  have := (mConvexFamily_withSeminorms (𝕜 := 𝕜) (A := A)).isTopologicalAddGroup
  { continuous_add, continuous_mul, continuous_neg }

instance instContinuousSMul : ContinuousSMul 𝕜 (PreEnvelope 𝕜 A) :=
  (mConvexFamily_withSeminorms (𝕜 := 𝕜) (A := A)).continuousSMul

instance instUniformContinuousConstSMul : UniformContinuousConstSMul 𝕜 (PreEnvelope 𝕜 A) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _
end
end PreEnvelope
/-- The universal **Arens–Michael envelope** of a topological `𝕜`-algebra `A`, constructed as the
separated uniform completion of `A` with respect to all continuous submultiplicative
`𝕜`-seminorms on `A`. -/
abbrev Envelope (𝕜 : Type u₁) (A : Type u₂) [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] : Type u₂ := Completion (PreEnvelope 𝕜 A)
section
variable {𝕜 : Type u₁} {A : Type u₂} [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A]
instance Envelope.instIsArensMichaelAlgebra : IsArensMichaelAlgebra 𝕜 (Envelope 𝕜 A) :=
  let ws := PreEnvelope.mConvexFamily_withSeminorms (𝕜 := 𝕜) (A := A)
  IsArensMichaelAlgebra.of_withSeminorms (WithSeminorms.completion ws) fun q ↦
    Seminorm.isSubmultiplicative_completion (ws.continuous_seminorm q)
      (PreEnvelope.mConvexFamily_submultiplicative q)

/-- Canonical `𝕜`-algebra homomorphism from `A` into its Arens–Michael envelope `Envelope 𝕜 A`. -/
noncomputable def toEnvelope : A →ₐ[𝕜] Envelope 𝕜 A where
  toFun a := ((PreEnvelope.mk a : PreEnvelope 𝕜 A) : Completion (PreEnvelope 𝕜 A))
  map_one' := Completion.coe_one _; map_mul' _ _ := Completion.coe_mul _ _
  map_zero' := Completion.coe_zero; map_add' _ _ := Completion.coe_add _ _; commutes' _ := rfl

theorem toEnvelope_def (a : A) : toEnvelope (𝕜 := 𝕜) (A := A) a =
    ((PreEnvelope.mk a : PreEnvelope 𝕜 A) : Completion (PreEnvelope 𝕜 A)) := by rfl

theorem denseRange_toEnvelope : DenseRange (toEnvelope (𝕜 := 𝕜) (A := A)) :=
  (Completion.denseRange_coe (α := PreEnvelope 𝕜 A)).comp
    (Function.Surjective.denseRange fun ⟨a⟩ ↦ ⟨a, rfl⟩) (Completion.continuous_coe _)

@[fun_prop] theorem continuous_toEnvelope [ContinuousSub A] :
    Continuous (toEnvelope (𝕜 := 𝕜) (A := A)) := by
  refine (Completion.continuous_coe (PreEnvelope 𝕜 A)).comp <|
    continuous_iff_continuousAt.mpr fun a U hU ↦ Filter.mem_map.mpr ?_
  obtain ⟨s, r, hr, hsr⟩ :=
    ((PreEnvelope.mConvexFamily_withSeminorms (𝕜 := 𝕜) (A := A)).mem_nhds_iff ⟨a⟩ U).mp hU
  refine Filter.mem_of_superset (s.eventually_all.mpr fun q _ ↦
    (q.property.1.comp (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (by
      change Set.Iio r ∈ 𝓝 (q.val (a - a)); rw [sub_self, map_zero]; exact Iio_mem_nhds hr))
    fun _ hx ↦ hsr (Seminorm.finset_sup_apply_lt hr fun q hq ↦ hx q hq)

/-- Universal property of `ArensMichael.Envelope 𝕜 A` for arbitrary target universe `v`. -/
theorem isEnvelope_toEnvelope [ContinuousSub A] :
    IsEnvelope.{u₁, u₂, u₂, v} (toEnvelope (𝕜 := 𝕜) (A := A)) := by
  refine IsEnvelope.of_banach continuous_toEnvelope fun B _ _ _ f hf ↦ ?_
  let q0 : {p : Seminorm 𝕜 A // Continuous p ∧ p.IsSubmultiplicative} :=
    ⟨(normSeminorm 𝕜 B).comp f.toLinearMap, continuous_norm.comp hf,
      Seminorm.isSubmultiplicative_comp_algHom Seminorm.isSubmultiplicative_normSeminorm f⟩
  let fPre : PreEnvelope 𝕜 A →ₐ[𝕜] B := f.comp PreEnvelope.ofAlgHom
  have hfPre : Continuous fPre :=
    (PreEnvelope.mConvexFamily_withSeminorms (𝕜 := 𝕜) (A := A)).continuous_normedSpace_rng
      B fPre.toLinearMap ⟨{q0}, 1, fun _ ↦ by simp [fPre, PreEnvelope.mConvexFamily, q0]⟩
  let gRing := Completion.extensionHom fPre.toRingHom hfPre
  let g : Envelope 𝕜 A →ₐ[𝕜] B :=
    { toRingHom := gRing, commutes' c := by
        change gRing (toEnvelope (algebraMap 𝕜 A c)) = algebraMap 𝕜 B c
        rw [toEnvelope_def, Completion.extensionHom_coe]; exact AlgHom.commutes fPre c }
  have hg_comp : g.comp toEnvelope = f := AlgHom.ext fun a ↦ by
    change gRing (toEnvelope a) = f a; rw [toEnvelope_def, Completion.extensionHom_coe]; rfl
  refine ⟨g, ⟨Completion.continuous_extension, hg_comp⟩, fun g' ⟨hg'_cont, hg'_comp⟩ ↦
    AlgHom.ext fun x ↦ denseRange_toEnvelope.induction_on x
      (isClosed_eq hg'_cont Completion.continuous_extension) fun a ↦ by
      rw [← AlgHom.comp_apply g' toEnvelope a, hg'_comp, ← AlgHom.comp_apply g toEnvelope a,
        hg_comp]⟩
end
end

/-! ### Character space bijection and trivial character modules -/
section
universe u₁ u₂ u₃
variable {𝕜 : Type u₁} {A : Type u₂} {Atilde : Type u₃} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Ring A] [Algebra 𝕜 A] [TopologicalSpace A]
  [Ring Atilde] [Algebra 𝕜 Atilde] [UniformSpace Atilde] {ω : A →ₐ[𝕜] Atilde}
/-- Restriction along `ω` identifies the continuous character space of any Arens–Michael envelope
`(Atilde, ω)` with `WeakDual.characterSpace 𝕜 A`. -/
noncomputable def characterSpaceEquiv (hω : IsEnvelope.{u₁, u₂, u₃, u₁} ω) :
    WeakDual.characterSpace 𝕜 Atilde ≃ WeakDual.characterSpace 𝕜 A where
  toFun ψ :=
    { val := StrongDual.toWeakDual
        ((WeakDual.CharacterSpace.toCLM ψ).comp ⟨ω.toLinearMap, hω.continuous⟩)
      property := by rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact
        ⟨by change ψ (ω 1) = 1; simp,
          fun x y ↦ by change ψ (ω (x * y)) = ψ (ω x) * ψ (ω y); simp⟩ }
  invFun φ := have := IsArensMichaelAlgebra.of_normed (𝕜 := 𝕜) (A := 𝕜)
    let g := hω.extend 𝕜 (WeakDual.CharacterSpace.toAlgHom φ) (map_continuous φ)
    { val := StrongDual.toWeakDual g.toContinuousLinearMap
      property := by
        rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨map_one g, map_mul g⟩ }
  left_inv ψ := by
    have := IsArensMichaelAlgebra.of_normed (𝕜 := 𝕜) (A := 𝕜); ext x
    let g : Atilde →A[𝕜] 𝕜 := ⟨WeakDual.CharacterSpace.toAlgHom ψ, map_continuous ψ⟩
    exact congrArg (fun k : Atilde →A[𝕜] 𝕜 ↦ k x) (hω.extend_unique 𝕜 _
      (g.continuous.comp hω.continuous) (g := g) (AlgHom.ext fun _ ↦ rfl)).symm
  right_inv φ := by
    have := IsArensMichaelAlgebra.of_normed (𝕜 := 𝕜) (A := 𝕜); ext a
    exact hω.extend_apply 𝕜 (WeakDual.CharacterSpace.toAlgHom φ) (map_continuous φ) a

@[simp, grind =] theorem characterSpaceEquiv_apply (hω : IsEnvelope.{u₁, u₂, u₃, u₁} ω)
    (ψ : WeakDual.characterSpace 𝕜 Atilde) (a : A) :
    characterSpaceEquiv hω ψ a = ψ (ω a) := by rfl

@[simp, grind =] theorem characterSpaceEquiv_symm_apply_comp
    (hω : IsEnvelope.{u₁, u₂, u₃, u₁} ω) (φ : WeakDual.characterSpace 𝕜 A) (a : A) :
    (characterSpaceEquiv hω).symm φ (ω a) = φ a :=
  have := IsArensMichaelAlgebra.of_normed (𝕜 := 𝕜) (A := 𝕜)
  hω.extend_apply 𝕜 (WeakDual.CharacterSpace.toAlgHom φ) (map_continuous φ) a
end

/-- The one-dimensional trivial character bimodule `𝕜(γ)` associated to `γ : A →ₐ[𝕜] 𝕜`. -/
@[ext] structure CharacterModule {𝕜 A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    (γ : A →ₐ[𝕜] 𝕜) where
  /-- The underlying scalar in `𝕜`. -/
  toVal : 𝕜
namespace CharacterModule
section
open MulOpposite
variable {𝕜 A : Type*} [NormedField 𝕜] [Ring A] [Algebra 𝕜 A] {γ : A →ₐ[𝕜] 𝕜}
instance instNormedAddCommGroup : NormedAddCommGroup (CharacterModule γ) where
  __ := Equiv.addCommGroup (show CharacterModule γ ≃ 𝕜 from ⟨toVal, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  norm x := ‖x.toVal‖
  toMetricSpace := MetricSpace.induced toVal (fun _ _ h ↦ CharacterModule.ext h) inferInstance
  dist_eq x y := dist_eq_norm_neg_add x.toVal y.toVal

private theorem norm_toVal (x : CharacterModule γ) : ‖x‖ = ‖x.toVal‖ := rfl

private theorem edist_toVal (x y : CharacterModule γ) : edist x y = edist x.toVal y.toVal := rfl

instance instNormedSpace : NormedSpace 𝕜 (CharacterModule γ) where
  smul c x := ⟨c * x.toVal⟩; one_smul x := congrArg mk (one_mul x.toVal)
  mul_smul _ _ x := congrArg mk (mul_assoc _ _ x.toVal); smul_zero c := congrArg mk (mul_zero c)
  zero_smul x := congrArg mk (zero_mul x.toVal); smul_add _ x y :=
      congrArg mk (mul_add _ x.toVal y.toVal)
  add_smul _ _ x := congrArg mk (add_mul _ _ x.toVal); norm_smul_le c x := (norm_mul c x.toVal).le

/-- Canonical continuous `𝕜`-linear equivalence `CharacterModule γ ≃L[𝕜] 𝕜`. -/
def equiv (γ : A →ₐ[𝕜] 𝕜) : CharacterModule γ ≃L[𝕜] 𝕜 where
  toFun := toVal; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := Isometry.continuous fun _ _ ↦ edist_toVal _ _
  continuous_invFun := Isometry.continuous fun _ _ ↦ edist_toVal _ _

@[simp, grind =] theorem equiv_apply (x : CharacterModule γ) : equiv γ x = x.toVal := by rfl

@[simp, grind =] theorem equiv_symm_apply (c : 𝕜) : (equiv γ).symm c = ⟨c⟩ := by rfl

/-- Canonical linear isometric equivalence `CharacterModule γ ≃ₗᵢ[𝕜] 𝕜`. -/
def linearIsometryEquiv (γ : A →ₐ[𝕜] 𝕜) : CharacterModule γ ≃ₗᵢ[𝕜] 𝕜 where
  toLinearEquiv := (equiv γ).toLinearEquiv
  norm_map' x := by change ‖equiv γ x‖ = ‖x‖; rw [equiv_apply, norm_toVal]

instance instCompleteSpace [CompleteSpace 𝕜] : CompleteSpace (CharacterModule γ) :=
  (linearIsometryEquiv γ).toIsometryEquiv.completeSpace

instance (priority := 100) instModuleLeft : Module A (CharacterModule γ) where
  smul a z := ⟨γ a * z.toVal⟩; smul_zero _ := congrArg mk (mul_zero _)
  one_smul z := congrArg mk ((congrArg (· * z.toVal) (map_one γ)).trans (one_mul z.toVal))
  mul_smul a b z := congrArg mk ((congrArg (· * z.toVal) (map_mul γ a b)).trans (mul_assoc _ _ _))
  smul_add a x y := congrArg mk (mul_add (γ a) x.toVal y.toVal)
  add_smul a b z := congrArg mk ((congrArg (· * z.toVal) (map_add γ a b)).trans (add_mul _ _ _))
  zero_smul z := congrArg mk ((congrArg (· * z.toVal) (map_zero γ)).trans (zero_mul z.toVal))

@[simp, grind =] theorem smul_def_toVal (a : A) (z : CharacterModule γ) :
    (a • z).toVal = γ a * z.toVal := by rfl

instance instIsScalarTowerLeft : IsScalarTower 𝕜 A (CharacterModule γ) where
  smul_assoc c a z :=
      congrArg mk (by change γ (c • a) * z.toVal = c * (γ a * z.toVal); simp [mul_assoc])

instance (priority := 100) instModuleOpposite : Module Aᵐᵒᵖ (CharacterModule γ) where
  smul a z := ⟨γ a.unop * z.toVal⟩; smul_zero _ := congrArg mk (mul_zero _)
  one_smul z := congrArg mk ((congrArg (· * z.toVal) (map_one γ)).trans (one_mul z.toVal))
  mul_smul a b z := congrArg mk ((congrArg (· * z.toVal) ((map_mul γ b.unop a.unop).trans
    (mul_comm _ _))).trans (mul_assoc _ _ _))
  smul_add a x y := congrArg mk (mul_add (γ a.unop) x.toVal y.toVal)
  add_smul a b z := congrArg mk ((congrArg (· * z.toVal) (map_add γ a.unop b.unop)).trans
    (add_mul _ _ _))
  zero_smul z := congrArg mk ((congrArg (· * z.toVal) (map_zero γ)).trans (zero_mul z.toVal))

@[simp, grind =] theorem op_smul_def_toVal (a : A) (z : CharacterModule γ) :
    (op a • z).toVal = γ a * z.toVal := by rfl

instance instIsScalarTowerOpposite : IsScalarTower 𝕜 Aᵐᵒᵖ (CharacterModule γ) where
  smul_assoc c a z :=
    congrArg mk (by change γ (c • a).unop * z.toVal = c * (γ a.unop * z.toVal); simp [mul_assoc])

theorem continuousSMul [TopologicalSpace A] (hγ : Continuous γ) :
    ContinuousSMul A (CharacterModule γ) :=
  ⟨(equiv γ).symm.continuous.comp
    ((hγ.comp continuous_fst).mul ((equiv γ).continuous.comp continuous_snd))⟩

theorem continuousSMul_op [TopologicalSpace A] (hγ : Continuous γ) :
    ContinuousSMul Aᵐᵒᵖ (CharacterModule γ) :=
  ⟨(equiv γ).symm.continuous.comp ((hγ.comp (continuous_unop.comp continuous_fst)).mul
    ((equiv γ).continuous.comp continuous_snd))⟩
end
instance instIsFrechetSpace {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [Ring A] [Algebra 𝕜 A] (γ : A →ₐ[𝕜] 𝕜) : IsFrechetSpace 𝕜 (CharacterModule γ) :=
  IsFrechetSpace.of_normed
end CharacterModule

/-! ### Nontrivial witnesses and separation checks -/
theorem isArensMichaelAlgebra_complex : Nontrivial ℂ ∧ IsArensMichaelAlgebra ℂ ℂ :=
  ⟨inferInstance, IsArensMichaelAlgebra.of_normed⟩

theorem exists_continuous_not_isSubmultiplicative_complex :
    ∃ p : Seminorm ℂ ℂ, Continuous p ∧ ¬ p.IsSubmultiplicative := by
  refine ⟨(2⁻¹ : ℝ≥0) • normSeminorm ℂ ℂ, (continuous_norm).const_smul (2⁻¹ : ℝ), fun hp ↦ ?_⟩
  have h1 := hp 1 1; simp at h1

theorem nonempty_characterSpace_envelope_polynomial_complex :
    let _ : TopologicalSpace (Polynomial ℂ) := ⊥
    Nonempty (WeakDual.characterSpace ℂ (Envelope ℂ (Polynomial ℂ))) := by
  let _ : TopologicalSpace (Polynomial ℂ) := ⊥
  have : DiscreteTopology (Polynomial ℂ) := ⟨rfl⟩
  have : ContinuousSub (Polynomial ℂ) := ⟨continuous_of_discreteTopology⟩
  let ev0 : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 0
  let ev0WD : WeakDual ℂ (Polynomial ℂ) :=
    StrongDual.toWeakDual { ev0.toLinearMap with cont := continuous_of_discreteTopology }
  refine ⟨(characterSpaceEquiv (isEnvelope_toEnvelope.{0, 0, 0})).symm ⟨ev0WD, ?_⟩⟩
  rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨map_one ev0, map_mul ev0⟩

theorem characterModule_witness : Nontrivial (CharacterModule (AlgHom.fst ℂ ℂ ℂ)) ∧
    IsFrechetSpace ℂ (CharacterModule (AlgHom.fst ℂ ℂ ℂ)) ∧
    ContinuousSMul (ℂ × ℂ) (CharacterModule (AlgHom.fst ℂ ℂ ℂ)) ∧
    ContinuousSMul (ℂ × ℂ)ᵐᵒᵖ (CharacterModule (AlgHom.fst ℂ ℂ ℂ)) :=
  ⟨⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg CharacterModule.toVal h)⟩⟩, inferInstance,
    CharacterModule.continuousSMul continuous_fst,
    CharacterModule.continuousSMul_op continuous_fst⟩
end ArensMichael
