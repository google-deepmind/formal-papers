module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneSerreTree
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import TauCeti.RingTheory.Invariant.ModuleDescent

import Mathlib.FieldTheory.Galois.Infinite

/-!
# Kambayashi's Theorem: Triviality of Forms of the Affine Plane

This module proves **Kambayashi's Theorem** (1975) in characteristic zero: every `K`-algebra `B`
whose base change `L ⊗[K] B` to an algebraic closure (or any finite Galois extension) `L` of `K`
is isomorphic over `L` to `MvPolynomial (Fin 2) L` is already isomorphic over `K` to
`MvPolynomial (Fin 2) K`.

## Strategy

1. **Finite Galois descent** (`nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_galois`):
   a `K`-form trivialized over a finite Galois extension `L/K` gives a 1-cocycle
   `c : Gal(L/K) → Aut_L(L[X_0, X_1])`, hence a finite subgroup of `Aut_L(L[X_0, X_1]) ⋊ Gal(L/K)`.
   By `isElliptic_of_pow_eq_one` and Serre's lemma (`TauCeti.GTree.IsEllipticSubgroup.of_fg`), it
   fixes a vertex in `bassSerreTree K L`. Replacing the trivialization conjugates the cocycle into
   either `affineSubgroup` (Case A) or `jonquieresSubgroup` (Case J). Applying Galois descent for
   modules (`TauCeti.MulSemiringAction.baseChangeInvariantsEquiv`) to a Galois-stable subspace of
   `L[X_0, X_1]` produces Galois-invariant coordinates, which descend via
   `TauCeti.MulSemiringAction.invariantsBaseChangeEquiv` to `B ≃ₐ[K] K[X_0, X_1]`.
2. **Algebraic closure descent** (`nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algClosed`,
   `nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algebraicClosure`): any trivialization over
   an algebraic, algebraically closed extension `L/K` involves only finitely many scalars in `L`,
   hence restricts to the finite normal closure `M ⊆ L` over `K`, where the finite Galois case
   applies.

## References

- T. Kambayashi, *On the absence of nontrivial separable forms of the affine plane*,
  J. Algebra **35** (1975), 449–456.
-/

open MvPolynomial MvPolynomial.PlaneAutomorphism TauCeti
open scoped TensorProduct Polynomial

namespace MvPolynomial.PlaneFormDescent

/-! ### 1. Finite Galois descent for `K`-forms of `K[X_0, X_1]` -/

universe uK uL uB

section FiniteGaloisDescent

variable {K : Type uK} {L : Type uL} {B : Type uB}
  [Field K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]

/-- Transported semilinear Galois action of `g : L ≃ₐ[K] L` on `L[X_0, X_1]` along a
trivialization `e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L`. -/
private noncomputable def transportedGal (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g : L ≃ₐ[K] L) : MvPolynomial (Fin 2) L ≃ₐ[K] MvPolynomial (Fin 2) L :=
  (e.symm.restrictScalars K).trans
    ((Algebra.TensorProduct.congr g (AlgEquiv.refl : B ≃ₐ[K] B)).trans (e.restrictScalars K))

private lemma congr_refl_tmul (g : L ≃ₐ[K] L) (a : L) (b : B) :
    Algebra.TensorProduct.congr g (AlgEquiv.refl : B ≃ₐ[K] B) (a ⊗ₜ[K] b) = (g a) ⊗ₜ[K] b :=
  rfl

private lemma transportedGal_C (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g : L ≃ₐ[K] L) (a : L) :
    transportedGal e g (C a) = C (g a) := by
  change e (Algebra.TensorProduct.congr g AlgEquiv.refl (e.symm (algebraMap L _ a))) =
    algebraMap L _ (g a)
  rw [e.symm.commutes]
  change e (Algebra.TensorProduct.congr g AlgEquiv.refl (a ⊗ₜ[K] (1 : B))) = _
  rw [congr_refl_tmul]
  exact e.commutes (g a)

private lemma transportedGal_one (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (p : MvPolynomial (Fin 2) L) :
    transportedGal e 1 p = p := by
  change e (Algebra.TensorProduct.congr (1 : L ≃ₐ[K] L) AlgEquiv.refl (e.symm p)) = p
  have h1 : ∀ z : L ⊗[K] B,
      Algebra.TensorProduct.congr (1 : L ≃ₐ[K] L) (AlgEquiv.refl : B ≃ₐ[K] B) z = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact congr_refl_tmul (1 : L ≃ₐ[K] L) a b
    | add x y hx hy => rw [map_add, hx, hy]
  rw [h1, AlgEquiv.apply_symm_apply]

private lemma transportedGal_mul (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g h : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L) :
    transportedGal e (g * h) p = transportedGal e g (transportedGal e h p) := by
  change e (Algebra.TensorProduct.congr (g * h) AlgEquiv.refl (e.symm p)) =
    e (Algebra.TensorProduct.congr g AlgEquiv.refl
      (e.symm (e (Algebra.TensorProduct.congr h AlgEquiv.refl (e.symm p)))))
  rw [AlgEquiv.symm_apply_apply]
  congr 1
  have hcomp : ∀ z : L ⊗[K] B,
      Algebra.TensorProduct.congr (g * h) (AlgEquiv.refl : B ≃ₐ[K] B) z =
        Algebra.TensorProduct.congr g AlgEquiv.refl
          (Algebra.TensorProduct.congr h AlgEquiv.refl z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  exact hcomp (e.symm p)

private lemma transportedGal_smul (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g : L ≃ₐ[K] L) (a : L) (p : MvPolynomial (Fin 2) L) :
    transportedGal e g (a • p) = (g a) • transportedGal e g p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, algebraMap_eq, transportedGal_C]

/-- The `1`-cocycle `c(g) = ψ_g ∘ (coeffMap g)⁻¹ ∈ Aut_L(L[X_0, X_1])` attached to `e`. -/
private noncomputable def formCocycle (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g : L ≃ₐ[K] L) : PlaneAut L :=
  AlgEquiv.ofCommutes ((coeffMap g).symm.trans (transportedGal e g).toRingEquiv) fun a ↦ by
    change transportedGal e g ((coeffMap g).symm (C a)) = C a
    rw [coeffMap_symm_C, transportedGal_C, AlgEquiv.apply_symm_apply]

private lemma formCocycle_apply (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L) :
    formCocycle e g p = transportedGal e g ((coeffMap g).symm p) :=
  rfl

private lemma formCocycle_X (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g : L ≃ₐ[K] L) (i : Fin 2) :
    formCocycle e g (X i) = transportedGal e g (X i) := by
  rw [formCocycle_apply, coeffMap_symm_X]

private lemma formCocycle_mul (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (g h : L ≃ₐ[K] L) :
    formCocycle e (g * h) = formCocycle e g * conjByGal g (formCocycle e h) := by
  apply AlgEquiv.ext; intro p
  change transportedGal e (g * h) ((coeffMap (g * h)).symm p) =
    transportedGal e g ((coeffMap g).symm (coeffMap g
      (transportedGal e h ((coeffMap h).symm ((coeffMap g).symm p)))))
  rw [RingEquiv.symm_apply_apply, coeffMap_symm_mul, transportedGal_mul]

private lemma formCocycle_trans (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (τ : PlaneAut L) (g : L ≃ₐ[K] L) :
    formCocycle (e.trans τ.symm) g = τ⁻¹ * formCocycle e g * conjByGal g τ := by
  apply AlgEquiv.ext; intro p
  change τ.symm (transportedGal e g (τ ((coeffMap g).symm p))) =
    τ.symm (transportedGal e g ((coeffMap g).symm (coeffMap g (τ ((coeffMap g).symm p)))))
  rw [RingEquiv.symm_apply_apply]

/-- The section `g ↦ (formCocycle e g, g)` from `Gal(L/K)` into `Aut_L(L[X_0, X_1]) ⋊ Gal(L/K)`. -/
private noncomputable def cocycleHom (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L) :
    (L ≃ₐ[K] L) →* PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L) where
  toFun g := ⟨formCocycle e g, g⟩
  map_one' := by
    ext : 1
    · apply AlgEquiv.ext; intro p
      change transportedGal e 1 ((coeffMap (1 : L ≃ₐ[K] L)).symm p) = p
      have h1 : (coeffMap (1 : L ≃ₐ[K] L)).symm p = p := by
        apply (coeffMap (1 : L ≃ₐ[K] L)).injective
        rw [RingEquiv.apply_symm_apply, coeffMap_one]
      rw [h1, transportedGal_one]
    · rfl
  map_mul' g h := by
    ext : 1
    · exact formCocycle_mul e g h
    · rfl

/-- Over a field extension `K → L`, a `K`-linear map `φ : M →ₗ[K] N` whose base change
`L ⊗_K φ` is bijective is itself bijective. -/
private lemma bijective_of_lTensor_bijective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] {φ : M →ₗ[K] N} (hφ : Function.Bijective (φ.lTensor L)) :
    Function.Bijective φ := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap K L) (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have hr1 : r 1 = 1 := by
    have := LinearMap.congr_fun hr (1 : K)
    simpa using this
  let retM : L ⊗[K] M →ₗ[K] M := (TensorProduct.lid K M).toLinearMap ∘ₗ r.rTensor M
  let retN : L ⊗[K] N →ₗ[K] N := (TensorProduct.lid K N).toLinearMap ∘ₗ r.rTensor N
  have hretM : ∀ m : M, retM (1 ⊗ₜ[K] m) = m := fun m ↦ by simp [retM, hr1]
  have hretN : ∀ n : N, retN (1 ⊗ₜ[K] n) = n := fun n ↦ by simp [retN, hr1]
  have hcomm : ∀ z : L ⊗[K] M, retN (φ.lTensor L z) = φ (retM z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m => simp [retM, retN]
    | add x y hx hy => simp [hx, hy]
  refine ⟨fun m₁ m₂ h ↦ ?_, fun n ↦ ?_⟩
  · have ht : φ.lTensor L (1 ⊗ₜ[K] m₁) = φ.lTensor L (1 ⊗ₜ[K] m₂) := by simp [h]
    have heq := hφ.1 ht
    calc m₁ = retM (1 ⊗ₜ[K] m₁) := (hretM m₁).symm
      _ = retM (1 ⊗ₜ[K] m₂) := by rw [heq]
      _ = m₂ := hretM m₂
  · obtain ⟨z, hz⟩ := hφ.2 (1 ⊗ₜ[K] n)
    refine ⟨retM z, ?_⟩
    rw [← hcomm z, hz, hretN]

/-- For a finite Galois extension `L/K`, the invariant field of `Gal(L/K)` on `L` is `K`. -/
private lemma gal_isInvariant [FiniteDimensional K L] [IsGalois K L] :
    Algebra.IsInvariant K L (L ≃ₐ[K] L) :=
  ⟨fun x hx ↦ (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hx⟩

/-- For a finite Galois extension `L/K`, the action of `Gal(L/K)` on `L` is free. -/
private lemma gal_free_ideal (g : L ≃ₐ[K] L)
    (hg : g ≠ 1) : Ideal.span (Set.range fun b : L ↦ g • b - b) = ⊤ := by
  have hex : ∃ b : L, g b ≠ b := by
    by_contra hall
    push Not at hall
    exact hg (AlgEquiv.ext hall)
  obtain ⟨b, hb⟩ := hex
  have hne : g • b - b ≠ 0 := sub_ne_zero.mpr hb
  rw [Ideal.eq_top_iff_one]
  have hmem : g • b - b ∈ Ideal.span (Set.range fun a : L ↦ g • a - a) :=
    Ideal.subset_span ⟨b, rfl⟩
  have h1 : (g • b - b)⁻¹ * (g • b - b) = 1 := inv_mul_cancel₀ hne
  rw [← h1]
  exact Ideal.mul_mem_left _ _ hmem

/-- Wrapper equipping a `transportedGal e`-stable `L`-submodule `V` of `L[X_0, X_1]` with
its semilinear `Gal(L/K)`-action for `TauCeti.MulSemiringAction.baseChangeInvariantsEquiv`. -/
private structure StableSubmod (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (V : Submodule L (MvPolynomial (Fin 2) L))
    (hV : ∀ (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L),
      p ∈ V → transportedGal e g p ∈ V) where
  val : MvPolynomial (Fin 2) L
  mem : val ∈ V

section StableSubmodInstances

variable {e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L}
  {V : Submodule L (MvPolynomial (Fin 2) L)}
  {hV : ∀ (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L), p ∈ V → transportedGal e g p ∈ V}

private lemma stableSubmod_ext {x y : StableSubmod e V hV} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance : Zero (StableSubmod e V hV) := ⟨⟨0, V.zero_mem⟩⟩

private noncomputable instance : Add (StableSubmod e V hV) :=
  ⟨fun x y ↦ ⟨x.val + y.val, V.add_mem x.mem y.mem⟩⟩

private noncomputable instance : Neg (StableSubmod e V hV) := ⟨fun x ↦ ⟨-x.val, V.neg_mem x.mem⟩⟩

private noncomputable instance : Sub (StableSubmod e V hV) :=
  ⟨fun x y ↦ ⟨x.val - y.val, V.sub_mem x.mem y.mem⟩⟩

private noncomputable instance : SMul ℕ (StableSubmod e V hV) :=
  ⟨fun n x ↦ ⟨n • x.val, V.nsmul_mem x.mem n⟩⟩

private noncomputable instance : SMul ℤ (StableSubmod e V hV) :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [← Int.cast_smul_eq_zsmul L]; exact V.smul_mem (n : L) x.mem⟩⟩

private noncomputable instance : SMul L (StableSubmod e V hV) :=
  ⟨fun a x ↦ ⟨a • x.val, V.smul_mem a x.mem⟩⟩

private noncomputable instance : SMul K (StableSubmod e V hV) :=
  ⟨fun a x ↦ ⟨a • x.val, by
    simpa only [algebraMap_smul] using V.smul_mem (algebraMap K L a) x.mem⟩⟩

private noncomputable instance : AddCommGroup (StableSubmod e V hV) :=
  Function.Injective.addCommGroup StableSubmod.val (fun _ _ h ↦ stableSubmod_ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance : Module L (StableSubmod e V hV) :=
  Function.Injective.module L
    { toFun := StableSubmod.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ stableSubmod_ext h) (fun _ _ ↦ rfl)

private noncomputable instance : Module K (StableSubmod e V hV) :=
  Function.Injective.module K
    { toFun := StableSubmod.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ stableSubmod_ext h) (fun _ _ ↦ rfl)

private instance : IsScalarTower K L (StableSubmod e V hV) where
  smul_assoc a b x := stableSubmod_ext (smul_assoc a b x.val)

private noncomputable instance : DistribMulAction (L ≃ₐ[K] L) (StableSubmod e V hV) where
  smul g x := ⟨transportedGal e g x.val, hV g x.val x.mem⟩
  one_smul x := stableSubmod_ext (transportedGal_one e x.val)
  mul_smul g h x := stableSubmod_ext (transportedGal_mul e g h x.val)
  smul_zero g := stableSubmod_ext (map_zero (transportedGal e g))
  smul_add g x y := stableSubmod_ext (map_add (transportedGal e g) x.val y.val)

private instance : SMulDistribClass (L ≃ₐ[K] L) L (StableSubmod e V hV) where
  smul_distrib_smul g a x := stableSubmod_ext (transportedGal_smul e g a x.val)

private instance : SMulCommClass (L ≃ₐ[K] L) K (StableSubmod e V hV) where
  smul_comm g a x := stableSubmod_ext (by
    change transportedGal e g (a • x.val) = a • transportedGal e g x.val
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, (transportedGal e g).commutes])

end StableSubmodInstances

/-- **Galois descent on a stable subspace**: if an `L`-linear map `φ : L[X_0, X_1] →ₗ[L] M` does
not vanish on a `transportedGal e`-stable `L`-submodule `V`, then there exists a
`transportedGal e`-fixed element `p ∈ V` with `φ p ≠ 0`. -/
private lemma exists_fixed_mem_ne_zero [FiniteDimensional K L] [IsGalois K L]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (V : Submodule L (MvPolynomial (Fin 2) L))
    (hV : ∀ (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L), p ∈ V → transportedGal e g p ∈ V)
    {M : Type*} [AddCommGroup M] [Module L M] (φ : MvPolynomial (Fin 2) L →ₗ[L] M)
    {p₀ : MvPolynomial (Fin 2) L} (hp₀ : p₀ ∈ V) (hφ : φ p₀ ≠ 0) :
    ∃ p ∈ V, (∀ g : L ≃ₐ[K] L, transportedGal e g p = p) ∧ φ p ≠ 0 := by
  have : Algebra.IsInvariant K L (L ≃ₐ[K] L) := gal_isInvariant
  let eqv := TauCeti.MulSemiringAction.baseChangeInvariantsEquiv K L (L ≃ₐ[K] L)
    (StableSubmod e V hV) (gal_free_ideal (K := K) (L := L))
  by_contra hno
  push Not at hno
  have hzero : ∀ z : L ⊗[K]
      (Representation.ofDistribMulAction K (L ≃ₐ[K] L) (StableSubmod e V hV)).invariants,
      φ (eqv z).val = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a w =>
      have heq : (eqv (a ⊗ₜ[K] w)).val = a • (w : StableSubmod e V hV).val := by
        rw [TauCeti.MulSemiringAction.baseChangeInvariantsEquiv_tmul]
        rfl
      have hfix : ∀ g : L ≃ₐ[K] L,
          transportedGal e g (w : StableSubmod e V hV).val = (w : StableSubmod e V hV).val :=
        fun g ↦ congrArg StableSubmod.val (w.property g)
      rw [heq, map_smul, hno _ (w : StableSubmod e V hV).mem hfix, smul_zero]
    | add x y hx hy =>
      have hadd : (eqv (x + y)).val = (eqv x).val + (eqv y).val := by
        rw [map_add]; rfl
      rw [hadd, map_add, hx, hy, add_zero]
  have hp₀_eq : (eqv (eqv.symm ⟨p₀, hp₀⟩)).val = p₀ :=
    congrArg StableSubmod.val (eqv.apply_symm_apply ⟨p₀, hp₀⟩)
  exact hφ (hp₀_eq ▸ hzero (eqv.symm ⟨p₀, hp₀⟩))

/-- Given an automorphism `σ : PlaneAut L` whose coordinate images `σ (X 0)` and `σ (X 1)` are
fixed by `transportedGal e`, descend to an isomorphism `B ≃ₐ[K] MvPolynomial (Fin 2) K`. -/
private lemma nonempty_algEquiv_of_fixed_aut [CharZero K] [FiniteDimensional K L] [IsGalois K L]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L) (σ : PlaneAut L)
    (h0 : ∀ g : L ≃ₐ[K] L, transportedGal e g (σ (X 0)) = σ (X 0))
    (h1 : ∀ g : L ≃ₐ[K] L, transportedGal e g (σ (X 1)) = σ (X 1)) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) := by
  have : Algebra.IsInvariant K L (L ≃ₐ[K] L) := gal_isInvariant
  have : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  have hcard_ne : (Fintype.card (L ≃ₐ[K] L) : L) ≠ 0 := by
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ∃ c : L, ∑ g : L ≃ₐ[K] L, g • c = 1 := by
    let c₀ : L := algebraMap K L ((Fintype.card (L ≃ₐ[K] L) : K)⁻¹)
    refine ⟨c₀, ?_⟩
    have hfix : ∀ g : L ≃ₐ[K] L, g • c₀ = c₀ := fun g ↦ g.commutes _
    calc ∑ g : L ≃ₐ[K] L, g • c₀ = ∑ _ : L ≃ₐ[K] L, c₀ := Finset.sum_congr rfl fun g _ ↦ hfix g
      _ = (Fintype.card (L ≃ₐ[K] L) : L) * c₀ := by simp [Finset.sum_const]
      _ = (Fintype.card (L ≃ₐ[K] L) : L) * (Fintype.card (L ≃ₐ[K] L) : L)⁻¹ := by
          simp [c₀, map_inv₀, map_natCast]
      _ = 1 := mul_inv_cancel₀ hcard_ne
  let invEqv := TauCeti.MulSemiringAction.invariantsBaseChangeEquiv K L (L ≃ₐ[K] L) B hc
  have pull_back : ∀ u : MvPolynomial (Fin 2) L,
      (∀ g : L ≃ₐ[K] L, transportedGal e g u = u) → ∃ b : B, e (1 ⊗ₜ[K] b) = u := by
    intro u hu
    have hmem : e.symm u ∈ (Representation.ofDistribMulAction K (L ≃ₐ[K] L)
        (L ⊗[K] B)).invariants := by
      rw [Representation.mem_invariants]
      intro g
      change g • e.symm u = e.symm u
      have hsmul : g • e.symm u = Algebra.TensorProduct.congr g AlgEquiv.refl (e.symm u) := by
        induction e.symm u using TensorProduct.inductionOn with
        | tmul a b =>
          rw [TensorProduct.smul_tmul', congr_refl_tmul]
          rfl
        | add x y hx hy => simp [smul_add, map_add, hx, hy]
      rw [hsmul]
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact hu g
    refine ⟨invEqv.symm ⟨e.symm u, hmem⟩, ?_⟩
    have htmul : (1 : L) ⊗ₜ[K] (invEqv.symm ⟨e.symm u, hmem⟩) = e.symm u := by
      rw [← TauCeti.MulSemiringAction.coe_invariantsBaseChangeEquiv_apply hc]
      exact congrArg Subtype.val (invEqv.apply_symm_apply ⟨e.symm u, hmem⟩)
    rw [htmul, AlgEquiv.apply_symm_apply]
  obtain ⟨b₀, hb₀⟩ := pull_back (σ (X 0)) h0
  obtain ⟨b₁, hb₁⟩ := pull_back (σ (X 1)) h1
  let φ : MvPolynomial (Fin 2) K →ₐ[K] B := MvPolynomial.aeval ![b₀, b₁]
  let baseEqv : L ⊗[K] MvPolynomial (Fin 2) K ≃ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.algebraTensorAlgEquiv K L
  have hcomp : ∀ z : L ⊗[K] MvPolynomial (Fin 2) K,
      e (φ.toLinearMap.lTensor L z) = σ (baseEqv z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a p =>
      have h1 : φ.toLinearMap.lTensor L (a ⊗ₜ[K] p) = a ⊗ₜ[K] φ p := rfl
      rw [h1]
      have hmul : a ⊗ₜ[K] φ p = a • ((1 : L) ⊗ₜ[K] φ p) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hmul' : baseEqv (a ⊗ₜ[K] p) = a • baseEqv (1 ⊗ₜ[K] p) := by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hmul, map_smul, hmul', map_smul]
      congr 1
      let lhs : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) L :=
        ((e.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight).comp φ
      let rhs : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) L :=
        ((σ.toAlgHom.restrictScalars K).comp (baseEqv.toAlgHom.restrictScalars K)).comp
          Algebra.TensorProduct.includeRight
      change lhs p = rhs p
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
      fin_cases i
      · change e (1 ⊗ₜ[K] φ (X 0)) = σ (baseEqv (1 ⊗ₜ[K] X 0))
        have hφ0 : φ (X 0) = b₀ := by simp [φ]
        rw [hφ0, hb₀]
        simp only [baseEqv, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
      · change e (1 ⊗ₜ[K] φ (X 1)) = σ (baseEqv (1 ⊗ₜ[K] X 1))
        have hφ1 : φ (X 1) = b₁ := by simp [φ]
        rw [hφ1, hb₁]
        simp only [baseEqv, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
  have hbij_L : Function.Bijective (φ.toLinearMap.lTensor L) := by
    have hfun : (⇑e ∘ ⇑(φ.toLinearMap.lTensor L)) = (⇑σ ∘ ⇑baseEqv) := funext hcomp
    have hbijs : Function.Bijective (⇑e ∘ ⇑(φ.toLinearMap.lTensor L)) := by
      rw [hfun]
      exact σ.bijective.comp baseEqv.bijective
    exact (Function.Bijective.of_comp_iff' e.bijective _).mp hbijs
  have hbij : Function.Bijective φ := bijective_of_lTensor_bijective hbij_L
  exact ⟨(AlgEquiv.ofBijective φ hbij).symm⟩

/-- **Case A**: if `formCocycle e g ∈ affineSubgroup (Fin 2) L` for all `g : L ≃ₐ[K] L`, then
`B ≃ₐ[K] MvPolynomial (Fin 2) K`. -/
private lemma descent_of_affine_cocycle [CharZero K] [FiniteDimensional K L] [IsGalois K L]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (hA : ∀ g : L ≃ₐ[K] L, formCocycle e g ∈ affineSubgroup (Fin 2) L) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) := by
  let V : Submodule L (MvPolynomial (Fin 2) L) :=
    Submodule.span L ({1, X (0 : Fin 2), X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) L))
  have h1_mem : (1 : MvPolynomial (Fin 2) L) ∈ V := Submodule.subset_span (by simp)
  have hX0_mem : (X (0 : Fin 2) : MvPolynomial (Fin 2) L) ∈ V := Submodule.subset_span (by simp)
  have hX1_mem : (X (1 : Fin 2) : MvPolynomial (Fin 2) L) ∈ V := Submodule.subset_span (by simp)
  have hlin_mem : ∀ p : MvPolynomial (Fin 2) L, p.totalDegree ≤ 1 → p ∈ V := by
    intro p hp
    rw [eq_linear_of_totalDegree_le_one hp]
    refine V.add_mem (V.add_mem ?_ ?_) ?_
    · rw [← algebraMap_eq, ← Algebra.smul_def]; exact V.smul_mem _ hX0_mem
    · rw [← algebraMap_eq, ← Algebra.smul_def]; exact V.smul_mem _ hX1_mem
    · have : C (p.coeff 0) = (p.coeff 0) • (1 : MvPolynomial (Fin 2) L) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this]; exact V.smul_mem _ h1_mem
  have hmem_deg : ∀ p ∈ V, p.totalDegree ≤ 1 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp [totalDegree_X]
      · simp [totalDegree_X]
    · simp
    · intro x y _ _ hx hy
      exact le_trans (totalDegree_add x y) (max_le hx hy)
    · intro a x _ hx
      rw [Algebra.smul_def]
      exact le_trans (totalDegree_mul _ _)
        (by rw [algebraMap_eq, totalDegree_C, zero_add]; exact hx)
  have hV_stable : ∀ (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L),
      p ∈ V → transportedGal e g p ∈ V := by
    intro g p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · rw [map_one]; exact h1_mem
      · rw [← formCocycle_X e g 0]
        exact hlin_mem _ ((mem_affineSubgroup_iff_totalDegree_le_one _).mp (hA g)).1
      · rw [← formCocycle_X e g 1]
        exact hlin_mem _ ((mem_affineSubgroup_iff_totalDegree_le_one _).mp (hA g)).2
    · rw [map_zero]; exact V.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact V.add_mem hx hy
    · intro a x _ hx; rw [transportedGal_smul]; exact V.smul_mem _ hx
  let φ : MvPolynomial (Fin 2) L →ₗ[L] L × L :=
    (lcoeff L (Finsupp.single (0 : Fin 2) 1)).prod (lcoeff L (Finsupp.single (1 : Fin 2) 1))
  have hφX0 : φ (X 0) ≠ 0 := by
    intro h
    have h0 : (φ (X 0)).1 = 0 := by rw [h]; rfl
    simp [φ, coeff_X] at h0
  obtain ⟨u, huV, hufix, huφ⟩ := exists_fixed_mem_ne_zero e V hV_stable φ hX0_mem hφX0
  set a₀₀ : L := u.coeff (Finsupp.single 0 1)
  set a₀₁ : L := u.coeff (Finsupp.single 1 1)
  set c₀ : L := u.coeff 0
  have ha0_ne : a₀₀ ≠ 0 ∨ a₀₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact huφ (Prod.ext h.1 h.2)
  let ψ : MvPolynomial (Fin 2) L →ₗ[L] L :=
    a₀₀ • lcoeff L (Finsupp.single (1 : Fin 2) 1) -
      a₀₁ • lcoeff L (Finsupp.single (0 : Fin 2) 1)
  have h01_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have := Finsupp.ext_iff.mp h 0
    simp at this
  have hex_nz : ∃ p₀ ∈ V, ψ p₀ ≠ 0 := by
    rcases ha0_ne with h00 | h01
    · exact ⟨X 1, hX1_mem, by simp [ψ, coeff_X, h01_ne, h00]⟩
    · exact ⟨X 0, hX0_mem, by simp [ψ, coeff_X, h01_ne.symm, h01]⟩
  obtain ⟨p₀, hp₀V, hp₀nz⟩ := hex_nz
  obtain ⟨v, hvV, hvfix, hvψ⟩ := exists_fixed_mem_ne_zero e V hV_stable ψ hp₀V hp₀nz
  set a₁₀ : L := v.coeff (Finsupp.single 0 1)
  set a₁₁ : L := v.coeff (Finsupp.single 1 1)
  set c₁ : L := v.coeff 0
  have hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0 := hvψ
  let σ : PlaneAut L := mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet
  have hσ0 : σ (X 0) = u := by
    rw [mkAffineAut_X_zero]
    exact (eq_linear_of_totalDegree_le_one (hmem_deg u huV)).symm
  have hσ1 : σ (X 1) = v := by
    rw [mkAffineAut_X_one]
    exact (eq_linear_of_totalDegree_le_one (hmem_deg v hvV)).symm
  exact nonempty_algEquiv_of_fixed_aut e σ (by rw [hσ0]; exact hufix) (by rw [hσ1]; exact hvfix)

/-- Explicit Jonquières automorphism sending `X 0 ↦ C a * X 0 + aeval (X 1) Q` and
`X 1 ↦ C b * X 1 + C d`. -/
private noncomputable def mkJonquieresAut (a b : L) (ha : a ≠ 0)
    (hb : b ≠ 0) (d : L) (Q : L[X]) : PlaneAut L :=
  let yinv : MvPolynomial (Fin 2) L := C b⁻¹ * (X 1 - C d)
  let xinv : MvPolynomial (Fin 2) L := C a⁻¹ * (X 0 - Polynomial.aeval yinv Q)
  let f : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![C a * X 0 + Polynomial.aeval (X 1) Q, C b * X 1 + C d]
  let g : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![xinv, yinv]
  AlgEquiv.ofAlgHom f g
    (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.comp_apply, AlgHom.id_apply, g, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, xinv, map_mul, map_sub]
        have hf0 : f (X 0) = C a * X 0 + Polynomial.aeval (X 1) Q := by
          simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        have hQ : f (Polynomial.aeval yinv Q) = Polynomial.aeval (X 1) Q := by
          rw [← Polynomial.aeval_algHom_apply]
          congr 1
          simp only [yinv, map_mul, map_sub, f, MvPolynomial.aeval_C, algebraMap_eq,
            MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul]
        have hfC : f (C a⁻¹) = C a⁻¹ := by
          rw [← algebraMap_eq, f.commutes, algebraMap_eq]
        rw [hfC, hf0, hQ, add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha,
          C_1, one_mul]
      · simp only [Fin.mk_one, AlgHom.comp_apply, AlgHom.id_apply, g, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, yinv, f, map_mul, map_sub,
          MvPolynomial.aeval_C, algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul])
    (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.comp_apply, AlgHom.id_apply, f, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, map_add, map_mul]
        have hg0 : g (X 0) = xinv := by simp only [g, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        have hgC : g (C a) = C a := by rw [← algebraMap_eq, g.commutes, algebraMap_eq]
        have hQ : g (Polynomial.aeval (X 1) Q) = Polynomial.aeval yinv Q := by
          rw [← Polynomial.aeval_algHom_apply]
          simp only [g, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hgC, hg0, hQ]
        dsimp only [xinv]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
      · simp only [Fin.mk_one, AlgHom.comp_apply, AlgHom.id_apply, f, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, g, map_add, map_mul, MvPolynomial.aeval_C,
          algebraMap_eq]
        dsimp only [yinv]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hb, C_1, one_mul, sub_add_cancel])

/-- **Case J**: if `formCocycle e g ∈ jonquieresSubgroup L` for all `g : L ≃ₐ[K] L`, then
`B ≃ₐ[K] MvPolynomial (Fin 2) K`. -/
private lemma descent_of_jonquieres_cocycle [CharZero K] [FiniteDimensional K L] [IsGalois K L]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L)
    (hJ : ∀ g : L ≃ₐ[K] L, formCocycle e g ∈ jonquieresSubgroup L) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) := by
  have : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  -- Step 1: Extract `y ∈ span {1, X 1}` fixed by `Gal(L/K)` with nonzero `X 1`-coefficient.
  let V₁ : Submodule L (MvPolynomial (Fin 2) L) :=
    Submodule.span L ({1, X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) L))
  have h1_V1 : (1 : MvPolynomial (Fin 2) L) ∈ V₁ := Submodule.subset_span (by simp)
  have hX1_V1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) L) ∈ V₁ := Submodule.subset_span (by simp)
  have hV1_stable : ∀ (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L),
      p ∈ V₁ → transportedGal e g p ∈ V₁ := by
    intro g p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with rfl | rfl
      · rw [map_one]; exact h1_V1
      · obtain ⟨-, b, c, -, -, h1⟩ := (mem_jonquieresSubgroup_iff _).mp (hJ g)
        rw [← formCocycle_X e g 1, h1]
        refine V₁.add_mem ?_ ?_
        · rw [← algebraMap_eq, ← Algebra.smul_def]; exact V₁.smul_mem _ hX1_V1
        · have : C c = c • (1 : MvPolynomial (Fin 2) L) := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [this]; exact V₁.smul_mem _ h1_V1
    · rw [map_zero]; exact V₁.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact V₁.add_mem hx hy
    · intro a x _ hx; rw [transportedGal_smul]; exact V₁.smul_mem _ hx
  have hcoeff1_X1 : lcoeff L (Finsupp.single (1 : Fin 2) 1) (X 1) ≠ 0 := by simp [coeff_X]
  obtain ⟨y, hyV1, hyfix, hyb⟩ := exists_fixed_mem_ne_zero e V₁ hV1_stable
    (lcoeff L (Finsupp.single (1 : Fin 2) 1)) hX1_V1 hcoeff1_X1
  have hy_form : ∃ b d : L, y = C b * X 1 + C d := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hyV1
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro x₁ x₂ _ _ ⟨b₁, d₁, rfl⟩ ⟨b₂, d₂, rfl⟩
      exact ⟨b₁ + b₂, d₁ + d₂, by simp only [map_add]; ring⟩
    · rintro r x _ ⟨b, d, rfl⟩
      exact ⟨r * b, r * d, by rw [Algebra.smul_def, algebraMap_eq]; simp only [map_mul]; ring⟩
  obtain ⟨b, d, hy_eq⟩ := hy_form
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hy_eq, hb0, C_0, zero_mul, zero_add] at hyb
    exact hyb (by simp [coeff_C])
  -- Step 2: Uniform degree bound `D` on the `P_g` polynomials appearing in `formCocycle e g (X 0)`.
  choose a_g b_g c_g P_g hP0 hP1 using fun g : L ≃ₐ[K] L ↦
    (mem_jonquieresSubgroup_iff _).mp (hJ g)
  let D : ℕ := Finset.univ.sup fun g : L ≃ₐ[K] L ↦ (P_g g).natDegree
  let S_W : Set (MvPolynomial (Fin 2) L) :=
    insert (X (0 : Fin 2))
      ((fun i : Fin (D + 1) ↦ (X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (i : ℕ)) '' Set.univ)
  let W : Submodule L (MvPolynomial (Fin 2) L) := Submodule.span L S_W
  have hX0_W : (X (0 : Fin 2) : MvPolynomial (Fin 2) L) ∈ W :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hpow_W : ∀ k ≤ D, (X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ k ∈ W := fun k hk ↦
    Submodule.subset_span
      (Set.mem_insert_of_mem _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, Set.mem_univ _, rfl⟩)
  have haeval_W : ∀ P : L[X], P.natDegree ≤ D → Polynomial.aeval (X (1 : Fin 2)) P ∈ W := by
    intro P hP
    rw [Polynomial.as_sum_range' P (D + 1) (Nat.lt_succ_of_le hP), map_sum]
    refine W.sum_mem fun k hk ↦ ?_
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact W.smul_mem _ (hpow_W k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hW_stable : ∀ (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L),
      p ∈ W → transportedGal e g p ∈ W := by
    intro g p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with rfl | ⟨i, -, rfl⟩
      · rw [← formCocycle_X e g 0, hP0 g]
        refine W.add_mem ?_ (haeval_W (P_g g)
          (Finset.le_sup (f := fun g ↦ (P_g g).natDegree) (Finset.mem_univ g)))
        rw [← algebraMap_eq, ← Algebra.smul_def]
        exact W.smul_mem _ hX0_W
      · rw [map_pow, ← formCocycle_X e g 1, hP1 g]
        let linP : L[X] := Polynomial.C (b_g g : L) * Polynomial.X + Polynomial.C (c_g g)
        have hpoly : (C (b_g g : L) * X (1 : Fin 2) + C (c_g g)) ^ (i : ℕ) =
            Polynomial.aeval (X (1 : Fin 2)) (linP ^ (i : ℕ)) := by
          simp [linP, algebraMap_eq]
        rw [hpoly]
        refine haeval_W _ ?_
        have hlin_deg : linP.natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        calc (linP ^ (i : ℕ)).natDegree ≤ (i : ℕ) * linP.natDegree := Polynomial.natDegree_pow_le
          _ ≤ (i : ℕ) * 1 := Nat.mul_le_mul_left _ hlin_deg
          _ = (i : ℕ) := mul_one _
          _ ≤ D := Nat.lt_succ_iff.mp i.isLt
    · rw [map_zero]; exact W.zero_mem
    · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact W.add_mem hx₁ hx₂
    · intro r x _ hx; rw [transportedGal_smul]; exact W.smul_mem _ hx
  have hcoeff0_X0 : lcoeff L (Finsupp.single (0 : Fin 2) 1) (X 0) ≠ 0 := by simp [coeff_X]
  obtain ⟨x, hxW, hxfix, hxa⟩ := exists_fixed_mem_ne_zero e W hW_stable
    (lcoeff L (Finsupp.single (0 : Fin 2) 1)) hX0_W hcoeff0_X0
  have hx_form : ∃ (a : L) (Q : L[X]), x = C a * X 0 + Polynomial.aeval (X 1) Q := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
    · intro z hz
      rcases hz with rfl | ⟨i, -, rfl⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, Polynomial.X ^ (i : ℕ), by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro z₁ z₂ _ _ ⟨a₁, Q₁, rfl⟩ ⟨a₂, Q₂, rfl⟩
      exact ⟨a₁ + a₂, Q₁ + Q₂, by simp only [map_add]; ring⟩
    · rintro r z _ ⟨a, Q, rfl⟩
      refine ⟨r * a, Polynomial.C r * Q, ?_⟩
      rw [Algebra.smul_def, algebraMap_eq, mul_add, ← mul_assoc, ← C_mul,
        Polynomial.aeval_mul, Polynomial.aeval_C, algebraMap_eq]
  obtain ⟨a, Q, hx_eq⟩ := hx_form
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [hx_eq, ha0, C_0, zero_mul, zero_add] at hxa
    have hzero : ∀ R : L[X],
        lcoeff L (Finsupp.single (0 : Fin 2) 1)
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) R) = 0 := by
      intro R
      induction R using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
      | monomial k r =>
        rw [Polynomial.aeval_monomial, algebraMap_eq, lcoeff_apply, coeff_C_mul,
          X_pow_eq_monomial, coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) k := by
          intro h
          have := Finsupp.ext_iff.mp h 0
          simp at this
        simp [hne]
    exact hxa (hzero Q)
  let σ : PlaneAut L := mkJonquieresAut a b ha_ne hb_ne d Q
  have hσ0 : σ (X 0) = x := by rw [hx_eq]; simp [σ, mkJonquieresAut]
  have hσ1 : σ (X 1) = y := by rw [hy_eq]; simp [σ, mkJonquieresAut]
  exact nonempty_algEquiv_of_fixed_aut e σ (by rw [hσ0]; exact hxfix) (by rw [hσ1]; exact hyfix)

/-- **Kambayashi's Theorem (finite Galois case)**: if `L/K` is a finite Galois extension of
characteristic-zero fields and `L ⊗[K] B ≃ₐ[L] L[X_0, X_1]`, then `B ≃ₐ[K] K[X_0, X_1]`. -/
public theorem nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_galois
    [CharZero K] [FiniteDimensional K L] [IsGalois K L]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let T := bassSerreTree K L
  let H : Subgroup (PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L)) := (cocycleHom e).range
  have hfin : (↑H : Set (PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L))).Finite := by
    simpa [H, MonoidHom.coe_range] using Set.finite_range (cocycleHom e)
  have : Fintype H := hfin.fintype
  have hfg : H.FG := ⟨Finset.univ, by simp⟩
  have hell : ∀ x ∈ H, T.IsElliptic x := by
    rintro x ⟨g, rfl⟩
    have hord : IsOfFinOrder g := isOfFinOrder_of_finite g
    rw [isOfFinOrder_iff_pow_eq_one] at hord
    obtain ⟨n, hn, hpow⟩ := hord
    have hpow' : (cocycleHom e g) ^ n = 1 := by
      rw [← map_pow, hpow, map_one]
    exact isElliptic_of_pow_eq_one T hn hpow'
  obtain ⟨v, hv⟩ :=
    GTree.isEllipticSubgroup_iff_forall.mp (GTree.IsEllipticSubgroup.of_fg hfg hell)
  cases v with
  | inl q =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep q
    refine descent_of_affine_cocycle (e.trans τ.symm) fun g ↦ ?_
    have hfix := hv (cocycleHom e g) ⟨g, rfl⟩
    change ((bassSerreTree K L).action (cocycleHom e g)).equivV
      (Sum.inl (QuotientGroup.mk τ : PlaneAut L ⧸ affineSubgroup (Fin 2) L)) =
      Sum.inl (QuotientGroup.mk τ : PlaneAut L ⧸ affineSubgroup (Fin 2) L) at hfix
    rw [bassSerreTree_action_inl] at hfix
    have hcos : ((formCocycle e g * conjByGal g τ : PlaneAut L) :
        PlaneAut L ⧸ affineSubgroup (Fin 2) L) =
        (τ : PlaneAut L ⧸ affineSubgroup (Fin 2) L) :=
      Sum.inl.inj hfix
    have hmem : τ⁻¹ * (formCocycle e g * conjByGal g τ) ∈ affineSubgroup (Fin 2) L :=
      QuotientGroup.eq.mp hcos.symm
    rw [formCocycle_trans, mul_assoc]
    exact hmem
  | inr q =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep q
    refine descent_of_jonquieres_cocycle (e.trans τ.symm) fun g ↦ ?_
    have hfix := hv (cocycleHom e g) ⟨g, rfl⟩
    change ((bassSerreTree K L).action (cocycleHom e g)).equivV
      (Sum.inr (QuotientGroup.mk τ : PlaneAut L ⧸ jonquieresSubgroup L)) =
      Sum.inr (QuotientGroup.mk τ : PlaneAut L ⧸ jonquieresSubgroup L) at hfix
    rw [bassSerreTree_action_inr] at hfix
    have hcos : ((formCocycle e g * conjByGal g τ : PlaneAut L) :
        PlaneAut L ⧸ jonquieresSubgroup L) = (τ : PlaneAut L ⧸ jonquieresSubgroup L) :=
      Sum.inr.inj hfix
    have hmem : τ⁻¹ * (formCocycle e g * conjByGal g τ) ∈ jonquieresSubgroup L :=
      QuotientGroup.eq.mp hcos.symm
    rw [formCocycle_trans, mul_assoc]
    exact hmem

end FiniteGaloisDescent

/-! ### 2. Kambayashi's Theorem over an algebraic closure -/

section AlgebraicClosureDescent

private lemma exists_list_eq_sum_tmul {K L B : Type*} [CommRing K] [CommRing L] [CommRing B]
    [Algebra K L] [Algebra K B] (z : L ⊗[K] B) :
    ∃ l : List (L × B), z = (l.map fun p ↦ p.1 ⊗ₜ[K] p.2).sum := by
  induction z using TensorProduct.inductionOn with
  | tmul c b => exact ⟨[(c, b)], by simp⟩
  | add x y hx hy =>
    obtain ⟨lx, rfl⟩ := hx
    obtain ⟨ly, rfl⟩ := hy
    exact ⟨lx ++ ly, by simp⟩

/-- **Kambayashi's Theorem**: over a field `K` of characteristic zero, if `L/K` is an algebraic,
algebraically closed extension and `L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L`, then
`B ≃ₐ[K] MvPolynomial (Fin 2) K`. -/
public theorem nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algClosed
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] [CommRing B] [Algebra K B]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) := by
  classical
  -- Step 1: Write `e.symm (X 0)` and `e.symm (X 1)` as finite sums of pure tensors.
  obtain ⟨l₀, hl₀⟩ := exists_list_eq_sum_tmul (e.symm (X (0 : Fin 2)))
  obtain ⟨l₁, hl₁⟩ := exists_list_eq_sum_tmul (e.symm (X (1 : Fin 2)))
  let S_B : Finset B := (l₀.map Prod.snd ++ l₁.map Prod.snd).toFinset
  let B₀ : Subalgebra K B := Algebra.adjoin K (S_B : Set B)
  -- Step 2: Show `B₀ = ⊤` by base-change surjectivity.
  have hB₀_top : B₀ = ⊤ := by
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
      (Algebra.linearMap K L) (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
    have hr1 : r 1 = 1 := by
      have := LinearMap.congr_fun hr (1 : K); simpa using this
    let ι : B₀ →ₐ[K] B := B₀.val
    let ιL : L ⊗[K] B₀ →ₐ[L] L ⊗[K] B :=
      Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft)
        ((Algebra.TensorProduct.includeRight.restrictScalars K).comp ι)
        (fun _ _ ↦ Commute.all _ _)
    have hιL_tmul : ∀ (a : L) (x : B₀), ιL (a ⊗ₜ[K] x) = a ⊗ₜ[K] (x : B) := fun a x ↦ by
      change Algebra.TensorProduct.lift _ _ _ (a ⊗ₜ[K] x) = _
      rw [Algebra.TensorProduct.lift_tmul]
      simp [ι, Algebra.TensorProduct.tmul_mul_tmul]
    have hX_mem : ∀ i : Fin 2, e.symm (X i) ∈ ιL.range := by
      intro i
      have hlist : ∀ l : List (L × B), (∀ p ∈ l, p.2 ∈ B₀) →
          (l.map fun p ↦ p.1 ⊗ₜ[K] p.2).sum ∈ ιL.range := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [List.map_cons, List.sum_cons]
          refine Subalgebra.add_mem _ ?_ (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
          exact ⟨p.1 ⊗ₜ[K] ⟨p.2, hl p List.mem_cons_self⟩, hιL_tmul _ _⟩
      fin_cases i
      · simp only [Fin.zero_eta]
        rw [hl₀]
        refine hlist l₀ fun p hp ↦ Algebra.subset_adjoin ?_
        simp only [S_B, Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map]
        exact Or.inl ⟨p, hp, rfl⟩
      · simp only [Fin.mk_one]
        rw [hl₁]
        refine hlist l₁ fun p hp ↦ Algebra.subset_adjoin ?_
        simp only [S_B, Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map]
        exact Or.inr ⟨p, hp, rfl⟩
    have hsurj : Function.Surjective ιL := by
      intro z
      have hmem : e.symm (e z) ∈ ιL.range := by
        have hle : (⊤ : Subalgebra L (MvPolynomial (Fin 2) L)) ≤
            ιL.range.comap e.symm.toAlgHom := by
          rw [← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          exact hX_mem i
        exact hle trivial
      rw [AlgEquiv.symm_apply_apply] at hmem
      exact hmem
    rw [eq_top_iff]
    intro b _
    obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ[K] b)
    let retB : L ⊗[K] B →ₗ[K] B := (TensorProduct.lid K B).toLinearMap ∘ₗ r.rTensor B
    let retB0 : L ⊗[K] B₀ →ₗ[K] B₀ := (TensorProduct.lid K B₀).toLinearMap ∘ₗ r.rTensor B₀
    have hcomm : ∀ w : L ⊗[K] B₀, retB (ιL w) = (retB0 w : B) := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul a x => simp [retB, retB0, hιL_tmul]
      | add x y hx hy => simp [retB, retB0, map_add, hx, hy]
    have hb_eq : b = (retB0 z : B) := by
      calc b = retB (1 ⊗ₜ[K] b) := by simp [retB, hr1]
        _ = retB (ιL z) := by rw [hz]
        _ = (retB0 z : B) := hcomm z
    rw [hb_eq]
    exact (retB0 z).property
  -- Step 3: Collect all finitely many scalars in `L` and take the finite normal closure `M ⊆ L`.
  let S_L : Finset L :=
    (l₀.map Prod.fst ++ l₁.map Prod.fst).toFinset ∪
      S_B.biUnion fun b ↦ (e (1 ⊗ₜ[K] b)).support.image fun d ↦ (e (1 ⊗ₜ[K] b)).coeff d
  let E : IntermediateField K L := IntermediateField.adjoin K (S_L : Set L)
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have : Normal K L := { splits' := fun x ↦ IsAlgClosed.splits _ }
  let M : IntermediateField K L := IntermediateField.normalClosure K E L
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K E L
  have : Normal K M := normalClosure.normal K E L
  have : IsGalois K M := {}
  have hSL_M : ∀ c ∈ S_L, c ∈ M := fun c hc ↦
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin K (S_L : Set L) hc)
  -- Step 4: Every `e (1 ⊗ₜ b)` has all coefficients in `M`.
  have hcoeff_M : ∀ (b : B) (d : Fin 2 →₀ ℕ), (e (1 ⊗ₜ[K] b)).coeff d ∈ M := by
    let B₁ : Subalgebra K B :=
      { carrier := {b | ∀ d : Fin 2 →₀ ℕ, (e (1 ⊗ₜ[K] b)).coeff d ∈ M}
        mul_mem' := fun {b₁ b₂} h₁ h₂ d ↦ by
          have htmul : (1 : L) ⊗ₜ[K] (b₁ * b₂) = (1 ⊗ₜ[K] b₁) * (1 ⊗ₜ[K] b₂) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [htmul, map_mul, MvPolynomial.coeff_mul]
          exact M.toSubring.sum_mem fun x _ ↦ M.mul_mem (h₁ x.1) (h₂ x.2)
        one_mem' := fun d ↦ by
          have h1 : (1 : L) ⊗ₜ[K] (1 : B) = 1 := rfl
          rw [h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · exact M.one_mem
          · exact M.zero_mem
        add_mem' := fun {b₁ b₂} h₁ h₂ d ↦ by
          rw [TensorProduct.tmul_add, map_add, ← MvPolynomial.lcoeff_apply, map_add,
            MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
          exact M.add_mem (h₁ d) (h₂ d)
        zero_mem' := fun d ↦ by
          rw [TensorProduct.tmul_zero, map_zero, ← MvPolynomial.lcoeff_apply, map_zero]
          exact M.zero_mem
        algebraMap_mem' := fun r d ↦ by
          have hr : (1 : L) ⊗ₜ[K] algebraMap K B r =
              algebraMap L (L ⊗[K] B) (algebraMap K L r) := by
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one]
            rfl
          rw [hr, e.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
          split_ifs
          · exact M.algebraMap_mem r
          · exact M.zero_mem }
    have hle : B₀ ≤ B₁ := Algebra.adjoin_le fun b hb d ↦ by
      by_cases hd : d ∈ (e (1 ⊗ₜ[K] b)).support
      · apply hSL_M
        simp only [S_L, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        exact Or.inr ⟨b, hb, d, hd, rfl⟩
      · rw [MvPolynomial.notMem_support_iff.mp hd]
        exact M.zero_mem
    intro b d
    have hb0 : b ∈ B₀ := by rw [hB₀_top]; trivial
    exact hle hb0 d
  -- Step 5: Construct the restricted `M`-algebra equivalence `M ⊗[K] B ≃ₐ[M] M[X_0, X_1]`.
  let liftPoly (p : MvPolynomial (Fin 2) L) (hp : ∀ d, p.coeff d ∈ M) : MvPolynomial (Fin 2) M :=
    ∑ d ∈ p.support, MvPolynomial.monomial d (⟨p.coeff d, hp d⟩ : M)
  have hmap_liftPoly : ∀ (p : MvPolynomial (Fin 2) L) (hp : ∀ d, p.coeff d ∈ M),
      MvPolynomial.map M.val.toRingHom (liftPoly p hp) = p := fun p hp ↦ by
    change MvPolynomial.map M.val.toRingHom
      (∑ d ∈ p.support, MvPolynomial.monomial d (⟨p.coeff d, hp d⟩ : M)) = p
    rw [map_sum]
    simp_rw [MvPolynomial.map_monomial]
    exact (MvPolynomial.as_sum p).symm
  have hmapM_inj : Function.Injective (MvPolynomial.map (M.val.toRingHom) :
      MvPolynomial (Fin 2) M → MvPolynomial (Fin 2) L) :=
    MvPolynomial.map_injective _ M.val.injective
  let fB : B →ₐ[K] MvPolynomial (Fin 2) M :=
    { toFun := fun b ↦ liftPoly (e (1 ⊗ₜ[K] b)) (hcoeff_M b)
      map_one' := hmapM_inj (by rw [hmap_liftPoly, map_one]; exact map_one e)
      map_mul' := fun b₁ b₂ ↦ hmapM_inj (by
        rw [hmap_liftPoly, map_mul, hmap_liftPoly, hmap_liftPoly, ← map_mul]
        simp [Algebra.TensorProduct.tmul_mul_tmul])
      map_zero' := hmapM_inj (by
        rw [hmap_liftPoly, map_zero, TensorProduct.tmul_zero, map_zero])
      map_add' := fun b₁ b₂ ↦ hmapM_inj (by
        rw [hmap_liftPoly, map_add, hmap_liftPoly, hmap_liftPoly, ← map_add,
          TensorProduct.tmul_add])
      commutes' := fun r ↦ hmapM_inj (by
        rw [hmap_liftPoly]
        have hr : (1 : L) ⊗ₜ[K] algebraMap K B r =
            algebraMap L (L ⊗[K] B) (algebraMap K L r) := by
          rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one]
          rfl
        rw [hr, e.commutes]
        ext d
        simp [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]) }
  let fwd : M ⊗[K] B →ₐ[M] MvPolynomial (Fin 2) M :=
    Algebra.TensorProduct.lift (Algebra.ofId M _) fB (fun _ _ ↦ Commute.all _ _)
  let incMB : M ⊗[K] B →ₐ[K] L ⊗[K] B :=
    Algebra.TensorProduct.map M.val (AlgHom.id K B)
  have hincMB_inj : Function.Injective incMB := by
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
      M.val.toLinearMap (LinearMap.ker_eq_bot.mpr M.val.injective)
    intro w₁ w₂ h
    have hret : ∀ w : M ⊗[K] B, π.rTensor B (incMB w) = w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul m b =>
        change (π (M.val m)) ⊗ₜ[K] b = m ⊗ₜ[K] b
        have hm := LinearMap.congr_fun hπ m
        simpa using congrArg (· ⊗ₜ[K] b) hm
      | add x y hx hy => simp [map_add, hx, hy]
    rw [← hret w₁, ← hret w₂, h]
  have hfwd_compat : ∀ w : M ⊗[K] B,
      MvPolynomial.map M.val.toRingHom (fwd w) = e (incMB w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul m b =>
      change MvPolynomial.map M.val.toRingHom
        (C m * liftPoly (e (1 ⊗ₜ[K] b)) (hcoeff_M b)) = e ((m : L) ⊗ₜ[K] b)
      rw [map_mul, MvPolynomial.map_C, hmap_liftPoly]
      have htmul : (m : L) ⊗ₜ[K] b = algebraMap L (L ⊗[K] B) (m : L) * (1 ⊗ₜ[K] b) := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [htmul, map_mul, e.commutes, MvPolynomial.algebraMap_eq]
      rfl
  let liftList (l : List (L × B)) (hl : ∀ p ∈ l, p.1 ∈ M) : M ⊗[K] B :=
    (l.attach.map fun ⟨p, hp⟩ ↦ (⟨p.1, hl p hp⟩ : M) ⊗ₜ[K] p.2).sum
  have hinc_liftList : ∀ (l : List (L × B)) (hl : ∀ p ∈ l, p.1 ∈ M),
      incMB (liftList l hl) = (l.map fun p ↦ p.1 ⊗ₜ[K] p.2).sum := by
    intro l hl
    induction l with
    | nil => simp [liftList]
    | cons p t ih =>
      simp only [liftList, List.attach_cons, List.map_cons, List.sum_cons, map_add, List.map_map]
      congr 1
      exact ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
  have hl₀_M : ∀ p ∈ l₀, p.1 ∈ M := fun p hp ↦ hSL_M p.1 (by
    simp only [S_L, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨p, hp, rfl⟩))
  have hl₁_M : ∀ p ∈ l₁, p.1 ∈ M := fun p hp ↦ hSL_M p.1 (by
    simp only [S_L, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨p, hp, rfl⟩))
  let z₀ : M ⊗[K] B := liftList l₀ hl₀_M
  let z₁ : M ⊗[K] B := liftList l₁ hl₁_M
  let bwd : MvPolynomial (Fin 2) M →ₐ[M] M ⊗[K] B := MvPolynomial.aeval ![z₀, z₁]
  have hbwd_compat : ∀ p : MvPolynomial (Fin 2) M,
      incMB (bwd p) = e.symm (MvPolynomial.map M.val.toRingHom p) := by
    let lhs : MvPolynomial (Fin 2) M →ₐ[K] L ⊗[K] B := incMB.comp (bwd.restrictScalars K)
    let rhs : MvPolynomial (Fin 2) M →ₐ[K] L ⊗[K] B :=
      (e.symm.toAlgHom.restrictScalars K).comp (MvPolynomial.mapAlgHom M.val)
    change ∀ p, lhs p = rhs p
    intro p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext' ?_ fun i ↦ ?_) p
    · ext m
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq,
        lhs, rhs, AlgHom.restrictScalars_apply, bwd, MvPolynomial.aeval_C,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
      have hm : incMB (algebraMap M (M ⊗[K] B) m) = algebraMap L (L ⊗[K] B) (m : L) := rfl
      rw [hm, ← MvPolynomial.algebraMap_eq]
      exact (e.symm.commutes (m : L)).symm
    · fin_cases i
      · simp only [Fin.zero_eta, lhs, rhs, AlgHom.comp_apply, AlgHom.restrictScalars_apply, bwd,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, MvPolynomial.mapAlgHom_apply,
          MvPolynomial.map_X]
        rw [hinc_liftList, ← hl₀]
        rfl
      · simp only [Fin.mk_one, lhs, rhs, AlgHom.comp_apply, AlgHom.restrictScalars_apply, bwd,
          MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
        rw [hinc_liftList, ← hl₁]
        rfl
  let eM : M ⊗[K] B ≃ₐ[M] MvPolynomial (Fin 2) M :=
    AlgEquiv.ofAlgHom fwd bwd
      (AlgHom.ext fun p ↦ hmapM_inj (by
        change MvPolynomial.map M.val.toRingHom (fwd (bwd p)) =
          MvPolynomial.map M.val.toRingHom p
        rw [hfwd_compat, hbwd_compat, AlgEquiv.apply_symm_apply]))
      (AlgHom.ext fun w ↦ hincMB_inj (by
        change incMB (bwd (fwd w)) = incMB w
        rw [hbwd_compat, hfwd_compat, AlgEquiv.symm_apply_apply]))
  exact nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_galois eM

/-- **Kambayashi's Theorem (algebraic closure specialization)**: over a field `K` of characteristic
zero, every `K`-algebra `B` whose geometric base change `AlgebraicClosure K ⊗[K] B` is isomorphic
to `MvPolynomial (Fin 2) (AlgebraicClosure K)` is already isomorphic over `K` to
`MvPolynomial (Fin 2) K`. -/
public theorem nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algebraicClosure
    {K B : Type*} [Field K] [CharZero K] [CommRing B] [Algebra K B]
    (e : AlgebraicClosure K ⊗[K] B ≃ₐ[AlgebraicClosure K]
      MvPolynomial (Fin 2) (AlgebraicClosure K)) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) :=
  nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algClosed e

end AlgebraicClosureDescent

end MvPolynomial.PlaneFormDescent
