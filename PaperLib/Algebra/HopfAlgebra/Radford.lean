module

public import PaperLib.Algebra.HopfAlgebra.Maschke
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.HopfAlgebra.Frobenius
public import TauCeti.Algebra.HopfAlgebra.Integral
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.Integral.MonoidAlgebra

/-!
# Canonical Inverse Antipodes, Modular Shift Operators, and Radford's Trace and Integral Identities

Over a field $k$ and a finite-dimensional $k$-Hopf algebra $H$ with antipode $S$ and distinguished
modular character $\alpha_H \colon H \to k$, this module develops the canonical inverse antipode
$S^{-1}$, the modular shift operators and the modular dagger algebra automorphism
$a \mapsto a^\dagger$, the Larson–Radford, Kashina–Montgomery–Ng, and
Aljadeff–Etingof–Gelaki–Nikshych integral identities, and Radford's trace and cyclic formulas:
1. **Canonical inverse antipode**: `HopfAlgebra.invAntipode` ($S^{-1}$) via unconditional
   Larson–Sweedler antipode bijectivity, with anti-multiplicativity, anti-comultiplicativity,
   reversed-coproduct antipode cancellation, and `BialgEquiv` naturality.
2. **Modular shift operators and `modularDagger`**: `HopfAlgebra.modularShiftLeft`
   ($a \mapsto \sum \alpha_H(a_{(1)})\,S(a_{(2)})$), `HopfAlgebra.modularShiftRight`
   ($a \mapsto \sum \alpha_H(a_{(1)})\,S^2(a_{(2)})$), and `HopfAlgebra.modularDagger` /
   `HopfAlgebra.modularDaggerAlgEquiv` ($a \mapsto \sum \alpha_H(S^{-1}(a_{(2)}))\,a_{(1)}$ with
   inverse $a \mapsto \sum \alpha_H(a_{(2)})\,a_{(1)}$), unimodular specializations, and
   `BialgEquiv` naturality.
3. **Integral coproduct and strong invariance identities**: Larson–Radford intertwining
   $(S(a) \otimes 1)\,\Delta(t) = (1 \otimes a)\,\Delta(t)$ (over any commutative semiring),
   Kashina–Montgomery–Ng right shift $\Delta(t)\,(a \otimes 1) =
   \Delta(t)\,(1 \otimes \mathrm{modularShiftLeft}(a))$, and Aljadeff–Etingof–Gelaki–Nikshych
   strong right invariance with $S^{-1}$.
4. **Cointegral pairing, Radford's trace formula, and Nakayama shift**: antipode pairing symmetry
   $\varphi(S(t)) = 1$ for normalized $(\varphi, t)$, reconstruction
   $\sum \varphi(S(t_{(2)})\,x)\,t_{(1)} = x$, Radford's trace formula
   $\mathrm{tr}(f) = \sum \varphi(S(t_{(2)})\,f(t_{(1)}))$, and Radford's cyclic formula
   $\varphi(a b) = \varphi(\mathrm{modularShiftRight}(b)\,a)$.
5. **Nontrivial witnesses**: unimodular group algebra $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}]$ and
   non-unimodular Sweedler Hopf algebra $H_4(\mathbb{Q})$ (including `modularDagger ≠ AlgHom.id`
   and sharpness showing $(S(a) \otimes 1)\,\Delta(t) \neq \Delta(t)\,(1 \otimes a)$ on
   $H_4(\mathbb{Q})$).

## Main declarations

- `HopfAlgebra.invAntipode`, `HopfAlgebra.invAntipode_mul`,
  `HopfAlgebra.invAntipode_comul_antidistrib`, `BialgEquiv.map_invAntipode`.
- `HopfAlgebra.modularShiftLeft`, `HopfAlgebra.modularShiftRight`, `HopfAlgebra.modularDagger`,
  `HopfAlgebra.modularDaggerAlgEquiv`, `BialgEquiv.map_modularChar`,
  `BialgEquiv.map_modularDagger`.
- `HopfAlgebra.leftIntegral_antipode_mul_comul`, `HopfAlgebra.leftIntegral_comul_mul_right`,
  `HopfAlgebra.isRightInvariantIntegral_strong_invariance_invAntipode`,
  `HopfAlgebra.isRightCointegral_strong_invariance_invAntipode`.
- `HopfAlgebra.isRightInvariantIntegral_antipode_eq_self_of_leftIntegral`,
  `HopfAlgebra.isRightCointegral_antipode_eq_self_of_leftIntegral`,
  `HopfAlgebra.sum_isRightInvariantIntegral_antipode_mul_smul_left`,
  `HopfAlgebra.sum_isRightCointegral_antipode_mul_smul_left`,
  `HopfAlgebra.trace_eq_rightIntegral_antipode_mul`,
  `HopfAlgebra.trace_eq_rightCointegral_antipode_mul`,
  `HopfAlgebra.isRightInvariantIntegral_mul_comm_modularShiftRight`,
  `HopfAlgebra.isRightCointegral_mul_comm_modularShiftRight`.
- `HopfAlgebra.SweedlerFour.modularDagger_ne_id`,
  `HopfAlgebra.SweedlerFour.isRightInvariantIntegral_cxHom`,
  `HopfAlgebra.SweedlerFour.isRightCointegral_cxHom`,
  `HopfAlgebra.exists_unimodular_radford_witness_monoidAlgebra`,
  `HopfAlgebra.exists_nonunimodular_radford_witness_sweedlerFour`.

## Formalization notes

None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped TensorProduct Coalgebra

namespace HopfAlgebra

/-! ### 1. Canonical Inverse Antipode for Finite-Dimensional Hopf Algebras -/

section InvAntipode

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Canonical $k$-linear inverse antipode $S^{-1} \colon H \to_k H$ of a finite-dimensional
$k$-Hopf algebra $H$, obtained from Larson–Sweedler antipode bijectivity. -/
noncomputable def invAntipode : H →ₗ[k] H :=
  TauCeti.HopfAlgebra.inverseAntipode (TauCeti.antipode_bijective k H)

/-- Unfolding equation expressing `HopfAlgebra.invAntipode` as `TauCeti.HopfAlgebra.inverseAntipode`
applied to `TauCeti.antipode_bijective`. -/
theorem invAntipode_def :
    invAntipode k H = TauCeti.HopfAlgebra.inverseAntipode (TauCeti.antipode_bijective k H) := rfl

variable {k H}

/-- Applying `antipode k` after `invAntipode k H` recovers the element: $S(S^{-1}(a)) = a$. -/
@[simp, grind =] theorem antipode_invAntipode (a : H) :
    antipode k (invAntipode k H a) = a :=
  TauCeti.HopfAlgebra.antipode_inverseAntipode _ a

/-- Applying `invAntipode k H` after `antipode k` recovers the element: $S^{-1}(S(a)) = a$. -/
@[simp, grind =] theorem invAntipode_antipode (a : H) :
    invAntipode k H (antipode k a) = a :=
  TauCeti.HopfAlgebra.inverseAntipode_antipode _ a

/-- `invAntipode k H` preserves the multiplicative identity: $S^{-1}(1) = 1$. -/
@[simp, grind =] theorem invAntipode_one : invAntipode k H 1 = 1 :=
  TauCeti.HopfAlgebra.inverseAntipode_one _

/-- `invAntipode k H` reverses multiplication: $S^{-1}(a b) = S^{-1}(b)\,S^{-1}(a)$. -/
theorem invAntipode_mul (a b : H) :
    invAntipode k H (a * b) = invAntipode k H b * invAntipode k H a :=
  TauCeti.HopfAlgebra.inverseAntipode_mul _ a b

/-- `invAntipode k H` fixes the scalar algebra map: $S^{-1}(\eta(r)) = \eta(r)$. -/
@[simp, grind =] theorem invAntipode_algebraMap (r : k) :
    invAntipode k H (algebraMap k H r) = algebraMap k H r :=
  TauCeti.HopfAlgebra.inverseAntipode_algebraMap _ r

/-- The counit is invariant under `invAntipode k H`: $\varepsilon(S^{-1}(a)) = \varepsilon(a)$. -/
@[simp, grind =] theorem counit_invAntipode (a : H) :
    Coalgebra.counit (R := k) (invAntipode k H a) = Coalgebra.counit (R := k) a := by
  rw [← counit_antipode (invAntipode k H a), antipode_invAntipode]

/-- Linear-map anti-comultiplicativity of `invAntipode k H`:
$\Delta \circ S^{-1} = (S^{-1} \otimes S^{-1}) \circ \tau_{H, H} \circ \Delta$. -/
theorem invAntipode_comul_antidistrib :
    Coalgebra.comul ∘ₗ invAntipode k H =
      _root_.TensorProduct.map (invAntipode k H) (invAntipode k H) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap ∘ₗ Coalgebra.comul := by
  ext a
  apply (_root_.TensorProduct.congr
    (LinearEquiv.ofBijective (antipode k) (TauCeti.antipode_bijective k H))
    (LinearEquiv.ofBijective (antipode k) (TauCeti.antipode_bijective k H))).injective
  have h1 : _root_.TensorProduct.map (antipode k) (antipode k)
      (Coalgebra.comul (invAntipode k H a)) = TensorProduct.comm k H H (Coalgebra.comul a) := by
    have h := TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := k) (invAntipode k H a)
    rw [antipode_invAntipode] at h
    have hcomm (w : H ⊗[k] H) :
        TensorProduct.comm k H H
          (_root_.TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H w)) =
          _root_.TensorProduct.map (antipode k) (antipode k) w := by
      induction w using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (hcomm _).symm.trans (congrArg (TensorProduct.comm k H H) h.symm)
  have h2 (w : H ⊗[k] H) : _root_.TensorProduct.map (antipode k) (antipode k)
      (_root_.TensorProduct.map (invAntipode k H) (invAntipode k H) w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  change _root_.TensorProduct.map (antipode k) (antipode k) (Coalgebra.comul (invAntipode k H a)) =
    _root_.TensorProduct.map (antipode k) (antipode k)
      (_root_.TensorProduct.map (invAntipode k H) (invAntipode k H)
        (TensorProduct.comm k H H (Coalgebra.comul a)))
  rw [h1, h2]

/-- Pointwise anti-comultiplicativity of `invAntipode k H`:
$\Delta(S^{-1}(a)) = (S^{-1} \otimes S^{-1})(\tau_{H, H}(\Delta(a)))$. -/
@[simp, grind =] theorem invAntipode_comul_antidistrib_apply (a : H) :
    Coalgebra.comul (invAntipode k H a) =
      _root_.TensorProduct.map (invAntipode k H) (invAntipode k H)
        (TensorProduct.comm k H H (Coalgebra.comul a)) :=
  LinearMap.congr_fun invAntipode_comul_antidistrib a

/-- First reversed-coproduct cancellation law
$\sum S^{-1}(a_{(2)})\,a_{(1)} = \varepsilon(a)\,1$. -/
@[simp] theorem mul_invAntipode_rTensor_comm_comul_apply (a : H) :
    LinearMap.mul' k H ((invAntipode k H).rTensor H
      (TensorProduct.comm k H H (Coalgebra.comul a))) = algebraMap k H (Coalgebra.counit a) :=
  TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply _ a

/-- Second reversed-coproduct cancellation law
$\sum a_{(2)}\,S^{-1}(a_{(1)}) = \varepsilon(a)\,1$. -/
@[simp] theorem mul_invAntipode_lTensor_comm_comul_apply (a : H) :
    LinearMap.mul' k H ((invAntipode k H).lTensor H
      (TensorProduct.comm k H H (Coalgebra.comul a))) = algebraMap k H (Coalgebra.counit a) :=
  TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply _ a

/-- `invAntipode k H` is bijective, with two-sided inverse `antipode k`. -/
theorem invAntipode_bijective : Function.Bijective (invAntipode k H) :=
  ⟨Function.LeftInverse.injective antipode_invAntipode,
    Function.RightInverse.surjective invAntipode_antipode⟩

/-- Any $k$-algebra homomorphism $\chi \colon H \to_k k$ satisfies
$\chi(S^{-1}(h)) = \chi(S(h))$. -/
@[simp, grind =] theorem algHom_invAntipode (χ : H →ₐ[k] k) (h : H) :
    χ (invAntipode k H h) = χ (antipode k h) :=
  algHom_inverseAntipode (TauCeti.antipode_bijective k H) χ h

end InvAntipode

/-! ### 2. Modular Shift Operators and the Modular Dagger Automorphism -/

section ModularOperators

private lemma sum_right_counit_smul_eq {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [Coalgebra R A] {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.right i) • r.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq (R := R) r)

private lemma rightSlice_comp_rightSlice {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [Coalgebra R A] {χ₁ χ₂ : A →ₗ[R] R}
    (hconv : ∀ b : A, ∑ j ∈ (ℛ R b).index, χ₁ ((ℛ R b).left j) * χ₂ ((ℛ R b).right j) =
      Coalgebra.counit (R := R) b) (a : A) :
    ((TensorProduct.rid R A).toLinearMap ∘ₗ χ₁.lTensor A ∘ₗ Coalgebra.comul)
      (((TensorProduct.rid R A).toLinearMap ∘ₗ χ₂.lTensor A ∘ₗ Coalgebra.comul) a) = a := by
  classical
  let ra := ℛ R a
  let P : A ⊗[R] (A ⊗[R] A) →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ
    (LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map χ₁ χ₂).lTensor A
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq ra
    (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i)))
  have hL : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ R (ra.left i)).index,
      (ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i)) =
      ((TensorProduct.rid R A).toLinearMap ∘ₗ χ₁.lTensor A ∘ₗ Coalgebra.comul)
        (((TensorProduct.rid R A).toLinearMap ∘ₗ χ₂.lTensor A ∘ₗ Coalgebra.comul) a) := by
    simp only [LinearMap.comp_apply]
    conv_rhs => rw [← ra.eq]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, ← (ℛ R (ra.left i)).eq]
    simp [P, map_sum, Finset.smul_sum, smul_smul, mul_comm]
  have hR : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ R (ra.right i)).index,
      ra.left i ⊗ₜ[R] ((ℛ R (ra.right i)).left j ⊗ₜ[R] (ℛ R (ra.right i)).right j)) = a := by
    rw [map_sum]
    have hstep : ∀ i ∈ ra.index, P (∑ j ∈ (ℛ R (ra.right i)).index,
        ra.left i ⊗ₜ[R] ((ℛ R (ra.right i)).left j ⊗ₜ[R] (ℛ R (ra.right i)).right j)) =
        Coalgebra.counit (R := R) (ra.right i) • ra.left i := fun i _ ↦ by
      rw [map_sum, ← hconv (ra.right i), Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [P]
    rw [Finset.sum_congr rfl hstep, sum_right_counit_smul_eq ra]
  exact hL.symm.trans (hc.trans hR)

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Left modular shift operator $a \mapsto \sum \alpha_H(a_{(1)})\,S(a_{(2)})$ on a
finite-dimensional $k$-Hopf algebra $H$. -/
noncomputable def modularShiftLeft : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ
    _root_.TensorProduct.map (modularChar k H).toLinearMap (antipode k) ∘ₗ Coalgebra.comul

/-- Explicit composition formula for `HopfAlgebra.modularShiftLeft`. -/
theorem modularShiftLeft_def :
    modularShiftLeft k H = (TensorProduct.lid k H).toLinearMap ∘ₗ
      _root_.TensorProduct.map (modularChar k H).toLinearMap (antipode k) ∘ₗ Coalgebra.comul := rfl

/-- Right modular shift operator $a \mapsto \sum \alpha_H(a_{(1)})\,S(S(a_{(2)}))$ on a
finite-dimensional $k$-Hopf algebra $H$. -/
noncomputable def modularShiftRight : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ
    _root_.TensorProduct.map (modularChar k H).toLinearMap (antipode k ∘ₗ antipode k) ∘ₗ
      Coalgebra.comul

/-- Explicit composition formula for `HopfAlgebra.modularShiftRight`. -/
theorem modularShiftRight_def :
    modularShiftRight k H = (TensorProduct.lid k H).toLinearMap ∘ₗ
      _root_.TensorProduct.map (modularChar k H).toLinearMap (antipode k ∘ₗ antipode k) ∘ₗ
        Coalgebra.comul := rfl

/-- Underlying $k$-algebra homomorphism $a \mapsto a^\dagger =
\sum \alpha_H(S^{-1}(a_{(2)}))\,a_{(1)}$ on a finite-dimensional $k$-Hopf algebra $H$. -/
noncomputable def modularDagger : H →ₐ[k] H :=
  AlgHom.ofLinearMap
    ((TensorProduct.rid k H).toLinearMap ∘ₗ
      ((modularChar k H).toLinearMap ∘ₗ invAntipode k H).lTensor H ∘ₗ Coalgebra.comul)
    (by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def])
    (fun a b ↦ by
      classical
      simp only [LinearMap.comp_apply, Bialgebra.comul_mul]
      rw [← (ℛ k a).eq, ← (ℛ k b).eq]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
        map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, invAntipode_mul, AlgHom.toLinearMap_apply, map_mul,
        smul_mul_smul_comm]
      exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (modularChar k H _)])

/-- Explicit linear-map definition of `HopfAlgebra.modularDagger`. -/
theorem modularDagger_def :
    (modularDagger k H).toLinearMap =
      (TensorProduct.rid k H).toLinearMap ∘ₗ
        ((modularChar k H).toLinearMap ∘ₗ invAntipode k H).lTensor H ∘ₗ Coalgebra.comul := rfl

/-- Inverse $k$-algebra homomorphism $a \mapsto \sum \alpha_H(a_{(2)})\,a_{(1)}$ of
`HopfAlgebra.modularDagger`. -/
noncomputable def modularDaggerInv : H →ₐ[k] H :=
  AlgHom.ofLinearMap
    ((TensorProduct.rid k H).toLinearMap ∘ₗ
      (modularChar k H).toLinearMap.lTensor H ∘ₗ Coalgebra.comul)
    (by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def])
    (fun a b ↦ by
      classical
      simp only [LinearMap.comp_apply, Bialgebra.comul_mul]
      rw [← (ℛ k a).eq, ← (ℛ k b).eq]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
        map_sum, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_mul, smul_mul_smul_comm])

/-- Explicit linear-map definition of `HopfAlgebra.modularDaggerInv`. -/
theorem modularDaggerInv_def :
    (modularDaggerInv k H).toLinearMap =
      (TensorProduct.rid k H).toLinearMap ∘ₗ
        (modularChar k H).toLinearMap.lTensor H ∘ₗ Coalgebra.comul := rfl

variable {k H}

/-- Sweedler sum expansion of `modularShiftLeft k H a` along any coproduct representation `r`. -/
theorem modularShiftLeft_apply_sum {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    modularShiftLeft k H a =
      ∑ i ∈ r.index, modularChar k H (r.left i) • antipode k (r.right i) := by
  rw [modularShiftLeft_def, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp [map_sum]

/-- `modularShiftLeft k H` preserves `1`. -/
@[simp, grind =] theorem modularShiftLeft_one : modularShiftLeft k H 1 = 1 := by
  simp [modularShiftLeft_def, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

/-- `modularShiftLeft k H` reverses multiplication. -/
theorem modularShiftLeft_mul (a b : H) :
    modularShiftLeft k H (a * b) = modularShiftLeft k H b * modularShiftLeft k H a := by
  classical
  rw [modularShiftLeft_apply_sum ((ℛ k a).mul (ℛ k b)), modularShiftLeft_apply_sum (ℛ k b),
    modularShiftLeft_apply_sum (ℛ k a)]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product, map_mul, antipode_mul_antidistrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (modularChar k H _)]

/-- Sweedler sum expansion of `modularShiftRight k H a` along any coproduct representation `r`. -/
theorem modularShiftRight_apply_sum {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    modularShiftRight k H a =
      ∑ i ∈ r.index, modularChar k H (r.left i) • antipode k (antipode k (r.right i)) := by
  rw [modularShiftRight_def, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp [map_sum]

/-- `modularShiftRight k H` preserves `1`. -/
@[simp, grind =] theorem modularShiftRight_one : modularShiftRight k H 1 = 1 := by
  simp [modularShiftRight_def, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

/-- `modularShiftRight k H` preserves multiplication. -/
theorem modularShiftRight_mul (a b : H) :
    modularShiftRight k H (a * b) = modularShiftRight k H a * modularShiftRight k H b := by
  classical
  rw [modularShiftRight_apply_sum ((ℛ k a).mul (ℛ k b)), modularShiftRight_apply_sum (ℛ k a),
    modularShiftRight_apply_sum (ℛ k b)]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product, map_mul, antipode_mul_antidistrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm]
  exact Finset.sum_comm.symm

/-- Applying `antipode k` to `modularShiftLeft k H a` produces `modularShiftRight k H a`. -/
@[simp, grind =] theorem antipode_modularShiftLeft (a : H) :
    antipode k (modularShiftLeft k H a) = modularShiftRight k H a := by
  classical
  rw [modularShiftLeft_apply_sum (ℛ k a), modularShiftRight_apply_sum (ℛ k a), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul (antipode k) _ _

/-- Sweedler sum expansion of `modularDagger k H a` along any coproduct representation `r`. -/
theorem modularDagger_apply_sum {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    modularDagger k H a =
      ∑ i ∈ r.index, modularChar k H (invAntipode k H (r.right i)) • r.left i := by
  change (modularDagger k H).toLinearMap a = _
  rw [modularDagger_def, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp [map_sum]

/-- Sweedler sum expansion of `modularDaggerInv k H a` along any coproduct representation `r`. -/
theorem modularDaggerInv_apply_sum {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    modularDaggerInv k H a = ∑ i ∈ r.index, modularChar k H (r.right i) • r.left i := by
  change (modularDaggerInv k H).toLinearMap a = _
  rw [modularDaggerInv_def, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp [map_sum]

/-- Left-inverse identity `modularDaggerInv k H (modularDagger k H a) = a`. -/
@[simp, grind =] theorem modularDaggerInv_modularDagger (a : H) :
    modularDaggerInv k H (modularDagger k H a) = a := by
  change (modularDaggerInv k H).toLinearMap ((modularDagger k H).toLinearMap a) = a
  rw [modularDaggerInv_def, modularDagger_def]
  refine rightSlice_comp_rightSlice (fun b ↦ ?_) a
  calc ∑ j ∈ (ℛ k b).index,
        modularChar k H ((ℛ k b).left j) * modularChar k H (invAntipode k H ((ℛ k b).right j))
      = modularChar k H (∑ j ∈ (ℛ k b).index, (ℛ k b).left j * antipode k ((ℛ k b).right j)) := by
        simp [map_sum]
    _ = Coalgebra.counit (R := k) b := by
        rw [sum_mul_antipode_eq_smul (ℛ k b), map_smul, map_one, smul_eq_mul, mul_one]

/-- Right-inverse identity `modularDagger k H (modularDaggerInv k H a) = a`. -/
@[simp, grind =] theorem modularDagger_modularDaggerInv (a : H) :
    modularDagger k H (modularDaggerInv k H a) = a := by
  change (modularDagger k H).toLinearMap ((modularDaggerInv k H).toLinearMap a) = a
  rw [modularDagger_def, modularDaggerInv_def]
  refine rightSlice_comp_rightSlice (fun b ↦ ?_) a
  calc ∑ j ∈ (ℛ k b).index,
        modularChar k H (invAntipode k H ((ℛ k b).left j)) * modularChar k H ((ℛ k b).right j)
      = modularChar k H (∑ j ∈ (ℛ k b).index, antipode k ((ℛ k b).left j) * (ℛ k b).right j) := by
        simp [map_sum]
    _ = Coalgebra.counit (R := k) b := by
        rw [sum_antipode_mul_eq_smul (ℛ k b), map_smul, map_one, smul_eq_mul, mul_one]

variable (k H) in
/-- Bundled $k$-algebra automorphism $H \simeq_{\mathrm{alg}} H$ sending
$a \mapsto a^\dagger = \sum \alpha_H(S^{-1}(a_{(2)}))\,a_{(1)}$ with inverse
$a \mapsto \sum \alpha_H(a_{(2)})\,a_{(1)}$. -/
noncomputable def modularDaggerAlgEquiv : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (modularDagger k H) (modularDaggerInv k H)
    (AlgHom.ext modularDagger_modularDaggerInv)
    (AlgHom.ext modularDaggerInv_modularDagger)

/-- Forward evaluation of `HopfAlgebra.modularDaggerAlgEquiv` agrees with `modularDagger`. -/
@[simp, grind =] theorem modularDaggerAlgEquiv_apply (a : H) :
    modularDaggerAlgEquiv k H a = modularDagger k H a := rfl

/-- Underlying forward `AlgHom` of `HopfAlgebra.modularDaggerAlgEquiv`. -/
@[simp] theorem modularDaggerAlgEquiv_toAlgHom :
    (modularDaggerAlgEquiv k H : H →ₐ[k] H) = modularDagger k H := rfl

/-- Inverse evaluation of `HopfAlgebra.modularDaggerAlgEquiv` agrees with `modularDaggerInv`. -/
@[simp, grind =] theorem modularDaggerAlgEquiv_symm_apply (a : H) :
    (modularDaggerAlgEquiv k H).symm a = modularDaggerInv k H a := rfl

/-- Sweedler sum formula for `(modularDaggerAlgEquiv k H).symm a` along `r : Coalgebra.Repr k a ι`:
$a \mapsto \sum \alpha_H(a_{(2)})\,a_{(1)}$. -/
theorem modularDaggerAlgEquiv_symm_apply_sum {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    (modularDaggerAlgEquiv k H).symm a =
      ∑ i ∈ r.index, modularChar k H (r.right i) • r.left i :=
  modularDaggerInv_apply_sum r

variable (k H) in
/-- When $H$ is unimodular, `modularShiftLeft k H` coincides with `antipode k`. -/
@[simp] theorem modularShiftLeft_eq_antipode_of_isUnimodular (hU : TauCeti.IsUnimodular k H) :
    modularShiftLeft k H = antipode k := by
  classical
  ext a
  rw [modularShiftLeft_apply_sum (ℛ k a),
    (isUnimodular_iff_modularChar_eq_counitAlgHom (k := k) (H := H)).mp hU]
  simp only [Bialgebra.counitAlgHom_apply, ← map_smul, ← map_sum,
    Coalgebra.sum_counit_smul (ℛ k a)]

variable (k H) in
/-- When $H$ is unimodular, `modularShiftRight k H` coincides with `antipode k ∘ₗ antipode k`. -/
@[simp] theorem modularShiftRight_eq_antipode_sq_of_isUnimodular (hU : TauCeti.IsUnimodular k H) :
    modularShiftRight k H = antipode k ∘ₗ antipode k := by
  classical
  ext a
  rw [modularShiftRight_apply_sum (ℛ k a),
    (isUnimodular_iff_modularChar_eq_counitAlgHom (k := k) (H := H)).mp hU]
  simp only [Bialgebra.counitAlgHom_apply, LinearMap.comp_apply, ← map_smul, ← map_sum,
    Coalgebra.sum_counit_smul (ℛ k a)]

variable (k H) in
/-- When $H$ is unimodular, `modularDagger k H` is the identity $k$-algebra endomorphism. -/
@[simp] theorem modularDagger_eq_id_of_isUnimodular (hU : TauCeti.IsUnimodular k H) :
    modularDagger k H = AlgHom.id k H := by
  classical
  ext a
  rw [modularDagger_apply_sum (ℛ k a),
    (isUnimodular_iff_modularChar_eq_counitAlgHom (k := k) (H := H)).mp hU]
  simp only [Bialgebra.counitAlgHom_apply, counit_invAntipode, AlgHom.id_apply,
    sum_right_counit_smul_eq (ℛ k a)]

end ModularOperators

/-! ### 3. Larson–Radford, KMN, and AEGN Integral Identities -/

section LarsonRadford

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- **Larson–Radford left-integral coproduct identity**: for any left integral
$t \in \int_H^l$ and any $a \in H$,
$(S(a) \otimes 1)\,\Delta(t) = (1 \otimes a)\,\Delta(t)$
(i.e. $\sum S(a)\,t_{(1)} \otimes t_{(2)} = \sum t_{(1)} \otimes a\,t_{(2)}$). -/
theorem leftIntegral_antipode_mul_comul {t : H} (ht : t ∈ TauCeti.leftIntegral R H) (a : H) :
    (antipode R a ⊗ₜ[R] (1 : H)) * Coalgebra.comul t =
      ((1 : H) ⊗ₜ[R] a) * Coalgebra.comul t := by
  classical
  let ra := ℛ R a
  let P : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := LinearMap.mul' R (H ⊗[R] H) ∘ₗ
    _root_.TensorProduct.map ((TensorProduct.mk R H H).flip 1 ∘ₗ antipode R)
      (LinearMap.mulRight R (Coalgebra.comul (R := R) t))
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq ra
    (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i)))
  have hR : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ R (ra.right i)).index,
      ra.left i ⊗ₜ[R] ((ℛ R (ra.right i)).left j ⊗ₜ[R] (ℛ R (ra.right i)).right j)) =
      (antipode R a ⊗ₜ[R] (1 : H)) * Coalgebra.comul t := by
    have hstep : ∀ i ∈ ra.index, P (∑ j ∈ (ℛ R (ra.right i)).index,
        ra.left i ⊗ₜ[R] ((ℛ R (ra.right i)).left j ⊗ₜ[R] (ℛ R (ra.right i)).right j)) =
        (antipode R (Coalgebra.counit (R := R) (ra.right i) • ra.left i) ⊗ₜ[R] (1 : H)) *
          Coalgebra.comul t := fun i _ ↦ by
      rw [← TensorProduct.tmul_sum, (ℛ R (ra.right i)).eq]
      simp only [P, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearMap.mulRight_apply, LinearMap.mul'_apply]
      rw [← Bialgebra.comul_mul, TauCeti.mem_leftIntegral_iff.mp ht (ra.right i), map_smul,
        mul_smul_comm, ← smul_mul_assoc, TensorProduct.smul_tmul', map_smul]
    rw [map_sum, Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← TensorProduct.sum_tmul,
      ← map_sum, Coalgebra.sum_smul_counit ra]
  have hL : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ R (ra.left i)).index,
      (ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i)) =
      ((1 : H) ⊗ₜ[R] a) * Coalgebra.comul t := by
    have hstep : ∀ i ∈ ra.index, P (∑ j ∈ (ℛ R (ra.left i)).index,
        (ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i)) =
        ((1 : H) ⊗ₜ[R] (Coalgebra.counit (R := R) (ra.left i) • ra.right i)) *
          Coalgebra.comul t := fun i _ ↦ by
      rw [map_sum]
      have hmul : (∑ j ∈ (ℛ R (ra.left i)).index,
          P ((ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i))) =
          ((∑ j ∈ (ℛ R (ra.left i)).index,
            antipode R ((ℛ R (ra.left i)).left j) * (ℛ R (ra.left i)).right j) ⊗ₜ[R]
              ra.right i) * Coalgebra.comul t := by
        rw [TensorProduct.sum_tmul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [P]
        rw [← mul_assoc]
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul, sum_antipode_mul_eq_smul (ℛ R (ra.left i)), TensorProduct.smul_tmul]
    rw [map_sum, Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← TensorProduct.tmul_sum,
      Coalgebra.sum_counit_smul ra]
  exact hR.symm.trans (hc.symm.trans hL)

/-- Sweedler-sum form of `HopfAlgebra.leftIntegral_antipode_mul_comul` along any coproduct
representation `rt : Coalgebra.Repr R t ι`:
$\sum_i (S(a)\,t_{1, i}) \otimes t_{2, i} = \sum_i t_{1, i} \otimes (a\,t_{2, i})$. -/
theorem leftIntegral_antipode_mul_comul_sum {t : H} (ht : t ∈ TauCeti.leftIntegral R H) (a : H)
    {ι : Type*} (rt : Coalgebra.Repr R t ι) :
    ∑ i ∈ rt.index, (antipode R a * rt.left i) ⊗ₜ[R] rt.right i =
      ∑ i ∈ rt.index, rt.left i ⊗ₜ[R] (a * rt.right i) := by
  have h := leftIntegral_antipode_mul_comul ht a
  rw [← rt.eq] at h
  simpa only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] using h

end LarsonRadford

section KMNAndAEGN

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Kashina–Montgomery–Ng left-integral right-multiplication coproduct identity**: for any left
integral $t \in \int_H^l$ and any $a \in H$,
$\Delta(t)\,(a \otimes 1) = \Delta(t)\,(1 \otimes \mathrm{modularShiftLeft}(a))$ (i.e.
$\sum t_{(1)}\,a \otimes t_{(2)} = \sum t_{(1)} \otimes t_{(2)}\,\alpha_H(a_{(1)})\,S(a_{(2)})$). -/
theorem leftIntegral_comul_mul_right {t : H} (ht : t ∈ TauCeti.leftIntegral k H) (a : H) :
    Coalgebra.comul t * (a ⊗ₜ[k] (1 : H)) =
      Coalgebra.comul t * ((1 : H) ⊗ₜ[k] modularShiftLeft k H a) := by
  classical
  let ra := ℛ k a
  let P : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H := LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    _root_.TensorProduct.map
      (LinearMap.mulLeft k (Coalgebra.comul (R := k) t) ∘ₗ (TensorProduct.mk k H H).flip 1)
      (TensorProduct.mk k H H 1 ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H)
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq ra
    (fun i ↦ ℛ k (ra.left i)) (fun i ↦ ℛ k (ra.right i)))
  have hR : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ k (ra.right i)).index,
      ra.left i ⊗ₜ[k] ((ℛ k (ra.right i)).left j ⊗ₜ[k] (ℛ k (ra.right i)).right j)) =
      Coalgebra.comul t * (a ⊗ₜ[k] (1 : H)) := by
    have hstep : ∀ i ∈ ra.index, P (∑ j ∈ (ℛ k (ra.right i)).index,
        ra.left i ⊗ₜ[k] ((ℛ k (ra.right i)).left j ⊗ₜ[k] (ℛ k (ra.right i)).right j)) =
        Coalgebra.comul t * ((Coalgebra.counit (R := k) (ra.right i) • ra.left i) ⊗ₜ[k] (1 : H)) :=
      fun i _ ↦ by
        rw [map_sum]
        have hmul : (∑ j ∈ (ℛ k (ra.right i)).index,
            P (ra.left i ⊗ₜ[k] ((ℛ k (ra.right i)).left j ⊗ₜ[k] (ℛ k (ra.right i)).right j))) =
            Coalgebra.comul t * (ra.left i ⊗ₜ[k] (1 : H)) *
              ((1 : H) ⊗ₜ[k] (∑ j ∈ (ℛ k (ra.right i)).index,
                (ℛ k (ra.right i)).left j * antipode k ((ℛ k (ra.right i)).right j))) := by
          rw [TensorProduct.tmul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hmul, sum_mul_antipode_eq_smul (ℛ k (ra.right i)), TensorProduct.tmul_smul,
          show ((1 : H) ⊗ₜ[k] (1 : H) : H ⊗[k] H) = 1 from rfl, mul_smul_comm, mul_one,
          ← mul_smul_comm, TensorProduct.smul_tmul']
    rw [map_sum, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← TensorProduct.sum_tmul,
      Coalgebra.sum_smul_counit ra]
  have hL : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ k (ra.left i)).index,
      (ℛ k (ra.left i)).left j ⊗ₜ[k] ((ℛ k (ra.left i)).right j ⊗ₜ[k] ra.right i)) =
      Coalgebra.comul t * ((1 : H) ⊗ₜ[k] modularShiftLeft k H a) := by
    have hstep : ∀ i ∈ ra.index, P (∑ j ∈ (ℛ k (ra.left i)).index,
        (ℛ k (ra.left i)).left j ⊗ₜ[k] ((ℛ k (ra.left i)).right j ⊗ₜ[k] ra.right i)) =
        Coalgebra.comul t *
          ((1 : H) ⊗ₜ[k] (modularChar k H (ra.left i) • antipode k (ra.right i))) := fun i _ ↦ by
      rw [map_sum]
      have hmul : (∑ j ∈ (ℛ k (ra.left i)).index,
          P ((ℛ k (ra.left i)).left j ⊗ₜ[k] ((ℛ k (ra.left i)).right j ⊗ₜ[k] ra.right i))) =
          Coalgebra.comul t *
            (Coalgebra.comul (ra.left i) * ((1 : H) ⊗ₜ[k] antipode k (ra.right i))) := by
        rw [← (ℛ k (ra.left i)).eq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [P]
        rw [mul_assoc]
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul, ← mul_assoc, ← Bialgebra.comul_mul, mul_eq_modularChar_smul ht (ra.left i),
        map_smul, smul_mul_assoc, ← mul_smul_comm, TensorProduct.tmul_smul]
    rw [map_sum, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← TensorProduct.tmul_sum,
      ← modularShiftLeft_apply_sum ra]
  exact hR.symm.trans (hc.symm.trans hL)

/-- Sweedler-sum form of `HopfAlgebra.leftIntegral_comul_mul_right` along coproduct representations
`rt : Coalgebra.Repr k t ι` and `ra : Coalgebra.Repr k a κ`. -/
theorem leftIntegral_comul_mul_right_sum {t : H} (ht : t ∈ TauCeti.leftIntegral k H) (a : H)
    {ι κ : Type*} (rt : Coalgebra.Repr k t ι) (ra : Coalgebra.Repr k a κ) :
    ∑ i ∈ rt.index, (rt.left i * a) ⊗ₜ[k] rt.right i =
      ∑ i ∈ rt.index, ∑ j ∈ ra.index,
        rt.left i ⊗ₜ[k]
          (rt.right i * (modularChar k H (ra.left j) • antipode k (ra.right j))) := by
  have h := leftIntegral_comul_mul_right ht a
  rw [← rt.eq, modularShiftLeft_apply_sum ra] at h
  simp only [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    TensorProduct.tmul_sum] at h
  exact h.trans <| Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; simp

/-- **AEGN inverse-antipode strong right invariance**: for any right-invariant integral
$\varphi \colon H \to_k k$ and elements $a, b \in H$,
$\sum_j \varphi(a\,b_{1, j})\,b_{2, j} = \sum_i \varphi(a_{1, i}\,b)\,S^{-1}(a_{2, i})$. -/
theorem isRightInvariantIntegral_strong_invariance_invAntipode {φ : H →ₗ[k] k}
    (hφ : φ.IsRightInvariantIntegral) {a b : H} {ι κ : Type*}
    (ra : Coalgebra.Repr k a ι) (rb : Coalgebra.Repr k b κ) :
    ∑ j ∈ rb.index, φ (a * rb.left j) • rb.right j =
      ∑ i ∈ ra.index, φ (ra.left i * b) • invAntipode k H (ra.right i) := by
  have h := congrArg (invAntipode k H) (hφ.strong_invariance ra rb).symm
  simpa only [map_sum, map_smul, invAntipode_antipode] using h

/-- `TauCeti.IsRightCointegral` form of
`HopfAlgebra.isRightInvariantIntegral_strong_invariance_invAntipode`. -/
theorem isRightCointegral_strong_invariance_invAntipode {φ : Module.Dual k H}
    (hφ : TauCeti.IsRightCointegral φ) {a b : H} {ι κ : Type*}
    (ra : Coalgebra.Repr k a ι) (rb : Coalgebra.Repr k b κ) :
    ∑ j ∈ rb.index, φ (a * rb.left j) • rb.right j =
      ∑ i ∈ ra.index, φ (ra.left i * b) • invAntipode k H (ra.right i) :=
  isRightInvariantIntegral_strong_invariance_invAntipode
    (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hφ) ra rb

end KMNAndAEGN

/-! ### 4. Cointegral Pairing, Reconstruction, Radford's Trace Formula, and Nakayama Shift -/

section RadfordTraceAndShift

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Normalized left-integral / right-cointegral antipode pairing**: if $\varphi \colon H \to_k k$
is a right-invariant integral and $t \in \int_H^l$ satisfies $\varphi(t) = 1$, then
$\varphi(S(t)) = 1$. -/
theorem isRightInvariantIntegral_antipode_eq_self_of_leftIntegral {φ : H →ₗ[k] k}
    (hφ : φ.IsRightInvariantIntegral) {t : H} (ht : t ∈ TauCeti.leftIntegral k H)
    (hφt : φ t = 1) : φ (antipode k t) = 1 := by
  classical
  let rt := ℛ k t
  have hSt_right : antipode k t ∈ TauCeti.rightIntegral k H :=
    TauCeti.antipode_mem_rightIntegral ht
  have ht_ne : t ≠ 0 := by rintro rfl; simp at hφt
  have hSt_ne : antipode k t ≠ 0 := fun h0 ↦ ht_ne <|
    (TauCeti.antipode_bijective k H).injective (h0.trans (map_zero (antipode k)).symm)
  have hrec := hφ.sum_apply_mul_smul_antipode ht hφt rt (antipode k t)
  have hterm : ∀ i ∈ rt.index, φ (antipode k t * rt.left i) • antipode k (rt.right i) =
      φ (antipode k t) • antipode k (Coalgebra.counit (R := k) (rt.left i) • rt.right i) :=
    fun i _ ↦ by
      rw [TauCeti.mem_rightIntegral_iff.mp hSt_right (rt.left i), map_smul, map_smul, smul_eq_mul,
        mul_comm, ← smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← map_sum, Coalgebra.sum_counit_smul rt]
    at hrec
  exact eq_of_sub_eq_zero ((smul_eq_zero.mp
    (by rw [sub_smul, one_smul, hrec, sub_self])).resolve_right hSt_ne)

/-- **Left-leg reconstruction from a normalized $(\varphi, t)$ pair**: for any right-invariant
integral $\varphi \colon H \to_k k$, any left integral $t \in \int_H^l$ with $\varphi(t) = 1$,
any coproduct representation `rt : Coalgebra.Repr k t ι`, and any $x \in H$,
$\sum_i \varphi(S(t_{2, i})\,x)\,t_{1, i} = x$. -/
theorem sum_isRightInvariantIntegral_antipode_mul_smul_left {φ : H →ₗ[k] k}
    (hφ : φ.IsRightInvariantIntegral) {t : H} (ht : t ∈ TauCeti.leftIntegral k H)
    (hφt : φ t = 1) {ι : Type*} (rt : Coalgebra.Repr k t ι) (x : H) :
    ∑ i ∈ rt.index, φ (antipode k (rt.right i) * x) • rt.left i = x := by
  have hL : TauCeti.IsLeftCointegral (φ ∘ₗ antipode k) :=
    (isLeftCointegral_comp_antipode_iff (TauCeti.antipode_bijective k H) φ).mpr
      ((TauCeti.isRightCointegral_def φ).mpr (LinearMap.isRightInvariantIntegral_iff.mp hφ))
  have hφSt : φ (antipode k t) = 1 :=
    isRightInvariantIntegral_antipode_eq_self_of_leftIntegral hφ ht hφt
  have hint := congrArg ((TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H)
    (leftIntegral_comul_antipode_intertwine ht x)
  rw [← rt.eq] at hint
  simp only [map_sum, _root_.TensorProduct.map_tmul, LinearMap.id_apply, Finset.mul_sum,
    Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.comp_apply,
    LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] at hint
  have hlhs : ∑ i ∈ rt.index, φ (antipode k (rt.right i)) • (x * rt.left i) = x := by
    calc ∑ i ∈ rt.index, φ (antipode k (rt.right i)) • (x * rt.left i)
        = x * ∑ i ∈ rt.index, (φ ∘ₗ antipode k) (rt.right i) • rt.left i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul_comm _ _ _).symm
      _ = x * (φ (antipode k t) • (1 : H)) := by rw [hL.sum rt, LinearMap.comp_apply]
      _ = x := by rw [hφSt, one_smul, mul_one]
  exact hint.symm.trans hlhs

/-- **Radford's trace formula**: for any right-invariant integral $\varphi \colon H \to_k k$,
any left integral $t \in \int_H^l$ with $\varphi(t) = 1$, any $k$-linear endomorphism
$f \colon H \to_k H$, and any coproduct representation `rt : Coalgebra.Repr k t ι`,
$\mathrm{tr}(f) = \sum_i \varphi(S(t_{2, i})\,f(t_{1, i}))$. -/
theorem trace_eq_rightIntegral_antipode_mul {φ : H →ₗ[k] k}
    (hφ : φ.IsRightInvariantIntegral) {t : H} (ht : t ∈ TauCeti.leftIntegral k H)
    (hφt : φ t = 1) (f : H →ₗ[k] H) {ι : Type*} (rt : Coalgebra.Repr k t ι) :
    LinearMap.trace k H f = ∑ i ∈ rt.index, φ (antipode k (rt.right i) * f (rt.left i)) := by
  let w : Module.Dual k H ⊗[k] H :=
    ∑ i ∈ rt.index, (φ ∘ₗ LinearMap.mulLeft k (antipode k (rt.right i))) ⊗ₜ[k] f (rt.left i)
  have hw : dualTensorHom k H H w = f := by
    ext x
    calc dualTensorHom k H H w x
        = ∑ i ∈ rt.index, φ (antipode k (rt.right i) * x) • f (rt.left i) := by
          simp [w, map_sum, LinearMap.sum_apply]
      _ = f (∑ i ∈ rt.index, φ (antipode k (rt.right i) * x) • rt.left i) := by
          simp [map_sum, map_smul]
      _ = f x := congrArg f (sum_isRightInvariantIntegral_antipode_mul_smul_left hφ ht hφt rt x)
  have htr : LinearMap.trace k H (dualTensorHom k H H w) = contractLeft k H w :=
    LinearMap.trace_eq_contract_apply k H w
  rw [hw] at htr
  exact htr.trans (by simp [w, map_sum])

/-- **Radford's cyclic / Nakayama shift formula**: for any right-invariant integral
$\varphi \colon H \to_k k$ and any $a, b \in H$,
$\varphi(a b) = \varphi(\mathrm{modularShiftRight}(b)\,a)$
(i.e. $\varphi(a b) = \varphi(\alpha_H(b_{(1)})\,S^2(b_{(2)})\,a)$). -/
theorem isRightInvariantIntegral_mul_comm_modularShiftRight {φ : H →ₗ[k] k}
    (hφ : φ.IsRightInvariantIntegral) (a b : H) :
    φ (a * b) = φ (modularShiftRight k H b * a) := by
  by_cases h0 : φ = 0
  · subst h0; simp
  classical
  obtain ⟨⟨t, ht⟩, hφt, _⟩ :=
    (hφ.isFrobeniusFunctional h0).existsUnique_leftIntegral_apply_eq_one
  let rt := ℛ k t
  let Ψ : H ⊗[k] H →ₗ[k] k := TensorProduct.lift <| LinearMap.mk₂ k
    (fun x y ↦ φ x * φ (antipode k y * a))
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [add_mul, mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm])
  have hkmn := congrArg Ψ (leftIntegral_comul_mul_right ht b)
  rw [← rt.eq] at hkmn
  have hlhs : Ψ ((∑ i ∈ rt.index, rt.left i ⊗ₜ[k] rt.right i) * (b ⊗ₜ[k] (1 : H))) =
      φ (a * b) := by
    calc Ψ ((∑ i ∈ rt.index, rt.left i ⊗ₜ[k] rt.right i) * (b ⊗ₜ[k] (1 : H)))
        = ∑ i ∈ rt.index, φ (rt.left i * b) * φ (antipode k (rt.right i) * a) := by
          simp [Ψ, Finset.sum_mul, map_sum]
      _ = φ ((∑ i ∈ rt.index, φ (antipode k (rt.right i) * a) • rt.left i) * b) := by
          simp [Finset.sum_mul, map_sum, mul_comm]
      _ = φ (a * b) :=
          congrArg (fun z ↦ φ (z * b))
            (sum_isRightInvariantIntegral_antipode_mul_smul_left hφ ht hφt rt a)
  have hrhs : Ψ ((∑ i ∈ rt.index, rt.left i ⊗ₜ[k] rt.right i) *
      ((1 : H) ⊗ₜ[k] modularShiftLeft k H b)) = φ (modularShiftRight k H b * a) := by
    calc Ψ ((∑ i ∈ rt.index, rt.left i ⊗ₜ[k] rt.right i) *
          ((1 : H) ⊗ₜ[k] modularShiftLeft k H b))
        = ∑ i ∈ rt.index,
            φ (rt.left i) *
              φ (antipode k (modularShiftLeft k H b) * antipode k (rt.right i) * a) := by
          simp [Ψ, Finset.sum_mul, map_sum, antipode_mul_antidistrib]
      _ = φ (antipode k (modularShiftLeft k H b) *
            antipode k (∑ i ∈ rt.index, φ (rt.left i) • rt.right i) * a) := by
          simp [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul]
      _ = φ (modularShiftRight k H b * a) := by
          rw [hφ.sum_smul rt, hφt, one_smul, antipode_one, mul_one, antipode_modularShiftLeft]
  exact hlhs.symm.trans (hkmn.trans hrhs)

/-- `TauCeti.IsRightCointegral` form of
`HopfAlgebra.isRightInvariantIntegral_antipode_eq_self_of_leftIntegral`. -/
theorem isRightCointegral_antipode_eq_self_of_leftIntegral {φ : Module.Dual k H}
    (hφ : TauCeti.IsRightCointegral φ) {t : H} (ht : t ∈ TauCeti.leftIntegral k H)
    (hφt : φ t = 1) : φ (antipode k t) = 1 :=
  isRightInvariantIntegral_antipode_eq_self_of_leftIntegral
    (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hφ) ht hφt

/-- `TauCeti.IsRightCointegral` form of
`HopfAlgebra.sum_isRightInvariantIntegral_antipode_mul_smul_left`. -/
theorem sum_isRightCointegral_antipode_mul_smul_left {φ : Module.Dual k H}
    (hφ : TauCeti.IsRightCointegral φ) {t : H} (ht : t ∈ TauCeti.leftIntegral k H)
    (hφt : φ t = 1) {ι : Type*} (rt : Coalgebra.Repr k t ι) (x : H) :
    ∑ i ∈ rt.index, φ (antipode k (rt.right i) * x) • rt.left i = x :=
  sum_isRightInvariantIntegral_antipode_mul_smul_left
    (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hφ) ht hφt rt x

/-- `TauCeti.IsRightCointegral` form of `HopfAlgebra.trace_eq_rightIntegral_antipode_mul`. -/
theorem trace_eq_rightCointegral_antipode_mul {φ : Module.Dual k H}
    (hφ : TauCeti.IsRightCointegral φ) {t : H} (ht : t ∈ TauCeti.leftIntegral k H)
    (hφt : φ t = 1) (f : H →ₗ[k] H) {ι : Type*} (rt : Coalgebra.Repr k t ι) :
    LinearMap.trace k H f = ∑ i ∈ rt.index, φ (antipode k (rt.right i) * f (rt.left i)) :=
  trace_eq_rightIntegral_antipode_mul
    (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hφ) ht hφt f rt

/-- `TauCeti.IsRightCointegral` form of
`HopfAlgebra.isRightInvariantIntegral_mul_comm_modularShiftRight`. -/
theorem isRightCointegral_mul_comm_modularShiftRight {φ : Module.Dual k H}
    (hφ : TauCeti.IsRightCointegral φ) (a b : H) :
    φ (a * b) = φ (modularShiftRight k H b * a) :=
  isRightInvariantIntegral_mul_comm_modularShiftRight
    (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hφ) a b

end RadfordTraceAndShift

/-! ### 5. Nontrivial Unimodular and Non-Unimodular Witnesses -/

namespace SweedlerFour

section FieldWitnesses

variable {k : Type*} [Field k]

/-- Inverse antipode on `g` in `HopfAlgebra.SweedlerFour k` is `g`. -/
@[simp, grind =] theorem invAntipode_g : invAntipode k (SweedlerFour k) g = g := by
  apply (TauCeti.antipode_bijective k (SweedlerFour k)).injective
  simp

/-- Inverse antipode on `x` in `HopfAlgebra.SweedlerFour k` is `gx`. -/
@[simp, grind =] theorem invAntipode_x : invAntipode k (SweedlerFour k) x = gx := by
  apply (TauCeti.antipode_bijective k (SweedlerFour k)).injective
  simp

/-- Inverse antipode on `gx` in `HopfAlgebra.SweedlerFour k` is `-x`. -/
@[simp, grind =] theorem invAntipode_gx : invAntipode k (SweedlerFour k) gx = -x := by
  apply (TauCeti.antipode_bijective k (SweedlerFour k)).injective
  simp

/-- Over any field `k`, the modular character of `SweedlerFour k` vanishes on `x`. -/
@[simp, grind =] theorem modularChar_x : modularChar k (SweedlerFour k) x = 0 := by
  have hmul : modularChar k (SweedlerFour k) x * modularChar k (SweedlerFour k) x = 0 := by
    rw [← map_mul, x_mul_x, map_zero]
  exact mul_self_eq_zero.mp hmul

/-- Over any field `k`, the modular character of `SweedlerFour k` vanishes on `gx`. -/
@[simp, grind =] theorem modularChar_gx : modularChar k (SweedlerFour k) gx = 0 := by
  rw [← g_mul_x, map_mul, modularChar_x, mul_zero]

/-- On `SweedlerFour k`, `modularDagger` sends `g` to `-g`. -/
@[simp, grind =] theorem modularDagger_g :
    modularDagger k (SweedlerFour k) g = -g := by
  change (modularDagger k (SweedlerFour k)).toLinearMap g = -g
  rw [modularDagger_def, LinearMap.comp_apply, LinearMap.comp_apply, comul_g]
  simp

/-- On `SweedlerFour k`, `modularDagger` sends `x` to `x`. -/
@[simp, grind =] theorem modularDagger_x :
    modularDagger k (SweedlerFour k) x = x := by
  change (modularDagger k (SweedlerFour k)).toLinearMap x = x
  rw [modularDagger_def, LinearMap.comp_apply, LinearMap.comp_apply, comul_x]
  simp [map_add]

/-- On `SweedlerFour k`, `modularDagger` sends `gx` to `-gx`. -/
@[simp, grind =] theorem modularDagger_gx :
    modularDagger k (SweedlerFour k) gx = -gx := by
  rw [← g_mul_x, map_mul, modularDagger_g, modularDagger_x, neg_mul, g_mul_x]

/-- Whenever `(2 : k) ≠ 0`, `modularDagger` on `SweedlerFour k` is distinct from `AlgHom.id`. -/
theorem modularDagger_ne_id (h2 : (2 : k) ≠ 0) :
    modularDagger k (SweedlerFour k) ≠ AlgHom.id k (SweedlerFour k) := by
  intro h
  have hg := congrArg cg (AlgHom.congr_fun h (g : SweedlerFour k))
  simp only [modularDagger_g, neg_cg, g_cg, AlgHom.id_apply] at hg
  exact h2 ((one_add_one_eq_two.symm.trans (congrArg (· + (1 : k)) hg.symm)).trans
    (neg_add_cancel 1))

/-- The coordinate functional `cxHom` on `SweedlerFour k` is a right-invariant integral. -/
theorem isRightInvariantIntegral_cxHom :
    (cxHom : SweedlerFour k →ₗ[k] k).IsRightInvariantIntegral := by
  rw [LinearMap.isRightInvariantIntegral_iff]
  have heq : (TensorProduct.lid k (SweedlerFour k)).toLinearMap ∘ₗ
      cxHom.rTensor (SweedlerFour k) ∘ₗ Coalgebra.comul =
      LinearMap.toSpanSingleton k (SweedlerFour k) 1 ∘ₗ cxHom := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]; rfl
    · simp; rfl
    · simp [map_add]; rfl
    · simp [map_add]; rfl
  exact fun u ↦ LinearMap.congr_fun heq u

/-- `TauCeti.IsRightCointegral` form of
`HopfAlgebra.SweedlerFour.isRightInvariantIntegral_cxHom`. -/
theorem isRightCointegral_cxHom :
    TauCeti.IsRightCointegral (cxHom : Module.Dual k (SweedlerFour k)) :=
  LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mp isRightInvariantIntegral_cxHom

/-- Sharpness witness on `SweedlerFour k` (`(2 : k) ≠ 0`) showing that in Larson–Radford's
left-integral identity `(S(g) ⊗ 1) * Δ((1 + g) * x) = (1 ⊗ g) * Δ((1 + g) * x)`, left
multiplication by `1 ⊗ g` cannot be replaced by right multiplication `Δ((1 + g) * x) * (1 ⊗ g)`. -/
theorem antipode_mul_comul_ne_comul_mul_right (h2 : (2 : k) ≠ 0) :
    (antipode k (g : SweedlerFour k) ⊗ₜ[k] (1 : SweedlerFour k)) *
        Coalgebra.comul (((1 + g) * x : SweedlerFour k)) ≠
      Coalgebra.comul (((1 + g) * x : SweedlerFour k)) *
        ((1 : SweedlerFour k) ⊗ₜ[k] (g : SweedlerFour k)) := by
  intro h
  have ht : ((1 + g) * x : SweedlerFour k) = x + gx := by rw [add_mul, one_mul, g_mul_x]
  let π : SweedlerFour k ⊗[k] SweedlerFour k →ₗ[k] k :=
    (TensorProduct.lid k k).toLinearMap ∘ₗ _root_.TensorProduct.map c1Hom cxHom
  have hπ := congrArg π h
  rw [ht, map_add, comul_x, comul_gx] at hπ
  simp only [π, antipode_g, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, g_mul_g,
    g_mul_x, g_mul_gx, x_mul_g, gx_mul_g, one_mul, mul_one, map_add, TensorProduct.tmul_neg,
    map_neg, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, c1Hom_apply, cxHom_apply, one_c1, g_c1, x_c1, gx_c1, one_cx, g_cx,
    x_cx, gx_cx, smul_eq_mul, mul_zero, add_zero, zero_add, neg_zero] at hπ
  exact h2 ((one_add_one_eq_two.symm.trans (congrArg (· + (1 : k)) hπ)).trans
    (neg_add_cancel 1))

end FieldWitnesses

end SweedlerFour

/-- Non-vacuity witness on the unimodular group Hopf algebra
`MonoidAlgebra ℚ (Multiplicative (ZMod 2))`: exhibits a normalized pair `(φ, t)` satisfying
`φ.IsRightInvariantIntegral`, `t ∈ leftIntegral`, `φ t = 1`, `φ (S t) = 1`, unimodular
specializations `modularShiftLeft = antipode` and `modularDagger = AlgHom.id`, and Radford's trace
formula `trace id = 2`. -/
theorem exists_unimodular_radford_witness_monoidAlgebra :
    ∃ (φ : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ)
      (t : MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
      φ.IsRightInvariantIntegral ∧
      t ∈ TauCeti.leftIntegral ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      φ t = 1 ∧ φ (antipode ℚ t) = 1 ∧
      modularShiftLeft ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = antipode ℚ ∧
      modularDagger ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
        AlgHom.id ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      LinearMap.trace ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) LinearMap.id = 2 := by
  let φ : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ :=
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).coord 1
  let t : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
    ∑ a : Multiplicative (ZMod 2), MonoidAlgebra.single a (1 : ℚ)
  have hφ : φ.IsRightInvariantIntegral :=
    LinearMap.isRightInvariantIntegral_iff.mpr
      ((TauCeti.isRightCointegral_def φ).mp TauCeti.isRightCointegral_monoidAlgebra_coord_one)
  have ht : t ∈ TauCeti.leftIntegral ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
    MonoidAlgebra.sum_single_one_mem_leftIntegral ℚ (Multiplicative (ZMod 2))
  have hφt : φ t = 1 := by
    simp [φ, t, map_sum, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have htr : LinearMap.trace ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) LinearMap.id = 2 := by
    rw [LinearMap.trace_id,
      Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ), hcard]
    norm_num
  exact ⟨φ, t, hφ, ht, hφt, isRightInvariantIntegral_antipode_eq_self_of_leftIntegral hφ ht hφt,
    modularShiftLeft_eq_antipode_of_isUnimodular ℚ _
      (MonoidAlgebra.isUnimodular ℚ (Multiplicative (ZMod 2))),
    modularDagger_eq_id_of_isUnimodular ℚ _
      (MonoidAlgebra.isUnimodular ℚ (Multiplicative (ZMod 2))), htr⟩

/-- Non-vacuity and non-unimodular separation witness on Sweedler's four-dimensional Hopf algebra
`HopfAlgebra.SweedlerFour ℚ`: exhibits a normalized pair `(φ, t)` (`cxHom` and `(1 + g) * x`)
with `φ t = 1`, `φ (S t) = 1`, `modularDagger ≠ AlgHom.id`, nontrivial Nakayama shift
`φ (x * g) = 0 = φ (modularShiftRight g * x)`, and Radford's trace formula `trace id = 4`. -/
theorem exists_nonunimodular_radford_witness_sweedlerFour :
    ∃ (φ : SweedlerFour ℚ →ₗ[ℚ] ℚ) (t : SweedlerFour ℚ),
      φ.IsRightInvariantIntegral ∧
      t ∈ TauCeti.leftIntegral ℚ (SweedlerFour ℚ) ∧
      φ t = 1 ∧ φ (antipode ℚ t) = 1 ∧
      modularDagger ℚ (SweedlerFour ℚ) ≠ AlgHom.id ℚ (SweedlerFour ℚ) ∧
      φ (SweedlerFour.x * SweedlerFour.g) =
        φ (modularShiftRight ℚ (SweedlerFour ℚ) SweedlerFour.g * SweedlerFour.x) ∧
      LinearMap.trace ℚ (SweedlerFour ℚ) LinearMap.id = 4 := by
  let φ : SweedlerFour ℚ →ₗ[ℚ] ℚ := SweedlerFour.cxHom
  let t : SweedlerFour ℚ := (1 + SweedlerFour.g) * SweedlerFour.x
  have hφ : φ.IsRightInvariantIntegral := SweedlerFour.isRightInvariantIntegral_cxHom
  have ht : t ∈ TauCeti.leftIntegral ℚ (SweedlerFour ℚ) :=
    SweedlerFour.one_add_g_mul_x_mem_leftIntegral
  have hφt : φ t = 1 := by simp [φ, t]
  have htr : LinearMap.trace ℚ (SweedlerFour ℚ) LinearMap.id = 4 := by
    rw [LinearMap.trace_id, SweedlerFour.finrank_eq_four]
    norm_num
  exact ⟨φ, t, hφ, ht, hφt, isRightInvariantIntegral_antipode_eq_self_of_leftIntegral hφ ht hφt,
    SweedlerFour.modularDagger_ne_id two_ne_zero,
    isRightInvariantIntegral_mul_comm_modularShiftRight hφ SweedlerFour.x SweedlerFour.g, htr⟩

end HopfAlgebra

namespace BialgEquiv

section HopfEquiv

variable {k H K : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- Every $k$-bialgebra isomorphism $e \colon H \simeq_{\mathrm{bialg}} K$ between
finite-dimensional $k$-Hopf algebras commutes with `HopfAlgebra.invAntipode`. -/
@[simp, grind =] theorem map_invAntipode (e : H ≃ₐc[k] K) (a : H) :
    e (HopfAlgebra.invAntipode k H a) = HopfAlgebra.invAntipode k K (e a) := by
  apply (TauCeti.antipode_bijective k K).injective
  rw [← BialgHomClass.map_antipode e, HopfAlgebra.antipode_invAntipode,
    HopfAlgebra.antipode_invAntipode]

/-- Every $k$-bialgebra isomorphism $e \colon H \simeq_{\mathrm{bialg}} K$ between
finite-dimensional $k$-Hopf algebras preserves the distinguished modular character:
$\alpha_K(e(h)) = \alpha_H(h)$. -/
@[simp, grind =] theorem map_modularChar (e : H ≃ₐc[k] K) (h : H) :
    HopfAlgebra.modularChar k K (e h) = HopfAlgebra.modularChar k H h := by
  have hnt : Nontrivial (TauCeti.leftIntegral k H) := Module.nontrivial_of_finrank_pos
    (by rw [TauCeti.finrank_leftIntegral k H]; exact Nat.zero_lt_one)
  obtain ⟨t₀, ht₀_ne⟩ := exists_ne (0 : TauCeti.leftIntegral k H)
  have het_mem : e t₀.val ∈ TauCeti.leftIntegral k K := e.apply_mem_leftIntegral_iff.mpr t₀.property
  have het_ne : e t₀.val ≠ 0 := fun h0 ↦
    ht₀_ne <| Subtype.ext <| e.injective (h0.trans (map_zero e).symm)
  exact (HopfAlgebra.eq_modularChar_apply_of_mul_eq_smul het_mem het_ne <| by
    rw [← map_mul, HopfAlgebra.mul_eq_modularChar_smul t₀.property h, map_smul]).symm

/-- Every $k$-bialgebra isomorphism $e \colon H \simeq_{\mathrm{bialg}} K$ between
finite-dimensional $k$-Hopf algebras intertwines `HopfAlgebra.modularDagger`:
$e(a^\dagger) = (e(a))^\dagger$. -/
@[simp, grind =] theorem map_modularDagger (e : H ≃ₐc[k] K) (a : H) :
    e (HopfAlgebra.modularDagger k H a) = HopfAlgebra.modularDagger k K (e a) := by
  classical
  let ra := ℛ k a
  let rea : Coalgebra.Repr k (e a) _ :=
    { index := ra.index
      left := fun i ↦ e (ra.left i)
      right := fun i ↦ e (ra.right i)
      eq := by
        rw [← CoalgHomClass.map_comp_comul_apply (R := k) e a, ← ra.eq, map_sum]
        rfl }
  rw [HopfAlgebra.modularDagger_apply_sum ra, HopfAlgebra.modularDagger_apply_sum rea, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ← e.map_invAntipode, e.map_modularChar]

end HopfEquiv

end BialgEquiv
