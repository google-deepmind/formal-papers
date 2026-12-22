module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Positive Cones, Euler's Homogeneous Function Theorem, and Fundamental Tensors

This module develops the coordinate-free differential calculus of positive cones, positively
homogeneous maps of arbitrary real degree $p \in \mathbb{R}$, Euler's homogeneous function theorem
and its open-cone converse characterization, and the fundamental tensor (fiber Hessian) of conic
Lagrangians on real normed spaces:

- **Positive cones (`LorentzFinsler.IsPosCone`)**: stability of subsets $C \subseteq E$ under
  strictly positive real scaling $t \bullet v$ ($t > 0$) at minimal `[SMul ℝ E]` generality, closed
  under intersections, unions, linear preimages and images, punctured modules $E \setminus \{0\}$,
  and the chronological future light cone `TauCeti.futureCone E`.
- **Positively homogeneous maps (`LorentzFinsler.IsPosHomogeneousOn`)**: maps $f : E \to F$
  satisfying $f(t \bullet v) = t^p \bullet f(v)$ for $v \in C$ and $t > 0$, closed under domain
  restriction, vector-space operations, scalar products, squares, guarded real powers, linear
  precomposition, continuous linear maps of degree $1$, and `TauCeti.minkowskiNormSq` of degree $2$.
- **Euler's homogeneous function theorem and converse**: forward radial identity
  $Df_v(v) = p \bullet f(v)$ at any differentiable point $v \in C$ or under local radial membership
  near $1$, derivative degree drop from $p$ to $p - 1$, and the full converse characterization
  `LorentzFinsler.IsPosCone.isPosHomogeneousOn_iff_fderiv_apply_self` on open positive cones.
- **Fundamental tensor and Euler--Finsler identities (`LorentzFinsler.fundamentalTensor`)**:
  the second Fréchet derivative $g_v = D(DL)_v : E \to \mathcal{L}(E, \mathbb{R})$, canonical
  bridges to `TauCeti.legendreMap` and `TauCeti.fiberHessian`, Schwarz symmetry, degree-$0$
  homogeneity, radial contractions $g_v(v, w) = DL_v(w) = g_v(w, v)$ and $g_v(v, v) = 2 L(v)$,
  vanishing radial derivative $D(v' \mapsto g_{v'})_v(v) = 0$ for $C^3$ Lagrangians, and degree-$1$
  radial degeneracy at every nonzero cone vector.

## Main declarations

- `LorentzFinsler.IsPosCone`: subsets stable under scaling by strictly positive reals.
- `LorentzFinsler.IsPosHomogeneousOn`: maps positively homogeneous of real degree `p` on a set `C`.
- `LorentzFinsler.IsPosHomogeneousOn.fderiv_apply_self`: forward Euler radial derivative identity.
- `LorentzFinsler.IsPosHomogeneousOn.fderiv`: Fréchet differentiation lowers homogeneity degree by
  `1` on an open positive cone.
- `LorentzFinsler.IsPosCone.isPosHomogeneousOn_iff_fderiv_apply_self`: Euler's differential
  characterization of positive `p`-homogeneity on an open positive cone.
- `LorentzFinsler.fundamentalTensor`: second Fréchet derivative `fderiv ℝ (fderiv ℝ L) v` of a
  conic Lagrangian `L : E → ℝ`, bridged via
  `LorentzFinsler.fiberHessian_constBase_eq_fundamentalTensor`.
- `LorentzFinsler.fundamentalTensor_apply_self_left`,
  `LorentzFinsler.fundamentalTensor_apply_self_right`,
  `LorentzFinsler.fundamentalTensor_apply_self_self`,
  `LorentzFinsler.fderiv_fundamentalTensor_apply_self`: Euler--Finsler identities in degree `2`.
- `LorentzFinsler.not_isInvertible_fundamentalTensor_of_one_homogeneous`: radial degeneracy of the
  fundamental tensor of any `C^2` positively `1`-homogeneous functional at nonzero cone points.
-/

public section

open Filter Set
open scoped Topology Manifold ContDiff

namespace PaperLib.LorentzFinsler

/-! ### 1. Positive Cones -/

section PosConeSMul

variable {E : Type*} [SMul ℝ E]

/-- A subset `C` of a type `E` with a real scalar action is a *positive cone* if `t • v ∈ C`
whenever `v ∈ C` and `0 < t`. Neither `0 ∈ C` nor `0 ∉ C` is imposed. -/
@[expose] def IsPosCone (C : Set E) : Prop :=
  ∀ ⦃v : E⦄, v ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • v ∈ C

/-- Definitional formula for `LorentzFinsler.IsPosCone`. -/
theorem isPosCone_def (C : Set E) :
    IsPosCone C = (∀ ⦃v : E⦄, v ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • v ∈ C) :=
  rfl

/-- Characterization of `LorentzFinsler.IsPosCone` by stability under strictly positive real
scaling. -/
@[grind =]
theorem isPosCone_iff {C : Set E} :
    IsPosCone C ↔ ∀ ⦃v : E⦄, v ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • v ∈ C :=
  Iff.rfl

/-- The empty subset is vacuously a positive cone. -/
theorem isPosCone_empty : IsPosCone (∅ : Set E) :=
  fun _ hv _ _ ↦ False.elim hv

/-- The whole carrier `Set.univ` is a positive cone. -/
theorem isPosCone_univ : IsPosCone (Set.univ : Set E) :=
  fun _ _ _ _ ↦ mem_univ _

/-- The intersection of two positive cones is a positive cone. -/
theorem IsPosCone.inter {C D : Set E} (hC : IsPosCone C) (hD : IsPosCone D) :
    IsPosCone (C ∩ D) :=
  fun _ hv _ ht ↦ ⟨hC hv.1 ht, hD hv.2 ht⟩

/-- The union of two positive cones is a positive cone. -/
theorem IsPosCone.union {C D : Set E} (hC : IsPosCone C) (hD : IsPosCone D) :
    IsPosCone (C ∪ D) :=
  fun _ hv _ ht ↦ hv.elim (fun h ↦ Or.inl (hC h ht)) (fun h ↦ Or.inr (hD h ht))

/-- An arbitrary indexed intersection of positive cones is a positive cone. -/
theorem isPosCone_iInter {ι : Sort*} {C : ι → Set E} (hC : ∀ i, IsPosCone (C i)) :
    IsPosCone (⋂ i, C i) :=
  fun _ hv _ ht ↦ mem_iInter.mpr fun i ↦ hC i (mem_iInter.mp hv i) ht

/-- The intersection of any family of positive cones is a positive cone. -/
theorem isPosCone_sInter {𝒮 : Set (Set E)} (h𝒮 : ∀ C ∈ 𝒮, IsPosCone C) :
    IsPosCone (⋂₀ 𝒮) :=
  fun _ hv _ ht _ hC ↦ h𝒮 _ hC (hv _ hC) ht

end PosConeSMul

section PosConeModule

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- In any real module, the punctured space `{0}ᶜ` is a positive cone. -/
theorem isPosCone_compl_singleton_zero :
    IsPosCone ({(0 : E)}ᶜ) := by
  intro v hv t ht
  simp only [mem_compl_iff, mem_singleton_iff] at hv ⊢
  exact smul_ne_zero ht.ne' hv

/-- The preimage of a positive cone under an `ℝ`-linear map is a positive cone. -/
theorem IsPosCone.preimage_linearMap {D : Set F} (hD : IsPosCone D) (L : E →ₗ[ℝ] F) :
    IsPosCone (L ⁻¹' D) := by
  intro v hv t ht
  simp only [mem_preimage, map_smul]
  exact hD hv ht

/-- The image of a positive cone under an `ℝ`-linear map is a positive cone. -/
theorem IsPosCone.image_linearMap {C : Set E} (hC : IsPosCone C) (L : E →ₗ[ℝ] F) :
    IsPosCone (L '' C) := by
  rintro _ ⟨v, hv, rfl⟩ t ht
  exact ⟨t • v, hC hv ht, map_smul L t v⟩

end PosConeModule

section FutureCone

variable {E : Type*} [NormedAddCommGroup E]

/-- The chronological future light cone `TauCeti.futureCone E = {(t, x) | ‖x‖ < t}` is open in
`ℝ × E`. -/
theorem isOpen_futureCone : IsOpen (TauCeti.futureCone E) := by
  have heq : TauCeti.futureCone E = {v : ℝ × E | ‖v.2‖ < v.1} :=
    Set.ext fun _ ↦ TauCeti.mem_futureCone
  rw [heq]
  exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst

/-- The origin `(0, 0)` does not belong to `TauCeti.futureCone E`. -/
theorem zero_notMem_futureCone : (0 : ℝ × E) ∉ TauCeti.futureCone E := by
  simp [TauCeti.mem_futureCone]

/-- The unit future timelike vector `(1, 0)` belongs to `TauCeti.futureCone E`. -/
theorem one_zero_mem_futureCone : ((1 : ℝ), (0 : E)) ∈ TauCeti.futureCone E := by
  simp [TauCeti.mem_futureCone]

/-- The future light cone `TauCeti.futureCone E` is a positive cone in `ℝ × E`. -/
theorem isPosCone_futureCone [NormedSpace ℝ E] : IsPosCone (TauCeti.futureCone E) := by
  intro v hv t ht
  rw [TauCeti.mem_futureCone] at hv ⊢
  simp only [Prod.smul_snd, Prod.smul_fst, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul]
  exact mul_lt_mul_of_pos_left hv ht

end FutureCone

/-! ### 2. Positively Homogeneous Maps and Algebraic Closure -/

section PosHomogeneousSMul

variable {E F : Type*} [SMul ℝ E] [SMul ℝ F]

/-- A map `f : E → F` is *positively homogeneous of degree `p`* on `C : Set E` if
`f (t • v) = t ^ p • f v` for every `v ∈ C` and every `t : ℝ` with `0 < t`. -/
@[expose] def IsPosHomogeneousOn (p : ℝ) (C : Set E) (f : E → F) : Prop :=
  ∀ ⦃v : E⦄, v ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → f (t • v) = t ^ p • f v

/-- Definitional formula for `LorentzFinsler.IsPosHomogeneousOn`. -/
theorem isPosHomogeneousOn_def (p : ℝ) (C : Set E) (f : E → F) :
    IsPosHomogeneousOn p C f =
      (∀ ⦃v : E⦄, v ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → f (t • v) = t ^ p • f v) :=
  rfl

/-- Pointwise characterization of `LorentzFinsler.IsPosHomogeneousOn`. -/
@[grind =]
theorem isPosHomogeneousOn_iff {p : ℝ} {C : Set E} {f : E → F} :
    IsPosHomogeneousOn p C f ↔
      ∀ ⦃v : E⦄, v ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → f (t • v) = t ^ p • f v :=
  Iff.rfl

/-- Positive homogeneity is antitone in the domain subset `C`. -/
theorem IsPosHomogeneousOn.mono {p : ℝ} {C D : Set E} {f : E → F}
    (hf : IsPosHomogeneousOn p D f) (hCD : C ⊆ D) :
    IsPosHomogeneousOn p C f :=
  fun _ hv _ ht ↦ hf (hCD hv) ht

/-- Every map is vacuously positively `p`-homogeneous on the empty set. -/
theorem isPosHomogeneousOn_empty (p : ℝ) (f : E → F) : IsPosHomogeneousOn p ∅ f :=
  fun _ hv _ _ ↦ False.elim hv

/-- On a positive cone `C`, positive `p`-homogeneity depends only on the values of `f` on `C`. -/
theorem IsPosHomogeneousOn.congr {p : ℝ} {C : Set E} {f g : E → F}
    (hf : IsPosHomogeneousOn p C f) (hC : IsPosCone C) (hfg : EqOn f g C) :
    IsPosHomogeneousOn p C g := by
  intro v hv t ht
  rw [← hfg (hC hv ht), hf hv ht, hfg hv]

end PosHomogeneousSMul

section PosHomogeneousConst

variable {E F : Type*} [SMul ℝ E]

/-- The constant zero map `fun _ ↦ 0` is positively `p`-homogeneous on any subset `C` for every
real degree `p`. -/
theorem isPosHomogeneousOn_const_zero [Zero F] [SMulZeroClass ℝ F] (p : ℝ) (C : Set E) :
    IsPosHomogeneousOn p C (fun _ : E ↦ (0 : F)) :=
  fun _ _ t _ ↦ (smul_zero (t ^ p)).symm

/-- Every constant map `fun _ ↦ c` is positively `0`-homogeneous on any subset `C`. -/
theorem isPosHomogeneousOn_zero_const [MulAction ℝ F] (C : Set E) (c : F) :
    IsPosHomogeneousOn 0 C (fun _ : E ↦ c) := by
  intro _ _ _ _
  dsimp only
  rw [Real.rpow_zero, one_smul]

end PosHomogeneousConst

section PosHomogeneousModule

variable {E F : Type*} [SMul ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The pointwise sum of two positively `p`-homogeneous maps on `C` is positively `p`-homogeneous
on `C`. -/
theorem IsPosHomogeneousOn.add {p : ℝ} {C : Set E} {f g : E → F}
    (hf : IsPosHomogeneousOn p C f) (hg : IsPosHomogeneousOn p C g) :
    IsPosHomogeneousOn p C (fun x ↦ f x + g x) := by
  intro v hv t ht
  dsimp only
  rw [hf hv ht, hg hv ht, smul_add]

/-- Scalar multiplication of a positively `p`-homogeneous map by a real constant preserves
positive `p`-homogeneity. -/
theorem IsPosHomogeneousOn.const_smul {p : ℝ} {C : Set E} {f : E → F}
    (hf : IsPosHomogeneousOn p C f) (c : ℝ) :
    IsPosHomogeneousOn p C (fun x ↦ c • f x) := by
  intro v hv t ht
  dsimp only
  rw [hf hv ht, smul_comm]

end PosHomogeneousModule

section PosHomogeneousGroup

variable {E F : Type*} [SMul ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The pointwise negation of a positively `p`-homogeneous map on `C` is positively `p`-homogeneous
on `C`. -/
theorem IsPosHomogeneousOn.neg {p : ℝ} {C : Set E} {f : E → F}
    (hf : IsPosHomogeneousOn p C f) :
    IsPosHomogeneousOn p C (fun x ↦ -f x) := by
  intro v hv t ht
  dsimp only
  rw [hf hv ht, smul_neg]

/-- The pointwise difference of two positively `p`-homogeneous maps on `C` is positively
`p`-homogeneous on `C`. -/
theorem IsPosHomogeneousOn.sub {p : ℝ} {C : Set E} {f g : E → F}
    (hf : IsPosHomogeneousOn p C f) (hg : IsPosHomogeneousOn p C g) :
    IsPosHomogeneousOn p C (fun x ↦ f x - g x) := by
  intro v hv t ht
  dsimp only
  rw [hf hv ht, hg hv ht, smul_sub]

end PosHomogeneousGroup

section PosHomogeneousReal

variable {E : Type*} [SMul ℝ E]

/-- The pointwise product of real-valued positively homogeneous maps of degrees `p` and `q` on `C`
is positively homogeneous of degree `p + q` on `C`. -/
theorem IsPosHomogeneousOn.mul {p q : ℝ} {C : Set E} {f g : E → ℝ}
    (hf : IsPosHomogeneousOn p C f) (hg : IsPosHomogeneousOn q C g) :
    IsPosHomogeneousOn (p + q) C (fun x ↦ f x * g x) := by
  intro v hv t ht
  dsimp only
  rw [hf hv ht, hg hv ht, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.rpow_add ht]
  ring

/-- Squaring a real-valued positively `p`-homogeneous map on `C` produces a positively
`(2 * p)`-homogeneous map on `C`. -/
theorem IsPosHomogeneousOn.sq {p : ℝ} {C : Set E} {f : E → ℝ}
    (hf : IsPosHomogeneousOn p C f) :
    IsPosHomogeneousOn (2 * p) C (fun x ↦ f x ^ 2) := by
  have hmul := hf.mul hf
  rw [← two_mul] at hmul
  simpa only [pow_two] using hmul

/-- Raising a strictly positive positively `p`-homogeneous map on `C` to an arbitrary real power
`q : ℝ` produces a positively `(p * q)`-homogeneous map on `C`. -/
theorem IsPosHomogeneousOn.rpow_pos {p : ℝ} {C : Set E} {f : E → ℝ}
    (hf : IsPosHomogeneousOn p C f) (hf_pos : ∀ v ∈ C, 0 < f v) (q : ℝ) :
    IsPosHomogeneousOn (p * q) C (fun x ↦ f x ^ q) := by
  intro v hv t ht
  dsimp only
  rw [hf hv ht, smul_eq_mul, Real.mul_rpow (Real.rpow_nonneg ht.le p) (hf_pos v hv).le,
    ← Real.rpow_mul ht.le, smul_eq_mul]

/-- Raising a nonnegative positively `p`-homogeneous map on `C` to a nonnegative real power
`0 ≤ q` produces a positively `(p * q)`-homogeneous map on `C` without evaluating negative real
powers at `0`. -/
theorem IsPosHomogeneousOn.rpow_nonneg {p q : ℝ} {C : Set E} {f : E → ℝ}
    (hf : IsPosHomogeneousOn p C f) (hf_nonneg : ∀ v ∈ C, 0 ≤ f v) (hq : 0 ≤ q) :
    IsPosHomogeneousOn (p * q) C (fun x ↦ f x ^ q) := by
  intro v hv t ht
  dsimp only
  rcases (hf_nonneg v hv).eq_or_lt with hfv0 | hfv_pos
  · rw [hf hv ht, ← hfv0, smul_eq_mul, mul_zero]
    rcases hq.eq_or_lt with rfl | hq_pos
    · simp
    · simp [Real.zero_rpow hq_pos.ne']
  · rw [hf hv ht, smul_eq_mul, Real.mul_rpow (Real.rpow_nonneg ht.le p) hfv_pos.le,
      ← Real.rpow_mul ht.le, smul_eq_mul]

end PosHomogeneousReal

section PosHomogeneousLinear

variable {G E F : Type*} [AddCommMonoid G] [Module ℝ G] [AddCommMonoid E] [Module ℝ E]

/-- Precomposing a positively `p`-homogeneous map `f` on `C` with an `ℝ`-linear map `L : G →ₗ[ℝ] E`
sending `K` into `C` gives a positively `p`-homogeneous map on `K`. -/
theorem IsPosHomogeneousOn.comp_linearMap_of_mapsTo [SMul ℝ F] {p : ℝ} {C : Set E} {K : Set G}
    {f : E → F} (hf : IsPosHomogeneousOn p C f) (L : G →ₗ[ℝ] E) (hLK : MapsTo L K C) :
    IsPosHomogeneousOn p K (fun x ↦ f (L x)) := by
  intro v hv t ht
  dsimp only
  rw [map_smul, hf (hLK hv) ht]

/-- Precomposing a positively `p`-homogeneous map `f` on `C` with an `ℝ`-linear map `L : G →ₗ[ℝ] E`
gives a positively `p`-homogeneous map on `L ⁻¹' C`. -/
theorem IsPosHomogeneousOn.comp_linearMap [SMul ℝ F] {p : ℝ} {C : Set E} {f : E → F}
    (hf : IsPosHomogeneousOn p C f) (L : G →ₗ[ℝ] E) :
    IsPosHomogeneousOn p (L ⁻¹' C) (fun x ↦ f (L x)) :=
  hf.comp_linearMap_of_mapsTo L (mapsTo_preimage L C)

/-- Precomposing a positively `p`-homogeneous map `f` on `C` with a continuous `ℝ`-linear map
`L : G →L[ℝ] E` gives a positively `p`-homogeneous map on `L ⁻¹' C`. -/
theorem IsPosHomogeneousOn.comp_continuousLinearMap [TopologicalSpace G] [TopologicalSpace E]
    [SMul ℝ F] {p : ℝ} {C : Set E} {f : E → F} (hf : IsPosHomogeneousOn p C f)
    (L : G →L[ℝ] E) :
    IsPosHomogeneousOn p (L ⁻¹' C) (fun x ↦ f (L x)) :=
  hf.comp_linearMap L.toLinearMap

/-- Every `ℝ`-linear map `L : E →ₗ[ℝ] F` is positively `1`-homogeneous on every subset `C`. -/
theorem isPosHomogeneousOn_one_linearMap [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (C : Set E) :
    IsPosHomogeneousOn 1 C L := by
  intro v _ t _
  rw [map_smul, Real.rpow_one]

/-- Every continuous `ℝ`-linear map `L : E →L[ℝ] F` is positively `1`-homogeneous on every subset
`C`. -/
theorem isPosHomogeneousOn_one_continuousLinearMap [TopologicalSpace E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] (L : E →L[ℝ] F) (C : Set E) :
    IsPosHomogeneousOn 1 C L :=
  isPosHomogeneousOn_one_linearMap L.toLinearMap C

end PosHomogeneousLinear

/-- The Minkowski square norm `TauCeti.minkowskiNormSq (t, x) = t ^ 2 - ‖x‖ ^ 2` is positively
`2`-homogeneous on every subset `C` of `ℝ × E`. -/
theorem isPosHomogeneousOn_minkowskiNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set (ℝ × E)) :
    IsPosHomogeneousOn 2 C (TauCeti.minkowskiNormSq (E := E)) := by
  intro v _ t _
  rw [TauCeti.minkowskiNormSq_smul, Real.rpow_two, smul_eq_mul]

/-! ### 3. Euler's Homogeneous Function Theorem and Open-Cone Characterization -/

section EulerTheorem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Forward Euler Homogeneous Function Identity.** If `f : E → F` is positively `p`-homogeneous
on `C`, `v ∈ C`, and `f` is Fréchet differentiable at `v`, then `fderiv ℝ f v v = p • f v`. -/
theorem IsPosHomogeneousOn.fderiv_apply_self {p : ℝ} {C : Set E} {f : E → F} {v : E}
    (hf : IsPosHomogeneousOn p C f) (hv : v ∈ C) (hd : DifferentiableAt ℝ f v) :
    fderiv ℝ f v v = p • f v := by
  have hγ : HasDerivAt (fun t : ℝ ↦ t • v) v 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const v
  have hdf : HasFDerivAt f (fderiv ℝ f v) ((1 : ℝ) • v) := by
    simpa only [one_smul] using hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t • v)) (fderiv ℝ f v v) 1 :=
    hdf.comp_hasDerivAt 1 hγ
  have heq : (fun t : ℝ ↦ f (t • v)) =ᶠ[𝓝 1] (fun t : ℝ ↦ t ^ p • f v) := by
    filter_upwards [Ioi_mem_nhds one_pos] with t ht0
    exact hf hv ht0
  have h2 : HasDerivAt (fun t : ℝ ↦ f (t • v)) (p • f v) 1 := by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p • f v) ((p * (1 : ℝ) ^ (p - 1)) • f v) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).smul_const (f v)
    rw [Real.one_rpow, mul_one] at hrpow
    exact hrpow.congr_of_eventuallyEq heq
  exact h1.unique h2

/-- Scalar-valued forward Euler identity at a differentiable point `v ∈ C`:
`fderiv ℝ g v v = p * g v`. -/
theorem IsPosHomogeneousOn.fderiv_apply_self_real {p : ℝ} {C : Set E} {g : E → ℝ} {v : E}
    (hg : IsPosHomogeneousOn p C g) (hv : v ∈ C) (hd : DifferentiableAt ℝ g v) :
    fderiv ℝ g v v = p * g v := by
  simpa only [smul_eq_mul] using hg.fderiv_apply_self hv hd

/-- Forward Euler identity assuming `t • v ∈ C` for `t` in a neighborhood of `1` in `ℝ`. -/
theorem IsPosHomogeneousOn.fderiv_apply_self_of_eventually_mem {p : ℝ} {C : Set E} {f : E → F}
    {v : E} (hf : IsPosHomogeneousOn p C f) (hd : DifferentiableAt ℝ f v)
    (hmem : ∀ᶠ t : ℝ in 𝓝 1, t • v ∈ C) :
    fderiv ℝ f v v = p • f v :=
  hf.fderiv_apply_self (by simpa only [one_smul] using hmem.self_of_nhds) hd

/-- Scalar-valued forward Euler identity under local radial membership near `1`. -/
theorem IsPosHomogeneousOn.fderiv_apply_self_real_of_eventually_mem {p : ℝ} {C : Set E}
    {g : E → ℝ} {v : E} (hg : IsPosHomogeneousOn p C g) (hd : DifferentiableAt ℝ g v)
    (hmem : ∀ᶠ t : ℝ in 𝓝 1, t • v ∈ C) :
    fderiv ℝ g v v = p * g v := by
  simpa only [smul_eq_mul] using hg.fderiv_apply_self_of_eventually_mem hd hmem

/-- Forward Euler identity on an open set `C` for a `DifferentiableOn` map `f`. -/
theorem IsPosHomogeneousOn.fderiv_apply_self_of_isOpen {p : ℝ} {C : Set E} {f : E → F} {v : E}
    (hf : IsPosHomogeneousOn p C f) (hC_open : IsOpen C) (hd : DifferentiableOn ℝ f C)
    (hv : v ∈ C) :
    fderiv ℝ f v v = p • f v :=
  hf.fderiv_apply_self hv ((hd v hv).differentiableAt (hC_open.mem_nhds hv))

/-- **Derivative Degree Drop.** On an open positive cone `C`, differentiating a positively
`p`-homogeneous differentiable map `f : E → F` scales the Fréchet derivative by `t ^ (p - 1)` for
every `v ∈ C` and `0 < t`. -/
theorem IsPosHomogeneousOn.fderiv_smul {p : ℝ} {C : Set E} {f : E → F}
    (hf : IsPosHomogeneousOn p C f) (hC_open : IsOpen C) (hC_cone : IsPosCone C)
    (hd : DifferentiableOn ℝ f C) {v : E} (hv : v ∈ C) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ f (t • v) = t ^ (p - 1) • fderiv ℝ f v := by
  let S : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have htv : t • v ∈ C := hC_cone hv ht
  have hdfv : DifferentiableAt ℝ f v := (hd v hv).differentiableAt (hC_open.mem_nhds hv)
  have hdftv : DifferentiableAt ℝ f (S v) := by
    simpa only [S, _root_.smul_apply, ContinuousLinearMap.id_apply] using
      (hd (t • v) htv).differentiableAt (hC_open.mem_nhds htv)
  have heq : f ∘ S =ᶠ[𝓝 v] fun x ↦ t ^ p • f x := by
    filter_upwards [hC_open.mem_nhds hv] with x hx
    exact hf hx ht
  have h1 : HasFDerivAt (f ∘ S) ((fderiv ℝ f (S v)).comp S) v :=
    hdftv.hasFDerivAt.comp v S.hasFDerivAt
  have h2 : HasFDerivAt (f ∘ S) (t ^ p • fderiv ℝ f v) v :=
    (hdfv.hasFDerivAt.const_smul (t ^ p)).congr_of_eventuallyEq heq
  have hcomp := h1.unique h2
  ext w
  have hw := congrArg (fun u : F ↦ t⁻¹ • u) (DFunLike.congr_fun hcomp w)
  simp only [S, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hw
  rw [hw, Real.rpow_sub_one ht.ne', div_eq_mul_inv, mul_comm, _root_.smul_apply]

/-- Fréchet differentiation lowers the homogeneity degree of a differentiable positively
`p`-homogeneous map on an open positive cone `C` from `p` to `p - 1`. -/
theorem IsPosHomogeneousOn.fderiv {p : ℝ} {C : Set E} {f : E → F}
    (hf : IsPosHomogeneousOn p C f) (hC_open : IsOpen C) (hC_cone : IsPosCone C)
    (hd : DifferentiableOn ℝ f C) :
    IsPosHomogeneousOn (p - 1) C (fderiv ℝ f) :=
  fun _ hv _ ht ↦ hf.fderiv_smul hC_open hC_cone hd hv ht

/-- **Converse of Euler's Homogeneous Function Theorem.** If `C` is an open positive cone,
`f : E → F` is Fréchet differentiable on `C`, and `fderiv ℝ f v v = p • f v` for all `v ∈ C`,
then `f` is positively `p`-homogeneous on `C`. -/
theorem IsPosCone.isPosHomogeneousOn_of_fderiv_apply_self {p : ℝ} {C : Set E} {f : E → F}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C) (hd : DifferentiableOn ℝ f C)
    (heuler : ∀ v ∈ C, fderiv ℝ f v v = p • f v) :
    IsPosHomogeneousOn p C f := by
  intro v hv t ht
  let φ : ℝ → F := fun s ↦ s ^ (-p) • f (s • v)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ 0 (Ioi 0) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hsv : s • v ∈ C := hC_cone hv hs_pos
    have hdf : DifferentiableAt ℝ f (s • v) :=
      (hd (s • v) hsv).differentiableAt (hC_open.mem_nhds hsv)
    have hray : HasDerivAt (fun r : ℝ ↦ f (r • v)) (fderiv ℝ f (s • v) v) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r • v) v s := by
        simpa only [one_smul] using (hasDerivAt_id' s).smul_const v
      exact hdf.hasFDerivAt.comp_hasDerivAt s hlin
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (-p)) (-p * s ^ (-p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hφ : HasDerivAt φ
        (s ^ (-p) • fderiv ℝ f (s • v) v + (-p * s ^ (-p - 1)) • f (s • v)) s :=
      hrpow.smul hray
    have hv_eq : fderiv ℝ f (s • v) v = s⁻¹ • (p • f (s • v)) := by
      calc
        fderiv ℝ f (s • v) v = fderiv ℝ f (s • v) (s⁻¹ • (s • v)) := by
          rw [inv_smul_smul₀ hs_pos.ne']
        _ = s⁻¹ • fderiv ℝ f (s • v) (s • v) := map_smul _ _ _
        _ = s⁻¹ • (p • f (s • v)) := by rw [heuler (s • v) hsv]
    have hzero : s ^ (-p) • fderiv ℝ f (s • v) v + (-p * s ^ (-p - 1)) • f (s • v) = 0 := by
      rw [hv_eq, smul_smul, smul_smul, ← add_smul, Real.rpow_sub_one hs_pos.ne',
        div_eq_mul_inv]
      have hcoef : s ^ (-p) * s⁻¹ * p + -p * (s ^ (-p) * s⁻¹) = 0 := by ring
      rw [hcoef, zero_smul]
    rw [hzero] at hφ
    exact hφ.hasDerivWithinAt
  have hnorm : ‖φ t - φ 1‖ ≤ 0 * ‖t - 1‖ :=
    (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun _ _ ↦ norm_zero.le) one_pos ht
  have hφ_eq : φ t = φ 1 :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hnorm))
  have hφ1 : φ 1 = f v := by simp [φ]
  have hft : t ^ (-p) • f (t • v) = f v := hφ_eq.trans hφ1
  calc
    f (t • v) = (t ^ p * t ^ (-p)) • f (t • v) := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul]
    _ = t ^ p • (t ^ (-p) • f (t • v)) := (smul_smul _ _ _).symm
    _ = t ^ p • f v := by rw [hft]

/-- **Euler's Homogeneous Function Theorem (Full Open-Cone Equivalence).** On an open positive
cone `C`, a Fréchet differentiable map `f : E → F` is positively `p`-homogeneous if and only if
`fderiv ℝ f v v = p • f v` for every `v ∈ C`. -/
theorem IsPosCone.isPosHomogeneousOn_iff_fderiv_apply_self {p : ℝ} {C : Set E} {f : E → F}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C) (hd : DifferentiableOn ℝ f C) :
    IsPosHomogeneousOn p C f ↔ ∀ v ∈ C, fderiv ℝ f v v = p • f v :=
  ⟨fun hf _ hv ↦ hf.fderiv_apply_self_of_isOpen hC_open hd hv,
    hC_cone.isPosHomogeneousOn_of_fderiv_apply_self hC_open hd⟩

/-- Scalar-valued converse of Euler's theorem on an open positive cone `C`. -/
theorem IsPosCone.isPosHomogeneousOn_of_fderiv_apply_self_real {p : ℝ} {C : Set E} {g : E → ℝ}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C) (hd : DifferentiableOn ℝ g C)
    (heuler : ∀ v ∈ C, fderiv ℝ g v v = p * g v) :
    IsPosHomogeneousOn p C g :=
  hC_cone.isPosHomogeneousOn_of_fderiv_apply_self hC_open hd fun v hv ↦ by
    simpa only [smul_eq_mul] using heuler v hv

/-- Scalar-valued full equivalence of Euler's theorem on an open positive cone `C`. -/
theorem IsPosCone.isPosHomogeneousOn_iff_fderiv_apply_self_real {p : ℝ} {C : Set E} {g : E → ℝ}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C) (hd : DifferentiableOn ℝ g C) :
    IsPosHomogeneousOn p C g ↔ ∀ v ∈ C, fderiv ℝ g v v = p * g v := by
  simpa only [smul_eq_mul] using hC_cone.isPosHomogeneousOn_iff_fderiv_apply_self hC_open hd

end EulerTheorem

/-! ### 4. Fundamental Tensor, Fiber Hessian Bridge, and Euler--Finsler Identities -/

section FundamentalTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *fundamental tensor* (fiber Hessian) of a scalar functional `L : E → ℝ` at velocity `v`,
defined as the second Fréchet derivative `fderiv ℝ (fderiv ℝ L) v : E →L[ℝ] E →L[ℝ] ℝ`. -/
@[expose] noncomputable def fundamentalTensor (L : E → ℝ) (v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ L) v

/-- Definitional formula for `LorentzFinsler.fundamentalTensor`. -/
theorem fundamentalTensor_def (L : E → ℝ) (v : E) :
    fundamentalTensor L v = fderiv ℝ (fderiv ℝ L) v :=
  rfl

/-- Evaluation of `LorentzFinsler.fundamentalTensor` on a pair of vectors `u, w : E`. -/
@[simp, grind =]
theorem fundamentalTensor_apply (L : E → ℝ) (v u w : E) :
    fundamentalTensor L v u w = fderiv ℝ (fderiv ℝ L) v u w :=
  rfl

/-- Negating a scalar functional negates its fundamental tensor at every velocity `v`. -/
theorem fundamentalTensor_neg (L : E → ℝ) (v : E) :
    fundamentalTensor (fun w ↦ -L w) v = -fundamentalTensor L v := by
  have h1 : fderiv ℝ (fun w ↦ -L w) = -(fderiv ℝ L) := funext fun _ ↦ fderiv_neg
  rw [fundamentalTensor_def, h1, fderiv_neg]
  rfl

/-- Scaling a scalar functional by a real constant scales its fundamental tensor by the same
constant at every velocity `v`. -/
theorem fundamentalTensor_const_smul (c : ℝ) (L : E → ℝ) (v : E) :
    fundamentalTensor (fun w ↦ c • L w) v = c • fundamentalTensor L v := by
  have h1 : fderiv ℝ (c • L) = c • fderiv ℝ L := fderiv_const_smul_field (𝕜 := ℝ) (f := L) c
  have h2 : fderiv ℝ (c • fderiv ℝ L) = c • fderiv ℝ (fderiv ℝ L) :=
    fderiv_const_smul_field (𝕜 := ℝ) (F := E →L[ℝ] ℝ) (f := fderiv ℝ L) c
  change fderiv ℝ (fderiv ℝ (c • L)) v = (c • fderiv ℝ (fderiv ℝ L)) v
  rw [h1, h2]

/-- The fundamental tensor of the sum of two `C^2` functionals at `v` is the sum of their
fundamental tensors. -/
theorem fundamentalTensor_add {L₁ L₂ : E → ℝ} {v : E}
    (hL₁ : ContDiffAt ℝ 2 L₁ v) (hL₂ : ContDiffAt ℝ 2 L₂ v) :
    fundamentalTensor (fun w ↦ L₁ w + L₂ w) v =
      fundamentalTensor L₁ v + fundamentalTensor L₂ v := by
  obtain ⟨u₁, hu₁, h'u₁⟩ := hL₁.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨u₂, hu₂, h'u₂⟩ := hL₂.contDiffOn (m := 2) le_rfl (by simp)
  have hd₁ : ∀ᶠ x in 𝓝 v, DifferentiableAt ℝ L₁ x :=
    (h'u₁.differentiableOn two_ne_zero).eventually_differentiableAt hu₁
  have hd₂ : ∀ᶠ x in 𝓝 v, DifferentiableAt ℝ L₂ x :=
    (h'u₂.differentiableOn two_ne_zero).eventually_differentiableAt hu₂
  have heq : fderiv ℝ (fun w ↦ L₁ w + L₂ w) =ᶠ[𝓝 v] fun w ↦ fderiv ℝ L₁ w + fderiv ℝ L₂ w := by
    filter_upwards [hd₁, hd₂] with x hx₁ hx₂
    exact fderiv_add hx₁ hx₂
  have hdf₁ : DifferentiableAt ℝ (fderiv ℝ L₁) v :=
    (hL₁.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdf₂ : DifferentiableAt ℝ (fderiv ℝ L₂) v :=
    (hL₂.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fundamentalTensor_def, heq.fderiv_eq, fderiv_fun_add hdf₁ hdf₂]
  rfl

/-- The fundamental tensor of the difference of two `C^2` functionals at `v` is the difference of
their fundamental tensors. -/
theorem fundamentalTensor_sub {L₁ L₂ : E → ℝ} {v : E}
    (hL₁ : ContDiffAt ℝ 2 L₁ v) (hL₂ : ContDiffAt ℝ 2 L₂ v) :
    fundamentalTensor (fun w ↦ L₁ w - L₂ w) v =
      fundamentalTensor L₁ v - fundamentalTensor L₂ v := by
  have hsub : (fun w ↦ L₁ w - L₂ w) = fun w ↦ L₁ w + -L₂ w := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, fundamentalTensor_add hL₁ hL₂.neg, fundamentalTensor_neg]
  exact (sub_eq_add_neg (fundamentalTensor L₁ v) (fundamentalTensor L₂ v)).symm

/-- For a translation-invariant Lagrangian `(q, v) ↦ L v` on the tangent bundle of `E`, the fiber
component of `TauCeti.legendreMap` coincides with `fderiv ℝ L`. -/
theorem legendreMap_constBase_snd_eq_fderiv (L : E → ℝ)
    (v : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E))) :
    (TauCeti.legendreMap (I := 𝓘(ℝ, E)) (M := E)
        (fun z : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E)) ↦ L z.snd) v).snd =
      fderiv ℝ L v.snd := by
  rw [TauCeti.legendreMap_snd]

/-- For a translation-invariant Lagrangian `(q, v) ↦ L v` on the tangent bundle of `E`,
`TauCeti.fiberHessian` coincides with `LorentzFinsler.fundamentalTensor L v.2`. -/
theorem fiberHessian_constBase_eq_fundamentalTensor (L : E → ℝ)
    (v : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E))) :
    TauCeti.fiberHessian (I := 𝓘(ℝ, E)) (M := E)
        (fun z : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E)) ↦ L z.snd) v =
      fundamentalTensor L v.snd := by
  rw [TauCeti.fiberHessian_def]
  rfl

/-- **Schwarz Symmetry of the Fundamental Tensor.** If `L : E → ℝ` is `C^2` at `v`, then its
fundamental tensor at `v` is symmetric: `g_v(u, w) = g_v(w, u)`. -/
theorem fundamentalTensor_symm {L : E → ℝ} {v : E} (hL : ContDiffAt ℝ 2 L v) (u w : E) :
    fundamentalTensor L v u w = fundamentalTensor L v w u :=
  (hL.isSymmSndFDerivAt (by simp)).eq u w

/-- Symmetry of the fundamental tensor at any point `v` of an open set `C` on which `L` is `C^2`. -/
theorem fundamentalTensor_symm_on {C : Set E} {L : E → ℝ} (hC_open : IsOpen C)
    (hL : ContDiffOn ℝ 2 L C) {v : E} (hv : v ∈ C) (u w : E) :
    fundamentalTensor L v u w = fundamentalTensor L v w u :=
  fundamentalTensor_symm (hL.contDiffAt (hC_open.mem_nhds hv)) u w

/-- When `L` is `C^2` at `v`, the bilinear form `(fundamentalTensor L v).toBilinForm` is
symmetric. -/
theorem fundamentalTensor_toBilinForm_isSymm {L : E → ℝ} {v : E} (hL : ContDiffAt ℝ 2 L v) :
    (fundamentalTensor L v).toBilinForm.IsSymm :=
  ContinuousLinearMap.isSymm_toBilinForm_iff.mpr (fundamentalTensor_symm hL)

/-- **Degree-Zero Homogeneity of the Fundamental Tensor.** If `L : E → ℝ` is `C^2` and positively
`2`-homogeneous on an open positive cone `C`, then `fundamentalTensor L` is positively
`0`-homogeneous on `C`. -/
theorem isPosHomogeneousOn_fundamentalTensor {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 2 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) :
    IsPosHomogeneousOn 0 C (fundamentalTensor L) := by
  have hL_diff : DifferentiableOn ℝ L C := hL_smooth.differentiableOn two_ne_zero
  have hfderiv_hom : IsPosHomogeneousOn 1 C (fderiv ℝ L) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using hL_hom.fderiv hC_open hC_cone hL_diff
  have hfderiv_diff : DifferentiableOn ℝ (fderiv ℝ L) C :=
    (hL_smooth.fderiv_of_isOpen hC_open (m := 1) (by norm_num)).differentiableOn one_ne_zero
  rw [funext (fundamentalTensor_def L)]
  simpa only [sub_self] using
    IsPosHomogeneousOn.fderiv (F := E →L[ℝ] ℝ) hfderiv_hom hC_open hC_cone hfderiv_diff

/-- Scaling invariance of the fundamental tensor of a `C^2` positively `2`-homogeneous Lagrangian
on an open positive cone: `g_{t • v} = g_v` for `v ∈ C` and `0 < t`. -/
theorem fundamentalTensor_smul {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 2 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) {t : ℝ} (ht : 0 < t) :
    fundamentalTensor L (t • v) = fundamentalTensor L v := by
  have h := isPosHomogeneousOn_fundamentalTensor hC_open hC_cone hL_smooth hL_hom hv ht
  rwa [Real.rpow_zero, one_smul] at h

/-- **Left Radial Contraction Identity (`g_v(v, ·) = DL_v`).** For a `C^2` positively
`2`-homogeneous Lagrangian `L` on an open positive cone `C` and `v ∈ C`, contracting the
fundamental tensor on the left with `v` yields the Legendre covector `fderiv ℝ L v`. -/
theorem fundamentalTensor_apply_self_left {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 2 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) :
    fundamentalTensor L v v = fderiv ℝ L v := by
  have hL_diff : DifferentiableOn ℝ L C := hL_smooth.differentiableOn two_ne_zero
  have hfderiv_hom : IsPosHomogeneousOn 1 C (fderiv ℝ L) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using hL_hom.fderiv hC_open hC_cone hL_diff
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ L) v :=
    ((hL_smooth.fderiv_of_isOpen hC_open (m := 1) (by norm_num)).differentiableOn one_ne_zero v
      hv).differentiableAt (hC_open.mem_nhds hv)
  rw [fundamentalTensor_def]
  simpa only [one_smul] using
    IsPosHomogeneousOn.fderiv_apply_self (F := E →L[ℝ] ℝ) hfderiv_hom hv hfderiv_diff

/-- Pointwise left radial contraction identity: `g_v(v, w) = DL_v(w)` for `v ∈ C` and `w : E`. -/
theorem fundamentalTensor_apply_self_left_apply {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 2 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) (w : E) :
    fundamentalTensor L v v w = fderiv ℝ L v w :=
  DFunLike.congr_fun (fundamentalTensor_apply_self_left hC_open hC_cone hL_smooth hL_hom hv) w

/-- **Right Radial Contraction Identity (`g_v(w, v) = DL_v(w)`).** For a `C^2` positively
`2`-homogeneous Lagrangian `L` on an open positive cone `C`, `v ∈ C`, and `w : E`,
`fundamentalTensor L v w v = fderiv ℝ L v w`. -/
theorem fundamentalTensor_apply_self_right {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 2 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) (w : E) :
    fundamentalTensor L v w v = fderiv ℝ L v w := by
  rw [fundamentalTensor_symm_on hC_open hL_smooth hv w v,
    fundamentalTensor_apply_self_left_apply hC_open hC_cone hL_smooth hL_hom hv w]

/-- **Diagonal Euler--Finsler Identity (`g_v(v, v) = 2 L(v)`).** For a `C^2` positively
`2`-homogeneous Lagrangian `L` on an open positive cone `C` and `v ∈ C`,
`fundamentalTensor L v v v = 2 * L v`. -/
theorem fundamentalTensor_apply_self_self {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 2 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) :
    fundamentalTensor L v v v = 2 * L v := by
  rw [fundamentalTensor_apply_self_left_apply hC_open hC_cone hL_smooth hL_hom hv v]
  exact hL_hom.fderiv_apply_self_real hv
    ((hL_smooth.differentiableOn two_ne_zero v hv).differentiableAt (hC_open.mem_nhds hv))

/-- **Vanishing of the Radial Derivative of the Fundamental Tensor (Contracted Cartan Torsion).**
If `L : E → ℝ` is `C^3` and positively `2`-homogeneous on an open positive cone `C`, then
`fderiv ℝ (fundamentalTensor L) v v = 0` for every `v ∈ C`. -/
theorem fderiv_fundamentalTensor_apply_self {C : Set E} {L : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hL_smooth : ContDiffOn ℝ 3 L C)
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) :
    fderiv ℝ (fundamentalTensor L) v v = 0 := by
  have hL2 : ContDiffOn ℝ 2 L C := hL_smooth.of_le (by norm_num)
  have hg_hom : IsPosHomogeneousOn 0 C (fundamentalTensor L) :=
    isPosHomogeneousOn_fundamentalTensor hC_open hC_cone hL2 hL_hom
  have hg_smooth : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ L)) C :=
    (hL_smooth.fderiv_of_isOpen hC_open (m := 2) (by norm_num)).fderiv_of_isOpen hC_open
      (m := 1) (by norm_num)
  have hg_diff : DifferentiableAt ℝ (fundamentalTensor L) v := by
    rw [funext (fundamentalTensor_def L)]
    exact (hg_smooth.differentiableOn one_ne_zero v hv).differentiableAt (hC_open.mem_nhds hv)
  have h := IsPosHomogeneousOn.fderiv_apply_self (F := E →L[ℝ] E →L[ℝ] ℝ) hg_hom hv hg_diff
  ext u w
  simpa using DFunLike.congr_fun (DFunLike.congr_fun h u) w

/-- **Degree-One Radial Kernel Identity.** If `F : E → ℝ` is `C^2` and positively `1`-homogeneous
on an open positive cone `C`, then `fundamentalTensor F v v = 0` for every `v ∈ C`. -/
theorem fundamentalTensor_apply_self_eq_zero_of_one_homogeneous {C : Set E} {F : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hF_smooth : ContDiffOn ℝ 2 F C)
    (hF_hom : IsPosHomogeneousOn 1 C F) {v : E} (hv : v ∈ C) :
    fundamentalTensor F v v = 0 := by
  have hF_diff : DifferentiableOn ℝ F C := hF_smooth.differentiableOn two_ne_zero
  have hfderiv_hom : IsPosHomogeneousOn 0 C (fderiv ℝ F) := by
    simpa only [sub_self] using hF_hom.fderiv hC_open hC_cone hF_diff
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) v :=
    ((hF_smooth.fderiv_of_isOpen hC_open (m := 1) (by norm_num)).differentiableOn one_ne_zero v
      hv).differentiableAt (hC_open.mem_nhds hv)
  rw [fundamentalTensor_def]
  simpa only [zero_smul] using
    IsPosHomogeneousOn.fderiv_apply_self (F := E →L[ℝ] ℝ) hfderiv_hom hv hfderiv_diff

/-- For any `C^2` positively `1`-homogeneous functional `F : E → ℝ` on an open positive cone `C`
and `v ∈ C`, the radial line `ℝ ∙ v` lies in the kernel of `fundamentalTensor F v`. -/
theorem span_le_ker_fundamentalTensor_of_one_homogeneous {C : Set E} {F : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hF_smooth : ContDiffOn ℝ 2 F C)
    (hF_hom : IsPosHomogeneousOn 1 C F) {v : E} (hv : v ∈ C) :
    Submodule.span ℝ {v} ≤ LinearMap.ker (fundamentalTensor F v).toLinearMap := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  exact fundamentalTensor_apply_self_eq_zero_of_one_homogeneous hC_open hC_cone hF_smooth hF_hom hv

/-- **Degree-One Radial Degeneracy.** If `F : E → ℝ` is `C^2` and positively `1`-homogeneous on an
open positive cone `C`, then at every nonzero vector `v ∈ C` its fundamental tensor
`fundamentalTensor F v : E →L[ℝ] E →L[ℝ] ℝ` is not invertible. -/
theorem not_isInvertible_fundamentalTensor_of_one_homogeneous {C : Set E} {F : E → ℝ}
    (hC_open : IsOpen C) (hC_cone : IsPosCone C) (hF_smooth : ContDiffOn ℝ 2 F C)
    (hF_hom : IsPosHomogeneousOn 1 C F) {v : E} (hv : v ∈ C) (hv0 : v ≠ 0) :
    ¬ (fundamentalTensor F v).IsInvertible := by
  intro hinv
  have hzero : fundamentalTensor F v v = fundamentalTensor F v 0 := by
    rw [fundamentalTensor_apply_self_eq_zero_of_one_homogeneous hC_open hC_cone hF_smooth hF_hom hv,
      map_zero]
  exact hv0 (hinv.injective hzero)

end FundamentalTensor

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- In any nontrivial real normed space `E`, `{0}ᶜ` is a nonempty proper open positive cone. -/
theorem exists_isPosCone_nonempty_ne_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ C : Set E, IsOpen C ∧ IsPosCone C ∧ C.Nonempty ∧ C ≠ Set.univ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨{(0 : E)}ᶜ, isOpen_compl_singleton, isPosCone_compl_singleton_zero, ⟨v, hv⟩, ?_⟩
  intro huniv
  have hmem : (0 : E) ∈ ({(0 : E)}ᶜ : Set E) := huniv ▸ mem_univ 0
  exact hmem rfl

/-- In any nontrivial real module `E`, a nonzero singleton `{v}` is a nonempty subset that is not
a positive cone. -/
theorem exists_not_isPosCone {E : Type*} [AddCommGroup E] [Module ℝ E] [Nontrivial E] :
    ∃ C : Set E, C.Nonempty ∧ ¬ IsPosCone C := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨{v}, singleton_nonempty v, fun hcone ↦ ?_⟩
  have h2 : (2 : ℝ) • v = v := hcone (mem_singleton v) two_pos
  have hsub : ((2 : ℝ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, h2, sub_self]
  norm_num at hsub
  exact hv hsub

/-- In any nontrivial real normed space `E`, the squared norm `fun x ↦ ‖x‖ ^ 2` is a nonzero
positively `2`-homogeneous functional on `Set.univ`. -/
theorem exists_isPosHomogeneousOn_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ f : E → ℝ, IsPosHomogeneousOn 2 Set.univ f ∧ f ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ ‖x‖ ^ 2, ?_, ?_⟩
  · intro x _ t ht
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, Real.rpow_two, smul_eq_mul]
  · intro hzero
    have hv_norm : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
    exact hv_norm.ne' (congrFun hzero v)

/-- On any nonempty type `E` with a real scalar action, the constant function `fun _ ↦ 1` is not
positively `2`-homogeneous on `Set.univ`. -/
theorem exists_not_isPosHomogeneousOn {E : Type*} [SMul ℝ E] [Nonempty E] :
    ∃ f : E → ℝ, ¬ IsPosHomogeneousOn 2 Set.univ f := by
  obtain ⟨v⟩ := ‹Nonempty E›
  refine ⟨fun _ ↦ 1, fun hhom ↦ ?_⟩
  have h2 := hhom (mem_univ v) two_pos
  norm_num at h2

/-- In any nontrivial real module `E` and for any nonzero degree `p ≠ 0`, the constant function
`fun _ ↦ 1` is not positively `p`-homogeneous on `{0}ᶜ`. -/
theorem exists_not_isPosHomogeneousOn_compl_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] {p : ℝ} (hp : p ≠ 0) :
    ∃ f : E → ℝ, ¬ IsPosHomogeneousOn p ({(0 : E)}ᶜ) f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ 1, fun hhom ↦ ?_⟩
  have h2 : (1 : ℝ) = (2 : ℝ) ^ p • (1 : ℝ) := hhom hv two_pos
  rw [smul_eq_mul, mul_one] at h2
  have hlog : p * Real.log 2 = 0 := by
    have h := congrArg Real.log h2.symm
    rwa [Real.log_rpow two_pos, Real.log_one] at h
  exact mul_ne_zero hp (Real.log_pos one_lt_two).ne' hlog

end Witnesses

end PaperLib.LorentzFinsler
