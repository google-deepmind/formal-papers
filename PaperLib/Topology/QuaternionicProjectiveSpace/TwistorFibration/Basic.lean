module

public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Penrose–Calabi Twistor Coordinates, Projection, Involution, and Fibers

Viewing Hamilton's division ring $\mathbb{H} = \mathbb{C} \oplus \mathbf{j}\mathbb{C}$ as a
two-dimensional right $\mathbb{C}$-vector space splits the quaternionic Hopf quotient
$S^{4n+3} \to \mathbb{HP}^n = S^{4n+3} / S^3$ into two stages: quotienting the complex unit sphere
$S^{4n+3}_{\mathbb{C}} \subseteq \mathbb{C}^{2n+2}$ by the left circle action $S^1 \subseteq
\mathbb{C}^\times$ yields $\mathbb{CP}^{2n+1}$, and quotienting further by right $S^3$-orbits yields
the **twistor projection** $\pi_{\mathrm{tw}} : \mathbb{CP}^{2n+1} \to \mathbb{HP}^n$ with fiber
$\mathbb{CP}^1 \simeq S^2$ and fixed-point-free quaternionic structure involution
$J([z]_{S^1}) = [\Phi_n^{-1}(\Phi_n(z) \cdot \mathbf{j})]_{S^1}$.

This module builds the coordinate $\mathbb{R}$-linear isometries `complexEvenToQuaternionPiLp` and
`complexToQuaternionPiLp`, constructs `twistorProj` and `twistorInvolution` together with their
quotient and involution properties, and identifies each twistor fiber homeomorphically with
$\mathbb{CP}^1$ via `twistorFiberHomeomorph`.

## Main declarations

- `TauCeti.complexEvenToQuaternionPiLp`: right-complex coordinate `ℝ`-linear isometric equivalence
  `EuclideanSpace ℂ (Fin (2 * n + 2)) ≃ₗᵢ[ℝ] (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` sending `z` at `k`
  to `z_{2k} + j z_{2k+1}`, intertwining left complex scalar multiplication with right quaternionic
  multiplication (`TauCeti.complexEvenToQuaternionPiLp_smul`).
- `TauCeti.complexToQuaternionPiLp`: coordinatewise `ℝ`-linear isometry
  `EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℝ] (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` sending `z_k` to
  `(z_k : ℍ)`.
- `TauCeti.QuaternionicProjectiveSpace.unitQuatJ`: the imaginary unit quaternion $\mathbf{j} \in
  S^3 \subseteq \mathbb{H}$.
- `TauCeti.QuaternionicProjectiveSpace.twistorProj`: twistor projection
  `ComplexProjectiveSpace (2 * n + 1) → QuaternionicProjectiveSpace n`, proved to be a surjective
  open quotient map (`isOpenQuotientMap_twistorProj`).
- `TauCeti.QuaternionicProjectiveSpace.twistorInvolution` and
  `TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph`: fixed-point-free quaternionic
  structure involution on `ComplexProjectiveSpace (2 * n + 1)` preserving `twistorProj`.
- `TauCeti.QuaternionicProjectiveSpace.complexFin2EquivQuaternion` and
  `TauCeti.QuaternionicProjectiveSpace.complexFin2SphereHomeomorphUnitQuat`: right-complex
  identifications $\mathbb{C}^2 \simeq_{\ell i} \mathbb{H}$ and $S^3_{\mathbb{C}} \simeq_t S^3$.
- `TauCeti.QuaternionicProjectiveSpace.twistorFiberHomeomorph`: explicit homeomorphism
  `ComplexProjectiveSpace 1 ≃ₜ twistorProj n ⁻¹' {mk n v}` onto each twistor fiber.
-/

public section

noncomputable section

open Metric MulOpposite Set
open scoped RightActions Quaternion

namespace TauCeti

/-! ### 1. Right-complex coordinate isometry and coordinatewise complex inclusion -/

section CoordinateIsometries

private lemma norm_sq_pairComplexToQuat (a b : ℂ) :
    ‖(a : ℍ) + ⟨0, 0, 1, 0⟩ * (b : ℍ)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hq : ‖(a : ℍ) + ⟨0, 0, 1, 0⟩ * (b : ℍ)‖ ^ 2 =
      a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [sq]; ring
  linarith

private def complexEvenToQuaternionInv (n : ℕ) (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    EuclideanSpace ℂ (Fin (2 * n + 2)) :=
  WithLp.toLp 2 fun i : Fin (2 * n + 2) ↦
    if i.val % 2 = 0 then
      ((x.ofLp ⟨i.val / 2, by omega⟩).re : ℂ) + Complex.I * ((x.ofLp ⟨i.val / 2, by omega⟩).imI : ℂ)
    else
      ((x.ofLp ⟨i.val / 2, by omega⟩).imJ : ℂ) -
        Complex.I * ((x.ofLp ⟨i.val / 2, by omega⟩).imK : ℂ)

/-- The right-complex coordinate `ℝ`-linear isometric equivalence
`EuclideanSpace ℂ (Fin (2 * n + 2)) ≃ₗᵢ[ℝ] (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` sending `z` at index
`k` to `(z_{2k} : ℍ) + j * (z_{2k+1} : ℍ)`. -/
def complexEvenToQuaternionPiLp (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 * n + 2)) ≃ₗᵢ[ℝ] (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) where
  toFun z := WithLp.toLp 2 fun k : Fin (n + 1) ↦
    (z.ofLp ⟨2 * k.val, by omega⟩ : ℍ) + ⟨0, 0, 1, 0⟩ * (z.ofLp ⟨2 * k.val + 1, by omega⟩ : ℍ)
  invFun := complexEvenToQuaternionInv n
  map_add' z w := PiLp.ext fun k ↦ by ext <;> simp; ring
  map_smul' r z := PiLp.ext fun k ↦ by ext <;> simp
  left_inv z := by
    refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
    dsimp [complexEvenToQuaternionInv]
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · simp only [hmod, ↓reduceIte]
      have hidx : (⟨2 * (i / 2), by omega⟩ : Fin (2 * n + 2)) = ⟨i, hi⟩ :=
        Fin.ext (by dsimp; omega)
      apply Complex.ext <;> simp [hidx]
    · simp only [hmod, one_ne_zero, ↓reduceIte]
      have hidx : (⟨2 * (i / 2) + 1, by omega⟩ : Fin (2 * n + 2)) = ⟨i, hi⟩ :=
        Fin.ext (by dsimp; omega)
      apply Complex.ext <;> simp [hidx]
  right_inv x := by
    refine PiLp.ext fun ⟨k, hk⟩ ↦ ?_
    dsimp [complexEvenToQuaternionInv]
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have hd1 : (⟨(2 * k + 1) / 2, by omega⟩ : Fin (n + 1)) = ⟨k, hk⟩ :=
      Fin.ext (by dsimp; omega)
    have hd0 : (⟨(2 * k) / 2, by omega⟩ : Fin (n + 1)) = ⟨k, hk⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [h0, h1, one_ne_zero, ↓reduceIte, hd1, hd0]
    ext <;> simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    let e : Fin (n + 1) × Fin 2 ≃ Fin (2 * n + 2) := finProdFinEquiv.trans (finCongr (by ring))
    calc
      ∑ k : Fin (n + 1),
          ‖(z.ofLp ⟨2 * k.val, by omega⟩ : ℍ) +
            ⟨0, 0, 1, 0⟩ * (z.ofLp ⟨2 * k.val + 1, by omega⟩ : ℍ)‖ ^ 2
          = ∑ k : Fin (n + 1), ∑ j : Fin 2, ‖z.ofLp (e (k, j))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_sq_pairComplexToQuat, Fin.sum_univ_two]
            have h0 : e (k, 0) = ⟨2 * k.val, by omega⟩ :=
              Fin.ext (by simp [e, finProdFinEquiv, mul_comm])
            have h1 : e (k, 1) = ⟨2 * k.val + 1, by omega⟩ :=
              Fin.ext (by simp [e, finProdFinEquiv, mul_comm, add_comm])
            rw [h0, h1]
      _ = ∑ p : Fin (n + 1) × Fin 2, ‖z.ofLp (e p)‖ ^ 2 :=
            (Fintype.sum_prod_type fun p : Fin (n + 1) × Fin 2 ↦ ‖z.ofLp (e p)‖ ^ 2).symm
      _ = ∑ i : Fin (2 * n + 2), ‖z.ofLp i‖ ^ 2 := Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Unfolding formula for `complexEvenToQuaternionPiLp`. -/
theorem complexEvenToQuaternionPiLp_def (n : ℕ)
    (z : EuclideanSpace ℂ (Fin (2 * n + 2))) :
    complexEvenToQuaternionPiLp n z =
      WithLp.toLp 2 fun k : Fin (n + 1) ↦
        (z ⟨2 * k.val, by omega⟩ : ℍ) + ⟨0, 0, 1, 0⟩ * (z ⟨2 * k.val + 1, by omega⟩ : ℍ) := by rfl

/-- Evaluating `complexEvenToQuaternionPiLp n z` at index `k` yields `z_{2k} + j z_{2k+1}`. -/
@[simp, grind =]
theorem complexEvenToQuaternionPiLp_apply (n : ℕ)
    (z : EuclideanSpace ℂ (Fin (2 * n + 2))) (k : Fin (n + 1)) :
    complexEvenToQuaternionPiLp n z k =
      (z ⟨2 * k.val, by omega⟩ : ℍ) + ⟨0, 0, 1, 0⟩ * (z ⟨2 * k.val + 1, by omega⟩ : ℍ) := by rfl

/-- Even-indexed coordinate formula for `(complexEvenToQuaternionPiLp n).symm`. -/
@[simp, grind =]
theorem complexEvenToQuaternionPiLp_symm_apply_even (n : ℕ)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) (k : Fin (n + 1)) :
    (complexEvenToQuaternionPiLp n).symm x ⟨2 * k.val, by omega⟩ =
      ((x k).re : ℂ) + Complex.I * ((x k).imI : ℂ) := by
  have h0 : (2 * k.val) % 2 = 0 := by omega
  change (if (2 * k.val) % 2 = 0 then _ else _) = _
  simp [h0]

/-- Odd-indexed coordinate formula for `(complexEvenToQuaternionPiLp n).symm`. -/
@[simp, grind =]
theorem complexEvenToQuaternionPiLp_symm_apply_odd (n : ℕ)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) (k : Fin (n + 1)) :
    (complexEvenToQuaternionPiLp n).symm x ⟨2 * k.val + 1, by omega⟩ =
      ((x k).imJ : ℂ) - Complex.I * ((x k).imK : ℂ) := by
  have h1 : (2 * k.val + 1) % 2 = 1 := by omega
  have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
  change (if (2 * k.val + 1) % 2 = 0 then _ else _) = _
  simp [h1, hd1]

/-- `complexEvenToQuaternionPiLp` intertwines left complex scalar multiplication with right
quaternionic multiplication by `(u : ℍ)`. -/
theorem complexEvenToQuaternionPiLp_smul (n : ℕ) (u : ℂ)
    (z : EuclideanSpace ℂ (Fin (2 * n + 2))) :
    complexEvenToQuaternionPiLp n (u • z) = complexEvenToQuaternionPiLp n z <• (u : ℍ) :=
  PiLp.ext fun k ↦ by ext <;> simp <;> ring

private lemma norm_coeComplex (w : ℂ) : ‖(w : ℍ)‖ = ‖w‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using norm_sq_pairComplexToQuat w 0)

/-- The coordinatewise `ℝ`-linear isometry embedding `EuclideanSpace ℂ (Fin (n + 1))` into
`PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)` via `ℂ ↪ ℍ`. -/
def complexToQuaternionPiLp (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℝ] (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) where
  toFun z := WithLp.toLp 2 fun k : Fin (n + 1) ↦ (z.ofLp k : ℍ)
  map_add' z w := PiLp.ext fun k ↦ Quaternion.coeComplex_add (z.ofLp k) (w.ofLp k)
  map_smul' r z := PiLp.ext fun k ↦ by ext <;> simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp; rw [norm_coeComplex]

/-- Unfolding formula for `complexToQuaternionPiLp`. -/
theorem complexToQuaternionPiLp_def (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    complexToQuaternionPiLp n z = WithLp.toLp 2 fun k : Fin (n + 1) ↦ (z k : ℍ) := by rfl

/-- Evaluating `complexToQuaternionPiLp n z` at index `k` yields `(z k : ℍ)`. -/
@[simp, grind =]
theorem complexToQuaternionPiLp_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1)))
    (k : Fin (n + 1)) :
    complexToQuaternionPiLp n z k = (z k : ℍ) := by rfl

/-- `complexToQuaternionPiLp` intertwines left complex scalar multiplication with right
quaternionic multiplication by `(u : ℍ)`. -/
theorem complexToQuaternionPiLp_smul (n : ℕ) (u : ℂ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    complexToQuaternionPiLp n (u • z) = complexToQuaternionPiLp n z <• (u : ℍ) :=
  PiLp.ext fun k ↦ by
    change ((u * z.ofLp k : ℂ) : ℍ) = (z.ofLp k : ℍ) * (u : ℍ)
    rw [mul_comm, Quaternion.coeComplex_mul]

end CoordinateIsometries

namespace QuaternionicProjectiveSpace

/-! ### 2. Twistor projection, quaternionic structure involution, and projective-line fibers -/

section TwistorMapsAndFibers

private def circleToUnitQuat (u : sphere (0 : ℂ) 1) : sphere (0 : ℍ) 1 :=
  ⟨(u : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_coeComplex]
    exact mem_sphere_zero_iff_norm.1 u.property⟩

/-- The imaginary quaternion unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$ as an element of the
unit $3$-sphere $S^3 \subseteq \mathbb{H}$. -/
def unitQuatJ : sphere (0 : ℍ) 1 :=
  ⟨⟨0, 0, 1, 0⟩, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp
    nlinarith [norm_nonneg (⟨0, 0, 1, 0⟩ : ℍ)]⟩

/-- Coercing `unitQuatJ` to `ℍ` yields `⟨0, 0, 1, 0⟩`. -/
@[simp, grind =]
theorem coe_unitQuatJ : (unitQuatJ : ℍ) = ⟨0, 0, 1, 0⟩ := by rfl

private lemma unitSphereIsometryEquiv_complexEven_smul (n : ℕ) (u : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv (u • z) =
      (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z <• circleToUnitQuat u := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, Sphere.coe_sphere_smul,
    Sphere.coe_op_sphere_smul, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, unop_op]
  exact complexEvenToQuaternionPiLp_smul n (u : ℂ) z.val

/-- The **twistor projection** $\pi_{\mathrm{tw}} : \mathbb{CP}^{2n+1} \to \mathbb{HP}^n$,
descending $p_n \circ \Phi_n\rvert_{S^{4n+3}_{\mathbb{C}}}$ along
`ComplexProjectiveSpace.mk (2 * n + 1)`. -/
def twistorProj (n : ℕ) :
    ComplexProjectiveSpace (2 * n + 1) → QuaternionicProjectiveSpace n :=
  ComplexProjectiveSpace.lift (2 * n + 1)
    (fun z ↦ mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z))
    fun u z ↦ by rw [unitSphereIsometryEquiv_complexEven_smul, mk_op_smul]

/-- Unfolding formula for `twistorProj`. -/
theorem twistorProj_def (n : ℕ) :
    twistorProj n =
      ComplexProjectiveSpace.lift (2 * n + 1)
        (fun z ↦ mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z))
        (fun u z ↦ by rw [unitSphereIsometryEquiv_complexEven_smul, mk_op_smul]) := by rfl

/-- Evaluating `twistorProj n` on `[z]_{S^1}` yields `[\Phi_n(z)]_{S^3}`. -/
@[simp, grind =]
theorem twistorProj_mk (n : ℕ)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    twistorProj n (ComplexProjectiveSpace.mk (2 * n + 1) z) =
      mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) :=
  ComplexProjectiveSpace.lift_mk (2 * n + 1) _ _ z

/-- The twistor projection `twistorProj n` is continuous. -/
@[fun_prop]
theorem continuous_twistorProj (n : ℕ) : Continuous (twistorProj n) := by
  rw [(ComplexProjectiveSpace.isOpenQuotientMap_mk (2 * n + 1)).isQuotientMap.continuous_iff]
  exact ((continuous_mk n).comp
    (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.continuous).congr
    fun z ↦ (twistorProj_mk n z).symm

/-- The twistor projection `twistorProj n` is surjective. -/
theorem twistorProj_surjective (n : ℕ) : Function.Surjective (twistorProj n) := by
  intro p
  obtain ⟨v, rfl⟩ := mk_surjective n p
  refine ⟨ComplexProjectiveSpace.mk (2 * n + 1)
    ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm v), ?_⟩
  rw [twistorProj_mk, IsometryEquiv.apply_symm_apply]

/-- The twistor projection `twistorProj n` is an open map. -/
theorem isOpenMap_twistorProj (n : ℕ) : IsOpenMap (twistorProj n) := by
  intro W hW
  have hpre : IsOpen (ComplexProjectiveSpace.mk (2 * n + 1) ⁻¹' W) :=
    hW.preimage (ComplexProjectiveSpace.continuous_mk (2 * n + 1))
  have himg : twistorProj n '' W =
      mk n '' ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.toHomeomorph ''
        (ComplexProjectiveSpace.mk (2 * n + 1) ⁻¹' W)) := by
    ext p
    simp only [mem_image, mem_preimage, IsometryEquiv.coe_toHomeomorph]
    exact ⟨by rintro ⟨x, hx, rfl⟩
              obtain ⟨z, rfl⟩ := ComplexProjectiveSpace.mk_surjective (2 * n + 1) x
              exact ⟨_, ⟨z, hx, rfl⟩, (twistorProj_mk n z).symm⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
         exact ⟨ComplexProjectiveSpace.mk (2 * n + 1) z, hz, twistorProj_mk n z⟩⟩
  rw [himg]
  exact (isOpenQuotientMap_mk n).isOpenMap _
    ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.toHomeomorph.isOpenMap _ hpre)

/-- The twistor projection `twistorProj n` is a surjective open quotient map. -/
theorem isOpenQuotientMap_twistorProj (n : ℕ) : IsOpenQuotientMap (twistorProj n) :=
  ⟨twistorProj_surjective n, continuous_twistorProj n, isOpenMap_twistorProj n⟩

private lemma coeComplex_mul_quatJ (u : ℂ) :
    (u : ℍ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * ((star u : ℂ) : ℍ) := by
  ext <;> simp

private def conjCircle (u : sphere (0 : ℂ) 1) : sphere (0 : ℂ) 1 :=
  ⟨star (u : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_star]
    exact mem_sphere_zero_iff_norm.1 u.property⟩

private lemma twistorInvolutionSphere_smul (n : ℕ) (u : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
        (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv (u • z)) <• unitQuatJ) =
      conjCircle u •
        (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) <• unitQuatJ) := by
  apply (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.injective
  rw [IsometryEquiv.apply_symm_apply, unitSphereIsometryEquiv_complexEven_smul,
    unitSphereIsometryEquiv_complexEven_smul, IsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  refine PiLp.ext fun k ↦ ?_
  simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
    circleToUnitQuat, conjCircle, coe_unitQuatJ, mul_assoc, coeComplex_mul_quatJ]

/-- The **quaternionic structure map** (or **twistor involution**)
$J : \mathbb{CP}^{2n+1} \to \mathbb{CP}^{2n+1}$ sending $[z]_{S^1}$ to
$[\Phi_n^{-1}(\Phi_n(z) \cdot \mathbf{j})]_{S^1}$. -/
def twistorInvolution (n : ℕ) :
    ComplexProjectiveSpace (2 * n + 1) → ComplexProjectiveSpace (2 * n + 1) :=
  ComplexProjectiveSpace.lift (2 * n + 1)
    (fun z ↦ ComplexProjectiveSpace.mk (2 * n + 1)
      ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
        (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) <• unitQuatJ)))
    fun u z ↦ by rw [twistorInvolutionSphere_smul, ComplexProjectiveSpace.mk_smul]

/-- Unfolding formula for `twistorInvolution`. -/
theorem twistorInvolution_def (n : ℕ) :
    twistorInvolution n =
      ComplexProjectiveSpace.lift (2 * n + 1)
        (fun z ↦ ComplexProjectiveSpace.mk (2 * n + 1)
          ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
            (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) <• unitQuatJ)))
        (fun u z ↦ by rw [twistorInvolutionSphere_smul, ComplexProjectiveSpace.mk_smul]) := by rfl

/-- Evaluating `twistorInvolution n` on a homogeneous representative `[z]_{S^1}`. -/
@[simp, grind =]
theorem twistorInvolution_mk (n : ℕ)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    twistorInvolution n (ComplexProjectiveSpace.mk (2 * n + 1) z) =
      ComplexProjectiveSpace.mk (2 * n + 1)
        ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) <• unitQuatJ)) :=
  ComplexProjectiveSpace.lift_mk (2 * n + 1) _ _ z

/-- The twistor involution `twistorInvolution n` is continuous. -/
@[fun_prop]
theorem continuous_twistorInvolution (n : ℕ) : Continuous (twistorInvolution n) := by
  rw [(ComplexProjectiveSpace.isOpenQuotientMap_mk (2 * n + 1)).isQuotientMap.continuous_iff]
  refine ((ComplexProjectiveSpace.continuous_mk (2 * n + 1)).comp
    ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm.continuous.comp
      ((continuous_const (y := op unitQuatJ)).smul
        (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.continuous))).congr fun z ↦ ?_
  exact (twistorInvolution_mk n z).symm

/-- Applying `twistorInvolution n` twice is the identity on `ComplexProjectiveSpace (2 * n + 1)`. -/
@[simp, grind =]
theorem twistorInvolution_twistorInvolution (n : ℕ)
    (x : ComplexProjectiveSpace (2 * n + 1)) :
    twistorInvolution n (twistorInvolution n x) = x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h z =>
    rw [twistorInvolution_mk, twistorInvolution_mk]
    have hsq : (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
        (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv
          ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
            (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) <• unitQuatJ))) <•
          unitQuatJ) =
        (⟨-1, by simp⟩ : sphere (0 : ℂ) 1) • z := by
      apply (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.injective
      rw [IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply,
        unitSphereIsometryEquiv_complexEven_smul]
      apply Subtype.ext
      refine PiLp.ext fun k ↦ ?_
      simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
        circleToUnitQuat, coe_unitQuatJ, mul_assoc]
      have hj2 : (⟨0, 0, 1, 0⟩ : ℍ) * ⟨0, 0, 1, 0⟩ = ((-1 : ℂ) : ℍ) := by ext <;> simp
      rw [hj2]
    exact (congrArg (ComplexProjectiveSpace.mk (2 * n + 1)) hsq).trans
      (ComplexProjectiveSpace.mk_smul (2 * n + 1) _ z)

/-- The twistor involution bundled as a self-homeomorphism of
`ComplexProjectiveSpace (2 * n + 1)`. -/
def twistorInvolutionHomeomorph (n : ℕ) :
    ComplexProjectiveSpace (2 * n + 1) ≃ₜ ComplexProjectiveSpace (2 * n + 1) where
  toFun := twistorInvolution n
  invFun := twistorInvolution n
  left_inv := twistorInvolution_twistorInvolution n
  right_inv := twistorInvolution_twistorInvolution n
  continuous_toFun := continuous_twistorInvolution n
  continuous_invFun := continuous_twistorInvolution n

/-- Unfolding formula for `twistorInvolutionHomeomorph`. -/
theorem twistorInvolutionHomeomorph_def (n : ℕ) :
    (twistorInvolutionHomeomorph n :
      ComplexProjectiveSpace (2 * n + 1) → ComplexProjectiveSpace (2 * n + 1)) =
      twistorInvolution n := by rfl

/-- Applying `twistorInvolutionHomeomorph n` evaluates `twistorInvolution n`. -/
@[simp, grind =]
theorem twistorInvolutionHomeomorph_apply (n : ℕ)
    (x : ComplexProjectiveSpace (2 * n + 1)) :
    twistorInvolutionHomeomorph n x = twistorInvolution n x := by rfl

/-- `twistorInvolutionHomeomorph n` is its own inverse. -/
@[simp, grind =]
theorem twistorInvolutionHomeomorph_symm (n : ℕ) :
    (twistorInvolutionHomeomorph n).symm = twistorInvolutionHomeomorph n := by rfl

/-- The twistor involution preserves fibers of `twistorProj`. -/
@[simp, grind =]
theorem twistorProj_twistorInvolution (n : ℕ)
    (x : ComplexProjectiveSpace (2 * n + 1)) :
    twistorProj n (twistorInvolution n x) = twistorProj n x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h z =>
    rw [twistorInvolution_mk, twistorProj_mk, twistorProj_mk, IsometryEquiv.apply_symm_apply,
      mk_op_smul]

/-- The twistor involution `twistorInvolution n` is fixed-point-free on
`ComplexProjectiveSpace (2 * n + 1)`. -/
theorem twistorInvolution_ne_self (n : ℕ) (x : ComplexProjectiveSpace (2 * n + 1)) :
    twistorInvolution n x ≠ x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h z =>
    rw [twistorInvolution_mk]
    intro h
    obtain ⟨u, hu⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff (2 * n + 1) _ z).1 h
    have hval := congrArg (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv hu
    rw [IsometryEquiv.apply_symm_apply, unitSphereIsometryEquiv_complexEven_smul] at hval
    set v := (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), v.val k ≠ 0 := by
      by_contra! h0
      exact ne_zero_of_mem_unit_sphere v (PiLp.ext h0)
    have hk_eq := congrArg (fun y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ y.val k) hval
    simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
      circleToUnitQuat, coe_unitQuatJ] at hk_eq
    have hu_eq : ((u : ℂ) : ℍ) = ⟨0, 0, 1, 0⟩ := mul_left_cancel₀ hk hk_eq
    have himJ := congrArg QuaternionAlgebra.imJ hu_eq
    simp at himJ

/-- The right-complex coordinate `ℝ`-linear isometric equivalence $\mathbb{C}^2 \simeq_{\ell i}
\mathbb{H}$ sending $(w_0, w_1)$ to $w_0 + \mathbf{j} w_1$, with inverse sending $q \in \mathbb{H}$
to $(q_{\mathrm{re}} + i q_{\mathbf{i}}, q_{\mathbf{j}} - i q_{\mathbf{k}})$. -/
def complexFin2EquivQuaternion : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] ℍ :=
  (complexEvenToQuaternionPiLp 0).trans
    { toFun := fun x ↦ x 0
      invFun := fun q ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ PiLp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i]
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ PiLp.norm_apply_eq_norm (ι := Fin 1) (by norm_num) x 0 }

/-- Unfolding formula for `complexFin2EquivQuaternion`. -/
theorem complexFin2EquivQuaternion_def (w : EuclideanSpace ℂ (Fin 2)) :
    complexFin2EquivQuaternion w = complexEvenToQuaternionPiLp 0 w 0 := by rfl

/-- Evaluating `complexFin2EquivQuaternion` on `w` yields `(w 0 : ℍ) + j * (w 1 : ℍ)`. -/
@[simp, grind =]
theorem complexFin2EquivQuaternion_apply (w : EuclideanSpace ℂ (Fin 2)) :
    complexFin2EquivQuaternion w = (w 0 : ℍ) + ⟨0, 0, 1, 0⟩ * (w 1 : ℍ) := by rfl

/-- The `0`-th coordinate of `complexFin2EquivQuaternion.symm q` is `q.re + I * q.imI`. -/
@[simp, grind =]
theorem complexFin2EquivQuaternion_symm_apply_zero (q : ℍ) :
    complexFin2EquivQuaternion.symm q 0 = (q.re : ℂ) + Complex.I * (q.imI : ℂ) :=
  complexEvenToQuaternionPiLp_symm_apply_even 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ q) 0

/-- The `1`-st coordinate of `complexFin2EquivQuaternion.symm q` is `q.imJ - I * q.imK`. -/
@[simp, grind =]
theorem complexFin2EquivQuaternion_symm_apply_one (q : ℍ) :
    complexFin2EquivQuaternion.symm q 1 = (q.imJ : ℂ) - Complex.I * (q.imK : ℂ) :=
  complexEvenToQuaternionPiLp_symm_apply_odd 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ q) 0

/-- `complexFin2EquivQuaternion` intertwines left complex scalar multiplication with right
quaternionic multiplication. -/
theorem complexFin2EquivQuaternion_smul (u : ℂ) (w : EuclideanSpace ℂ (Fin 2)) :
    complexFin2EquivQuaternion (u • w) = complexFin2EquivQuaternion w * (u : ℍ) := by
  rw [complexFin2EquivQuaternion_def, complexEvenToQuaternionPiLp_smul]
  rfl

/-- The right-complex coordinate homeomorphism $S^3_{\mathbb{C}} \simeq_t S^3 \subseteq \mathbb{H}$
at $n = 0$, sending $w = (w_0, w_1) \in S(\mathbb{C}^2)$ to $w_0 + \mathbf{j} w_1 \in
S(\mathbb{H})$. -/
def complexFin2SphereHomeomorphUnitQuat :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : ℍ) 1 :=
  complexFin2EquivQuaternion.unitSphereIsometryEquiv.toHomeomorph

/-- Unfolding formula for `complexFin2SphereHomeomorphUnitQuat`. -/
theorem complexFin2SphereHomeomorphUnitQuat_def :
    complexFin2SphereHomeomorphUnitQuat =
      complexFin2EquivQuaternion.unitSphereIsometryEquiv.toHomeomorph := by rfl

/-- Coercing `complexFin2SphereHomeomorphUnitQuat w` to `ℍ` yields
`(w.1 0 : ℍ) + j * (w.1 1 : ℍ)`. -/
@[simp, grind =]
theorem coe_complexFin2SphereHomeomorphUnitQuat_apply
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (complexFin2SphereHomeomorphUnitQuat w : ℍ) = (w.val 0 : ℍ) + ⟨0, 0, 1, 0⟩ * (w.val 1 : ℍ) :=
  LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply complexFin2EquivQuaternion w

/-- Coercing `complexFin2SphereHomeomorphUnitQuat.symm q` to `EuclideanSpace ℂ (Fin 2)` yields
`complexFin2EquivQuaternion.symm q.1`. -/
@[simp, grind =]
theorem coe_complexFin2SphereHomeomorphUnitQuat_symm_apply (q : sphere (0 : ℍ) 1) :
    (complexFin2SphereHomeomorphUnitQuat.symm q : EuclideanSpace ℂ (Fin 2)) =
      complexFin2EquivQuaternion.symm q.val := by
  have h : complexFin2SphereHomeomorphUnitQuat.symm q =
      complexFin2EquivQuaternion.symm.unitSphereIsometryEquiv q := by
    apply complexFin2SphereHomeomorphUnitQuat.injective
    rw [Homeomorph.apply_symm_apply, complexFin2SphereHomeomorphUnitQuat_def,
      IsometryEquiv.coe_toHomeomorph, ← LinearIsometryEquiv.unitSphereIsometryEquiv_symm,
      IsometryEquiv.apply_symm_apply]
  rw [h, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]

private lemma complexFin2SphereHomeomorphUnitQuat_smul (u : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    complexFin2SphereHomeomorphUnitQuat (u • w) =
      complexFin2SphereHomeomorphUnitQuat w * circleToUnitQuat u := by
  apply Subtype.ext
  rw [coe_complexFin2SphereHomeomorphUnitQuat_apply, Sphere.coe_sphere_smul,
    Metric.unitSphere.coe_mul, coe_complexFin2SphereHomeomorphUnitQuat_apply]
  exact complexFin2EquivQuaternion_smul (u : ℂ) w.val

private def twistorFiberVal {n : ℕ}
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    ComplexProjectiveSpace 1 → ComplexProjectiveSpace (2 * n + 1) :=
  ComplexProjectiveSpace.lift 1
    (fun w ↦ ComplexProjectiveSpace.mk (2 * n + 1)
      ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
        (v <• complexFin2SphereHomeomorphUnitQuat w)))
    fun u w ↦ by
      have hsmul : (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (v <• complexFin2SphereHomeomorphUnitQuat (u • w)) =
          u • (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
            (v <• complexFin2SphereHomeomorphUnitQuat w) := by
        apply (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.injective
        rw [IsometryEquiv.apply_symm_apply, unitSphereIsometryEquiv_complexEven_smul,
          IsometryEquiv.apply_symm_apply, complexFin2SphereHomeomorphUnitQuat_smul]
        apply Subtype.ext
        refine PiLp.ext fun k ↦ ?_
        simp [Sphere.coe_op_sphere_smul, circleToUnitQuat, mul_assoc]
      rw [hsmul, ComplexProjectiveSpace.mk_smul]

private lemma twistorFiberVal_mk {n : ℕ}
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    twistorFiberVal v (ComplexProjectiveSpace.mk 1 w) =
      ComplexProjectiveSpace.mk (2 * n + 1)
        ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (v <• complexFin2SphereHomeomorphUnitQuat w)) :=
  ComplexProjectiveSpace.lift_mk 1 _ _ w

private lemma twistorFiberVal_mem {n : ℕ}
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (p : ComplexProjectiveSpace 1) :
    twistorFiberVal v p ∈ twistorProj n ⁻¹' {mk n v} := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h w =>
    rw [mem_preimage, mem_singleton_iff, twistorFiberVal_mk, twistorProj_mk,
      IsometryEquiv.apply_symm_apply, mk_op_smul]

private def twistorFiberMap {n : ℕ}
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (p : ComplexProjectiveSpace 1) : twistorProj n ⁻¹' {mk n v} :=
  ⟨twistorFiberVal v p, twistorFiberVal_mem v p⟩

/-- For every unit vector $v \in S^{4n+3}$, the map sending $[w_0 : w_1]_{S^1} \in \mathbb{CP}^1$
to $[\Phi_n^{-1}(v \cdot \Phi_0(w))]_{S^1}$ defines a homeomorphism
$\mathbb{CP}^1 \simeq_t \pi_{\mathrm{tw}}^{-1}(\{[v]_{S^3}\})$. -/
def twistorFiberHomeomorph {n : ℕ}
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    ComplexProjectiveSpace 1 ≃ₜ twistorProj n ⁻¹' {mk n v} :=
  have hc_val : Continuous (twistorFiberVal v) := by
    rw [(ComplexProjectiveSpace.isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff]
    exact ((ComplexProjectiveSpace.continuous_mk (2 * n + 1)).comp
      ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm.continuous.comp
        ((continuous_op.comp complexFin2SphereHomeomorphUnitQuat.continuous).smul
          continuous_const))).congr fun w ↦ (twistorFiberVal_mk v w).symm
  have hc : Continuous (twistorFiberMap v) := hc_val.subtype_mk _
  have hb : Function.Bijective (twistorFiberMap v) := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun y ↦ ?_⟩
    · induction p₁ using ComplexProjectiveSpace.inductionOn with | h w₁ => ?_
      induction p₂ using ComplexProjectiveSpace.inductionOn with | h w₂ => ?_
      have hval0 := congrArg Subtype.val h
      dsimp only [twistorFiberMap] at hval0
      rw [twistorFiberVal_mk, twistorFiberVal_mk] at hval0
      obtain ⟨u, hu⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff (2 * n + 1) _ _).1 hval0
      have hval := congrArg (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv hu
      rw [unitSphereIsometryEquiv_complexEven_smul, IsometryEquiv.apply_symm_apply,
        IsometryEquiv.apply_symm_apply] at hval
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), v.val k ≠ 0 := by
        by_contra! h0
        exact ne_zero_of_mem_unit_sphere v (PiLp.ext h0)
      have hk_eq := congrArg (fun y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ y.val k) hval
      simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
        circleToUnitQuat, mul_assoc] at hk_eq
      have hq : (complexFin2SphereHomeomorphUnitQuat w₂ : ℍ) * (u : ℍ) =
          (complexFin2SphereHomeomorphUnitQuat w₁ : ℍ) :=
        mul_left_cancel₀ hk hk_eq
      have hq' : complexFin2SphereHomeomorphUnitQuat (u • w₂) =
          complexFin2SphereHomeomorphUnitQuat w₁ := by
        rw [complexFin2SphereHomeomorphUnitQuat_smul]
        exact Subtype.ext hq
      exact (ComplexProjectiveSpace.mk_eq_mk_iff 1 w₁ w₂).2
        ⟨u, complexFin2SphereHomeomorphUnitQuat.injective hq'⟩
    · rcases y with ⟨x, hx⟩
      induction x using ComplexProjectiveSpace.inductionOn with
      | h z =>
        have hmk : mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) = mk n v := by
          simpa only [mem_preimage, mem_singleton_iff, twistorProj_mk] using hx
        obtain ⟨q, hq⟩ := (mk_eq_mk_iff n _ v).1 hmk
        refine ⟨ComplexProjectiveSpace.mk 1 (complexFin2SphereHomeomorphUnitQuat.symm q),
          Subtype.ext ?_⟩
        dsimp only [twistorFiberMap]
        rw [twistorFiberVal_mk, Homeomorph.apply_symm_apply, hq, IsometryEquiv.symm_apply_apply]
  hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)

/-- Evaluating `twistorFiberHomeomorph v` on a homogeneous representative `[w]_{S^1}`. -/
@[simp, grind =]
theorem coe_twistorFiberHomeomorph_mk {n : ℕ}
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (twistorFiberHomeomorph v (ComplexProjectiveSpace.mk 1 w) :
      ComplexProjectiveSpace (2 * n + 1)) =
      ComplexProjectiveSpace.mk (2 * n + 1)
        ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (v <• complexFin2SphereHomeomorphUnitQuat w)) :=
  twistorFiberVal_mk v w

end TwistorMapsAndFibers

end QuaternionicProjectiveSpace

end TauCeti

end
