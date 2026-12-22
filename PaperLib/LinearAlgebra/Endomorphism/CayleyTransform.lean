module

public import PaperLib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.End.InvertibleTwo

/-!
# Involutive Endomorphisms, Cayley Transforms, and Skew-Adjoint Isometry Duality

Over an associative unital ring $R$ with $2 \in R^\times$ and a left $R$-module $M$, two rational
correspondences translate nonlinear multiplicative constraints in $\mathrm{End}_R(M)$ into linear
ones without power-series exponentials or logarithms:

1. **Signed reflections and the idempotent–involution bijection**: `Module.End.signedReflection`
   ($e \mapsto 2 e - 1$) sends idempotents to involutions over any ring $R$, and under
   `Invertible (2 : R)` (`TauCeti.invertibleTwoModuleEnd`), `Module.End.evenProj`
   ($s \mapsto \frac{1}{2}(1 + s)$) furnishes `Module.End.idempotentInvolutionEquiv`, identifies
   $\ker(s_e - 1) = \mathrm{im}(e)$ and $\ker(s_e + 1) = \ker(e)$, and preserves centralizers,
   while collapsing $0, 1$, and `Module.End.zmodTwoFstIdempotent` in characteristic $2$.
2. **Proof-guarded Cayley transforms**: `Module.End.cayleyTransform` ($(1 + f)(1 - f)^{-1}$) and
   `Module.End.invCayleyTransform` ($(u - 1)(1 + u)^{-1}$), guarded by `IsUnit`, form mutually
   inverse bijections (`Module.End.cayleyTransformEquiv`) when $2 \in R^\times$, invert via
   $\mathcal{C}(f)^{-1} = \mathcal{C}(-f)$, preserve centralizers and all iterated kernels/ranges,
   and restrict to `Module.End.cayleyNilpotentUnipotentEquiv`.
3. **Skew-adjoint to isometry duality**: Over a commutative ring $R$ with `Invertible (2 : R)` and
   any $R$-bilinear form $B : M \to_R M \to_R R$, $\mathcal{C}(f)$ preserves $B$ iff $f$ is
   $B$-skew-adjoint (`Module.End.forall_bilin_cayleyTransform_eq_iff_skewAdjoint`), witnessed on
   $(\mathbb{Z}/5\mathbb{Z})^2$ by `zmodFiveSkewEndo` and `zmodFiveNonSkewEndo`.

## Main declarations

- `Module.End.signedReflection`, `Module.End.evenProj`,
  `Module.End.idempotentInvolutionEquiv`, `Module.End.ker_signedReflection_sub_one`,
  `Module.End.ker_signedReflection_add_one`, `Module.End.commute_signedReflection_iff`,
  `Module.End.zmodTwoFstIdempotent`, `Module.End.not_injective_signedReflection_zmodTwo`.
- `Module.End.cayleyTransform`, `Module.End.invCayleyTransform`,
  `Module.End.cayleyTransformEquiv`, `Module.End.isUnit_cayleyTransform_iff`,
  `Module.End.cayleyTransform_mul_cayleyTransform_neg`, `Module.End.commute_cayleyTransform_iff`,
  `Module.End.cayleyTransform_sub_one_pow`, `Module.End.ker_cayleyTransform_sub_one_pow`,
  `Module.End.range_cayleyTransform_sub_one_pow`, `Module.End.cayleyNilpotentUnipotentEquiv`,
  `Module.End.zmodThreeShearEndo`.
- `Module.End.forall_bilin_cayleyTransform_eq_iff_skewAdjoint`,
  `Module.End.forall_bilin_eq_iff_invCayleyTransform_skewAdjoint`, `Module.End.zmodFiveDotBilin`,
  `Module.End.zmodFiveSkewEndo`, `Module.End.zmodFiveNonSkewEndo`.

## References

* Colin J. Cotter, *Compatible finite element methods for geophysical fluid dynamics*,
  arXiv:2302.13337 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Module.End

/-! ### Signed reflections and the idempotent–involution correspondence -/

section SignedReflection

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The associated signed reflection $2 e - 1 \in \mathrm{End}_R(M)$ of a linear endomorphism
$e$. When $e$ is idempotent, `signedReflection e` acts as $+1$ on $\mathrm{im}(e)$ and $-1$ on
$\ker(e)$ and squares to $1$. -/
def signedReflection (e : Module.End R M) : Module.End R M := 2 * e - 1

/-- Definitional expansion of `Module.End.signedReflection`. -/
theorem signedReflection_def (e : Module.End R M) : signedReflection e = 2 * e - 1 := rfl

/-- Splitting formula $2 e - 1 = e - (1 - e)$ expressing `signedReflection e` as the difference
of $e$ and its complementary operator $1 - e$. -/
theorem signedReflection_eq_sub_one_sub (e : Module.End R M) :
    signedReflection e = e - (1 - e) := by
  rw [signedReflection_def]
  noncomm_ring

/-- Pointwise evaluation of `signedReflection e` on $x \in M$: $(2 e - 1)(x) = 2 e(x) - x$. -/
@[simp, grind =]
theorem signedReflection_apply (e : Module.End R M) (x : M) :
    signedReflection e x = 2 • e x - x := by
  rw [signedReflection_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, ofNat_apply,
    _root_.one_apply_eq_self]

/-- The signed reflection of the zero endomorphism is $-1$. -/
@[simp]
theorem signedReflection_zero : signedReflection (0 : Module.End R M) = -1 := by
  rw [signedReflection_def, mul_zero, zero_sub]

/-- The signed reflection of the identity endomorphism is $1$. -/
@[simp]
theorem signedReflection_one : signedReflection (1 : Module.End R M) = 1 := by
  rw [signedReflection_def, mul_one, ← one_add_one_eq_two, add_sub_cancel_right]

/-- Complementation $e \mapsto 1 - e$ intertwines with negation of the associated signed
reflection: $s_{1 - e} = -s_e$. -/
@[simp] theorem signedReflection_one_sub (e : Module.End R M) :
    signedReflection (1 - e) = -signedReflection e := by
  rw [signedReflection_def, signedReflection_def]
  noncomm_ring

/-- Shifted identity $s_e - 1 = 2(e - 1)$ for `signedReflection`. -/
theorem signedReflection_sub_one (e : Module.End R M) : signedReflection e - 1 = 2 * (e - 1) := by
  rw [signedReflection_def]
  noncomm_ring

/-- Shifted identity $s_e + 1 = 2 e$ for `signedReflection`. -/
theorem signedReflection_add_one (e : Module.End R M) : signedReflection e + 1 = 2 * e := by
  rw [signedReflection_def, sub_add_cancel]

/-- For every idempotent endomorphism $e \in \mathrm{End}_R(M)$ over any ring $R$, the associated
signed reflection $2 e - 1$ satisfies $(2 e - 1)(2 e - 1) = 1$. -/
theorem signedReflection_mul_self {e : Module.End R M} (he : IsIdempotentElem e) :
    signedReflection e * signedReflection e = 1 := by
  calc
    signedReflection e * signedReflection e
      = 4 * (e * e) - 4 * e + 1 := by
          rw [signedReflection_def]
          noncomm_ring
    _ = 1 := by rw [he.eq, sub_self, zero_add]

/-- For every idempotent endomorphism $e \in \mathrm{End}_R(M)$, $(2 e - 1)^2 = 1$. -/
theorem signedReflection_sq {e : Module.End R M} (he : IsIdempotentElem e) :
    signedReflection e ^ 2 = 1 := by
  rw [sq, signedReflection_mul_self he]

/-- Every idempotent endomorphism $e$ yields an invertible signed reflection $2 e - 1$. -/
theorem isUnit_signedReflection {e : Module.End R M} (he : IsIdempotentElem e) :
    IsUnit (signedReflection e) :=
  isUnit_iff_exists.mpr ⟨signedReflection e, signedReflection_mul_self he,
    signedReflection_mul_self he⟩

/-- If $e$ is idempotent, then `signedReflection e` fixes every vector in `LinearMap.range e`. -/
theorem signedReflection_apply_of_mem_range {e : Module.End R M} (he : IsIdempotentElem e)
    {x : M} (hx : x ∈ LinearMap.range e) :
    signedReflection e x = x := by
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  have hey : e (e y) = e y := by
    simpa [_root_.mul_apply_eq_comp] using DFunLike.congr_fun he.eq y
  rw [signedReflection_apply, hey, two_nsmul, add_sub_cancel_right]

/-- For any endomorphism $e$, `signedReflection e` acts as $-1$ on `LinearMap.ker e`. -/
theorem signedReflection_apply_of_mem_ker {e : Module.End R M} {x : M} (hx : x ∈ LinearMap.ker e) :
    signedReflection e x = -x := by
  rw [signedReflection_apply, LinearMap.mem_ker.mp hx, smul_zero, zero_sub]

/-- Any endomorphism $u$ commuting with $e$ also commutes with `signedReflection e`. -/
theorem _root_.Commute.signedReflection {e u : Module.End R M} (h : Commute e u) :
    Commute (signedReflection e) u := by
  rw [signedReflection_def]
  exact ((Commute.ofNat_left 2 u).mul_left h).sub_left (Commute.one_left u)

end SignedReflection
section IdempotentInvolutionEquiv

variable {R M : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- Evaluating `signedReflection` on `Module.End.evenProj s` recovers $s$ for every endomorphism $s$
when $2 \in R^\times$. -/
@[simp] theorem signedReflection_evenProj (s : Module.End R M) :
    signedReflection (evenProj s) = s := by
  ext x
  rw [signedReflection_apply, evenProj_apply, two_nsmul, ← two_smul R, smul_smul, mul_invOf_self,
    one_smul, add_sub_cancel_left]

/-- Evaluating `Module.End.evenProj` on `signedReflection e` recovers $e$ for every endomorphism $e$
when $2 \in R^\times$. -/
@[simp] theorem evenProj_signedReflection (e : Module.End R M) :
    evenProj (signedReflection e) = e := by
  ext x
  have hsum : x + (2 • e x - x) = (2 : R) • e x := by rw [two_nsmul, two_smul]; abel
  rw [evenProj_apply, signedReflection_apply, hsum, invOf_smul_smul]

/-- The computable bijection $\{e \in \mathrm{End}_R(M) \mid e^2 = e\} \simeq \{s \in
\mathrm{End}_R(M) \mid s^2 = 1\}$ between idempotent and involutive endomorphisms over any ring $R$
with `Invertible (2 : R)`, given forward by `signedReflection` and backward by `evenProj`. -/
def idempotentInvolutionEquiv :
    {e : Module.End R M // IsIdempotentElem e} ≃ {s : Module.End R M // s * s = 1} where
  toFun e := ⟨signedReflection e.val, signedReflection_mul_self e.property⟩
  invFun s := ⟨evenProj s.val, isIdempotentElem_evenProj (by rw [sq, s.property])⟩
  left_inv e := Subtype.ext (evenProj_signedReflection e.val)
  right_inv s := Subtype.ext (signedReflection_evenProj s.val)

/-- Forward coercion of `idempotentInvolutionEquiv` applies `signedReflection`. -/
@[simp, grind =]
theorem coe_idempotentInvolutionEquiv_apply
    (e : {e : Module.End R M // IsIdempotentElem e}) :
    (idempotentInvolutionEquiv e : Module.End R M) = signedReflection e.val := rfl

/-- Inverse coercion of `idempotentInvolutionEquiv` applies `evenProj`. -/
@[simp, grind =]
theorem coe_idempotentInvolutionEquiv_symm_apply
    (s : {s : Module.End R M // s * s = 1}) :
    (idempotentInvolutionEquiv.symm s : Module.End R M) = evenProj s.val := rfl

/-- When $2 \in R^\times$ and $e$ is idempotent, the $+1$-eigenspace $\ker(s_e - 1)$ of
`signedReflection e` equals $\mathrm{im}(e)$. -/
theorem ker_signedReflection_sub_one {e : Module.End R M} (he : IsIdempotentElem e) :
    LinearMap.ker (signedReflection e - 1) = LinearMap.range e := by
  rw [← range_evenProj (signedReflection_sq he), evenProj_signedReflection]

/-- When $2 \in R^\times$, the $-1$-eigenspace $\ker(s_e + 1)$ of `signedReflection e` equals
$\ker(e)$ (valid for every endomorphism $e$, and in particular for every idempotent $e$). -/
theorem ker_signedReflection_add_one (e : Module.End R M) :
    LinearMap.ker (signedReflection e + 1) = LinearMap.ker e := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have h2 : (2 : R) • e x = 0 := by
      have hx' : (2 * e) x = 0 := by rwa [← signedReflection_add_one]
      simpa [_root_.mul_apply_eq_comp, ofNat_apply, two_nsmul, two_smul] using hx'
    simpa using congrArg (⅟(2 : R) • ·) h2
  · intro hx
    rw [signedReflection_add_one, _root_.mul_apply_eq_comp, hx, map_zero]

/-- When $2 \in R^\times$, an endomorphism $u$ commutes with `signedReflection e` if and only if
$u$ commutes with $e$. -/
@[simp] theorem commute_signedReflection_iff {e u : Module.End R M} :
    Commute (signedReflection e) u ↔ Commute e u := by
  refine ⟨fun h ↦ ?_, Commute.signedReflection⟩
  rw [← evenProj_signedReflection e]
  ext x
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, evenProj_apply, evenProj_apply,
    map_smul, map_add]
  have hu : signedReflection e (u x) = u (signedReflection e x) := DFunLike.congr_fun h.eq x
  rw [hu]

end IdempotentInvolutionEquiv
section CharTwoSharpness

/-- First-coordinate projection $(x, y) \mapsto (x, 0)$ on $(\mathbb{Z}/2\mathbb{Z})^2$, serving
alongside $0$ and $1$ as one of three pairwise distinct idempotents collapsing to the identity
under `signedReflection` in characteristic $2$. -/
def zmodTwoFstIdempotent : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
  (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).prod 0

/-- Definitional expansion of `Module.End.zmodTwoFstIdempotent`. -/
theorem zmodTwoFstIdempotent_def :
    zmodTwoFstIdempotent = (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).prod 0 := rfl

/-- Pointwise evaluation of `zmodTwoFstIdempotent` sends $(x, y)$ to $(x, 0)$. -/
@[simp, grind =]
theorem zmodTwoFstIdempotent_apply (p : ZMod 2 × ZMod 2) :
    zmodTwoFstIdempotent p = (p.1, 0) := rfl

/-- `zmodTwoFstIdempotent` is an idempotent endomorphism of $(\mathbb{Z}/2\mathbb{Z})^2$. -/
theorem isIdempotentElem_zmodTwoFstIdempotent : IsIdempotentElem zmodTwoFstIdempotent := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rfl

/-- `zmodTwoFstIdempotent` is distinct from $0$. -/
theorem zmodTwoFstIdempotent_ne_zero : zmodTwoFstIdempotent ≠ 0 := by
  intro h
  have h10 := DFunLike.congr_fun h (1, 0)
  simp at h10

/-- `zmodTwoFstIdempotent` is distinct from $1$. -/
theorem zmodTwoFstIdempotent_ne_one : zmodTwoFstIdempotent ≠ 1 := by
  intro h
  have h01 := DFunLike.congr_fun h (0, 1)
  simp at h01

/-- On $(\mathbb{Z}/2\mathbb{Z})^2$ over $\mathbb{Z}/2\mathbb{Z}$, every endomorphism $e$ (and in
particular each of the three distinct idempotents $0$, $1$, and `zmodTwoFstIdempotent`) satisfies
`signedReflection e = 1`. -/
@[simp] theorem signedReflection_zmodTwo_eq_one (e : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) :
    signedReflection e = 1 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [signedReflection_apply, two_nsmul, ← two_smul (ZMod 2) (e (x, y)), h2, zero_smul, zero_sub,
    _root_.one_apply_eq_self]
  ext
  · change -x = x
    rw [← neg_one_mul, hneg, one_mul]
  · change -y = y
    rw [← neg_one_mul, hneg, one_mul]

/-- Sharpness of `Invertible (2 : R)` in the idempotent–involution correspondence: on
$(\mathbb{Z}/2\mathbb{Z})^2$ over $\mathbb{Z}/2\mathbb{Z}$, `signedReflection` is not injective
(collapsing $0$, $1$, and `zmodTwoFstIdempotent` all to $1$). -/
theorem not_injective_signedReflection_zmodTwo :
    ¬ Function.Injective (signedReflection (R := ZMod 2) (M := ZMod 2 × ZMod 2)) := by
  intro hinj
  have h01 :
      signedReflection (0 : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) =
        signedReflection (zmodTwoFstIdempotent) := by
    rw [signedReflection_zmodTwo_eq_one, signedReflection_zmodTwo_eq_one]
  exact zmodTwoFstIdempotent_ne_zero (hinj h01).symm

end CharTwoSharpness

/-! ### Proof-guarded Cayley and inverse Cayley transforms -/

section CayleyGeneral

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The algebraic Cayley transform $\mathcal{C}(f) = (1 + f)(1 - f)^{-1} \in \mathrm{End}_R(M)$
of a linear endomorphism $f$ guarded by the invertibility witness `hf : IsUnit (1 - f)`. -/
noncomputable def cayleyTransform (f : Module.End R M) (hf : IsUnit (1 - f)) :
    Module.End R M := (1 + f) * ↑hf.unit⁻¹

/-- Definitional expansion of `Module.End.cayleyTransform`. -/
theorem cayleyTransform_def (f : Module.End R M) (hf : IsUnit (1 - f)) :
    cayleyTransform f hf = (1 + f) * ↑hf.unit⁻¹ := rfl

/-- The algebraic inverse Cayley transform $\mathcal{C}^{-1}(u) = (u - 1)(1 + u)^{-1} \in
\mathrm{End}_R(M)$ of a linear endomorphism $u$ guarded by `hu : IsUnit (1 + u)`. -/
noncomputable def invCayleyTransform (u : Module.End R M) (hu : IsUnit (1 + u)) :
    Module.End R M := (u - 1) * ↑hu.unit⁻¹

/-- Definitional expansion of `Module.End.invCayleyTransform`. -/
theorem invCayleyTransform_def (u : Module.End R M) (hu : IsUnit (1 + u)) :
    invCayleyTransform u hu = (u - 1) * ↑hu.unit⁻¹ := rfl

/-- The Cayley transform of $0$ is $1$. -/
@[simp]
theorem cayleyTransform_zero (h0 : IsUnit (1 - (0 : Module.End R M))) :
    cayleyTransform 0 h0 = 1 := by
  have h1 : (h0.unit : Module.End R M) = 1 := by simp [sub_zero]
  have hinv : (↑h0.unit⁻¹ : Module.End R M) = 1 := by
    have hu : h0.unit⁻¹ = 1 := inv_eq_one.mpr (Units.ext h1)
    exact congrArg Units.val hu
  rw [cayleyTransform_def, add_zero, hinv, mul_one]

/-- The inverse Cayley transform of $1$ is $0$. -/
@[simp]
theorem invCayleyTransform_one (h1 : IsUnit (1 + (1 : Module.End R M))) :
    invCayleyTransform 1 h1 = 0 := by
  rw [invCayleyTransform_def, sub_self, zero_mul]

/-- The factors $1 + f$ and $(1 - f)^{-1}$ in $\mathcal{C}(f)$ commute. -/
theorem commute_one_add_unit_inv (f : Module.End R M) (hf : IsUnit (1 - f)) :
    Commute (1 + f) (↑hf.unit⁻¹ : Module.End R M) := by
  have hc : Commute (1 + f) (↑hf.unit : Module.End R M) := by
    rw [IsUnit.unit_spec]
    change (1 + f) * (1 - f) = (1 - f) * (1 + f)
    noncomm_ring
  exact hc.units_inv_right

/-- Reversed-factor presentation $\mathcal{C}(f) = (1 - f)^{-1}(1 + f)$. -/
theorem cayleyTransform_eq_unit_inv_mul (f : Module.End R M) (hf : IsUnit (1 - f)) :
    cayleyTransform f hf = ↑hf.unit⁻¹ * (1 + f) := by
  rw [cayleyTransform_def, (commute_one_add_unit_inv f hf).eq]

/-- Right defining equation $\mathcal{C}(f) (1 - f) = 1 + f$. -/
theorem cayleyTransform_mul_one_sub (f : Module.End R M) (hf : IsUnit (1 - f)) :
    cayleyTransform f hf * (1 - f) = 1 + f := by
  rw [cayleyTransform_def, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- Left defining equation $(1 - f) \mathcal{C}(f) = 1 + f$. -/
theorem one_sub_mul_cayleyTransform (f : Module.End R M) (hf : IsUnit (1 - f)) :
    (1 - f) * cayleyTransform f hf = 1 + f := by
  rw [cayleyTransform_eq_unit_inv_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- Pointwise defining equation $\mathcal{C}(f)((1 - f) x) = (1 + f) x$. -/
@[grind =]
theorem cayleyTransform_one_sub_apply (f : Module.End R M) (hf : IsUnit (1 - f))
    (x : M) :
    cayleyTransform f hf ((1 - f) x) = (1 + f) x := by
  rw [← _root_.mul_apply_eq_comp, cayleyTransform_mul_one_sub]

/-- The factors $u - 1$ and $(1 + u)^{-1}$ in $\mathcal{C}^{-1}(u)$ commute. -/
theorem commute_sub_one_unit_inv (u : Module.End R M) (hu : IsUnit (1 + u)) :
    Commute (u - 1) (↑hu.unit⁻¹ : Module.End R M) := by
  have hc : Commute (u - 1) (↑hu.unit : Module.End R M) := by
    rw [IsUnit.unit_spec]
    change (u - 1) * (1 + u) = (1 + u) * (u - 1)
    noncomm_ring
  exact hc.units_inv_right

/-- Reversed-factor presentation $\mathcal{C}^{-1}(u) = (1 + u)^{-1}(u - 1)$. -/
theorem invCayleyTransform_eq_unit_inv_mul (u : Module.End R M) (hu : IsUnit (1 + u)) :
    invCayleyTransform u hu = ↑hu.unit⁻¹ * (u - 1) := by
  rw [invCayleyTransform_def, (commute_sub_one_unit_inv u hu).eq]

/-- Right defining equation $\mathcal{C}^{-1}(u) (1 + u) = u - 1$. -/
theorem invCayleyTransform_mul_one_add (u : Module.End R M) (hu : IsUnit (1 + u)) :
    invCayleyTransform u hu * (1 + u) = u - 1 := by
  rw [invCayleyTransform_def, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- Left defining equation $(1 + u) \mathcal{C}^{-1}(u) = u - 1$. -/
theorem one_add_mul_invCayleyTransform (u : Module.End R M) (hu : IsUnit (1 + u)) :
    (1 + u) * invCayleyTransform u hu = u - 1 := by
  rw [invCayleyTransform_eq_unit_inv_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- Pointwise defining equation $\mathcal{C}^{-1}(u)((1 + u) x) = (u - 1) x$. -/
@[grind =]
theorem invCayleyTransform_one_add_apply (u : Module.End R M) (hu : IsUnit (1 + u))
    (x : M) :
    invCayleyTransform u hu ((1 + u) x) = (u - 1) x := by
  rw [← _root_.mul_apply_eq_comp, invCayleyTransform_mul_one_add]

/-- Expansion $1 + \mathcal{C}(f) = 2 (1 - f)^{-1}$. -/
theorem one_add_cayleyTransform (f : Module.End R M) (hf : IsUnit (1 - f)) :
    1 + cayleyTransform f hf = 2 * ↑hf.unit⁻¹ := by
  have hsum : (1 - f) + (1 + f) = (2 : Module.End R M) := by rw [← one_add_one_eq_two]; abel
  calc
    1 + cayleyTransform f hf = (1 - f) * ↑hf.unit⁻¹ + (1 + f) * ↑hf.unit⁻¹ := by
      rw [IsUnit.mul_val_inv, cayleyTransform_def]
    _ = 2 * ↑hf.unit⁻¹ := by rw [← add_mul, hsum]

/-- Expansion $\mathcal{C}(f) - 1 = 2 f (1 - f)^{-1}$. -/
theorem cayleyTransform_sub_one (f : Module.End R M) (hf : IsUnit (1 - f)) :
    cayleyTransform f hf - 1 = 2 * f * ↑hf.unit⁻¹ := by
  have hdiff : (1 + f) - (1 - f) = 2 * f := by rw [two_mul]; abel
  calc
    cayleyTransform f hf - 1 = (1 + f) * ↑hf.unit⁻¹ - (1 - f) * ↑hf.unit⁻¹ := by
      rw [IsUnit.mul_val_inv, cayleyTransform_def]
    _ = 2 * f * ↑hf.unit⁻¹ := by rw [← sub_mul, hdiff]

/-- Expansion $1 - \mathcal{C}^{-1}(u) = 2 (1 + u)^{-1}$. -/
theorem one_sub_invCayleyTransform (u : Module.End R M) (hu : IsUnit (1 + u)) :
    1 - invCayleyTransform u hu = 2 * ↑hu.unit⁻¹ := by
  have hdiff : (1 + u) - (u - 1) = (2 : Module.End R M) := by rw [← one_add_one_eq_two]; abel
  calc
    1 - invCayleyTransform u hu = (1 + u) * ↑hu.unit⁻¹ - (u - 1) * ↑hu.unit⁻¹ := by
      rw [IsUnit.mul_val_inv, invCayleyTransform_def]
    _ = 2 * ↑hu.unit⁻¹ := by rw [← sub_mul, hdiff]

/-- Expansion $1 + \mathcal{C}^{-1}(u) = 2 u (1 + u)^{-1}$. -/
theorem one_add_invCayleyTransform (u : Module.End R M) (hu : IsUnit (1 + u)) :
    1 + invCayleyTransform u hu = 2 * u * ↑hu.unit⁻¹ := by
  have hsum : (1 + u) + (u - 1) = 2 * u := by rw [two_mul]; abel
  calc
    1 + invCayleyTransform u hu = (1 + u) * ↑hu.unit⁻¹ + (u - 1) * ↑hu.unit⁻¹ := by
      rw [IsUnit.mul_val_inv, invCayleyTransform_def]
    _ = 2 * u * ↑hu.unit⁻¹ := by rw [← add_mul, hsum]

/-- $\mathcal{C}(f)$ is a unit in $\mathrm{End}_R(M)$ if and only if $1 + f$ is a unit. -/
theorem isUnit_cayleyTransform_iff (f : Module.End R M) (hf : IsUnit (1 - f)) :
    IsUnit (cayleyTransform f hf) ↔ IsUnit (1 + f) := by
  rw [cayleyTransform_def, Units.isUnit_mul_units]

/-- When both $1 - f$ and $1 - (-f) = 1 + f$ are units, $\mathcal{C}(-f)$ is a right inverse of
$\mathcal{C}(f)$: $\mathcal{C}(f) \cdot \mathcal{C}(-f) = 1$. -/
theorem cayleyTransform_mul_cayleyTransform_neg (f : Module.End R M)
    (hf : IsUnit (1 - f)) (hf_neg : IsUnit (1 - -f)) :
    cayleyTransform f hf * cayleyTransform (-f) hf_neg = 1 := by
  calc
    cayleyTransform f hf * cayleyTransform (-f) hf_neg
      = ((1 + f) * ((↑hf.unit⁻¹ : Module.End R M) * (1 - f))) * ↑hf_neg.unit⁻¹ := by
          rw [cayleyTransform_def, cayleyTransform_def, ← sub_eq_add_neg]
          simp only [mul_assoc]
    _ = (1 + f) * ↑hf_neg.unit⁻¹ := by rw [IsUnit.val_inv_mul, mul_one]
    _ = (1 - -f) * ↑hf_neg.unit⁻¹ := by
          congr 1
          exact (sub_neg_eq_add 1 f).symm
    _ = 1 := IsUnit.mul_val_inv hf_neg

/-- When both $1 - f$ and $1 - (-f) = 1 + f$ are units, $\mathcal{C}(-f)$ is a left inverse of
$\mathcal{C}(f)$: $\mathcal{C}(-f) \cdot \mathcal{C}(f) = 1$. -/
theorem cayleyTransform_neg_mul_cayleyTransform (f : Module.End R M)
    (hf : IsUnit (1 - f)) (hf_neg : IsUnit (1 - -f)) :
    cayleyTransform (-f) hf_neg * cayleyTransform f hf = 1 := by
  have h1f : (1 : Module.End R M) + f = 1 - -f := (sub_neg_eq_add 1 f).symm
  calc
    cayleyTransform (-f) hf_neg * cayleyTransform f hf
      = (1 + -f) * ↑hf_neg.unit⁻¹ * ((1 + f) * ↑hf.unit⁻¹) := rfl
    _ = ((1 + -f) * ((↑hf_neg.unit⁻¹ : Module.End R M) * (1 - -f))) * ↑hf.unit⁻¹ := by
          rw [h1f]
          simp only [mul_assoc]
    _ = (1 - f) * ↑hf.unit⁻¹ := by rw [IsUnit.val_inv_mul, mul_one, ← sub_eq_add_neg]
    _ = 1 := IsUnit.mul_val_inv hf

/-- Any endomorphism $g$ commuting with $f$ commutes with $\mathcal{C}(f)$. -/
theorem _root_.Commute.cayleyTransform {f g : Module.End R M} (hf : IsUnit (1 - f))
    (hfg : Commute f g) :
    Commute (cayleyTransform f hf) g := by
  rw [cayleyTransform_def]
  have hplus : Commute (1 + f) g := (Commute.one_left g).add_left hfg
  have hminus : Commute (↑hf.unit : Module.End R M) g := by
    rw [IsUnit.unit_spec]
    exact (Commute.one_left g).sub_left hfg
  exact hplus.mul_left hminus.units_inv_left

/-- Any endomorphism $g$ commuting with $u$ commutes with $\mathcal{C}^{-1}(u)$. -/
theorem _root_.Commute.invCayleyTransform {u g : Module.End R M} (hu : IsUnit (1 + u))
    (hug : Commute u g) :
    Commute (invCayleyTransform u hu) g := by
  rw [invCayleyTransform_def]
  have hsub : Commute (u - 1) g := hug.sub_left (Commute.one_left g)
  have hadd : Commute (↑hu.unit : Module.End R M) g := by
    rw [IsUnit.unit_spec]
    exact (Commute.one_left g).add_left hug
  exact hsub.mul_left hadd.units_inv_left

/-- The endomorphism $f$ commutes with $2 (1 - f)^{-1}$. -/
theorem commute_two_mul_unit_inv (f : Module.End R M) (hf : IsUnit (1 - f)) :
    Commute f (2 * (↑hf.unit⁻¹ : Module.End R M)) := by
  have hc : Commute f (↑hf.unit : Module.End R M) := by
    rw [IsUnit.unit_spec]
    exact (Commute.one_right f).sub_right rfl
  exact (Commute.ofNat_right f 2).mul_right hc.units_inv_right

/-- Iterated power identity $(\mathcal{C}(f) - 1)^k = f^k \cdot (2 (1 - f)^{-1})^k$ for every $k
\in \mathbb{N}$. -/
theorem cayleyTransform_sub_one_pow (f : Module.End R M) (hf : IsUnit (1 - f)) (k : ℕ) :
    (cayleyTransform f hf - 1) ^ k = f ^ k * (2 * ↑hf.unit⁻¹) ^ k := by
  have heq : cayleyTransform f hf - 1 = f * (2 * ↑hf.unit⁻¹) := by
    rw [cayleyTransform_sub_one, ← mul_assoc, (Commute.ofNat_left 2 f).eq]
  rw [heq, (commute_two_mul_unit_inv f hf).mul_pow]

/-- Commuted iterated power identity $(\mathcal{C}(f) - 1)^k = (2 (1 - f)^{-1})^k \cdot f^k$ for
every $k \in \mathbb{N}$. -/
theorem cayleyTransform_sub_one_pow_eq_pow_mul (f : Module.End R M) (hf : IsUnit (1 - f)) (k : ℕ) :
    (cayleyTransform f hf - 1) ^ k = (2 * ↑hf.unit⁻¹) ^ k * f ^ k := by
  rw [cayleyTransform_sub_one_pow, ((commute_two_mul_unit_inv f hf).pow_pow k k).eq]

/-- If $u - 1$ is nilpotent and $1 + u$ is a unit, then $\mathcal{C}^{-1}(u)$ is nilpotent. -/
theorem isNilpotent_invCayleyTransform_of_isNilpotent_sub_one {u : Module.End R M}
    (hu_nil : IsNilpotent (u - 1)) (hu : IsUnit (1 + u)) :
    IsNilpotent (invCayleyTransform u hu) := by
  rw [invCayleyTransform_def]
  exact (commute_sub_one_unit_inv u hu).isNilpotent_mul_right hu_nil

end CayleyGeneral

/-! ### Cayley duality, centralizers, iterated kernels/ranges, and nilpotent–unipotent bijection -/

section CayleyInvertibleTwo

variable {R M : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- When $2 \in R^\times$ and $1 - f$ is a unit, $1 + \mathcal{C}(f) = 2 (1 - f)^{-1}$ is a unit
in $\mathrm{End}_R(M)$. -/
theorem isUnit_one_add_cayleyTransform (f : Module.End R M) (hf : IsUnit (1 - f)) :
    IsUnit (1 + cayleyTransform f hf) := by
  let _ : Invertible (2 : Module.End R M) := TauCeti.invertibleTwoModuleEnd R
  rw [one_add_cayleyTransform]
  exact (isUnit_of_invertible (2 : Module.End R M)).mul hf.unit⁻¹.isUnit

/-- When $2 \in R^\times$ and $1 + u$ is a unit, $1 - \mathcal{C}^{-1}(u) = 2 (1 + u)^{-1}$ is a
unit in $\mathrm{End}_R(M)$. -/
theorem isUnit_one_sub_invCayleyTransform (u : Module.End R M) (hu : IsUnit (1 + u)) :
    IsUnit (1 - invCayleyTransform u hu) := by
  let _ : Invertible (2 : Module.End R M) := TauCeti.invertibleTwoModuleEnd R
  rw [one_sub_invCayleyTransform]
  exact (isUnit_of_invertible (2 : Module.End R M)).mul hu.unit⁻¹.isUnit

/-- Left-inverse law $\mathcal{C}^{-1}(\mathcal{C}(f)) = f$ when $2 \in R^\times$. -/
@[simp] theorem invCayleyTransform_cayleyTransform (f : Module.End R M) (hf : IsUnit (1 - f))
    (hc : IsUnit (1 + cayleyTransform f hf) := isUnit_one_add_cayleyTransform f hf) :
    invCayleyTransform (cayleyTransform f hf) hc = f := by
  apply hc.mul_right_cancel
  rw [invCayleyTransform_mul_one_add, cayleyTransform_sub_one, one_add_cayleyTransform,
    ← mul_assoc, (Commute.ofNat_left 2 f).eq]

/-- Right-inverse law $\mathcal{C}(\mathcal{C}^{-1}(u)) = u$ when $2 \in R^\times$. -/
@[simp] theorem cayleyTransform_invCayleyTransform (u : Module.End R M) (hu : IsUnit (1 + u))
    (hc : IsUnit (1 - invCayleyTransform u hu) := isUnit_one_sub_invCayleyTransform u hu) :
    cayleyTransform (invCayleyTransform u hu) hc = u := by
  apply hc.mul_right_cancel
  rw [cayleyTransform_mul_one_sub, one_add_invCayleyTransform, one_sub_invCayleyTransform,
    ← mul_assoc, (Commute.ofNat_left 2 u).eq]

/-- The Cayley domain bijection $\{f \in \mathrm{End}_R(M) \mid \mathrm{IsUnit}(1 - f)\} \simeq
\{u \in \mathrm{End}_R(M) \mid \mathrm{IsUnit}(1 + u)\}$ when `Invertible (2 : R)`. -/
noncomputable def cayleyTransformEquiv :
    {f : Module.End R M // IsUnit (1 - f)} ≃ {u : Module.End R M // IsUnit (1 + u)} where
  toFun f := ⟨cayleyTransform f.val f.property, isUnit_one_add_cayleyTransform f.val f.property⟩
  invFun u := ⟨invCayleyTransform u.val u.property, isUnit_one_sub_invCayleyTransform u.val
      u.property⟩
  left_inv f := Subtype.ext (invCayleyTransform_cayleyTransform f.val f.property _)
  right_inv u := Subtype.ext (cayleyTransform_invCayleyTransform u.val u.property _)

/-- Forward coercion of `cayleyTransformEquiv` applies `cayleyTransform`. -/
@[simp, grind =]
theorem coe_cayleyTransformEquiv_apply
    (f : {f : Module.End R M // IsUnit (1 - f)}) :
    (cayleyTransformEquiv f : Module.End R M) = cayleyTransform f.val f.property := rfl

/-- Inverse coercion of `cayleyTransformEquiv` applies `invCayleyTransform`. -/
@[simp, grind =]
theorem coe_cayleyTransformEquiv_symm_apply
    (u : {u : Module.End R M // IsUnit (1 + u)}) :
    (cayleyTransformEquiv.symm u : Module.End R M) = invCayleyTransform u.val u.property := rfl

/-- Centralizer invariance of the Cayley transform when $2 \in R^\times$: $\mathcal{C}(f)$
commutes with $g$ if and only if $f$ commutes with $g$. -/
@[simp] theorem commute_cayleyTransform_iff {f g : Module.End R M} (hf : IsUnit (1 - f)) :
    Commute (cayleyTransform f hf) g ↔ Commute f g := by
  refine ⟨fun h ↦ ?_, Commute.cayleyTransform hf⟩
  have hinv := h.invCayleyTransform (isUnit_one_add_cayleyTransform f hf)
  rwa [invCayleyTransform_cayleyTransform] at hinv

/-- Iterated kernel preservation: for every $k \in \mathbb{N}$ when $2 \in R^\times$,
$\ker((\mathcal{C}(f) - 1)^k) = \ker(f^k)$. -/
theorem ker_cayleyTransform_sub_one_pow (f : Module.End R M) (hf : IsUnit (1 - f)) (k : ℕ) :
    LinearMap.ker ((cayleyTransform f hf - 1) ^ k) = LinearMap.ker (f ^ k) := by
  let _ : Invertible (2 : Module.End R M) := TauCeti.invertibleTwoModuleEnd R
  have hw : IsUnit ((2 * (↑hf.unit⁻¹ : Module.End R M)) ^ k) :=
    ((isUnit_of_invertible (2 : Module.End R M)).mul hf.unit⁻¹.isUnit).pow k
  obtain ⟨w, hwk⟩ := hw
  rw [cayleyTransform_sub_one_pow_eq_pow_mul, ← hwk]
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have h1 : (↑w⁻¹ : Module.End R M) (((w : Module.End R M) * f ^ k) x) = 0 := by
      rw [hx, map_zero]
    rw [← _root_.mul_apply_eq_comp, ← mul_assoc, Units.inv_mul, one_mul] at h1
    exact h1
  · intro hx
    rw [_root_.mul_apply_eq_comp, hx, map_zero]

/-- Iterated range preservation: for every $k \in \mathbb{N}$ when $2 \in R^\times$,
$\mathrm{im}((\mathcal{C}(f) - 1)^k) = \mathrm{im}(f^k)$. -/
theorem range_cayleyTransform_sub_one_pow (f : Module.End R M) (hf : IsUnit (1 - f)) (k : ℕ) :
    LinearMap.range ((cayleyTransform f hf - 1) ^ k) = LinearMap.range (f ^ k) := by
  let _ : Invertible (2 : Module.End R M) := TauCeti.invertibleTwoModuleEnd R
  have hw : IsUnit ((2 * (↑hf.unit⁻¹ : Module.End R M)) ^ k) :=
    ((isUnit_of_invertible (2 : Module.End R M)).mul hf.unit⁻¹.isUnit).pow k
  obtain ⟨w, hwk⟩ := hw
  rw [cayleyTransform_sub_one_pow, ← hwk]
  ext y
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(w : Module.End R M) x, by rw [_root_.mul_apply_eq_comp]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(↑w⁻¹ : Module.End R M) x, ?_⟩
    have hwx : (w : Module.End R M) ((↑w⁻¹ : Module.End R M) x) = x := by
      have hm := DFunLike.congr_fun w.mul_inv x
      rwa [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] at hm
    rw [_root_.mul_apply_eq_comp, hwx]

/-- Exact nilpotency-index preservation: when $2 \in R^\times$, $(\mathcal{C}(f) - 1)^k = 0$ if
and only if $f^k = 0$. -/
@[simp] theorem cayleyTransform_sub_one_pow_eq_zero_iff (f : Module.End R M) (hf : IsUnit (1 - f))
    (k : ℕ) :
    (cayleyTransform f hf - 1) ^ k = 0 ↔ f ^ k = 0 := by
  rw [← LinearMap.ker_eq_top, ker_cayleyTransform_sub_one_pow, LinearMap.ker_eq_top]

/-- When $2 \in R^\times$, $\mathcal{C}(f) - 1$ is nilpotent if and only if $f$ is nilpotent. -/
@[simp] theorem isNilpotent_cayleyTransform_sub_one_iff (f : Module.End R M) (hf : IsUnit (1 - f)) :
    IsNilpotent (cayleyTransform f hf - 1) ↔ IsNilpotent f := by
  simp only [IsNilpotent, cayleyTransform_sub_one_pow_eq_zero_iff]

/-- Every unipotent endomorphism $u \in \mathrm{End}_R(M)$ (meaning `IsNilpotent (u - 1)`) over a
ring with `Invertible (2 : R)` satisfies `IsUnit (1 + u)`. -/
theorem isUnit_one_add_of_isNilpotent_sub_one {u : Module.End R M} (hu : IsNilpotent (u - 1)) :
    IsUnit (1 + u) := by
  let _ : Invertible (2 : Module.End R M) := TauCeti.invertibleTwoModuleEnd R
  have hcomm : Commute (u - 1) (2 : Module.End R M) := Commute.ofNat_right (u - 1) 2
  have hsum : 1 + u = (2 : Module.End R M) + (u - 1) := by
    rw [← one_add_one_eq_two]
    abel
  rw [hsum]
  exact hu.isUnit_add_left_of_commute (isUnit_of_invertible (2 : Module.End R M)) hcomm

/-- The logarithm-free Cayley bijection $\{f \in \mathrm{End}_R(M) \mid \mathrm{IsNilpotent}(f)\}
\simeq \{u \in \mathrm{End}_R(M) \mid \mathrm{IsNilpotent}(u - 1)\}$ between nilpotent and
unipotent endomorphisms over any ring $R$ with `Invertible (2 : R)`. -/
noncomputable def cayleyNilpotentUnipotentEquiv :
    {f : Module.End R M // IsNilpotent f} ≃ {u : Module.End R M // IsNilpotent (u - 1)} where
  toFun f := ⟨cayleyTransform f.val f.property.isUnit_one_sub,
      (isNilpotent_cayleyTransform_sub_one_iff f.val f.property.isUnit_one_sub).mpr f.property⟩
  invFun u := ⟨invCayleyTransform u.val (isUnit_one_add_of_isNilpotent_sub_one u.property),
      isNilpotent_invCayleyTransform_of_isNilpotent_sub_one u.property _⟩
  left_inv f := Subtype.ext (invCayleyTransform_cayleyTransform f.val f.property.isUnit_one_sub _)
  right_inv u := Subtype.ext (cayleyTransform_invCayleyTransform u.val _ _)

/-- Forward coercion of `cayleyNilpotentUnipotentEquiv` applies `cayleyTransform`. -/
@[simp, grind =]
theorem coe_cayleyNilpotentUnipotentEquiv_apply
    (f : {f : Module.End R M // IsNilpotent f}) :
    (cayleyNilpotentUnipotentEquiv f : Module.End R M) =
      cayleyTransform f.val f.property.isUnit_one_sub := rfl

/-- Inverse coercion of `cayleyNilpotentUnipotentEquiv` applies `invCayleyTransform`. -/
@[simp, grind =]
theorem coe_cayleyNilpotentUnipotentEquiv_symm_apply
    (u : {u : Module.End R M // IsNilpotent (u - 1)}) :
    (cayleyNilpotentUnipotentEquiv.symm u : Module.End R M) =
      invCayleyTransform u.val (isUnit_one_add_of_isNilpotent_sub_one u.property) := rfl

end CayleyInvertibleTwo
section ZModThreeNilpotentWitness

/-- Nilpotent shear endomorphism $(x, y) \mapsto (y, 0)$ of nilpotency index $2$ on
$(\mathbb{Z}/3\mathbb{Z})^2$. -/
def zmodThreeShearEndo : Module.End (ZMod 3) (ZMod 3 × ZMod 3) :=
  (LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)).prod 0

/-- Definitional expansion of `Module.End.zmodThreeShearEndo`. -/
theorem zmodThreeShearEndo_def :
    zmodThreeShearEndo = (LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)).prod 0 := rfl

/-- Pointwise evaluation of `zmodThreeShearEndo` sends $(x, y)$ to $(y, 0)$. -/
@[simp, grind =]
theorem zmodThreeShearEndo_apply (p : ZMod 3 × ZMod 3) :
    zmodThreeShearEndo p = (p.2, 0) := rfl

/-- `zmodThreeShearEndo` is nonzero on $(\mathbb{Z}/3\mathbb{Z})^2$. -/
theorem zmodThreeShearEndo_ne_zero : zmodThreeShearEndo ≠ 0 := by
  intro h
  have h01 := DFunLike.congr_fun h (0, 1)
  simp at h01

/-- The square of `zmodThreeShearEndo` vanishes. -/
@[simp]
theorem zmodThreeShearEndo_sq : zmodThreeShearEndo ^ 2 = 0 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp [sq]

/-- `zmodThreeShearEndo` is nilpotent on $(\mathbb{Z}/3\mathbb{Z})^2$. -/
theorem isNilpotent_zmodThreeShearEndo :
    IsNilpotent zmodThreeShearEndo := ⟨2, zmodThreeShearEndo_sq⟩

/-- On $(\mathbb{Z}/3\mathbb{Z})^2$, the Cayley transform of `zmodThreeShearEndo` is a
non-identity unipotent operator of unipotency index $2$. -/
theorem cayleyTransform_zmodThreeShearEndo_ne_one :
    cayleyTransform zmodThreeShearEndo isNilpotent_zmodThreeShearEndo.isUnit_one_sub ≠ 1 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  intro h
  have hpow :
      (cayleyTransform zmodThreeShearEndo isNilpotent_zmodThreeShearEndo.isUnit_one_sub - 1) ^ 1 =
        0 := by
    rw [h, sub_self, pow_one]
  have hf0 : zmodThreeShearEndo = 0 := by
    simpa [pow_one] using
      (cayleyTransform_sub_one_pow_eq_zero_iff zmodThreeShearEndo
        isNilpotent_zmodThreeShearEndo.isUnit_one_sub 1).mp hpow
  exact zmodThreeShearEndo_ne_zero hf0

/-- The unipotent image of `zmodThreeShearEndo` under `cayleyTransform` has exact unipotency
exponent $2$: $(\mathcal{C}(f) - 1)^2 = 0$. -/
theorem cayleyTransform_zmodThreeShearEndo_sub_one_sq :
    (cayleyTransform zmodThreeShearEndo isNilpotent_zmodThreeShearEndo.isUnit_one_sub - 1) ^ 2 =
      0 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  exact (cayleyTransform_sub_one_pow_eq_zero_iff zmodThreeShearEndo
    isNilpotent_zmodThreeShearEndo.isUnit_one_sub 2).mpr zmodThreeShearEndo_sq

end ZModThreeNilpotentWitness

/-! ### Cayley's skew-adjoint to isometry theorem for arbitrary bilinear forms -/

section BilinearPolarization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Bilinear polarization identity for any $R$-bilinear form $B : M \to_R M \to_R R$ and $f \in
\mathrm{End}_R(M)$: $B((1 + f)v, (1 + f)w) - B((1 - f)v, (1 - f)w) = 2 (B(f v, w) + B(v, f w))$. -/
theorem bilin_one_add_sub_one_sub (B : M →ₗ[R] M →ₗ[R] R) (f : Module.End R M) (v w : M) :
    B ((1 + f) v) ((1 + f) w) - B ((1 - f) v) ((1 - f) w) =
      2 * (B (f v) w + B v (f w)) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, _root_.one_apply_eq_self, map_add, map_sub]
  ring

end BilinearPolarization
section BilinearCayley

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- **Cayley's skew-adjoint to isometry theorem for arbitrary bilinear forms**: over a commutative
ring $R$ with `Invertible (2 : R)` and for any $R$-bilinear form $B : M \to_R M \to_R R$ (without
symmetry, alternation, nondegeneracy, or finiteness assumptions), $\mathcal{C}(f)$ preserves $B$
if and only if $f$ is $B$-skew-adjoint. -/
theorem forall_bilin_cayleyTransform_eq_iff_skewAdjoint (B : M →ₗ[R] M →ₗ[R] R)
    (f : Module.End R M) (hf : IsUnit (1 - f)) :
    (∀ x y : M, B (cayleyTransform f hf x) (cayleyTransform f hf y) = B x y) ↔
      (∀ x y : M, B (f x) y + B x (f y) = 0) := by
  constructor
  · intro hiso v w
    have hpol := bilin_one_add_sub_one_sub B f v w
    rw [← cayleyTransform_one_sub_apply f hf v, ← cayleyTransform_one_sub_apply f hf w,
      hiso ((1 - f) v) ((1 - f) w), sub_self] at hpol
    have hzero := congrArg (⅟(2 : R) * ·) hpol.symm
    simpa [← mul_assoc] using hzero
  · intro hskew x y
    let v : M := (↑hf.unit⁻¹ : Module.End R M) x
    let w : M := (↑hf.unit⁻¹ : Module.End R M) y
    have hv : (1 - f) v = x := by
      have h := DFunLike.congr_fun (IsUnit.mul_val_inv hf) x
      rwa [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] at h
    have hw : (1 - f) w = y := by
      have h := DFunLike.congr_fun (IsUnit.mul_val_inv hf) y
      rwa [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] at h
    have hpol := bilin_one_add_sub_one_sub B f v w
    rw [← cayleyTransform_one_sub_apply f hf v, ← cayleyTransform_one_sub_apply f hf w,
      hv, hw, hskew v w, mul_zero, sub_eq_zero] at hpol
    exact hpol

/-- **Dual Cayley isometry characterization**: over a commutative ring $R$ with `Invertible (2 : R)`
and for any $R$-bilinear form $B : M \to_R M \to_R R$, an operator $u \in \mathrm{End}_R(M)$ with
$1 + u \in \mathrm{End}_R(M)^\times$ preserves $B$ if and only if $\mathcal{C}^{-1}(u)$ is
$B$-skew-adjoint. -/
theorem forall_bilin_eq_iff_invCayleyTransform_skewAdjoint (B : M →ₗ[R] M →ₗ[R] R)
    (u : Module.End R M) (hu : IsUnit (1 + u)) :
    (∀ x y : M, B (u x) (u y) = B x y) ↔
      (∀ x y : M, B (invCayleyTransform u hu x) y + B x (invCayleyTransform u hu y) = 0) := by
  have hc := isUnit_one_sub_invCayleyTransform u hu
  rw [← forall_bilin_cayleyTransform_eq_iff_skewAdjoint B (invCayleyTransform u hu) hc]
  simp only [cayleyTransform_invCayleyTransform u hu hc]

end BilinearCayley
section ZModFiveOrthogonalWitness

/-- Standard dot-product bilinear form $B((x_1, x_2), (y_1, y_2)) = x_1 y_1 + x_2 y_2$ on
$(\mathbb{Z}/5\mathbb{Z})^2$. -/
def zmodFiveDotBilin : (ZMod 5 × ZMod 5) →ₗ[ZMod 5] (ZMod 5 × ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
  LinearMap.mk₂ (ZMod 5) (fun x y ↦ x.1 * y.1 + x.2 * y.2)
    (fun x₁ x₂ y ↦ by simp; ring)
    (fun c x y ↦ by simp; ring)
    (fun x y₁ y₂ ↦ by simp; ring)
    (fun c x y ↦ by simp; ring)

/-- Definitional expansion of `Module.End.zmodFiveDotBilin`. -/
theorem zmodFiveDotBilin_def : zmodFiveDotBilin =
      LinearMap.mk₂ (ZMod 5) (fun x y ↦ x.1 * y.1 + x.2 * y.2)
        (fun x₁ x₂ y ↦ by simp; ring)
        (fun c x y ↦ by simp; ring)
        (fun x y₁ y₂ ↦ by simp; ring)
        (fun c x y ↦ by simp; ring) := rfl

/-- Pointwise evaluation of `zmodFiveDotBilin` computes $x_1 y_1 + x_2 y_2$. -/
@[simp, grind =]
theorem zmodFiveDotBilin_apply (x y : ZMod 5 × ZMod 5) :
    zmodFiveDotBilin x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- Quarter-turn skew-adjoint operator $g(x_1, x_2) = (-x_2, x_1)$ on
$(\mathbb{Z}/5\mathbb{Z})^2$. -/
def zmodFiveSkewEndo : Module.End (ZMod 5) (ZMod 5 × ZMod 5) :=
  (-LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5)).prod (LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5))

/-- Definitional expansion of `Module.End.zmodFiveSkewEndo`. -/
theorem zmodFiveSkewEndo_def : zmodFiveSkewEndo = (-LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5)).prod
        (LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)) := rfl

/-- Pointwise evaluation of `zmodFiveSkewEndo` sends $(x_1, x_2)$ to $(-x_2, x_1)$. -/
@[simp, grind =]
theorem zmodFiveSkewEndo_apply (x : ZMod 5 × ZMod 5) :
    zmodFiveSkewEndo x = (-x.2, x.1) := rfl

/-- Non-skew-adjoint coordinate scaling operator $h(x_1, x_2) = (2 x_1, 0)$ on
$(\mathbb{Z}/5\mathbb{Z})^2$. -/
def zmodFiveNonSkewEndo : Module.End (ZMod 5) (ZMod 5 × ZMod 5) :=
  ((2 : ZMod 5) • LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)).prod 0

/-- Definitional expansion of `Module.End.zmodFiveNonSkewEndo`. -/
theorem zmodFiveNonSkewEndo_def : zmodFiveNonSkewEndo =
      ((2 : ZMod 5) • LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)).prod 0 := rfl

/-- Pointwise evaluation of `zmodFiveNonSkewEndo` sends $(x_1, x_2)$ to $(2 x_1, 0)$. -/
@[simp, grind =]
theorem zmodFiveNonSkewEndo_apply (x : ZMod 5 × ZMod 5) :
    zmodFiveNonSkewEndo x = (2 * x.1, 0) := rfl

/-- On $(\mathbb{Z}/5\mathbb{Z})^2$, $1 - g$ is invertible with explicit inverse $3 (1 + g)$. -/
theorem isUnit_one_sub_zmodFiveSkewEndo : IsUnit (1 - zmodFiveSkewEndo) := by
  have hsq : zmodFiveSkewEndo * zmodFiveSkewEndo = -1 := by ext <;> simp
  have h6 : (3 : ZMod 5) • (2 : Module.End (ZMod 5) (ZMod 5 × ZMod 5)) = 1 := by
    have h2 : (2 : Module.End (ZMod 5) (ZMod 5 × ZMod 5)) = (2 : ZMod 5) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    rw [h2, smul_smul, show (3 * 2 : ZMod 5) = 1 by decide, one_smul]
  have hmul1 : (1 - zmodFiveSkewEndo) * (1 + zmodFiveSkewEndo) = 2 := by
    calc
      (1 - zmodFiveSkewEndo) * (1 + zmodFiveSkewEndo) =
          1 - zmodFiveSkewEndo * zmodFiveSkewEndo := by noncomm_ring
      _ = 2 := by rw [hsq, sub_neg_eq_add, one_add_one_eq_two]
  have hmul2 : (1 + zmodFiveSkewEndo) * (1 - zmodFiveSkewEndo) = 2 := by
    calc
      (1 + zmodFiveSkewEndo) * (1 - zmodFiveSkewEndo) =
          1 - zmodFiveSkewEndo * zmodFiveSkewEndo := by noncomm_ring
      _ = 2 := by rw [hsq, sub_neg_eq_add, one_add_one_eq_two]
  refine ⟨⟨1 - zmodFiveSkewEndo, (3 : ZMod 5) • (1 + zmodFiveSkewEndo), ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, hmul1, h6]
  · rw [smul_mul_assoc, hmul2, h6]

/-- `zmodFiveSkewEndo` is skew-adjoint with respect to `zmodFiveDotBilin`. -/
theorem zmodFiveDotBilin_zmodFiveSkewEndo_skewAdjoint (x y : ZMod 5 × ZMod 5) :
    zmodFiveDotBilin (zmodFiveSkewEndo x) y + zmodFiveDotBilin x (zmodFiveSkewEndo y) = 0 := by
  simp only [zmodFiveDotBilin_apply, zmodFiveSkewEndo_apply]
  ring

/-- Positive odd-characteristic witness: the Cayley transform of `zmodFiveSkewEndo` preserves the
dot-product bilinear form `zmodFiveDotBilin` on $(\mathbb{Z}/5\mathbb{Z})^2$. -/
theorem forall_zmodFiveDotBilin_cayleyTransform_zmodFiveSkewEndo :
    ∀ x y : ZMod 5 × ZMod 5, zmodFiveDotBilin
        (cayleyTransform zmodFiveSkewEndo isUnit_one_sub_zmodFiveSkewEndo x)
        (cayleyTransform zmodFiveSkewEndo isUnit_one_sub_zmodFiveSkewEndo y) =
      zmodFiveDotBilin x y := by
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  exact (forall_bilin_cayleyTransform_eq_iff_skewAdjoint zmodFiveDotBilin zmodFiveSkewEndo
    isUnit_one_sub_zmodFiveSkewEndo).mpr zmodFiveDotBilin_zmodFiveSkewEndo_skewAdjoint

/-- The Cayley transform of `zmodFiveSkewEndo` is a non-identity isometry of
$(\mathbb{Z}/5\mathbb{Z})^2$. -/
theorem cayleyTransform_zmodFiveSkewEndo_ne_one :
    cayleyTransform zmodFiveSkewEndo isUnit_one_sub_zmodFiveSkewEndo ≠ 1 := by
  intro h
  have hmul := cayleyTransform_mul_one_sub zmodFiveSkewEndo isUnit_one_sub_zmodFiveSkewEndo
  rw [h, one_mul] at hmul
  have h10 := congrArg Prod.snd (DFunLike.congr_fun hmul (1, 0))
  revert h10
  decide

/-- On $(\mathbb{Z}/5\mathbb{Z})^2$, $1 - h$ is an involution $(x_1, x_2) \mapsto (-x_1, x_2)$
and hence a unit in $\mathrm{End}_{\mathbb{Z}/5\mathbb{Z}}((\mathbb{Z}/5\mathbb{Z})^2)$. -/
theorem isUnit_one_sub_zmodFiveNonSkewEndo : IsUnit (1 - zmodFiveNonSkewEndo) := by
  have hsq : (1 - zmodFiveNonSkewEndo) * (1 - zmodFiveNonSkewEndo) = 1 := by
    apply LinearMap.ext
    rintro ⟨x₁, x₂⟩
    ext
    · change (x₁ - 2 * x₁) - 2 * (x₁ - 2 * x₁) = x₁
      ring
    · simp
  exact ⟨⟨1 - zmodFiveNonSkewEndo, 1 - zmodFiveNonSkewEndo, hsq, hsq⟩, rfl⟩

/-- `zmodFiveNonSkewEndo` is not skew-adjoint with respect to `zmodFiveDotBilin`. -/
theorem not_zmodFiveDotBilin_zmodFiveNonSkewEndo_skewAdjoint :
    ¬ ∀ x y : ZMod 5 × ZMod 5, zmodFiveDotBilin (zmodFiveNonSkewEndo x) y +
        zmodFiveDotBilin x (zmodFiveNonSkewEndo y) = 0 := by
  intro h
  have h10 := h (1, 0) (1, 0)
  revert h10
  decide

/-- Negative odd-characteristic witness: the Cayley transform of `zmodFiveNonSkewEndo` does not
preserve `zmodFiveDotBilin` on $(\mathbb{Z}/5\mathbb{Z})^2$. -/
theorem not_forall_zmodFiveDotBilin_cayleyTransform_zmodFiveNonSkewEndo :
    ¬ ∀ x y : ZMod 5 × ZMod 5, zmodFiveDotBilin
        (cayleyTransform zmodFiveNonSkewEndo isUnit_one_sub_zmodFiveNonSkewEndo x)
        (cayleyTransform zmodFiveNonSkewEndo isUnit_one_sub_zmodFiveNonSkewEndo y) =
      zmodFiveDotBilin x y := by
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  rw [forall_bilin_cayleyTransform_eq_iff_skewAdjoint]
  exact not_zmodFiveDotBilin_zmodFiveNonSkewEndo_skewAdjoint

end ZModFiveOrthogonalWitness

end Module.End
