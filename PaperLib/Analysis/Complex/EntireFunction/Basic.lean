module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# The Ring of Entire Functions and Vanishing-Order Divisibility

This module constructs the canonical commutative $\mathbb{C}$-algebra `Complex.EntireFunction` of
entire functions $f : \mathbb{C} \to \mathbb{C}$ (everywhere complex-differentiable maps), equips
it with `FunLike`, `CommRing`, `Algebra ℂ`, `IsDomain`, and `CharZero` instances together with
canonical algebra isomorphisms to the subalgebra of everywhere-differentiable functions and to
`TauCeti.holomorphicFunctions ⊤`, and develops its elementary divisibility and zero-order theory:

1. **Algebraic structure and bridges**: `Complex.EntireFunction`, `@[simp]` evaluation API,
   `Complex.entireSubalgebra`, `Complex.EntireFunction.equivSubalgebra`, and
   `Complex.EntireFunction.equivHolomorphicTop`.
2. **Domain structure and units**: `Complex.EntireFunction.instIsDomain` via the identity theorem,
   `Complex.EntireFunction.isUnit_iff` ($f \in \mathcal{O}(\mathbb{C})^\times \iff \forall z,
   f(z) \neq 0$), and logarithmic lifting `Complex.EntireFunction.exists_exp_eq_of_isUnit`.
3. **Zero sets and analytic vanishing orders**: `Complex.EntireFunction.zeroSet` (closed and
   discrete for $f \neq 0$), `Complex.EntireFunction.orderAt` in $\mathbb{N}_\infty$, additivity
   under multiplication, and the exact divisor characterization
   `Complex.EntireFunction.dvd_iff_forall_orderAt_le`.
4. **Canonical building blocks**: coordinate `Complex.EntireFunction.coord`, exponential
   `Complex.EntireFunction.exp`, sine `Complex.EntireFunction.sin`, normalized integer-zero
   function `Complex.EntireFunction.sinePi` ($\sin(\pi z)$), derivative
   `Complex.EntireFunction.deriv`, and linear-factor division
   `Complex.EntireFunction.exists_eq_sub_mul_of_apply_eq_zero`.

## Main declarations

* `Complex.EntireFunction`, `Complex.entireSubalgebra`, `Complex.EntireFunction.equivSubalgebra`,
  `Complex.EntireFunction.equivHolomorphicTop`
* `Complex.EntireFunction.instCommRing`, `Complex.EntireFunction.instAlgebra`,
  `Complex.EntireFunction.instIsDomain`, `Complex.EntireFunction.instCharZero`
* `Complex.EntireFunction.coord`, `Complex.EntireFunction.exp`, `Complex.EntireFunction.sin`,
  `Complex.EntireFunction.sinePi`, `Complex.EntireFunction.deriv`
* `Complex.EntireFunction.isUnit_iff`, `Complex.EntireFunction.exists_exp_eq_of_isUnit`,
  `Complex.EntireFunction.exists_exp_eq_of_forall_ne_zero`
* `Complex.EntireFunction.zeroSet`, `Complex.EntireFunction.isClosed_zeroSet`,
  `Complex.EntireFunction.isDiscrete_zeroSet`, `Complex.EntireFunction.orderAt`,
  `Complex.EntireFunction.orderAt_mul`, `Complex.EntireFunction.dvd_iff_forall_orderAt_le`,
  `Complex.EntireFunction.exists_mul_isUnit_of_orderAt_eq`,
  `Complex.EntireFunction.exists_eq_sub_mul_of_apply_eq_zero`

## References

* Béchir Amri, *On the structure of the ring of integer-valued entire functions*,
  arXiv:2110.12872 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace Complex

/-- The $\mathbb{C}$-subalgebra of everywhere complex-differentiable maps inside $\mathbb{C} \to
\mathbb{C}$. -/
def entireSubalgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | Differentiable ℂ f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := differentiable_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiable_const 0
  algebraMap_mem' c := differentiable_const c

/-- Definitional carrier formula for `Complex.entireSubalgebra`. -/
theorem coe_entireSubalgebra :
    (entireSubalgebra : Set (ℂ → ℂ)) = {f : ℂ → ℂ | Differentiable ℂ f} := by
  rfl

/-- Membership characterization for `Complex.entireSubalgebra`. -/
@[simp, grind =]
theorem mem_entireSubalgebra {f : ℂ → ℂ} : f ∈ entireSubalgebra ↔ Differentiable ℂ f := by
  rfl

/-- The commutative $\mathbb{C}$-algebra of entire functions $\mathbb{C} \to \mathbb{C}$, i.e.
functions complex-differentiable everywhere on $\mathbb{C}$. -/
structure EntireFunction where
  /-- The underlying function $\mathbb{C} \to \mathbb{C}$. -/
  toFun : ℂ → ℂ
  /-- Everywhere complex differentiability. -/
  differentiable' : Differentiable ℂ toFun

namespace EntireFunction

instance : FunLike EntireFunction ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `Complex.EntireFunction` via pointwise equality on $\mathbb{C}$. -/
@[ext]
theorem ext {f g : EntireFunction} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.coe_injective (funext h)

/-- Definitional evaluation formula for `Complex.EntireFunction`. -/
theorem coe_apply (f : EntireFunction) (z : ℂ) : f z = f.toFun z := rfl

/-- Every `Complex.EntireFunction` is everywhere complex differentiable on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable (f : EntireFunction) : Differentiable ℂ (f : ℂ → ℂ) :=
  f.differentiable'

/-- Every `Complex.EntireFunction` is continuous on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous (f : EntireFunction) : Continuous (f : ℂ → ℂ) :=
  f.differentiable.continuous

/-- Every `Complex.EntireFunction` is complex analytic at every point $z \in \mathbb{C}$. -/
@[fun_prop]
theorem analyticAt (f : EntireFunction) (z : ℂ) : AnalyticAt ℂ (f : ℂ → ℂ) z :=
  f.differentiable.analyticAt z

/-- Every `Complex.EntireFunction` is complex analytic on every subset $s \subseteq \mathbb{C}$. -/
theorem analyticOnNhd (f : EntireFunction) (s : Set ℂ) : AnalyticOnNhd ℂ (f : ℂ → ℂ) s :=
  fun z _ ↦ f.analyticAt z

instance : Zero EntireFunction where
  zero := ⟨0, differentiable_const 0⟩

instance : One EntireFunction where
  one := ⟨1, differentiable_const 1⟩

instance : Add EntireFunction where
  add f g := ⟨fun z ↦ f z + g z, f.differentiable.add g.differentiable⟩

instance : Neg EntireFunction where
  neg f := ⟨fun z ↦ -f z, f.differentiable.neg⟩

instance : Sub EntireFunction where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiable.sub g.differentiable⟩

instance : Mul EntireFunction where
  mul f g := ⟨fun z ↦ f z * g z, f.differentiable.mul g.differentiable⟩

instance : SMul ℕ EntireFunction where
  smul n f := ⟨fun z ↦ n • f z, by
    simpa only [nsmul_eq_mul] using (differentiable_const (n : ℂ)).fun_mul f.differentiable⟩

instance : SMul ℤ EntireFunction where
  smul n f := ⟨fun z ↦ n • f z, by
    simpa only [zsmul_eq_mul] using (differentiable_const (n : ℂ)).fun_mul f.differentiable⟩

instance : SMul ℂ EntireFunction where
  smul c f := ⟨fun z ↦ c * f z, (differentiable_const c).fun_mul f.differentiable⟩

instance : Pow EntireFunction ℕ where
  pow f n := ⟨fun z ↦ f z ^ n, by exact f.differentiable.pow n⟩

instance : NatCast EntireFunction where
  natCast n := ⟨fun _ ↦ n, differentiable_const (n : ℂ)⟩

instance : IntCast EntireFunction where
  intCast n := ⟨fun _ ↦ n, differentiable_const (n : ℂ)⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : EntireFunction) z = 0 := rfl

@[simp, grind =] theorem one_apply (z : ℂ) : (1 : EntireFunction) z = 1 := rfl

@[simp, grind =] theorem add_apply (f g : EntireFunction) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : EntireFunction) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : EntireFunction) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem mul_apply (f g : EntireFunction) (z : ℂ) :
    (f * g) z = f z * g z := rfl

@[simp, grind =] theorem pow_apply (f : EntireFunction) (n : ℕ) (z : ℂ) :
    (f ^ n) z = f z ^ n := rfl

@[simp, grind =] theorem natCast_apply (n : ℕ) (z : ℂ) :
    ((n : EntireFunction) z) = (n : ℂ) := rfl

@[simp, grind =] theorem intCast_apply (n : ℤ) (z : ℂ) :
    ((n : EntireFunction) z) = (n : ℂ) := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : EntireFunction) (z : ℂ) :
    (c • f) z = c * f z := rfl

private theorem nsmul_apply (n : ℕ) (f : EntireFunction) (z : ℂ) :
    (n • f) z = n • f z := rfl

private theorem zsmul_apply (n : ℤ) (f : EntireFunction) (z : ℂ) :
    (n • f) z = n • f z := rfl

/-- Commutative ring structure on `Complex.EntireFunction`. -/
instance instCommRing : CommRing EntireFunction where
  add_assoc a b c := by ext z; simp [add_assoc]
  zero_add a := by ext z; simp
  add_zero a := by ext z; simp
  nsmul := (· • ·)
  nsmul_zero a := by ext z; simp [nsmul_apply]
  nsmul_succ n a := by ext z; simp [nsmul_apply]; ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext z; simp [zsmul_apply]
  zsmul_succ' n a := by ext z; simp [zsmul_apply]; ring
  zsmul_neg' n a := by ext z; simp [zsmul_apply, Int.negSucc_eq]; ring
  neg_add_cancel a := by ext z; simp
  add_comm a b := by ext z; simp [add_comm]
  left_distrib a b c := by ext z; simp [mul_add]
  right_distrib a b c := by ext z; simp [add_mul]
  zero_mul a := by ext z; simp
  mul_zero a := by ext z; simp
  mul_assoc a b c := by ext z; simp [mul_assoc]
  one_mul a := by ext z; simp
  mul_one a := by ext z; simp
  npow n a := a ^ n
  npow_zero a := by ext z; simp
  npow_succ n a := by ext z; simp [pow_succ]
  natCast n := n
  natCast_zero := by ext z; simp
  natCast_succ n := by ext z; simp
  intCast n := n
  intCast_ofNat n := by ext z; simp
  intCast_negSucc n := by ext z; simp [Int.negSucc_eq]
  mul_comm a b := by ext z; simp [mul_comm]
  sub_eq_add_neg a b := by ext z; simp [sub_eq_add_neg]

/-- Evaluation at a point $z \in \mathbb{C}$ as a ring homomorphism `EntireFunction →+* ℂ`. -/
def evalRingHom (z : ℂ) : EntireFunction →+* ℂ where
  toFun f := f z
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem evalRingHom_apply (z : ℂ) (f : EntireFunction) :
    evalRingHom z f = f z := by rfl

/-- Constant entire function $z \mapsto c$. -/
def const (c : ℂ) : EntireFunction :=
  ⟨fun _ ↦ c, differentiable_const c⟩

@[simp, grind =] theorem const_apply (c z : ℂ) : const c z = c := by rfl

/-- $\mathbb{C}$-algebra structure on `Complex.EntireFunction`. -/
instance instAlgebra : Algebra ℂ EntireFunction where
  algebraMap :=
    { toFun := const
      map_one' := by ext z; simp
      map_mul' _ _ := by ext z; simp
      map_zero' := by ext z; simp
      map_add' _ _ := by ext z; simp }
  commutes' c f := by ext z; simp [mul_comm]
  smul_def' c f := by ext z; rfl

@[simp, grind =] theorem algebraMap_apply (c z : ℂ) :
    (algebraMap ℂ EntireFunction c) z = c := by rfl

/-- `Complex.EntireFunction` has characteristic zero. -/
instance instCharZero : CharZero EntireFunction where
  cast_injective m n h := by
    have h0 := congrArg (fun f : EntireFunction ↦ f 0) h
    simpa using h0

/-- `Complex.EntireFunction` is nontrivial. -/
instance instNontrivial : Nontrivial EntireFunction :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun f : EntireFunction ↦ f 0) h)⟩⟩

/-- If an entire function vanishes on a nonempty open ball, it is identically zero. -/
theorem eq_zero_of_eqOn_ball {f : EntireFunction} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.ball c r, f z = 0) : f = 0 := by
  ext z
  have hfreq : ∃ᶠ w in 𝓝[≠] c, (f : ℂ → ℂ) w = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hs
    let ρ : ℝ := min r δ / 2
    have hρ_pos : 0 < ρ := by positivity
    have hw_ball : c + (ρ : ℂ) ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ_pos]
      exact (half_lt_self (lt_min hr hδ_pos)).trans_le (min_le_left _ _)
    have hw_nhds : c + (ρ : ℂ) ∈ Metric.ball c δ \ {c} := by
      refine ⟨?_, fun h ↦ hρ_pos.ne' (by simpa [add_eq_left] using h)⟩
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ_pos]
      exact (half_lt_self (lt_min hr hδ_pos)).trans_le (min_le_right _ _)
    exact ⟨c + ρ, hδ hw_nhds, hf _ hw_ball⟩
  exact (f.analyticOnNhd univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ c) hfreq (mem_univ z)

/-- The ring of entire functions is an integral domain (by the identity theorem on $\mathbb{C}$). -/
instance instIsDomain : IsDomain EntireFunction := by
  have : NoZeroDivisors EntireFunction := ⟨by
    intro f g hfg
    by_contra hne
    push Not at hne
    obtain ⟨hf0, hg0⟩ := hne
    have hfnz : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
      by_contra hz
      push Not at hz
      exact hf0 (by ext z; exact hz z)
    obtain ⟨z₀, hz₀⟩ := hfnz
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne.preimage f.continuous) z₀ hz₀
    have hg_ball : ∀ z ∈ Metric.ball z₀ r, g z = 0 := by
      intro z hz
      have hmul : f z * g z = 0 := congrArg (fun h : EntireFunction ↦ h z) hfg
      exact (mul_eq_zero.mp hmul).resolve_left (hball hz)
    exact hg0 (eq_zero_of_eqOn_ball hr_pos hg_ball)⟩
  exact NoZeroDivisors.to_isDomain EntireFunction

/-- Canonical $\mathbb{C}$-algebra isomorphism between `Complex.EntireFunction` and
`Complex.entireSubalgebra`. -/
def equivSubalgebra : EntireFunction ≃ₐ[ℂ] entireSubalgebra where
  toFun f := ⟨f, f.differentiable⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical $\mathbb{C}$-algebra isomorphism between `Complex.EntireFunction` and
`TauCeti.holomorphicFunctions ⊤`. -/
noncomputable def equivHolomorphicTop :
    EntireFunction ≃ₐ[ℂ] TauCeti.holomorphicFunctions (⊤ : TopologicalSpace.Opens ℂ) where
  toFun f := TauCeti.HolomorphicFunctions.of ⊤ f f.differentiable.differentiableOn
  invFun f := ⟨TauCeti.HolomorphicFunctions.extend f, by
    simpa only [TopologicalSpace.Opens.coe_top] using
      differentiableOn_univ.mp (TauCeti.HolomorphicFunctions.differentiableOn_extend f)⟩
  left_inv f := by
    ext z
    have h1 := TauCeti.HolomorphicFunctions.extend_apply
      (TauCeti.HolomorphicFunctions.of ⊤ (f : ℂ → ℂ) f.differentiable.differentiableOn) ⟨z, trivial⟩
    have h2 := TauCeti.HolomorphicFunctions.of_apply
      (U := (⊤ : TopologicalSpace.Opens ℂ)) (f : ℂ → ℂ) f.differentiable.differentiableOn
      ⟨z, trivial⟩
    exact h1.trans h2
  right_inv f := by
    apply Subtype.ext
    ext ⟨z, _⟩
    rw [TauCeti.HolomorphicFunctions.of_apply]
    exact TauCeti.HolomorphicFunctions.extend_apply f ⟨z, trivial⟩
  map_mul' f g := by
    apply Subtype.ext
    ext ⟨z, _⟩
    simp only [Subalgebra.coe_mul, FunLike.coe_mul, Pi.mul_apply,
      TauCeti.HolomorphicFunctions.of_apply, mul_apply]
  map_add' f g := by
    apply Subtype.ext
    ext ⟨z, _⟩
    simp only [Subalgebra.coe_add, FunLike.coe_add, Pi.add_apply,
      TauCeti.HolomorphicFunctions.of_apply, add_apply]
  map_smul' c f := by
    apply Subtype.ext
    ext ⟨z, _⟩
    simp only [Subalgebra.coe_smul, _root_.smul_apply, smul_eq_mul,
      TauCeti.HolomorphicFunctions.of_apply, smul_apply]

/-- Definitional evaluation formula for `Complex.EntireFunction.equivSubalgebra`. -/
theorem equivSubalgebra_def (f : EntireFunction) :
    equivSubalgebra f = ⟨f, mem_entireSubalgebra.mpr f.differentiable⟩ := by
  apply Subtype.ext
  rfl

/-- Coercion of `Complex.EntireFunction.equivSubalgebra f` to `ℂ → ℂ`. -/
@[simp, grind =]
theorem coe_equivSubalgebra (f : EntireFunction) :
    (equivSubalgebra f : ℂ → ℂ) = f := by
  rfl

/-- Pointwise evaluation of `Complex.EntireFunction.equivSubalgebra f`. -/
theorem equivSubalgebra_apply (f : EntireFunction) (z : ℂ) :
    (equivSubalgebra f : ℂ → ℂ) z = f z := by
  rfl

/-- Definitional inverse formula for `Complex.EntireFunction.equivSubalgebra`. -/
theorem equivSubalgebra_symm_def (g : entireSubalgebra) :
    equivSubalgebra.symm g = ⟨g.val, mem_entireSubalgebra.mp g.property⟩ := by
  apply ext
  intro z
  rfl

/-- Coercion of `Complex.EntireFunction.equivSubalgebra.symm g` to `ℂ → ℂ`. -/
@[simp, grind =]
theorem coe_equivSubalgebra_symm (g : entireSubalgebra) :
    (equivSubalgebra.symm g : ℂ → ℂ) = g := by
  rfl

/-- Pointwise evaluation of `Complex.EntireFunction.equivSubalgebra.symm g`. -/
theorem equivSubalgebra_symm_apply (g : entireSubalgebra) (z : ℂ) :
    equivSubalgebra.symm g z = (g : ℂ → ℂ) z := by
  rfl

/-- Definitional formula for `Complex.EntireFunction.equivHolomorphicTop`. -/
theorem equivHolomorphicTop_def (f : EntireFunction) :
    equivHolomorphicTop f =
      TauCeti.HolomorphicFunctions.of ⊤ f f.differentiable.differentiableOn := by
  rfl

/-- Pointwise evaluation of `Complex.EntireFunction.equivHolomorphicTop f`. -/
@[simp, grind =]
theorem equivHolomorphicTop_apply (f : EntireFunction) (z : (⊤ : TopologicalSpace.Opens ℂ)) :
    (equivHolomorphicTop f).val z = f z := by
  rw [equivHolomorphicTop_def, TauCeti.HolomorphicFunctions.of_apply]

/-- Coercion of `Complex.EntireFunction.equivHolomorphicTop.symm g` to `ℂ → ℂ`. -/
theorem coe_equivHolomorphicTop_symm
    (g : TauCeti.holomorphicFunctions (⊤ : TopologicalSpace.Opens ℂ)) :
    (equivHolomorphicTop.symm g : ℂ → ℂ) = TauCeti.HolomorphicFunctions.extend g := by
  rfl

/-- Pointwise evaluation of `Complex.EntireFunction.equivHolomorphicTop.symm g`. -/
@[simp, grind =]
theorem equivHolomorphicTop_symm_apply
    (g : TauCeti.holomorphicFunctions (⊤ : TopologicalSpace.Opens ℂ)) (z : ℂ) :
    equivHolomorphicTop.symm g z = g.val ⟨z, trivial⟩ := by
  change TauCeti.HolomorphicFunctions.extend g z = g.val ⟨z, trivial⟩
  exact TauCeti.HolomorphicFunctions.extend_apply g ⟨z, trivial⟩

section Constructors

/-- The coordinate function $z \mapsto z$ as an entire function. -/
def coord : EntireFunction :=
  ⟨id, differentiable_id⟩

@[simp, grind =] theorem coord_apply (z : ℂ) : coord z = z := by rfl

/-- Composition of two entire functions. -/
def comp (f g : EntireFunction) : EntireFunction :=
  ⟨fun z ↦ f (g z), f.differentiable.comp g.differentiable⟩

@[simp, grind =] theorem comp_apply (f g : EntireFunction) (z : ℂ) :
    comp f g z = f (g z) := by rfl

/-- The complex exponential of an entire function, $z \mapsto \exp(f(z))$. -/
noncomputable def exp (f : EntireFunction) : EntireFunction :=
  ⟨fun z ↦ _root_.Complex.exp (f z), Complex.differentiable_exp.comp f.differentiable⟩

@[simp, grind =] theorem exp_apply (f : EntireFunction) (z : ℂ) :
    f.exp z = _root_.Complex.exp (f z) := by rfl

/-- The complex sine of an entire function, $z \mapsto \sin(f(z))$. -/
noncomputable def sin (f : EntireFunction) : EntireFunction :=
  ⟨fun z ↦ _root_.Complex.sin (f z), Complex.differentiable_sin.comp f.differentiable⟩

@[simp, grind =] theorem sin_apply (f : EntireFunction) (z : ℂ) :
    f.sin z = _root_.Complex.sin (f z) := by rfl

/-- The normalized sine function $z \mapsto \sin(\pi z)$, whose zeros are precisely $\mathbb{Z}$
with multiplicity $1$. -/
noncomputable def sinePi : EntireFunction :=
  ((Real.pi : ℂ) • coord).sin

@[simp, grind =] theorem sinePi_apply (z : ℂ) :
    sinePi z = _root_.Complex.sin (Real.pi * z) := by rfl

/-- Derivative $f'$ of an entire function as an entire function. -/
noncomputable def deriv (f : EntireFunction) : EntireFunction :=
  ⟨_root_.deriv f, fun z ↦ (f.analyticAt z).deriv.differentiableAt⟩

@[simp, grind =] theorem deriv_apply (f : EntireFunction) (z : ℂ) :
    f.deriv z = _root_.deriv f z := by rfl

end Constructors

section Units

/-- An entire function is a unit in `Complex.EntireFunction` if and only if it is nowhere
vanishing on $\mathbb{C}$. -/
theorem isUnit_iff {f : EntireFunction} : IsUnit f ↔ ∀ z : ℂ, f z ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ z hz
    have h1 : ((u : EntireFunction) * (u⁻¹ : Units EntireFunction)) z = 1 := by
      simp
    rw [mul_apply, hz, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    refine isUnit_iff_exists_inv.mpr ⟨⟨fun z ↦ (f z)⁻¹, f.differentiable.inv hne⟩, ?_⟩
    ext z
    exact mul_inv_cancel₀ (hne z)

/-- Every nowhere-vanishing entire function is the complex exponential of an entire function. -/
theorem exists_exp_eq_of_forall_ne_zero {f : EntireFunction} (hf : ∀ z : ℂ, f z ≠ 0) :
    ∃ g : EntireFunction, g.exp = f := by
  obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ f.differentiable.differentiableOn
    (by simpa [Set.mem_image, Set.mem_univ, true_and, not_exists] using hf)
  refine ⟨⟨L, differentiableOn_univ.mp hL_diff⟩, ?_⟩
  ext z
  rw [exp_apply]
  exact hL_eq (mem_univ z)

/-- Every unit in `Complex.EntireFunction` is the complex exponential of an entire function. -/
theorem exists_exp_eq_of_isUnit {f : EntireFunction} (hf : IsUnit f) :
    ∃ g : EntireFunction, g.exp = f :=
  exists_exp_eq_of_forall_ne_zero (isUnit_iff.mp hf)

end Units

section ZerosAndDivisibility

/-- The zero set $\{z \in \mathbb{C} \mid f(z) = 0\}$ of an entire function $f$. -/
def zeroSet (f : EntireFunction) : Set ℂ :=
  {z : ℂ | f z = 0}

/-- Definitional formula for `Complex.EntireFunction.zeroSet`. -/
theorem zeroSet_def (f : EntireFunction) :
    f.zeroSet = {z : ℂ | f z = 0} := by rfl

@[simp, grind =] theorem mem_zeroSet_iff {f : EntireFunction} {z : ℂ} :
    z ∈ f.zeroSet ↔ f z = 0 := by rfl

/-- The zero set of any entire function is closed in $\mathbb{C}$. -/
theorem isClosed_zeroSet (f : EntireFunction) : IsClosed f.zeroSet := by
  rw [zeroSet_def]
  exact isClosed_eq f.continuous continuous_const

/-- The zero set of a nonzero entire function is discrete in $\mathbb{C}$. -/
theorem isDiscrete_zeroSet {f : EntireFunction} (hf : f ≠ 0) : IsDiscrete f.zeroSet := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro a ha
  rcases (f.analyticAt a).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hzero
    exact False.elim (hf (eq_zero_of_eqOn_ball hr_pos hball))
  · obtain ⟨r, hr_pos, hball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hne)
    refine ⟨Metric.ball a r, Metric.isOpen_ball, ?_⟩
    ext z
    refine ⟨fun ⟨hzb, hfz⟩ ↦ ?_, fun hza ↦ ?_⟩
    · by_contra hne_za
      exact hball z hzb hne_za hfz
    · rw [Set.mem_singleton_iff.mp hza]
      exact ⟨Metric.mem_ball_self hr_pos, ha⟩

/-- The zero set of a product is the union of the zero sets. -/
@[simp] theorem zeroSet_mul (f g : EntireFunction) :
    (f * g).zeroSet = f.zeroSet ∪ g.zeroSet := by
  ext z
  simp [mul_eq_zero]

/-- The complex exponential of an entire function has empty zero set. -/
@[simp] theorem zeroSet_exp (f : EntireFunction) : f.exp.zeroSet = ∅ := by
  ext z
  simp [Complex.exp_ne_zero]

/-- `Complex.EntireFunction.sinePi` vanishes at $z \in \mathbb{C}$ iff $z \in \mathbb{Z}$. -/
theorem sinePi_eq_zero_iff {z : ℂ} :
    sinePi z = 0 ↔ ∃ k : ℤ, z = k := by
  rw [sinePi_apply, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_left_cancel₀ hpi (hk.trans (mul_comm (k : ℂ) (Real.pi : ℂ)))
  · rintro ⟨k, rfl⟩
    exact ⟨k, mul_comm (Real.pi : ℂ) (k : ℂ)⟩

/-- The zero set of `Complex.EntireFunction.sinePi` is `Set.range ((↑) : ℤ → ℂ)`. -/
@[simp] theorem zeroSet_sinePi : sinePi.zeroSet = Set.range ((↑) : ℤ → ℂ) := by
  ext z
  rw [mem_zeroSet_iff, sinePi_eq_zero_iff]
  exact exists_congr fun k ↦ eq_comm

/-- Order of vanishing of an entire function at $z \in \mathbb{C}$, in $\mathbb{N}_\infty$. -/
noncomputable def orderAt (f : EntireFunction) (z : ℂ) : ℕ∞ :=
  analyticOrderAt (f : ℂ → ℂ) z

/-- Definitional formula for `Complex.EntireFunction.orderAt`. -/
theorem orderAt_def (f : EntireFunction) (z : ℂ) :
    f.orderAt z = analyticOrderAt (f : ℂ → ℂ) z := by rfl

@[simp] theorem orderAt_zero (z : ℂ) : (0 : EntireFunction).orderAt z = ⊤ := by
  rw [orderAt_def]
  exact analyticOrderAt_zero

@[simp] theorem orderAt_one (z : ℂ) : (1 : EntireFunction).orderAt z = 0 := by
  rw [orderAt_def, (1 : EntireFunction).analyticAt z |>.analyticOrderAt_eq_zero]
  simp

/-- A nonzero entire function has finite vanishing order at every point. -/
theorem orderAt_ne_top {f : EntireFunction} (hf : f ≠ 0) (z : ℂ) :
    f.orderAt z ≠ ⊤ := by
  rw [orderAt_def, ne_eq, analyticOrderAt_eq_top]
  intro hzero
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hzero
  exact hf (eq_zero_of_eqOn_ball hr_pos hball)

/-- An entire function has order $0$ at $z$ if and only if $f(z) \neq 0$. -/
@[simp] theorem orderAt_eq_zero_iff {f : EntireFunction} {z : ℂ} :
    f.orderAt z = 0 ↔ f z ≠ 0 := by
  rw [orderAt_def, (f.analyticAt z).analyticOrderAt_eq_zero]

/-- An entire function has strictly positive order at $z$ if and only if $f(z) = 0$. -/
theorem orderAt_pos_iff {f : EntireFunction} {z : ℂ} :
    0 < f.orderAt z ↔ f z = 0 := by
  rw [pos_iff_ne_zero, ne_eq, orderAt_eq_zero_iff, not_not]

/-- Vanishing orders are additive under multiplication of entire functions. -/
@[simp] theorem orderAt_mul (f g : EntireFunction) (z : ℂ) :
    (f * g).orderAt z = f.orderAt z + g.orderAt z := by
  rw [orderAt_def, orderAt_def, orderAt_def]
  have hmul : ((f * g : EntireFunction) : ℂ → ℂ) = (f : ℂ → ℂ) * (g : ℂ → ℂ) := by
    ext w; rfl
  rw [hmul, analyticOrderAt_mul (f.analyticAt z) (g.analyticAt z)]

/-- Vanishing order of a power of an entire function. -/
@[simp] theorem orderAt_pow (f : EntireFunction) (n : ℕ) (z : ℂ) :
    (f ^ n).orderAt z = n * f.orderAt z := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, orderAt_one]
  | succ n ih =>
    rw [pow_succ, orderAt_mul, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The order of vanishing of `Complex.EntireFunction.coord - const a` at $a$ is $1$. -/
@[simp] theorem orderAt_coord_sub_self (a : ℂ) :
    (coord - const a).orderAt a = 1 := by
  rw [orderAt_def]
  refine ((coord - const a).analyticAt a).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp) ?_
  have hd : HasDerivAt (fun z : ℂ ↦ z - a) 1 a := (hasDerivAt_id a).sub_const a
  have hfn : ((coord - const a : EntireFunction) : ℂ → ℂ) = fun z : ℂ ↦ z - a := by
    ext z; simp
  rw [hfn, hd.deriv]
  exact one_ne_zero

/-- The order of vanishing of `Complex.EntireFunction.coord - const a` at $z \neq a$ is $0$. -/
theorem orderAt_coord_sub_of_ne {a z : ℂ} (hza : z ≠ a) :
    (coord - const a).orderAt z = 0 := by
  rw [orderAt_eq_zero_iff]
  simp [sub_ne_zero.mpr hza]

/-- Every integer $k \in \mathbb{Z}$ is a simple zero of `Complex.EntireFunction.sinePi`. -/
@[simp] theorem orderAt_sinePi_int (k : ℤ) : sinePi.orderAt (k : ℂ) = 1 := by
  rw [orderAt_def]
  refine (sinePi.analyticAt (k : ℂ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (sinePi_eq_zero_iff.mpr ⟨k, rfl⟩) ?_
  have hd : HasDerivAt (fun z : ℂ ↦ _root_.Complex.sin (Real.pi * z))
      (_root_.Complex.cos (Real.pi * (k : ℂ)) * Real.pi) (k : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) Real.pi (k : ℂ) := by
      simpa using (hasDerivAt_id (k : ℂ)).const_mul (Real.pi : ℂ)
    exact (Complex.hasDerivAt_sin _).comp (k : ℂ) hmul
  have hfn : (sinePi : ℂ → ℂ) = fun z : ℂ ↦ _root_.Complex.sin (Real.pi * z) := by
    ext z; simp
  rw [hfn, hd.deriv]
  have hcos : _root_.Complex.cos (Real.pi * (k : ℂ)) ≠ 0 := by
    have hreal : _root_.Complex.cos (Real.pi * (k : ℂ)) =
        ((Real.cos ((k : ℤ) * Real.pi) : ℝ) : ℂ) := by
      rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
    rw [hreal, Real.cos_int_mul_pi]
    exact_mod_cast zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)
  exact mul_ne_zero hcos (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Every zero of `Complex.EntireFunction.sinePi` has order $1$. -/
theorem orderAt_sinePi_eq_one_iff {z : ℂ} :
    sinePi.orderAt z = 1 ↔ ∃ k : ℤ, z = k := by
  constructor
  · intro h
    have hz : sinePi z = 0 := orderAt_pos_iff.mp (by rw [h]; exact zero_lt_one)
    exact sinePi_eq_zero_iff.mp hz
  · rintro ⟨k, rfl⟩
    exact orderAt_sinePi_int k

/-- Divisibility in `Complex.EntireFunction` is equivalent to pointwise inequality of vanishing
orders across $\mathbb{C}$. -/
theorem dvd_iff_forall_orderAt_le {g f : EntireFunction} (hg : g ≠ 0) :
    g ∣ f ↔ ∀ z : ℂ, g.orderAt z ≤ f.orderAt z := by
  constructor
  · rintro ⟨q, rfl⟩ z
    rw [orderAt_mul]
    exact le_self_add
  · intro hle
    by_cases hf : f = 0
    · subst hf; exact dvd_zero g
    · let q₀ := toMeromorphicNFOn (fun z : ℂ ↦ f z / g z) univ
      have hqm : MeromorphicOn (fun z : ℂ ↦ f z / g z) univ :=
        (f.analyticOnNhd univ).meromorphicOn.div (g.analyticOnNhd univ).meromorphicOn
      have hqnf : MeromorphicNFOn q₀ univ := meromorphicNFOn_toMeromorphicNFOn _ _
      have hq_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt q₀ z := by
        intro z
        rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z),
          fun_meromorphicOrderAt_div (f.analyticAt z).meromorphicAt (g.analyticAt z).meromorphicAt,
          (f.analyticAt z).meromorphicOrderAt_eq, (g.analyticAt z).meromorphicOrderAt_eq,
          ← orderAt_def, ← orderAt_def]
        have hf_ne := orderAt_ne_top hf z
        have hg_ne := orderAt_ne_top hg z
        obtain ⟨mf, hmf⟩ := ENat.ne_top_iff_exists.mp hf_ne
        obtain ⟨mg, hmg⟩ := ENat.ne_top_iff_exists.mp hg_ne
        have hle_nat : mg ≤ mf := by
          have := hle z
          rw [← hmf, ← hmg] at this
          exact WithTop.coe_le_coe.mp this
        rw [← hmf, ← hmg]
        change (0 : WithTop ℤ) ≤ ((mf : ℕ) : WithTop ℤ) - ((mg : ℕ) : WithTop ℤ)
        exact WithTop.coe_le_coe.mpr (by omega)
      have hq_an : AnalyticOnNhd ℂ q₀ univ := fun z _ ↦
        (hqnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hq_nonneg z)
      let q : EntireFunction := ⟨q₀, fun z ↦ (hq_an z (mem_univ z)).differentiableAt⟩
      refine ⟨q, ?_⟩
      have heq_open : EqOn (f : ℂ → ℂ) (fun z ↦ g z * q z) (g.zeroSet)ᶜ := by
        intro z hgz
        have hgz_ne : g z ≠ 0 := hgz
        have hga : AnalyticAt ℂ (fun w ↦ f w / g w) z :=
          (f.analyticAt z).div (g.analyticAt z) hgz_ne
        have hnf_eq : q₀ =ᶠ[𝓝[≠] z] fun w ↦ f w / g w :=
          hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
        have hcont : q₀ z = f z / g z :=
          (((hq_an z (mem_univ z)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
            hga.continuousAt).mp hnf_eq).eq_of_nhds
        change f z = g z * q₀ z
        rw [hcont, mul_div_cancel₀ _ hgz_ne]
      have hdense : Dense (g.zeroSet)ᶜ := by
        rw [dense_iff_inter_open]
        intro U hU hUne
        by_contra hinter
        rw [Set.not_nonempty_iff_eq_empty] at hinter
        have hU_sub : U ⊆ g.zeroSet := by
          intro z hzU
          by_contra hnot
          have hz_mem : z ∈ U ∩ (g.zeroSet)ᶜ := ⟨hzU, hnot⟩
          rw [hinter] at hz_mem
          exact hz_mem
        obtain ⟨z₀, hz₀⟩ := hUne
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
        exact hg (eq_zero_of_eqOn_ball hr_pos fun z hz ↦ hU_sub (hr_sub hz))
      ext z
      exact heq_open.closure f.continuous (g.continuous.mul q.continuous)
        (hdense.closure_eq ▸ mem_univ z)

/-- Dividing an entire function by a linear factor $(z - a)$ whenever $f(a) = 0$. -/
theorem exists_eq_sub_mul_of_apply_eq_zero {f : EntireFunction} {a : ℂ} (hfa : f a = 0) :
    ∃ q : EntireFunction, f = (coord - const a) * q := by
  have hne : coord - const a ≠ 0 := by
    intro h0
    have h1 := congrArg (fun g : EntireFunction ↦ g (a + 1)) h0
    simp at h1
  refine (dvd_iff_forall_orderAt_le hne).mpr fun z ↦ ?_
  rcases eq_or_ne z a with rfl | hza
  · rw [orderAt_coord_sub_self]
    exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hfa)
  · rw [orderAt_coord_sub_of_ne hza]
    exact bot_le

/-- Two nonzero entire functions with identical vanishing orders at every point differ by a unit
(and hence by a complex exponential). -/
theorem exists_mul_isUnit_of_orderAt_eq {f g : EntireFunction} (hf : f ≠ 0) (hg : g ≠ 0)
    (hord : ∀ z : ℂ, f.orderAt z = g.orderAt z) :
    ∃ u : EntireFunction, IsUnit u ∧ f = u * g := by
  obtain ⟨u, hfg⟩ := (dvd_iff_forall_orderAt_le hg).mpr (fun z ↦ (hord z).ge)
  obtain ⟨v, hgf⟩ := (dvd_iff_forall_orderAt_le hf).mpr (fun z ↦ (hord z).le)
  have huv : u * v = 1 := by
    have : IsCancelMulZero EntireFunction := instIsDomain.to_isCancelMulZero
    apply mul_left_cancel₀ hg
    calc g * (u * v) = (g * u) * v := by ring
      _ = f * v := by rw [← hfg]
      _ = g := hgf.symm
      _ = g * 1 := (mul_one g).symm
  exact ⟨u, isUnit_iff_exists_inv.mpr ⟨v, huv⟩, by rw [hfg, mul_comm]⟩

end ZerosAndDivisibility

end EntireFunction

end Complex
