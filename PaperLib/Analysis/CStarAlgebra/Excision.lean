module

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.CStarAlgebra.PureState

import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector

/-!
# Excision of Pure States

This module develops the Akemann–Anderson–Pedersen pure-state excision theorem for possibly
non-unital complex $C^*$-algebras: every pure state $f \in \mathrm{ext}\, S(A)$ extends to a pure
state $\widetilde{f}$ on the minimal unitization $A^{+1}$, whose restricted GNS representation
$\pi_{\widetilde{f}}|_A$ is irreducible and satisfies one-vector self-adjoint Kadison transitivity.
Consequently $\ker f = L_f + L_f^*$ for the left kernel $L_f = \{x \in A : f(x^* x) = 0\}$, there
exists a positive unit-norm peak element $c \in A_+$ with $f(c) = 1$, and the decreasing net
$e_u = c - c^{1/2} u c^{1/2}$ indexed by the directed open positive unit ball of the hereditary
kernel $B_f = L_f \cap L_f^*$ excises $f$:
$\lim_u \|e_u x e_u - f(x) e_u^2\| = 0$ for all $x \in A$.

## Main declarations

* `CStarAlgebra.IsExcisingNet`, `CStarAlgebra.isExcisingNet_def`,
  `CStarAlgebra.isExcisingNet_iff`: excising nets for states on possibly non-unital complex
  $C^*$-algebras.
* `CStarAlgebra.leftKernel`, `CStarAlgebra.isClosedLeftIdeal_leftKernel`,
  `CStarAlgebra.hereditaryKernel`, `CStarAlgebra.isHereditary_hereditaryKernel`: the left kernel
  $L_f = \{x \in A : f(x^* x) = 0\}$ and its hereditary symmetric core $B_f = L_f \cap L_f^*$.
* `CStarAlgebra.unitizationExtend`, `CStarAlgebra.unitizationExtend_mem_stateSpace`,
  `CStarAlgebra.unitizationExtend_mem_extremePoints_stateSpace`,
  `CStarAlgebra.unitizationGNS`: extension of states and pure states to the minimal unitization
  `Unitization ℂ A`.
* `CStarAlgebra.isIrreducible_gnsStarAlgHom_comp_inr`,
  `CStarAlgebra.exists_isSelfAdjoint_norm_le_one_norm_sub_lt`,
  `CStarAlgebra.exists_isSelfAdjoint_gnsStarAlgHom_apply_eq`: irreducibility of
  $\pi_{\widetilde{f}}|_A$, strong-operator approximation by self-adjoint contractions in $A$, and
  one-vector self-adjoint Kadison transitivity.
* `CStarAlgebra.mem_ker_iff_exists_add_star_leftKernel`,
  `CStarAlgebra.exists_nonneg_norm_eq_one_apply_eq_one`: the kernel decomposition
  $\ker f = L_f + L_f^*$ and existence of a positive unit-norm element peaking at $f(c) = 1$.
* `CStarAlgebra.exists_excising_net_of_mem_extremePoints_stateSpace`: the Akemann–Anderson–Pedersen
  pure-state excision theorem.
* `CStarAlgebra.exists_pure_state_and_excising_net_cstarMatrix_two`: explicit `[Nontrivial]`
  noncommutative witness on $M_2(\mathbb{C})$ for the vector state $e_{00}$.

## References

* Yongqi Fan, Xiaofei Qi, Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of
  Triple Products on $C^*$-Algebras*, arXiv:2607.12623 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology Unitization
open scoped ComplexOrder ComplexStarModule CStarAlgebra InnerProductSpace Pointwise

namespace CStarAlgebra

/-! ### Excising Nets -/

section ExcisingNet

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A net `e : Λ → A` of positive unit-norm elements *excises* a functional `f : WeakDual ℂ A`
if `‖e α * x * e α - f x • (e α * e α)‖ → 0` along `Filter.atTop` for every `x : A`.
For non-vacuous excision, `Λ` should be a nonempty directed preorder (so `Filter.atTop` is
`NeBot`). -/
def IsExcisingNet {Λ : Type*} [Preorder Λ] (f : WeakDual ℂ A) (e : Λ → A) : Prop :=
  (∀ α : Λ, 0 ≤ e α ∧ ‖e α‖ = 1) ∧
    ∀ x : A, Tendsto (fun α : Λ ↦ ‖e α * x * e α - f x • (e α * e α)‖) atTop (𝓝 0)

/-- Definitional unfolding of `CStarAlgebra.IsExcisingNet`. -/
theorem isExcisingNet_def {Λ : Type*} [Preorder Λ] (f : WeakDual ℂ A) (e : Λ → A) :
    IsExcisingNet f e = ((∀ α : Λ, 0 ≤ e α ∧ ‖e α‖ = 1) ∧
      ∀ x : A, Tendsto (fun α : Λ ↦ ‖e α * x * e α - f x • (e α * e α)‖) atTop (𝓝 0)) := rfl

/-- Characterization of `CStarAlgebra.IsExcisingNet`. -/
theorem isExcisingNet_iff {Λ : Type*} [Preorder Λ] {f : WeakDual ℂ A} {e : Λ → A} :
    IsExcisingNet f e ↔ (∀ α : Λ, 0 ≤ e α ∧ ‖e α‖ = 1) ∧
      ∀ x : A, Tendsto (fun α : Λ ↦ ‖e α * x * e α - f x • (e α * e α)‖) atTop (𝓝 0) := Iff.rfl

end ExcisingNet

/-! ### Left Kernel and Hereditary Kernel of a State -/

section Kernels

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma map_star_of_mem_stateSpace {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {φ : WeakDual ℂ B} (hφ : φ ∈ TauCeti.stateSpace B) (a : B) :
    φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  exact map_star ω a

private lemma map_mul_eq_zero_of_star_mul_self_eq_zero {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {φ : WeakDual ℂ B} (hφ : φ ∈ TauCeti.stateSpace B)
    {x : B} (hx : φ (star x * x) = 0) (y : B) : φ (star x * y) = 0 := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω x y
  have h0 : ω (star x * x) = 0 := hx
  rw [h0, norm_zero, zero_mul] at hcs
  have hn0 : ‖ω (star x * y)‖ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)

private lemma map_mul_star_eq_zero_of_mul_star_self_eq_zero {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {φ : WeakDual ℂ B} (hφ : φ ∈ TauCeti.stateSpace B)
    {y : B} (hy : φ (y * star y) = 0) (x : B) : φ (x * star y) = 0 := by
  have h := map_mul_eq_zero_of_star_mul_self_eq_zero hφ (x := star y)
    (by simpa [star_star] using hy) (star x)
  rw [star_star] at h
  have hst := map_star_of_mem_stateSpace hφ (x * star y)
  rw [star_mul, star_star, h] at hst
  exact star_eq_zero.mp hst.symm

private lemma add_star_mul_self_le_two_smul (x y : A) :
    star (x + y) * (x + y) ≤ (2 : ℝ) • (star x * x + star y * y) := by
  rw [← sub_nonneg]
  have hdiff : (2 : ℝ) • (star x * x + star y * y) - star (x + y) * (x + y) =
      star (x - y) * (x - y) := by
    rw [two_smul, star_add, star_sub]; noncomm_ring
  exact hdiff ▸ star_mul_self_nonneg (x - y)

/-- The *left kernel* $L_f = \{x \in A : f(x^* x) = 0\}$ of a state $f \in S(A)$, bundled as a
$\mathbb{C}$-submodule of $A$. -/
def leftKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) : Submodule ℂ A where
  carrier := {x : A | f (star x * x) = 0}
  add_mem' {x y} hx hy := by
    let ω := TauCeti.stateToPositiveLinearMap f hf
    have h0 : (0 : ℂ) ≤ f (star (x + y) * (x + y)) :=
      TauCeti.map_nonneg_of_mem_stateSpace hf (star_mul_self_nonneg (x + y))
    have hle : f (star (x + y) * (x + y)) ≤ f ((2 : ℝ) • (star x * x + star y * y)) := by
      change ω (star (x + y) * (x + y)) ≤ ω ((2 : ℝ) • (star x * x + star y * y))
      exact OrderHomClass.mono ω (add_star_mul_self_le_two_smul x y)
    have hzero : f ((2 : ℝ) • (star x * x + star y * y)) = 0 := by
      have h1 : f (star x * x) = 0 := hx
      have h2 : f (star y * y) = 0 := hy
      change (WeakDual.toStrongDual f) (((2 : ℝ) : ℂ) • (star x * x + star y * y)) = 0
      simp only [map_smul, map_add, WeakDual.toStrongDual_apply, h1, h2, add_zero, smul_zero]
    exact le_antisymm (hle.trans_eq hzero) h0
  zero_mem' := by change f (star (0 : A) * 0) = 0; rw [star_zero, zero_mul]; exact map_zero f
  smul_mem' c {x} hx := by
    change f (star (c • x) * (c • x)) = 0
    have hx' : f (star x * x) = 0 := hx
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (WeakDual.toStrongDual f) ((star c * c) • (star x * x)) = 0
    rw [map_smul, WeakDual.toStrongDual_apply, hx', smul_zero]

/-- Underlying set of `CStarAlgebra.leftKernel f hf`. -/
@[simp]
theorem coe_leftKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    (leftKernel f hf : Set A) = {x : A | f (star x * x) = 0} := rfl

/-- Membership characterization of `CStarAlgebra.leftKernel f hf`: $x \in L_f$ iff
$f(x^* x) = 0$. -/
@[simp, grind =]
theorem mem_leftKernel_iff (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) {x : A} :
    x ∈ leftKernel f hf ↔ f (star x * x) = 0 := Iff.rfl

/-- The left kernel $L_f$ of a state $f \in S(A)$ is a closed left ideal of $A$. -/
theorem isClosedLeftIdeal_leftKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    (leftKernel f hf).IsClosedLeftIdeal := by
  rw [Submodule.isClosedLeftIdeal_iff]
  refine ⟨?_, fun a x hx ↦ ?_⟩
  · rw [coe_leftKernel]
    exact (isClosed_singleton (x := (0 : ℂ))).preimage
      ((WeakDual.toStrongDual f).continuous.comp (continuous_star.mul continuous_id))
  · rw [mem_leftKernel_iff] at hx ⊢
    let ω := TauCeti.stateToPositiveLinearMap f hf
    have h0 : (0 : ℂ) ≤ f (star (a * x) * (a * x)) :=
      TauCeti.map_nonneg_of_mem_stateSpace hf (star_mul_self_nonneg (a * x))
    have hle_alg : star (a * x) * (a * x) ≤ ‖star a * a‖ • (star x * x) := by
      calc star (a * x) * (a * x) = star x * (star a * a) * x := by rw [star_mul]; noncomm_ring
        _ ≤ ‖star a * a‖ • (star x * x) :=
          CStarAlgebra.star_left_conjugate_le_norm_smul x (star a * a)
            (star_mul_self_nonneg a).isSelfAdjoint
    have hle : f (star (a * x) * (a * x)) ≤ f (‖star a * a‖ • (star x * x)) := by
      change ω (star (a * x) * (a * x)) ≤ ω (‖star a * a‖ • (star x * x))
      exact OrderHomClass.mono ω hle_alg
    have hzero : f (‖star a * a‖ • (star x * x)) = 0 := by
      change (WeakDual.toStrongDual f) ((‖star a * a‖ : ℂ) • (star x * x)) = 0
      rw [map_smul, WeakDual.toStrongDual_apply, hx, smul_zero]
    exact le_antisymm (hle.trans_eq hzero) h0

/-- Every element of the left kernel $L_f$ lies in $\ker f$. -/
theorem map_eq_zero_of_mem_leftKernel {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) {x : A}
    (hx : x ∈ leftKernel f hf) : f x = 0 := by
  let ω := TauCeti.stateToPositiveLinearMap f hf
  let ωP : A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
  have hcs := ωP.norm_map_sq_le_opNorm_mul x
  have h0 : (ωP : A → ℂ) (star x * x) = 0 := by
    change f (star x * x) = 0; exact (mem_leftKernel_iff f hf).mp hx
  rw [h0, norm_zero, mul_zero] at hcs
  have hn0 : ‖ωP x‖ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)

/-- The *hereditary kernel* $B_f = L_f \cap L_f^*$ of a state $f \in S(A)$, bundled as a
non-unital $*$-subalgebra of $A$. -/
def hereditaryKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    NonUnitalStarSubalgebra ℂ A :=
  (isClosedLeftIdeal_leftKernel f hf).symmetricCore

/-- Definitional unfolding of `CStarAlgebra.hereditaryKernel`. -/
theorem hereditaryKernel_def (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    hereditaryKernel f hf = (isClosedLeftIdeal_leftKernel f hf).symmetricCore := rfl

/-- Underlying set of `CStarAlgebra.hereditaryKernel f hf`. -/
@[simp]
theorem coe_hereditaryKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    (hereditaryKernel f hf : Set A) = {x : A | f (star x * x) = 0 ∧ f (x * star x) = 0} := by
  ext x; simp [hereditaryKernel_def]

/-- Membership characterization of `CStarAlgebra.hereditaryKernel f hf`: $x \in B_f$ iff
$f(x^* x) = 0$ and $f(x x^*) = 0$. -/
@[simp, grind =]
theorem mem_hereditaryKernel_iff (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) {x : A} :
    x ∈ hereditaryKernel f hf ↔ f (star x * x) = 0 ∧ f (x * star x) = 0 := by
  simp [hereditaryKernel_def]

/-- The hereditary kernel $B_f$ of a state $f \in S(A)$ is norm-closed in $A$. -/
instance isClosed_hereditaryKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    IsClosed (hereditaryKernel f hf : Set A) :=
  (isClosedLeftIdeal_leftKernel f hf).isClosed_symmetricCore

/-- The hereditary kernel $B_f = L_f \cap L_f^*$ of a state $f \in S(A)$ is a hereditary
$C^*$-subalgebra of $A$. -/
theorem isHereditary_hereditaryKernel (f : WeakDual ℂ A) (hf : f ∈ TauCeti.stateSpace A) :
    (hereditaryKernel f hf).IsHereditary :=
  (isClosedLeftIdeal_leftKernel f hf).isHereditary_symmetricCore

/-- Every element of $B_f$ belongs to $L_f$. -/
theorem mem_leftKernel_of_mem_hereditaryKernel {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A)
    {x : A} (hx : x ∈ hereditaryKernel f hf) : x ∈ leftKernel f hf :=
  (mem_leftKernel_iff f hf).mpr ((mem_hereditaryKernel_iff f hf).mp hx).1

/-- Every element of $B_f$ lies in $\ker f$. -/
theorem map_eq_zero_of_mem_hereditaryKernel {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A)
    {x : A} (hx : x ∈ hereditaryKernel f hf) : f x = 0 :=
  map_eq_zero_of_mem_leftKernel hf (mem_leftKernel_of_mem_hereditaryKernel hf hx)

/-- For every $x \in L_f$, $x^* x$ lies in the hereditary kernel $B_f$. -/
theorem star_mul_self_mem_hereditaryKernel_of_mem_leftKernel {f : WeakDual ℂ A}
    (hf : f ∈ TauCeti.stateSpace A) {x : A} (hx : x ∈ leftKernel f hf) :
    star x * x ∈ hereditaryKernel f hf := by
  have hB := isHereditary_hereditaryKernel f hf
  rw [← hB.mem_associatedLeftIdeal_iff]
  have hL : (isClosedLeftIdeal_leftKernel f hf).isHereditary_symmetricCore.associatedLeftIdeal =
      leftKernel f hf :=
    (isClosedLeftIdeal_leftKernel f hf).associatedLeftIdeal_symmetricCore
  change x ∈ (isClosedLeftIdeal_leftKernel f hf).isHereditary_symmetricCore.associatedLeftIdeal
  rw [hL]
  exact hx

end Kernels

/-! ### Extension of Pure States to the Minimal Unitization -/

section UnitizationExtend

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Canonical extension $\widetilde{f}(z, a) = z + f(a)$ of a continuous linear functional
`f : WeakDual ℂ A` to the minimal unitization `Unitization ℂ A`. -/
noncomputable def unitizationExtend (f : WeakDual ℂ A) : WeakDual ℂ (Unitization ℂ A) :=
  StrongDual.toWeakDual
    { toFun := fun x ↦ x.fst + f x.snd
      map_add' := fun x y ↦ by simp only [fst_add, snd_add, map_add]; ring
      map_smul' := fun c x ↦ by
        simp only [fst_smul, snd_smul, smul_eq_mul, map_smul, RingHom.id_apply]; ring
      cont := Unitization.continuous_fst.add
        ((WeakDual.toStrongDual f).continuous.comp Unitization.continuous_snd) }

/-- Definitional equation for `CStarAlgebra.unitizationExtend`. -/
theorem unitizationExtend_def (f : WeakDual ℂ A) :
    unitizationExtend f = StrongDual.toWeakDual
      { toFun := fun x : Unitization ℂ A ↦ x.fst + f x.snd
        map_add' := fun x y ↦ by simp only [fst_add, snd_add, map_add]; ring
        map_smul' := fun c x ↦ by
          simp only [fst_smul, snd_smul, smul_eq_mul, map_smul, RingHom.id_apply]; ring
        cont := Unitization.continuous_fst.add
          ((WeakDual.toStrongDual f).continuous.comp Unitization.continuous_snd) } := rfl

/-- Evaluation formula for `CStarAlgebra.unitizationExtend`: $\widetilde{f}(z, a) = z + f(a)$. -/
@[simp, grind =]
theorem unitizationExtend_apply (f : WeakDual ℂ A) (x : Unitization ℂ A) :
    unitizationExtend f x = x.fst + f x.snd := rfl

/-- Restricting `unitizationExtend f` to `A` via `Unitization.inr` recovers `f`. -/
theorem unitizationExtend_inr (f : WeakDual ℂ A) (a : A) :
    unitizationExtend f (a : Unitization ℂ A) = f a := by simp

/-- `unitizationExtend f` sends the identity of `Unitization ℂ A` to `1`. -/
theorem unitizationExtend_one (f : WeakDual ℂ A) :
    unitizationExtend f 1 = 1 := by simp

variable [PartialOrder A] [StarOrderedRing A]

/-- Extending a state `f ∈ TauCeti.stateSpace A` to `Unitization ℂ A` yields a state
`unitizationExtend f ∈ TauCeti.stateSpace (Unitization ℂ A)`. -/
theorem unitizationExtend_mem_stateSpace {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) :
    unitizationExtend f ∈ TauCeti.stateSpace (Unitization ℂ A) := by
  rw [TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one]
  refine ⟨le_antisymm ?_ ?_, unitizationExtend_one f⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hl := CStarAlgebra.increasingApproximateUnit A
    have hne := hl.neBot
    have hf_pos : ∀ a : A, 0 ≤ a → 0 ≤ f a := fun a ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hf ha
    have hf_lim : Tendsto (fun u : A ↦ f u) (CStarAlgebra.approximateUnit A) (𝓝 (1 : ℂ)) := by
      simpa [TauCeti.norm_toStrongDual_of_mem_stateSpace hf] using
        WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hf_pos
    have hprod_lim : Tendsto (fun u : A ↦ f (x.fst • u + x.snd * u))
        (CStarAlgebra.approximateUnit A) (𝓝 (unitizationExtend f x)) := by
      have h1 : Tendsto (fun u : A ↦ x.fst * f u) (CStarAlgebra.approximateUnit A)
          (𝓝 (x.fst * 1)) := tendsto_const_nhds.mul hf_lim
      have h2 : Tendsto (fun u : A ↦ f (x.snd * u)) (CStarAlgebra.approximateUnit A)
          (𝓝 (f x.snd)) :=
        ((WeakDual.toStrongDual f).continuous.tendsto x.snd).comp (hl.tendsto_mul_left x.snd)
      have hsum := h1.add h2
      rw [mul_one] at hsum
      refine hsum.congr fun u ↦ ?_
      change x.fst * (WeakDual.toStrongDual f) u + (WeakDual.toStrongDual f) (x.snd * u) =
        (WeakDual.toStrongDual f) (x.fst • u + x.snd * u)
      rw [map_add, map_smul, smul_eq_mul]
    refine le_of_tendsto hprod_lim.norm ?_
    filter_upwards [hl.eventually_norm] with u hu
    have hmul_eq : x * (u : Unitization ℂ A) =
        ((x.fst • u + x.snd * u : A) : Unitization ℂ A) :=
      Unitization.ext (by simp [Unitization.fst_mul]) (by simp [Unitization.snd_mul])
    calc ‖f (x.fst • u + x.snd * u)‖
      _ ≤ ‖WeakDual.toStrongDual f‖ * ‖x.fst • u + x.snd * u‖ :=
          (WeakDual.toStrongDual f).le_opNorm _
      _ = ‖((x.fst • u + x.snd * u : A) : Unitization ℂ A)‖ := by
          rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hf, one_mul, Unitization.norm_inr]
      _ = ‖x * (u : Unitization ℂ A)‖ := by rw [hmul_eq]
      _ ≤ ‖x‖ * ‖(u : Unitization ℂ A)‖ := norm_mul_le _ _
      _ ≤ ‖x‖ * 1 := by
          rw [Unitization.norm_inr]
          exact mul_le_mul_of_nonneg_left hu (norm_nonneg x)
      _ = ‖x‖ := mul_one _
  · have h1 : (1 : ℂ) = WeakDual.toStrongDual (unitizationExtend f) 1 :=
      (unitizationExtend_one f).symm
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖WeakDual.toStrongDual (unitizationExtend f) 1‖ := by rw [← h1]
      _ ≤ ‖WeakDual.toStrongDual (unitizationExtend f)‖ * ‖(1 : Unitization ℂ A)‖ :=
          (WeakDual.toStrongDual (unitizationExtend f)).le_opNorm 1
      _ = ‖WeakDual.toStrongDual (unitizationExtend f)‖ := by simp

/-- Extending a pure state `f ∈ extremePoints ℝ (TauCeti.stateSpace A)` to `Unitization ℂ A`
yields a pure state
`unitizationExtend f ∈ extremePoints ℝ (TauCeti.stateSpace (Unitization ℂ A))`. -/
theorem unitizationExtend_mem_extremePoints_stateSpace {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    unitizationExtend f ∈ extremePoints ℝ (TauCeti.stateSpace (Unitization ℂ A)) := by
  refine ⟨unitizationExtend_mem_stateSpace hf.1, fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
  rcases hseg with ⟨u, v, hu, hv, huv, hcomb⟩
  let inrH := Unitization.inrNonUnitalStarAlgHom ℂ A
  let ψ₁ : WeakDual ℂ A := TauCeti.pullbackFunctional A inrH φ₁
  let ψ₂ : WeakDual ℂ A := TauCeti.pullbackFunctional A inrH φ₂
  have hψ₁_pos : ∀ a : A, 0 ≤ a → 0 ≤ ψ₁ a := fun a ha ↦ by
    rw [TauCeti.pullbackFunctional_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hφ₁ ((Unitization.inr_nonneg_iff ℂ).mpr ha)
  have hψ₂_pos : ∀ a : A, 0 ≤ a → 0 ≤ ψ₂ a := fun a ha ↦ by
    rw [TauCeti.pullbackFunctional_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hφ₂ ((Unitization.inr_nonneg_iff ℂ).mpr ha)
  have hψ₁_le : ‖WeakDual.toStrongDual ψ₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul, WeakDual.toStrongDual_apply, TauCeti.pullbackFunctional_apply]
      simpa [inrH, Unitization.norm_inr] using TauCeti.norm_apply_le_of_mem_stateSpace hφ₁ (inrH a)
  have hψ₂_le : ‖WeakDual.toStrongDual ψ₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul, WeakDual.toStrongDual_apply, TauCeti.pullbackFunctional_apply]
      simpa [inrH, Unitization.norm_inr] using TauCeti.norm_apply_le_of_mem_stateSpace hφ₂ (inrH a)
  have hcomb_A : u • ψ₁ + v • ψ₂ = f := by
    refine DFunLike.ext _ _ fun a ↦ ?_
    dsimp only [ψ₁, ψ₂]
    change u • TauCeti.pullbackFunctional A inrH φ₁ a +
      v • TauCeti.pullbackFunctional A inrH φ₂ a = f a
    rw [TauCeti.pullbackFunctional_apply, TauCeti.pullbackFunctional_apply]
    have ha := DFunLike.congr_fun hcomb (inrH a)
    change u • φ₁ (inrH a) + v • φ₂ (inrH a) = unitizationExtend f (inrH a) at ha
    rwa [show unitizationExtend f (inrH a) = f a from unitizationExtend_inr f a] at ha
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hne := hl.neBot
  have hlim1 := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hψ₁_pos
  have hlim2 := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hψ₂_pos
  have hlimf : Tendsto (fun e : A ↦ f e) (CStarAlgebra.approximateUnit A) (𝓝 (1 : ℂ)) := by
    simpa [TauCeti.norm_toStrongDual_of_mem_stateSpace hf.1] using
      WeakDual.tendsto_approximateUnit_norm_of_map_nonneg
        (fun a ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hf.1 ha)
  have hlim_sum : Tendsto (fun e : A ↦ f e) (CStarAlgebra.approximateUnit A)
      (𝓝 (((u * ‖WeakDual.toStrongDual ψ₁‖ +
        v * ‖WeakDual.toStrongDual ψ₂‖ : ℝ) : ℂ))) := by
    have h := (hlim1.const_smul u).add (hlim2.const_smul v)
    have heq : (fun e : A ↦ u • ψ₁ e + v • ψ₂ e) = fun e : A ↦ f e := by
      funext e; exact congrArg (fun g : WeakDual ℂ A ↦ g e) hcomb_A
    rw [heq] at h
    convert h using 2
    simp [Complex.real_smul]
  have hnorm_sum : u * ‖WeakDual.toStrongDual ψ₁‖ + v * ‖WeakDual.toStrongDual ψ₂‖ = 1 := by
    exact_mod_cast tendsto_nhds_unique hlim_sum hlimf
  have hψ₁_norm : ‖WeakDual.toStrongDual ψ₁‖ = 1 := by
    refine le_antisymm hψ₁_le (le_of_not_gt fun hlt ↦ ?_)
    have h1 := mul_lt_mul_of_pos_left hlt hu
    have h2 := mul_le_mul_of_nonneg_left hψ₂_le hv.le
    linarith
  have hψ₂_norm : ‖WeakDual.toStrongDual ψ₂‖ = 1 := by
    refine le_antisymm hψ₂_le (le_of_not_gt fun hlt ↦ ?_)
    have h1 := mul_le_mul_of_nonneg_left hψ₁_le hu.le
    have h2 := mul_lt_mul_of_pos_left hlt hv
    linarith
  have hψ₁_eq : ψ₁ = f := hf.2
    (TauCeti.mem_stateSpace_iff.mpr ⟨hψ₁_pos, hψ₁_norm⟩)
    (TauCeti.mem_stateSpace_iff.mpr ⟨hψ₂_pos, hψ₂_norm⟩) ⟨u, v, hu, hv, huv, hcomb_A⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  have hx : x = x.fst • (1 : Unitization ℂ A) + (x.snd : Unitization ℂ A) :=
    Unitization.ext (by simp) (by simp)
  conv_lhs => rw [hx]
  have hφ₁_1 : φ₁ 1 = 1 := TauCeti.map_one_of_mem_stateSpace hφ₁
  have hφ₁_snd : φ₁ (x.snd : Unitization ℂ A) = f x.snd := by
    simpa [ψ₁, inrH, TauCeti.pullbackFunctional_apply] using DFunLike.congr_fun hψ₁_eq x.snd
  change (WeakDual.toStrongDual φ₁) (x.fst • (1 : Unitization ℂ A) + (x.snd : Unitization ℂ A)) =
    x.fst + f x.snd
  rw [map_add, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
    hφ₁_1, smul_eq_mul, mul_one, hφ₁_snd]

/-- The bundled positive linear functional on `Unitization ℂ A` associated to the extended state
`unitizationExtend f`. -/
noncomputable def unitizationGNS {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) :
    Unitization ℂ A →ₚ[ℂ] ℂ :=
  TauCeti.stateToPositiveLinearMap (unitizationExtend f) (unitizationExtend_mem_stateSpace hf)

/-- Definitional equation for `CStarAlgebra.unitizationGNS`. -/
theorem unitizationGNS_def {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) :
    unitizationGNS hf = TauCeti.stateToPositiveLinearMap (unitizationExtend f)
      (unitizationExtend_mem_stateSpace hf) := rfl

/-- Evaluation formula for `CStarAlgebra.unitizationGNS`. -/
@[simp, grind =]
theorem unitizationGNS_apply {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A)
    (x : Unitization ℂ A) :
    unitizationGNS hf x = unitizationExtend f x := rfl

end UnitizationExtend

/-! ### Irreducibility of the Restricted GNS Representation and Kadison Transitivity -/

section GNSKadison

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma inner_gns_comp_inr {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A) (a : A) :
    ⟪(unitizationGNS hf).gnsVector,
      (unitizationGNS hf).gnsStarAlgHom (a : Unitization ℂ A) (unitizationGNS hf).gnsVector⟫_ℂ =
      f a := by
  let ω := unitizationGNS hf
  change ⟪ω.gnsVector, ω.gnsNonUnitalStarAlgHom (a : A⁺¹) ω.gnsVector⟫_ℂ = f a
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector,
    PositiveLinearMap.inner_gnsVector_coe]
  exact unitizationExtend_inr f a

private lemma isIrreducible_unitizationGNS {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    (unitizationGNS hf.1).gnsStarAlgHom.IsIrreducible := by
  have hf_ext := unitizationExtend_mem_extremePoints_stateSpace hf
  change (TauCeti.stateToPositiveLinearMap (unitizationExtend f)
    (unitizationExtend_mem_stateSpace hf.1)).gnsStarAlgHom.IsIrreducible
  exact (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible
    (unitizationExtend_mem_stateSpace hf.1)).mp hf_ext

/-- The restriction
$\pi = \pi_{\widetilde{f}} \circ \mathrm{inr} : A \to \mathcal{B}(\mathcal{H}_{\widetilde{f}})$
of the GNS representation of the extended pure state $\widetilde{f}$ on $A^{+1}$ is topologically
irreducible. -/
theorem isIrreducible_gnsStarAlgHom_comp_inr {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ((unitizationGNS hf.1).gnsStarAlgHom.toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A)).IsIrreducible := by
  let ω := unitizationGNS hf.1
  let π₁ := ω.gnsStarAlgHom
  let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hirr₁ : π₁.IsIrreducible := isIrreducible_unitizationGNS hf
  rw [StarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isIrreducible_iff] at hirr₁
  rw [NonUnitalStarAlgHom.isIrreducible_iff]
  refine ⟨fun hπ0 ↦ ?_, fun K hK_closed hK_inv ↦ ?_⟩
  · have hf0 : f = 0 := DFunLike.ext _ _ fun a ↦ by
      have ha0 : π a = 0 := DFunLike.congr_fun hπ0 a
      have hinner : f a = ⟪ω.gnsVector, π a ω.gnsVector⟫_ℂ := (inner_gns_comp_inr hf.1 a).symm
      rw [hinner, ha0, zero_apply, inner_zero_right]
      rfl
    have hnorm : ‖WeakDual.toStrongDual f‖ = 1 := TauCeti.norm_toStrongDual_of_mem_stateSpace hf.1
    have h0 : WeakDual.toStrongDual f = 0 :=
      ContinuousLinearMap.ext fun a ↦ DFunLike.congr_fun hf0 a
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · refine hirr₁.2 K hK_closed fun x v hv ↦ ?_
    have hx : x = x.fst • (1 : Unitization ℂ A) + (x.snd : Unitization ℂ A) :=
      Unitization.ext (by simp) (by simp)
    have h1 : π₁.toNonUnitalStarAlgHom 1 = 1 := π₁.map_one
    rw [hx, map_add, map_smul, add_apply, smul_apply, h1, one_apply_eq_self]
    exact K.add_mem (K.smul_mem x.fst hv) (hK_inv x.snd v hv)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exists_cfc_trunc_selfAdjoint_norm_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {a₁ : A} (ha₁_sa : IsSelfAdjoint a₁) (hnorm : ‖π a₁‖ ≤ 1) :
    ∃ b : A, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧ π b = π a₁ := by
  let τ : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hτ_cont : Continuous τ :=
    continuous_const.max (continuous_const.min continuous_id)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_abs : ∀ t : ℝ, |τ t| ≤ 1 := fun t ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let b : A := cfcₙ τ a₁
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.cfcₙ
  have hb_norm : ‖b‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_eq_abs]; exact hτ_abs t
  have hπ_cont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le π x
  have hπa₁_sa : IsSelfAdjoint (π a₁) := ha₁_sa.map π
  have hπb : π b = π a₁ := by
    have hmap : π (cfcₙ τ a₁) = cfcₙ τ (π a₁) :=
      π.map_cfcₙ τ a₁ hτ_cont.continuousOn hτ0 hπ_cont ha₁_sa hπa₁_sa
    have h_unital : cfcₙ τ (π a₁) = cfc τ (π a₁) :=
      cfcₙ_eq_cfc (a := π a₁) hτ_cont.continuousOn hτ0
    have h_eqOn : Set.EqOn τ id (spectrum ℝ (π a₁)) := fun t ht ↦ by
      have hle : |t| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using
          (IsometricContinuousFunctionalCalculus.norm_spectrum_le (π a₁) ht hπa₁_sa).trans hnorm
      simp only [τ, id_eq, min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
    rw [show b = cfcₙ τ a₁ from rfl, hmap, h_unital, cfc_congr h_eqOn, cfc_id ℝ (π a₁) hπa₁_sa]
  exact ⟨b, hb_sa, hb_norm, hπb⟩

private lemma exists_isSelfAdjoint_norm_le_one_norm_sub_lt_of_isIrreducible {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π₁ : Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr₁ : π₁.IsIrreducible)
    (hnondeg : (π₁.toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A)).IsNondegenerate)
    {T : H →L[ℂ] H} (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 1)
    (η : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧ ‖π₁ (b : Unitization ℂ A) η - T η‖ < ε := by
  let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := π₁.range
  have hS_coe : (S : Set (H →L[ℂ] H)) = Set.range π₁ := rfl
  have hstar_range : star (Set.range π₁) = Set.range π₁ := by
    rw [← hS_coe]; exact StarMemClass.star_coe_eq S
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_vonNeumannAlgebra_eq_top] at hirr₁
  have hadj : (VonNeumannAlgebra.adjoin (Set.range π₁) : Set (H →L[ℂ] H)) =
      (Set.range π₁).centralizer.centralizer :=
    VonNeumannAlgebra.coe_adjoin_of_star_subset hstar_range.subset
  have hrange_eq : Set.range π₁.toNonUnitalStarAlgHom = Set.range π₁ := rfl
  rw [← hrange_eq, ← NonUnitalStarAlgHom.vonNeumannAlgebra_def, hirr₁.2,
    VonNeumannAlgebra.coe_top] at hadj
  rw [hrange_eq] at hadj
  have hcc : (S : Set (H →L[ℂ] H)).centralizer.centralizer = Set.univ := by rw [hS_coe, ← hadj]
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hT_mem_closure : q T ∈ closure (q '' ((S : Set (H →L[ℂ] H)) ∩
      selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall, hcc]
    refine ⟨T, ⟨⟨trivial, hT_sa⟩, ?_⟩, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hne := hl.neBot
  have htend_η : Tendsto (fun u : A ↦ π u η) (CStarAlgebra.approximateUnit A) (𝓝 η) :=
    (NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
      hl.tendsto_mul_right).mp hnondeg η
  have htend_Tη : Tendsto (fun u : A ↦ π u (T η)) (CStarAlgebra.approximateUnit A) (𝓝 (T η)) :=
    (NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
      hl.tendsto_mul_right).mp hnondeg (T η)
  have hev_u : ∀ᶠ u : A in CStarAlgebra.approximateUnit A,
      0 ≤ u ∧ ‖u‖ ≤ 1 ∧ ‖π u η - η‖ < ε / 3 ∧ ‖π u (T η) - T η‖ < ε / 3 := by
    refine hl.eventually_nonneg.and (hl.eventually_norm.and ?_)
    have h1 := Metric.tendsto_nhds.mp htend_η (ε / 3) (by positivity)
    have h2 := Metric.tendsto_nhds.mp htend_Tη (ε / 3) (by positivity)
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨by simpa [dist_eq_norm] using hu1, by simpa [dist_eq_norm] using hu2⟩
  obtain ⟨u, hu0, hu1, huη, huTη⟩ := hev_u.exists
  have hu_sa : IsSelfAdjoint u := hu0.isSelfAdjoint
  let U : Set (H →Lₚₜ[ℂ] H) :=
    (fun P : H →Lₚₜ[ℂ] H ↦ P (π u η)) ⁻¹' Metric.ball (T (π u η)) (ε / 3)
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_eval_const (π u η))
  have hTU : q T ∈ U := Metric.mem_ball_self (by positivity : 0 < ε / 3)
  obtain ⟨P, hPU, ⟨R, ⟨⟨hRS, hRsa⟩, hRball⟩, hPR⟩⟩ :=
    mem_closure_iff.mp hT_mem_closure U hU_open hTU
  obtain ⟨x₀, hx₀⟩ := hRS
  have hR_sa' : IsSelfAdjoint (π₁ x₀) := hx₀ ▸ hRsa
  have hR_norm : ‖π₁ x₀‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hRball
    exact hx₀ ▸ hRball
  have hR_app : ‖π₁ x₀ (π u η) - T (π u η)‖ < ε / 3 := by
    change dist (P (π u η)) (T (π u η)) < ε / 3 at hPU
    rw [← hPR] at hPU
    change dist (R (π u η)) (T (π u η)) < ε / 3 at hPU
    rwa [← hx₀, dist_eq_norm] at hPU
  let x₁ : Unitization ℂ A := (2⁻¹ : ℂ) • (x₀ + star x₀)
  have hx₁_sa : IsSelfAdjoint x₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [x₁]
  have hπx₁ : π₁ x₁ = π₁ x₀ := by
    rw [map_smul, map_add, map_star, hR_sa'.star_eq, ← two_smul ℂ (π₁ x₀), smul_smul]; norm_num
  let yU : Unitization ℂ A := (u : Unitization ℂ A) * x₁ * (u : Unitization ℂ A)
  have hyU_fst : yU.fst = 0 := by simp [yU, Unitization.fst_mul]
  let a₁ : A := yU.snd
  have ha₁_inr : (a₁ : Unitization ℂ A) = yU :=
    Unitization.ext (by simp [hyU_fst]) (by simp [a₁])
  have hyU_sa : IsSelfAdjoint yU := by
    change star ((u : A⁺¹) * x₁ * (u : A⁺¹)) = (u : A⁺¹) * x₁ * (u : A⁺¹)
    rw [star_mul, star_mul, ← Unitization.inr_star, hu_sa.star_eq, hx₁_sa.star_eq, mul_assoc]
  have ha₁_sa : IsSelfAdjoint a₁ :=
    Unitization.isSelfAdjoint_inr.mp (ha₁_inr.symm ▸ hyU_sa)
  have hπa₁ : π a₁ = π u * π₁ x₀ * π u := by
    change π₁ (a₁ : Unitization ℂ A) = _
    rw [ha₁_inr]
    change π₁ ((u : Unitization ℂ A) * x₁ * (u : Unitization ℂ A)) = _
    rw [map_mul, map_mul, hπx₁]; rfl
  have hπu_norm : ‖π u‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π u).trans hu1
  have hπa₁_norm : ‖π a₁‖ ≤ 1 := by
    rw [hπa₁]
    calc ‖π u * π₁ x₀ * π u‖ ≤ ‖π u‖ * ‖π₁ x₀‖ * ‖π u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  obtain ⟨b, hb_sa, hb_norm, hπb⟩ :=
    exists_cfc_trunc_selfAdjoint_norm_le_one π ha₁_sa hπa₁_norm
  refine ⟨b, hb_sa, hb_norm, ?_⟩
  change ‖π b η - T η‖ < ε
  rw [hπb, hπa₁]
  have hdecomp : (π u * π₁ x₀ * π u) η - T η =
      π u (π₁ x₀ (π u η) - T (π u η)) + π u (T (π u η) - T η) + (π u (T η) - T η) := by
    simp only [mul_apply_eq_comp, map_sub]; abel
  rw [hdecomp]
  have ht1 : ‖π u (π₁ x₀ (π u η) - T (π u η))‖ < ε / 3 :=
    ((π u).le_of_opNorm_le hπu_norm _).trans_lt (by simpa [one_mul] using hR_app)
  have ht2 : ‖π u (T (π u η) - T η)‖ < ε / 3 := by
    calc ‖π u (T (π u η) - T η)‖
      _ ≤ ‖π u‖ * ‖T (π u η - η)‖ := by rw [← map_sub]; exact (π u).le_opNorm _
      _ ≤ 1 * (‖T‖ * ‖π u η - η‖) :=
          mul_le_mul hπu_norm (T.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖π u η - η‖) := by gcongr
      _ = ‖π u η - η‖ := by ring
      _ < ε / 3 := huη
  exact norm_add₃_le.trans_lt (by linarith)

/-- **Self-adjoint contraction approximation in the restricted GNS representation.** For any
self-adjoint contraction `T : (unitizationGNS hf.1).GNS →L[ℂ] (unitizationGNS hf.1).GNS`,
vector `η`, and `ε > 0`, there exists `b : A` with `IsSelfAdjoint b`, `‖b‖ ≤ 1`, and
`‖π b η - T η‖ < ε`. -/
theorem exists_isSelfAdjoint_norm_le_one_norm_sub_lt {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A))
    {T : (unitizationGNS hf.1).GNS →L[ℂ] (unitizationGNS hf.1).GNS}
    (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 1)
    (η : (unitizationGNS hf.1).GNS) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧
      ‖(unitizationGNS hf.1).gnsStarAlgHom (b : Unitization ℂ A) η - T η‖ < ε :=
  exists_isSelfAdjoint_norm_le_one_norm_sub_lt_of_isIrreducible
    (unitizationGNS hf.1).gnsStarAlgHom (isIrreducible_unitizationGNS hf)
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      (isIrreducible_gnsStarAlgHom_comp_inr hf)).2.1
    hT_sa hT_norm η hε

private noncomputable def rankAtMostTwoSelfAdjointCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ξ η : H) : H →L[ℂ] H :=
  { toFun := fun v ↦ ⟪ξ, v⟫_ℂ • η + ⟪η, v⟫_ℂ • ξ - ⟪η, ξ⟫_ℂ • (⟪ξ, v⟫_ℂ • ξ)
    map_add' := fun u v ↦ by
      simp only [inner_add_right, add_smul, smul_add, sub_eq_add_neg, neg_add]; abel
    map_smul' := fun c v ↦ by
      simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_sub, smul_smul]; ring_nf
    cont := by fun_prop }

private lemma rankAtMostTwoSelfAdjointCLM_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ξ η v : H) :
    rankAtMostTwoSelfAdjointCLM ξ η v =
      ⟪ξ, v⟫_ℂ • η + ⟪η, v⟫_ℂ • ξ - ⟪η, ξ⟫_ℂ • (⟪ξ, v⟫_ℂ • ξ) := rfl

private lemma rankAtMostTwoSelfAdjointCLM_apply_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ξ : H} (hξ : ‖ξ‖ = 1) (η : H) :
    rankAtMostTwoSelfAdjointCLM ξ η ξ = η := by
  have h1 : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  rw [rankAtMostTwoSelfAdjointCLM_apply, h1, one_smul, one_smul, add_sub_cancel_right]

private lemma isSelfAdjoint_rankAtMostTwoSelfAdjointCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ξ η : H} (hη : (⟪ξ, η⟫_ℂ).im = 0) :
    IsSelfAdjoint (rankAtMostTwoSelfAdjointCLM ξ η) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  have hξη : ⟪η, ξ⟫_ℂ = ⟪ξ, η⟫_ℂ := calc
    ⟪η, ξ⟫_ℂ = star ⟪ξ, η⟫_ℂ := (inner_conj_symm _ _).symm
    _ = ⟪ξ, η⟫_ℂ := Complex.conj_eq_iff_im.mpr hη
  simp only [rankAtMostTwoSelfAdjointCLM_apply, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm, hξη]
  ring

private lemma norm_rankAtMostTwoSelfAdjointCLM_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ξ : H} (hξ : ‖ξ‖ = 1) (η : H) :
    ‖rankAtMostTwoSelfAdjointCLM ξ η‖ ≤ 2 * ‖η‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let v_perp : H := v - ⟪ξ, v⟫_ℂ • ξ
  have hT_eq : rankAtMostTwoSelfAdjointCLM ξ η v = ⟪ξ, v⟫_ℂ • η + ⟪η, v_perp⟫_ℂ • ξ := by
    rw [rankAtMostTwoSelfAdjointCLM_apply]
    simp only [v_perp, inner_sub_right, inner_smul_right, sub_smul, smul_smul,
      mul_comm ⟪η, ξ⟫_ℂ ⟪ξ, v⟫_ℂ]
    abel
  have hperp_norm : ‖v_perp‖ ≤ ‖v‖ := by
    have hsq : ‖v_perp‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hin : ⟪v, ⟪ξ, v⟫_ℂ • ξ⟫_ℂ = ((‖⟪ξ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, ← inner_conj_symm v ξ, Complex.mul_conj', Complex.ofReal_pow]
      have hre : RCLike.re ⟪v, ⟪ξ, v⟫_ℂ • ξ⟫_ℂ = ‖⟪ξ, v⟫_ℂ‖ ^ 2 := by
        rw [hin, RCLike.re_to_complex, Complex.ofReal_re]
      have hns : ‖⟪ξ, v⟫_ℂ • ξ‖ ^ 2 = ‖⟪ξ, v⟫_ℂ‖ ^ 2 := by
        rw [norm_smul, hξ, mul_one]
      have hsub : ‖v_perp‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪ξ, v⟫_ℂ‖ ^ 2 := by
        dsimp only [v_perp]
        rw [@norm_sub_sq ℂ _ _ _ _ v (⟪ξ, v⟫_ℂ • ξ), hre, hns]
        ring
      linarith [sq_nonneg ‖⟪ξ, v⟫_ℂ‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h1 : ‖⟪ξ, v⟫_ℂ • η‖ ≤ ‖η‖ * ‖v‖ := by
    rw [norm_smul]
    calc ‖⟪ξ, v⟫_ℂ‖ * ‖η‖ ≤ (‖ξ‖ * ‖v‖) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm ξ v) (norm_nonneg η)
      _ = ‖η‖ * ‖v‖ := by rw [hξ, one_mul, mul_comm]
  have h2 : ‖⟪η, v_perp⟫_ℂ • ξ‖ ≤ ‖η‖ * ‖v‖ := by
    rw [norm_smul, hξ, mul_one]
    exact (norm_inner_le_norm η v_perp).trans (mul_le_mul_of_nonneg_left hperp_norm (norm_nonneg η))
  rw [hT_eq]
  exact (norm_add_le _ _).trans (by linarith)

private lemma exists_isSelfAdjoint_norm_le_two_mul_norm_sub_lt {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A))
    (w : (unitizationGNS hf.1).GNS)
    (hw : (⟪(unitizationGNS hf.1).gnsVector, w⟫_ℂ).im = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 2 * ‖w‖ ∧
      ‖(unitizationGNS hf.1).gnsStarAlgHom (a : Unitization ℂ A)
        (unitizationGNS hf.1).gnsVector - w‖ < ε := by
  let ω := unitizationGNS hf.1
  by_cases hw0 : w = 0
  · refine ⟨0, IsSelfAdjoint.zero A, by simp [hw0], ?_⟩; simpa [hw0] using hε
  · have hω1 : ω 1 = 1 := by simp [ω]
    have hξ_norm : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector hω1
    let T := rankAtMostTwoSelfAdjointCLM ω.gnsVector w
    have hT_sa : IsSelfAdjoint T := isSelfAdjoint_rankAtMostTwoSelfAdjointCLM hw
    have hT_norm : ‖T‖ ≤ 2 * ‖w‖ := norm_rankAtMostTwoSelfAdjointCLM_le hξ_norm w
    have hTξ : T ω.gnsVector = w := rankAtMostTwoSelfAdjointCLM_apply_self hξ_norm w
    let r : ℝ := 2 * ‖w‖
    have hr_pos : 0 < r := mul_pos two_pos (norm_pos_iff.mpr hw0)
    let S : ω.GNS →L[ℂ] ω.GNS := ((r⁻¹ : ℝ) : ℂ) • T
    have hS_sa : IsSelfAdjoint S := by
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hT_sa.star_eq]
    have hS_norm : ‖S‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact (inv_mul_le_one₀ hr_pos).mpr hT_norm
    obtain ⟨b, hb_sa, hb_norm, hb_lt⟩ :=
      exists_isSelfAdjoint_norm_le_one_norm_sub_lt hf hS_sa hS_norm ω.gnsVector
        (div_pos hε hr_pos)
    let a : A := (r : ℂ) • b
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hb_sa.star_eq]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_of_le_one_right hr_pos.le hb_norm
    · have hSξ : S ω.gnsVector = ((r : ℂ)⁻¹) • w := by
        change ((r⁻¹ : ℝ) : ℂ) • (T ω.gnsVector) = _
        rw [hTξ, Complex.ofReal_inv]
      have hdiff : ω.gnsStarAlgHom (a : Unitization ℂ A) ω.gnsVector - w =
          (r : ℂ) • (ω.gnsStarAlgHom (b : Unitization ℂ A) ω.gnsVector - S ω.gnsVector) := by
        rw [smul_sub, hSξ, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          one_smul]
        simp only [a, Unitization.inr_smul, map_smul, smul_apply]
      rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (mul_lt_mul_of_pos_left hb_lt hr_pos).trans_eq (mul_div_cancel₀ ε hr_pos.ne')

/-- **One-vector self-adjoint Kadison transitivity.** If `f` is a pure state on `A` and
`η : (unitizationGNS hf.1).GNS` satisfies `(⟪(unitizationGNS hf.1).gnsVector, η⟫_ℂ).im = 0`,
then there exists a self-adjoint element `a : A` such that
`(unitizationGNS hf.1).gnsStarAlgHom (a : Unitization ℂ A) (unitizationGNS hf.1).gnsVector = η`. -/
theorem exists_isSelfAdjoint_gnsStarAlgHom_apply_eq {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A))
    (η : (unitizationGNS hf.1).GNS)
    (hη : (⟪(unitizationGNS hf.1).gnsVector, η⟫_ℂ).im = 0) :
    ∃ a : A, IsSelfAdjoint a ∧
      (unitizationGNS hf.1).gnsStarAlgHom (a : Unitization ℂ A)
        (unitizationGNS hf.1).gnsVector = η := by
  let ω := unitizationGNS hf.1
  let ξ := ω.gnsVector
  let π₁ := ω.gnsStarAlgHom
  have him_rem (s : A) (hs : IsSelfAdjoint s) : (⟪ξ, η - π₁ (s : A⁺¹) ξ⟫_ℂ).im = 0 := by
    have hπs : IsSelfAdjoint (π₁ (s : A⁺¹)) := (Unitization.isSelfAdjoint_inr.mpr hs).map π₁
    have hstar : star ⟪ξ, π₁ (s : A⁺¹) ξ⟫_ℂ = ⟪ξ, π₁ (s : A⁺¹) ξ⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hπs.star_eq]
    have him0 : (⟪ξ, π₁ (s : A⁺¹) ξ⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hstar
    rw [inner_sub_right, Complex.sub_im, hη, him0, sub_zero]
  have hstep0 : ∃ p : A × A, IsSelfAdjoint p.1 ∧ IsSelfAdjoint p.2 ∧
      ‖η - π₁ (p.1 : A⁺¹) ξ‖ < (4 : ℝ)⁻¹ ∧ p.1 = p.2 := by
    obtain ⟨d₀, hd₀_sa, _, hd₀_lt⟩ :=
      exists_isSelfAdjoint_norm_le_two_mul_norm_sub_lt hf η hη (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
    refine ⟨(d₀, d₀), hd₀_sa, hd₀_sa, ?_, rfl⟩; rwa [norm_sub_rev]
  have hstep : ∀ n : ℕ, ∀ s : A, IsSelfAdjoint s → ‖η - π₁ (s : A⁺¹) ξ‖ < (4 : ℝ)⁻¹ ^ (n + 1) →
      ∃ d : A, IsSelfAdjoint d ∧ ‖d‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (n + 1) ∧
        ‖η - π₁ ((s + d : A) : A⁺¹) ξ‖ < (4 : ℝ)⁻¹ ^ (n + 2) := by
    intro n s hs hlt
    let w := η - π₁ (s : A⁺¹) ξ
    have hw_im : (⟪ξ, w⟫_ℂ).im = 0 := him_rem s hs
    obtain ⟨d, hd_sa, hd_norm, hd_lt⟩ :=
      exists_isSelfAdjoint_norm_le_two_mul_norm_sub_lt hf w hw_im
        (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 2))
    refine ⟨d, hd_sa, hd_norm.trans (mul_le_mul_of_nonneg_left hlt.le (by norm_num)), ?_⟩
    have heq : η - π₁ ((s + d : A) : A⁺¹) ξ = w - π₁ (d : A⁺¹) ξ := by
      simp only [w, Unitization.inr_add, map_add, add_apply]; abel
    rw [heq, norm_sub_rev]; exact hd_lt
  let P (n : ℕ) := {p : A × A // IsSelfAdjoint p.1 ∧ IsSelfAdjoint p.2 ∧
    ‖η - π₁ (p.1 : A⁺¹) ξ‖ < (4 : ℝ)⁻¹ ^ (n + 1) ∧ (n ≠ 0 → ‖p.2‖ ≤ 2 * (4 : ℝ)⁻¹ ^ n)}
  let seq : ∀ n : ℕ, P n := Nat.rec
    (⟨hstep0.choose, hstep0.choose_spec.1, hstep0.choose_spec.2.1,
      by simpa using hstep0.choose_spec.2.2.1, fun hn ↦ False.elim (hn rfl)⟩)
    (fun n prev ↦
      let h_ex := hstep n prev.val.1 prev.property.1 prev.property.2.2.1
      ⟨(prev.val.1 + h_ex.choose, h_ex.choose),
        prev.property.1.add h_ex.choose_spec.1, h_ex.choose_spec.1, h_ex.choose_spec.2.2,
        fun _ ↦ h_ex.choose_spec.2.1⟩)
  let d : ℕ → A := fun n ↦ (seq n).val.2
  have hd_sa : ∀ n : ℕ, IsSelfAdjoint (d n) := fun n ↦ (seq n).property.2.1
  have hd_norm : ∀ n : ℕ, n ≠ 0 → ‖d n‖ ≤ 2 * (4 : ℝ)⁻¹ ^ n := fun n hn ↦ (seq n).property.2.2.2 hn
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), d k = (seq n).val.1 := by
    intro n
    induction n with
    | zero => simp [d, seq, hstep0.choose_spec.2.2.2]
    | succ k ih => rw [Finset.sum_range_succ, ih]
  have hgeom : Summable (fun n : ℕ ↦ 2 * ((4 : ℝ)⁻¹ ^ n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hd_summable : Summable d := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ 2 * ((4 : ℝ)⁻¹ ^ n)) hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hd_norm n (Nat.pos_iff_ne_zero.mp hn)
  let a : A := ∑' n : ℕ, d n
  have htend_sum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), d k) atTop (𝓝 a) :=
    hd_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ha_sa : IsSelfAdjoint a := by
    change star a = a
    have hclosed : IsClosed {x : A | star x = x} := isClosed_eq continuous_star continuous_id
    refine hclosed.mem_of_tendsto htend_sum (Eventually.of_forall fun n ↦ ?_)
    change star (∑ k ∈ Finset.range (n + 1), d k) = ∑ k ∈ Finset.range (n + 1), d k
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hd_sa k).star_eq
  have ha_eq : π₁ (a : A⁺¹) ξ = η := by
    let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
    have hπ_cont : Continuous π :=
      AddMonoidHomClass.continuous_of_bound π 1 fun x ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le π x
    have hcont : Continuous fun x : A ↦ π₁ (x : A⁺¹) ξ :=
      (ContinuousLinearMap.apply ℂ ω.GNS ξ).continuous.comp hπ_cont
    have h1 : Tendsto (fun n : ℕ ↦ π₁ ((∑ k ∈ Finset.range (n + 1), d k : A) : A⁺¹) ξ)
        atTop (𝓝 (π₁ (a : A⁺¹) ξ)) := (hcont.tendsto a).comp htend_sum
    have h2 : Tendsto (fun n : ℕ ↦ π₁ ((∑ k ∈ Finset.range (n + 1), d k : A) : A⁺¹) ξ)
        atTop (𝓝 η) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow
      rw [hsum_eq n, norm_sub_rev]
      exact (seq n).property.2.2.1.le
    exact tendsto_nhds_unique h1 h2
  exact ⟨a, ha_sa, ha_eq⟩

end GNSKadison

/-! ### Kernel Decomposition and Existence of a State-Peak Element -/

section KernelAndPeak

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma mem_leftKernel_of_gns_apply_eq_zero {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) {x : A}
    (hx : (unitizationGNS hf.1).gnsStarAlgHom (x : Unitization ℂ A)
      (unitizationGNS hf.1).gnsVector = 0) :
    x ∈ leftKernel f hf.1 := by
  let ω := unitizationGNS hf.1
  rw [mem_leftKernel_iff]
  have h1 : f (star x * x) =
      ⟪ω.gnsVector, ω.gnsStarAlgHom ((star x * x : A) : A⁺¹) ω.gnsVector⟫_ℂ :=
    (inner_gns_comp_inr hf.1 (star x * x)).symm
  rw [h1, Unitization.inr_mul, Unitization.inr_star, map_mul, map_star]
  change ⟪ω.gnsVector,
    (star (ω.gnsStarAlgHom (x : A⁺¹))) (ω.gnsStarAlgHom (x : A⁺¹) ω.gnsVector)⟫_ℂ = 0
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hx,
    inner_zero_right]

/-- For a pure state `f ∈ extremePoints ℝ (TauCeti.stateSpace A)`, the kernel of `f` decomposes as
$\ker f = L_f + L_f^*$: `f x = 0` iff `x = y + star z` for some `y, z ∈ leftKernel f hf.1`. -/
theorem mem_ker_iff_exists_add_star_leftKernel {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) (x : A) :
    f x = 0 ↔ ∃ y ∈ leftKernel f hf.1, ∃ z ∈ leftKernel f hf.1, x = y + star z := by
  refine ⟨fun hfx ↦ ?_, ?_⟩
  · have h_sa_split : ∀ h : A, IsSelfAdjoint h → f h = 0 →
        ∃ y ∈ leftKernel f hf.1, ∃ z ∈ leftKernel f hf.1, h = y + star z := by
      intro h hh_sa hfh
      let ω := unitizationGNS hf.1
      let ξ := ω.gnsVector
      let π₁ := ω.gnsStarAlgHom
      let η : ω.GNS := π₁ (h : A⁺¹) ξ
      have hξη : ⟪ξ, η⟫_ℂ = 0 := by
        change ⟪ξ, π₁ (h : A⁺¹) ξ⟫_ℂ = 0
        rw [inner_gns_comp_inr hf.1 h, hfh]
      have h1_im : (⟪ξ, (2⁻¹ : ℂ) • η⟫_ℂ).im = 0 := by
        rw [inner_smul_right, hξη, mul_zero, Complex.zero_im]
      have h2_im : (⟪ξ, (Complex.I / 2) • η⟫_ℂ).im = 0 := by
        rw [inner_smul_right, hξη, mul_zero, Complex.zero_im]
      obtain ⟨r, hr_sa, hr_eq⟩ :=
        exists_isSelfAdjoint_gnsStarAlgHom_apply_eq hf ((2⁻¹ : ℂ) • η) h1_im
      obtain ⟨s, hs_sa, hs_eq⟩ :=
        exists_isSelfAdjoint_gnsStarAlgHom_apply_eq hf ((Complex.I / 2) • η) h2_im
      let y : A := r + Complex.I • s
      have hy_eq : π₁ (y : A⁺¹) ξ = 0 := by
        have hI : Complex.I * (Complex.I / 2) = -(2⁻¹ : ℂ) := by
          rw [mul_div_assoc', Complex.I_mul_I]; ring
        rw [Unitization.inr_add, Unitization.inr_smul, map_add, map_smul, add_apply, smul_apply,
          hr_eq, hs_eq, smul_smul, hI, neg_smul, add_neg_cancel]
      have hy_mem : y ∈ leftKernel f hf.1 := mem_leftKernel_of_gns_apply_eq_zero hf hy_eq
      let z : A := h - star y
      have hst_y : star y = r - Complex.I • s := by
        simp only [y, star_add, star_smul, hr_sa.star_eq, hs_sa.star_eq, Complex.star_def,
          Complex.conj_I, neg_smul, sub_eq_add_neg]
      have hz_eq : π₁ (z : A⁺¹) ξ = 0 := by
        have hI : Complex.I * (Complex.I / 2) = -(2⁻¹ : ℂ) := by
          rw [mul_div_assoc', Complex.I_mul_I]; ring
        have hsub : π₁ ((star y : A) : A⁺¹) ξ = η := by
          rw [hst_y, Unitization.inr_sub, Unitization.inr_smul, map_sub, map_smul,
            sub_apply, smul_apply, hr_eq, hs_eq,
            smul_smul, hI, neg_smul, sub_neg_eq_add, ← add_smul]
          norm_num
        rw [Unitization.inr_sub, map_sub, sub_apply, hsub, sub_self]
      have hz_mem : z ∈ leftKernel f hf.1 := mem_leftKernel_of_gns_apply_eq_zero hf hz_eq
      exact ⟨y, hy_mem, z, hz_mem, by simp [z, hh_sa.star_eq]⟩
    let h : A := (ℜ x : A)
    let k : A := (ℑ x : A)
    have hh_sa : IsSelfAdjoint h := (ℜ x).property
    have hk_sa : IsSelfAdjoint k := (ℑ x).property
    have hf_star : f (star x) = 0 := by
      rw [map_star_of_mem_stateSpace hf.1, hfx, star_zero]
    have hfh : f h = 0 := by
      change (WeakDual.toStrongDual f) (realPart x : A) = 0
      rw [realPart_apply_coe x, ← Complex.coe_smul, map_smul, map_add,
        WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hfx, hf_star, add_zero,
        smul_zero]
    have hfk : f k = 0 := by
      change (WeakDual.toStrongDual f) (imaginaryPart x : A) = 0
      rw [imaginaryPart_apply_coe x, ← Complex.coe_smul, map_smul, map_smul, map_sub,
        WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hfx, hf_star, sub_zero,
        smul_zero, smul_zero]
    obtain ⟨y₁, hy₁, z₁, hz₁, h_eq⟩ := h_sa_split h hh_sa hfh
    obtain ⟨y₂, hy₂, z₂, hz₂, k_eq⟩ := h_sa_split k hk_sa hfk
    let L := leftKernel f hf.1
    refine ⟨y₁ + Complex.I • y₂, L.add_mem hy₁ (L.smul_mem Complex.I hy₂),
      z₁ - Complex.I • z₂, L.sub_mem hz₁ (L.smul_mem Complex.I hz₂), ?_⟩
    rw [← realPart_add_I_smul_imaginaryPart x]
    change (realPart x : A) + Complex.I • (imaginaryPart x : A) =
      (y₁ + Complex.I • y₂) + star (z₁ - Complex.I • z₂)
    change (realPart x : A) = y₁ + star z₁ at h_eq
    change (imaginaryPart x : A) = y₂ + star z₂ at k_eq
    rw [h_eq, k_eq, star_sub, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
      sub_neg_eq_add, smul_add]
    abel
  · rintro ⟨y, hy, z, hz, rfl⟩
    change (WeakDual.toStrongDual f) (y + star z) = 0
    rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      map_eq_zero_of_mem_leftKernel hf.1 hy, map_star_of_mem_stateSpace hf.1,
      map_eq_zero_of_mem_leftKernel hf.1 hz, star_zero, add_zero]

/-- Every pure state `f ∈ extremePoints ℝ (TauCeti.stateSpace A)` attains `1` at some positive
unit-norm element `c : A`. -/
theorem exists_nonneg_norm_eq_one_apply_eq_one {f : WeakDual ℂ A}
    (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ∃ c : A, 0 ≤ c ∧ ‖c‖ = 1 ∧ f c = 1 := by
  let ω := unitizationGNS hf.1
  let ξ := ω.gnsVector
  have hω1 : ω 1 = 1 := by simp [ω]
  have hξ_norm : ‖ξ‖ = 1 := ω.norm_gnsVector hω1
  have hξ_im : (⟪ξ, ξ⟫_ℂ).im = 0 := by rw [inner_self_eq_norm_sq_to_K, hξ_norm]; simp
  obtain ⟨a₀, ha₀_sa, ha₀_eq⟩ := exists_isSelfAdjoint_gnsStarAlgHom_apply_eq hf ξ hξ_im
  let g : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * t))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g]
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ le_max_left 0 _
  have hg_le_one : ∀ t : ℝ, g t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_left 1 (2 * t))
  let c : A := cfcₙ g a₀
  have hc_nonneg : 0 ≤ c := cfcₙ_nonneg fun t _ ↦ hg_nonneg t
  have hc_norm_le : ‖c‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (hg_nonneg t)]; exact hg_le_one t
  have hq_cont : ContinuousOn (fun t : ℝ ↦ (g t - g 1) / (t - 1)) (spectrum ℝ (a₀ : A⁺¹)) := by
    let q : ℝ → ℝ := fun t ↦ (g t - g 1) / (t - 1)
    have hq_cont_all : Continuous q := by
      rw [continuous_iff_continuousAt]
      intro t
      rcases lt_or_ge t 1 with ht1 | ht1
      · exact ((hg_cont.continuousAt.sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht1.ne))
      · have hev : ∀ᶠ s in 𝓝 t, q s = 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 / 2 : ℝ) < t)] with s hs
          have hs' : (1 / 2 : ℝ) < s := hs
          have hgs : g s = 1 := by
            simp only [g, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * s),
              max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
          simp [q, hgs, hg1]
        exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
    exact hq_cont_all.continuousOn
  have hπc_ξ : ω.gnsStarAlgHom (c : A⁺¹) ξ = ξ := by
    let _ : Module A⁺¹ ω.GNS := Module.compHom ω.GNS ω.gnsStarAlgHom.toRingHom
    have hsmul_def (x : A⁺¹) (v : ω.GNS) : x • v = ω.gnsStarAlgHom x v := rfl
    have h1ξ : ω.gnsStarAlgHom 1 ξ = ξ :=
      (congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ) (map_one ω.gnsStarAlgHom)).trans
        (one_apply_eq_self ξ)
    have hm : (a₀ : A⁺¹) • ξ = algebraMap ℝ A⁺¹ 1 • ξ := by
      rw [hsmul_def, ha₀_eq, hsmul_def, map_one, h1ξ]
    have hact := TauCeti.cfc_smul_of_smul_eq_algebraMap_smul g hm hq_cont
      (Unitization.isSelfAdjoint_inr.mpr ha₀_sa)
    have hc_inr : (c : A⁺¹) = cfc g (a₀ : A⁺¹) :=
      Unitization.real_cfcₙ_eq_cfc_inr a₀ g hg0
    rw [← hsmul_def, hc_inr, hact, hg1, map_one, hsmul_def]
    exact h1ξ
  have hfc : f c = 1 := by
    rw [← inner_gns_comp_inr hf.1 c, hπc_ξ, inner_self_eq_norm_sq_to_K, hξ_norm]; simp
  have hc_norm_ge : 1 ≤ ‖c‖ := by
    have h1 : (1 : ℝ) = ‖f c‖ := by rw [hfc, norm_one]
    calc (1 : ℝ) = ‖f c‖ := h1
      _ ≤ ‖WeakDual.toStrongDual f‖ * ‖c‖ := (WeakDual.toStrongDual f).le_opNorm c
      _ = ‖c‖ := by rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hf.1, one_mul]
  exact ⟨c, hc_nonneg, le_antisymm hc_norm_le hc_norm_ge, hfc⟩

end KernelAndPeak

/-! ### Akemann–Anderson–Pedersen Pure-State Excision Theorem -/

section ExcisionTheorem

universe u

private lemma one_sub_sq_le_one_sub_sq_and_self {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {x : C} (hx0 : 0 ≤ x) (hx1 : ‖x‖ ≤ 1) :
    (1 - x) * (1 - x) ≤ 1 - x * x ∧ (1 - x) * (1 - x) ≤ 1 - x := by
  have hx_sa : IsSelfAdjoint x := hx0.isSelfAdjoint
  have hx_spec : ∀ t ∈ spectrum ℝ x, 0 ≤ t ∧ t ≤ 1 := fun t ht ↦ by
    refine ⟨spectrum_nonneg_of_nonneg hx0 ht, ?_⟩
    have hnorm : |t| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        (IsometricContinuousFunctionalCalculus.norm_spectrum_le x ht hx_sa).trans hx1
    exact (abs_le.mp hnorm).2
  have h1x : 1 - x = cfc (fun t : ℝ ↦ 1 - t) x := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) x continuous_const.continuousOn
      continuous_id.continuousOn, cfc_const (1 : ℝ) x, map_one, cfc_id' ℝ x hx_sa]
  have h1x_sq : (1 - x) * (1 - x) = cfc (fun t : ℝ ↦ (1 - t) * (1 - t)) x := by
    rw [h1x]
    exact (cfc_mul (fun t : ℝ ↦ 1 - t) (fun t : ℝ ↦ 1 - t) x
      (continuous_const.sub continuous_id).continuousOn
      (continuous_const.sub continuous_id).continuousOn).symm
  have h1xx : 1 - x * x = cfc (fun t : ℝ ↦ 1 - t * t) x := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t * t) x continuous_const.continuousOn
      (continuous_id.mul continuous_id).continuousOn, cfc_const (1 : ℝ) x, map_one,
      cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) x continuous_id.continuousOn
        continuous_id.continuousOn,
      cfc_id' ℝ x hx_sa]
  refine ⟨?_, ?_⟩
  · rw [h1x_sq, h1xx]
    rw [cfc_le_iff (fun t : ℝ ↦ (1 - t) * (1 - t)) (fun t : ℝ ↦ 1 - t * t) x
      ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
      (continuous_const.sub (continuous_id.mul continuous_id)).continuousOn hx_sa]
    intro t ht; obtain ⟨ht0, ht1⟩ := hx_spec t ht; nlinarith
  · rw [h1x_sq, h1x]
    rw [cfc_le_iff (fun t : ℝ ↦ (1 - t) * (1 - t)) (fun t : ℝ ↦ 1 - t) x
      ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
      (continuous_const.sub continuous_id).continuousOn hx_sa]
    intro t ht; obtain ⟨ht0, ht1⟩ := hx_spec t ht; nlinarith

private lemma unitizationExtend_mul_sqrt_eq {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ TauCeti.stateSpace A)
    {c : A} (hc0 : 0 ≤ c) (hc_norm : ‖c‖ = 1) (hfc : f c = 1) :
    let s : A := CFC.sqrt c
    let s₁ : A⁺¹ := (s : A⁺¹)
    (∀ w : A⁺¹, unitizationExtend f (s₁ * w) = unitizationExtend f w) ∧
      (∀ w : A⁺¹, unitizationExtend f (w * s₁) = unitizationExtend f w) ∧
      (s - s * c ∈ hereditaryKernel f hf) := by
  intro s s₁
  let f_ext := unitizationExtend f
  have hf_ext_state : f_ext ∈ TauCeti.stateSpace A⁺¹ := unitizationExtend_mem_stateSpace hf
  let ω := unitizationGNS hf
  let c₁ : A⁺¹ := (c : A⁺¹)
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg c
  have hs_sa : IsSelfAdjoint s := hs0.isSelfAdjoint
  have hss : s * s = c := CFC.sqrt_mul_sqrt_self c hc0
  have hs_norm : ‖s‖ = 1 := by
    have hsq : ‖s‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs_sa.star_eq, hss, hc_norm]
    nlinarith [norm_nonneg s]
  have hs₁_0 : 0 ≤ s₁ := (Unitization.inr_nonneg_iff ℂ).mpr hs0
  have hs₁_norm : ‖s₁‖ = 1 := (Unitization.norm_inr (𝕜 := ℂ) s).trans hs_norm
  have hc₁_0 : 0 ≤ c₁ := (Unitization.inr_nonneg_iff ℂ).mpr hc0
  have hc₁_norm : ‖c₁‖ = 1 := (Unitization.norm_inr (𝕜 := ℂ) c).trans hc_norm
  have hs₁_sq : s₁ * s₁ = c₁ := by simp [s₁, c₁, ← Unitization.inr_mul, hss]
  have h1s_sq_le : (1 - s₁) * (1 - s₁) ≤ 1 - c₁ := by
    simpa [hs₁_sq] using (one_sub_sq_le_one_sub_sq_and_self hs₁_0 hs₁_norm.le).1
  have h1c_sq_le : (1 - c₁) * (1 - c₁) ≤ 1 - c₁ :=
    (one_sub_sq_le_one_sub_sq_and_self hc₁_0 hc₁_norm.le).2
  have h1s_sa : IsSelfAdjoint (1 - s₁) :=
    (sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg s₁ hs₁_0).mp
      hs₁_norm.le)).isSelfAdjoint
  have h1c_sa : IsSelfAdjoint (1 - c₁) :=
    (sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg c₁ hc₁_0).mp
      hc₁_norm.le)).isSelfAdjoint
  have hf_ext_1c : f_ext (1 - c₁) = 0 := by
    change (WeakDual.toStrongDual f_ext) (1 - (c : A⁺¹)) = 0
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      unitizationExtend_one, unitizationExtend_inr, hfc, sub_self]
  have hf_ext_sq_zero {x : A⁺¹} (hx_sa : IsSelfAdjoint x) (hx_le : x * x ≤ 1 - c₁) :
      f_ext (star x * x) = 0 := by
    have h0 : (0 : ℂ) ≤ f_ext (star x * x) :=
      TauCeti.map_nonneg_of_mem_stateSpace hf_ext_state (star_mul_self_nonneg x)
    have hle : f_ext (star x * x) ≤ f_ext (1 - c₁) := by
      change ω (star x * x) ≤ ω (1 - c₁)
      exact OrderHomClass.mono ω (by simpa [hx_sa.star_eq] using hx_le)
    exact le_antisymm (hle.trans_eq hf_ext_1c) h0
  have hf_ext_1s_sq : f_ext (star (1 - s₁) * (1 - s₁)) = 0 := hf_ext_sq_zero h1s_sa h1s_sq_le
  have hf_ext_1c_sq : f_ext (star (1 - c₁) * (1 - c₁)) = 0 := hf_ext_sq_zero h1c_sa h1c_sq_le
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, ?_⟩
  · have hmul : f_ext ((1 - s₁) * w) = 0 := by
      have h := map_mul_eq_zero_of_star_mul_self_eq_zero hf_ext_state hf_ext_1s_sq w
      rwa [h1s_sa.star_eq] at h
    have h0 : f_ext (w - s₁ * w) = 0 := by rwa [sub_mul, one_mul] at hmul
    change (WeakDual.toStrongDual f_ext) (w - s₁ * w) = 0 at h0
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, sub_eq_zero] at h0
    exact h0.symm
  · have hmul : f_ext (w * (1 - s₁)) = 0 := by
      have h1 : f_ext ((1 - s₁) * star (1 - s₁)) = 0 := by
        simpa [h1s_sa.star_eq] using hf_ext_1s_sq
      have h := map_mul_star_eq_zero_of_mul_star_self_eq_zero hf_ext_state h1 w
      rwa [h1s_sa.star_eq] at h
    have h0 : f_ext (w - w * s₁) = 0 := by rwa [mul_sub, mul_one] at hmul
    change (WeakDual.toStrongDual f_ext) (w - w * s₁) = 0 at h0
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, sub_eq_zero] at h0
    exact h0.symm
  · let d : A := s - s * c
    have hd_sa : IsSelfAdjoint d := by
      have hsc : star (s * c) = s * c := by
        rw [star_mul, hc0.isSelfAdjoint.star_eq, hs_sa.star_eq, ← hss, mul_assoc]
      exact hs_sa.sub hsc
    have hd_sq : f (star d * d) = 0 := by
      have hd_inr : (d : A⁺¹) = (1 - c₁) * s₁ := by
        simp only [d, s₁, c₁, Unitization.inr_sub, Unitization.inr_mul, sub_mul, one_mul,
          ← hss, mul_assoc]
      have hd₁_sa : IsSelfAdjoint (d : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr hd_sa
      rw [← unitizationExtend_inr f (star d * d), Unitization.inr_mul, Unitization.inr_star,
        hd₁_sa.star_eq, hd_inr, mul_assoc]
      have h := map_mul_eq_zero_of_star_mul_self_eq_zero hf_ext_state hf_ext_1c_sq
        (s₁ * ((1 - c₁) * s₁))
      rwa [h1c_sa.star_eq] at h
    rw [mem_hereditaryKernel_iff]
    refine ⟨hd_sq, ?_⟩
    have hds : d * star d = star d * d := by rw [hd_sa.star_eq]
    change f (d * star d) = 0
    rwa [hds]

/-- **Akemann–Anderson–Pedersen pure-state excision theorem.** Every pure state `f` of a
(possibly non-unital) complex $C^*$-algebra `A : Type u` admits a decreasing net `e : Λ → A`
indexed by a nonempty directed preorder `Λ : Type u` such that `f (e α) = 1` for all `α` and
`e` excises `f`. -/
theorem exists_excising_net_of_mem_extremePoints_stateSpace
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {f : WeakDual ℂ A} (hf : f ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ) (e : Λ → A),
      Antitone e ∧ (∀ α : Λ, f (e α) = 1) ∧ IsExcisingNet f e := by
  obtain ⟨c, hc0, hc_norm, hfc⟩ := exists_nonneg_norm_eq_one_apply_eq_one hf
  let s : A := CFC.sqrt c
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg c
  have hs_sa : IsSelfAdjoint s := hs0.isSelfAdjoint
  have hss : s * s = c := CFC.sqrt_mul_sqrt_self c hc0
  have hs_norm : ‖s‖ = 1 := by
    have hsq : ‖s‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs_sa.star_eq, hss, hc_norm]
    nlinarith [norm_nonneg s]
  let s₁ : A⁺¹ := (s : A⁺¹)
  have hs₁_sa : IsSelfAdjoint s₁ := ((Unitization.inr_nonneg_iff ℂ).mpr hs0).isSelfAdjoint
  have hs₁_norm : ‖s₁‖ = 1 := (Unitization.norm_inr (𝕜 := ℂ) s).trans hs_norm
  have hs₁_sq : s₁ * s₁ = (c : A⁺¹) := by simp [s₁, ← Unitization.inr_mul, hss]
  obtain ⟨hf_ext_s_left, hf_ext_s_right, hd_mem_B⟩ :=
    unitizationExtend_mul_sqrt_eq hf.1 hc0 hc_norm hfc
  have hf_sas (a : A) : f (s * a * s) = f a := by
    rw [← unitizationExtend_inr f (s * a * s), Unitization.inr_mul, Unitization.inr_mul]
    change unitizationExtend f (s₁ * (a : A⁺¹) * s₁) = f a
    rw [hf_ext_s_right, hf_ext_s_left]
    exact unitizationExtend_inr f a
  let B := hereditaryKernel f hf.1
  let L := leftKernel f hf.1
  have hL_ideal := isClosedLeftIdeal_leftKernel f hf.1
  have h_mul_s_L {x : A} (hx : x ∈ L) : x * s ∈ L := by
    rw [mem_leftKernel_iff] at hx ⊢
    have heq : star (x * s) * (x * s) = s * (star x * x) * s := by
      rw [star_mul, hs_sa.star_eq]; noncomm_ring
    rw [heq, hf_sas, hx]
  have h_mul_s_B {b : A} (hb : b ∈ B) : b * s ∈ B := by
    rw [mem_hereditaryKernel_iff]
    refine ⟨(mem_leftKernel_iff f hf.1).mp
      (h_mul_s_L (mem_leftKernel_of_mem_hereditaryKernel hf.1 hb)), ?_⟩
    have hsbL : star b ∈ L := (hL_ideal.mem_symmetricCore_iff.mp hb).2
    have h_eq : (b * s) * star (b * s) = star (s * star b) * (s * star b) := by
      simp only [star_mul, hs_sa.star_eq, star_star, mul_assoc]
    rw [h_eq]
    exact (mem_leftKernel_iff f hf.1).mp (hL_ideal.mul_mem s hsbL)
  let Λ : Type u := {u : B // 0 ≤ u ∧ ‖u‖ < 1}
  have hΛ_dir : IsDirected Λ (· ≤ ·) := ⟨fun a b ↦ by
    have ha : (a.val : B) ∈ {x : B | 0 ≤ x} ∩ Metric.ball 0 1 :=
      ⟨a.property.1, by simpa [Metric.mem_ball, dist_zero_right] using a.property.2⟩
    have hb : (b.val : B) ∈ {x : B | 0 ≤ x} ∩ Metric.ball 0 1 :=
      ⟨b.property.1, by simpa [Metric.mem_ball, dist_zero_right] using b.property.2⟩
    obtain ⟨z, ⟨hz0, hz1⟩, haz, hbz⟩ := CStarAlgebra.directedOn_nonneg_ball a.val ha b.val hb
    exact ⟨⟨z, hz0, by simpa [Metric.mem_ball, dist_zero_right] using hz1⟩, haz, hbz⟩⟩
  have hΛ_ne : Nonempty Λ := ⟨⟨0, le_rfl, by simp⟩⟩
  let e : Λ → A := fun u ↦ c - s * (u.val : A) * s
  have he_anti : Antitone e := fun u₁ u₂ hu ↦ by
    rw [← sub_nonneg, show e u₁ - e u₂ = s * ((u₂.val : A) - (u₁.val : A)) * s by
      simp only [e]; noncomm_ring]
    exact hs_sa.conjugate_nonneg (sub_nonneg.mpr (show (u₁.val : A) ≤ (u₂.val : A) from hu))
  have he_nonneg : ∀ u : Λ, 0 ≤ e u := fun u ↦ by
    rw [← Unitization.inr_nonneg_iff ℂ]
    have hu_A0 : (0 : A) ≤ (u.val : A) := u.property.1
    have hu_A1 : ‖((u.val : A) : A⁺¹)‖ ≤ 1 := by
      rw [Unitization.norm_inr]; exact u.property.2.le
    have hu_ball : ((u.val : A) : A⁺¹) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _
        ((Unitization.inr_nonneg_iff ℂ).mpr hu_A0)).mp hu_A1
    have he_inr : (e u : A⁺¹) = s₁ * (1 - ((u.val : A) : A⁺¹)) * s₁ := by
      simp only [e, s₁, ← hss, Unitization.inr_sub, Unitization.inr_mul]
      noncomm_ring
    rw [he_inr]
    exact hs₁_sa.conjugate_nonneg (sub_nonneg.mpr hu_ball)
  have he_le_c : ∀ u : Λ, e u ≤ c := fun u ↦ by
    rw [← sub_nonneg, show c - e u = s * (u.val : A) * s by simp only [e]; noncomm_ring]
    exact hs_sa.conjugate_nonneg (show (0 : A) ≤ (u.val : A) from u.property.1)
  have hfe : ∀ u : Λ, f (e u) = 1 := fun u ↦ by
    have hfu : f (u.val : A) = 0 := map_eq_zero_of_mem_hereditaryKernel hf.1 u.val.property
    change (WeakDual.toStrongDual f) (c - s * (u.val : A) * s) = 1
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hfc, hf_sas, hfu,
      sub_zero]
  have he_norm : ∀ u : Λ, ‖e u‖ = 1 := fun u ↦ by
    have hle : ‖e u‖ ≤ 1 :=
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg (he_le_c u) (he_nonneg u)).trans_eq hc_norm
    have hge : 1 ≤ ‖e u‖ := by
      have h1 : (1 : ℝ) = ‖f (e u)‖ := by rw [hfe u, norm_one]
      calc (1 : ℝ) = ‖f (e u)‖ := h1
        _ ≤ ‖WeakDual.toStrongDual f‖ * ‖e u‖ := (WeakDual.toStrongDual f).le_opNorm (e u)
        _ = ‖e u‖ := by rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hf.1, one_mul]
    exact le_antisymm hle hge
  have h_tend_B : Tendsto (fun u : Λ ↦ u.val) atTop (CStarAlgebra.approximateUnit B) := by
    rw [(CStarAlgebra.hasBasis_approximateUnit B).tendsto_right_iff]
    intro a ha
    refine eventually_atTop.mpr ⟨⟨a, ha⟩, fun u hu ↦ ⟨hu, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact u.property.2.le
  have hlB := CStarAlgebra.increasingApproximateUnit B
  have h_tend_mul_right (b : B) :
      Tendsto (fun u : Λ ↦ ‖(b : A) - (u.val : A) * (b : A)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp ((hlB.tendsto_mul_right b).comp h_tend_B)).congr
      fun u ↦ by rw [norm_sub_rev]; rfl
  have h_tend_mul_left (b : B) :
      Tendsto (fun u : Λ ↦ ‖(b : A) - (b : A) * (u.val : A)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp ((hlB.tendsto_mul_left b).comp h_tend_B)).congr
      fun u ↦ by rw [norm_sub_rev]; rfl
  have h_left_ideal_tendsto {y : A} (hy : y ∈ L) :
      Tendsto (fun u : Λ ↦ ‖e u * y * e u‖) atTop (𝓝 0) := by
    let by_elem : B := ⟨(star y * y) * s,
      h_mul_s_B (star_mul_self_mem_hereditaryKernel_of_mem_leftKernel hf.1 hy)⟩
    have hbound : ∀ u : Λ,
        ‖e u * y * e u‖ ≤ Real.sqrt ‖(by_elem : A) - (by_elem : A) * (u.val : A)‖ := by
      intro u
      have heu_sa : star (e u) = e u := (he_nonneg u).isSelfAdjoint.star_eq
      have h1 : ‖e u * y * e u‖ ≤ ‖y * e u‖ := by
        rw [mul_assoc]; exact (norm_mul_le _ _).trans_eq (by rw [he_norm u, one_mul])
      have h2 : ‖y * e u‖ ^ 2 ≤ ‖(star y * y) * e u‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, star_mul, heu_sa]
        calc ‖e u * star y * (y * e u)‖ = ‖e u * ((star y * y) * e u)‖ := by noncomm_ring
          _ ≤ ‖e u‖ * ‖(star y * y) * e u‖ := norm_mul_le _ _
          _ = ‖(star y * y) * e u‖ := by rw [he_norm u, one_mul]
      have h3 : ‖(star y * y) * e u‖ ≤ ‖(by_elem : A) - (by_elem : A) * (u.val : A)‖ := by
        have hinr : (((star y * y) * e u : A) : A⁺¹) =
            (((by_elem : A) - (by_elem : A) * (u.val : A) : A) : A⁺¹) * s₁ := by
          simp only [by_elem, e, s₁, ← hss, Unitization.inr_sub, Unitization.inr_mul]
          noncomm_ring
        rw [← Unitization.norm_inr (𝕜 := ℂ) ((star y * y) * e u), hinr]
        exact (norm_mul_le _ _).trans_eq (by rw [Unitization.norm_inr, hs₁_norm, mul_one])
      exact h1.trans (Real.le_sqrt_of_sq_le (h2.trans h3))
    have hsqrt : Tendsto (fun u : Λ ↦ Real.sqrt ‖(by_elem : A) - (by_elem : A) * (u.val : A)‖)
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (h_tend_mul_left by_elem)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt
  refine ⟨Λ, inferInstance, hΛ_dir, hΛ_ne, e, he_anti, hfe, ⟨fun u ↦ ⟨he_nonneg u, he_norm u⟩, ?_⟩⟩
  intro x
  have hker : f (x - f x • c) = 0 := by
    change (WeakDual.toStrongDual f) (x - f x • c) = 0
    rw [map_sub, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hfc,
      smul_eq_mul, mul_one, sub_self]
  obtain ⟨y, hy, z, hz, hxyz⟩ := (mem_ker_iff_exists_add_star_leftKernel hf (x - f x • c)).mp hker
  have hx_eq : x = f x • c + y + star z := by
    calc x = f x • c + (x - f x • c) := by abel
      _ = f x • c + (y + star z) := by rw [hxyz]
      _ = f x • c + y + star z := by abel
  let dB : B := ⟨s - s * c, hd_mem_B⟩
  have h_tend_c : Tendsto (fun u : Λ ↦ ‖e u * c - e u‖) atTop (𝓝 0) := by
    have hbound : ∀ u : Λ, ‖e u * c - e u‖ ≤ ‖(dB : A) - (u.val : A) * (dB : A)‖ := by
      intro u
      have hinr : ((e u * c - e u : A) : A⁺¹) =
          s₁ * (((dB : A) - (u.val : A) * (dB : A) : A) : A⁺¹) * (-1) := by
        simp only [dB, e, s₁, ← hss, Unitization.inr_sub, Unitization.inr_mul]
        noncomm_ring
      rw [← Unitization.norm_inr (𝕜 := ℂ) (e u * c - e u), hinr, mul_neg, mul_one, norm_neg]
      exact (norm_mul_le _ _).trans_eq (by rw [hs₁_norm, one_mul, Unitization.norm_inr])
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (h_tend_mul_right dB)
  have hlim : Tendsto (fun u : Λ ↦
      ‖f x‖ * ‖e u * c - e u‖ + ‖e u * y * e u‖ + ‖e u * z * e u‖) atTop (𝓝 0) := by
    have h := ((h_tend_c.const_mul ‖f x‖).add (h_left_ideal_tendsto hy)).add
      (h_left_ideal_tendsto hz)
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) hlim
  have heu_sa : star (e u) = e u := (he_nonneg u).isSelfAdjoint.star_eq
  have hsplit : e u * x * e u - f x • (e u * e u) =
      f x • ((e u * c - e u) * e u) + e u * y * e u + star (e u * z * e u) := by
    nth_rw 1 [hx_eq]
    rw [star_mul, star_mul, heu_sa]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, mul_assoc]
    abel
  rw [hsplit]
  have h1 : ‖f x • ((e u * c - e u) * e u)‖ ≤ ‖f x‖ * ‖e u * c - e u‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans_eq (by rw [he_norm u, mul_one])) (norm_nonneg _)
  have h2 : ‖star (e u * z * e u)‖ = ‖e u * z * e u‖ := norm_star _
  exact norm_add₃_le.trans (by linarith)

end ExcisionTheorem

/-! ### Noncommutative Nontrivial Witness -/

section Witness

/-- On the nontrivial noncommutative $C^*$-algebra $M_2(\mathbb{C}) = \mathrm{CStarMatrix}\,
(\mathrm{Fin}\, 2)\, (\mathrm{Fin}\, 2)\, \mathbb{C}$, the vector state $M \mapsto M_{0,0}$ is a
pure state and admits an explicit excising net. -/
theorem exists_pure_state_and_excising_net_cstarMatrix_two :
    ∃ (f : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (e : PUnit → CStarMatrix (Fin 2) (Fin 2) ℂ),
      f ∈ extremePoints ℝ (TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      IsExcisingNet f e := by
  let e₀₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 1 0 0 0
  let p : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 0 0 1
  let ω : CStarMatrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun M ↦ M 0 0
        map_add' := fun M N ↦ rfl
        map_smul' := fun c M ↦ rfl }
      fun M hM ↦ CStarMatrix.nonneg_diag_of_nonneg hM 0
  let ωP : CStarMatrix (Fin 2) (Fin 2) ℂ →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
  let f : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := StrongDual.toWeakDual (ωP : _ →L[ℂ] ℂ)
  have hf_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) : f M = M 0 0 := rfl
  have hf_state : f ∈ TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    exact ⟨fun M hM ↦ CStarMatrix.nonneg_diag_of_nonneg hM 0, by rw [hf_apply]; rfl⟩
  have he00_sq : e₀₀ * e₀₀ = e₀₀ := by simp [e₀₀]
  have he00_sa : star e₀₀ = e₀₀ := by simp [e₀₀]
  have he00_nonneg : 0 ≤ e₀₀ := by
    have h := star_mul_self_nonneg e₀₀; rwa [he00_sa, he00_sq] at h
  have he00_norm : ‖e₀₀‖ = 1 := by
    have hle : ‖e₀₀‖ ≤ 1 := by
      have hsq : ‖e₀₀‖ ^ 2 = ‖e₀₀‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, he00_sa, he00_sq]
      nlinarith [norm_nonneg e₀₀]
    have hge : 1 ≤ ‖e₀₀‖ := by
      have h1 : f e₀₀ = 1 := by rw [hf_apply]; simp [e₀₀]
      calc (1 : ℝ) = ‖f e₀₀‖ := by rw [h1, norm_one]
        _ ≤ ‖WeakDual.toStrongDual f‖ * ‖e₀₀‖ := (WeakDual.toStrongDual f).le_opNorm _
        _ = ‖e₀₀‖ := by rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hf_state, one_mul]
    exact le_antisymm hle hge
  have hf_pure : f ∈ extremePoints ℝ (TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    refine ⟨hf_state, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, v, hu, hv, _, hcomb⟩ ↦ ?_⟩
    have hp_sq : p * p = p := by simp [p]
    have hp_sa : star p = p := by simp [p]
    have hp_nonneg : 0 ≤ p := by
      have h := star_mul_self_nonneg p; rwa [hp_sa, hp_sq] at h
    have hsum_p : (u : ℂ) * φ₁ p + (v : ℂ) * φ₂ p = 0 := by
      have h := DFunLike.congr_fun hcomb p
      have hfp : f p = 0 := by rw [hf_apply]; simp [p]
      change u • φ₁ p + v • φ₂ p = f p at h
      rwa [Complex.real_smul, Complex.real_smul, hfp] at h
    have h1_nonneg : (0 : ℂ) ≤ (u : ℂ) * φ₁ p :=
      mul_nonneg (Complex.zero_le_real.mpr hu.le)
        (TauCeti.map_nonneg_of_mem_stateSpace hφ₁ hp_nonneg)
    have h2_nonneg : (0 : ℂ) ≤ (v : ℂ) * φ₂ p :=
      mul_nonneg (Complex.zero_le_real.mpr hv.le)
        (TauCeti.map_nonneg_of_mem_stateSpace hφ₂ hp_nonneg)
    have huφ₁ : (u : ℂ) * φ₁ p = 0 :=
      le_antisymm ((le_add_of_nonneg_right h2_nonneg).trans_eq hsum_p) h1_nonneg
    have hφ₁_p : φ₁ p = 0 :=
      (mul_eq_zero.mp huφ₁).resolve_left (Complex.ofReal_ne_zero.mpr hu.ne')
    have hφ₁_psq : φ₁ (star p * p) = 0 := by rw [hp_sa, hp_sq, hφ₁_p]
    have hφ₁_pmul (M : CStarMatrix (Fin 2) (Fin 2) ℂ) : φ₁ (p * M) = 0 := by
      rw [← hp_sa]
      exact map_mul_eq_zero_of_star_mul_self_eq_zero hφ₁ hφ₁_psq M
    have hφ₁_mulp (M : CStarMatrix (Fin 2) (Fin 2) ℂ) : φ₁ (M * p) = 0 := by
      have hφ₁_psq' : φ₁ (p * star p) = 0 := by rw [hp_sa, hp_sq, hφ₁_p]
      rw [← hp_sa]
      exact map_mul_star_eq_zero_of_mul_star_self_eq_zero hφ₁ hφ₁_psq' M
    have h_one_sub : 1 - p = e₀₀ := by
      refine CStarMatrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [p, e₀₀]
    have hφ₁_e00 : φ₁ e₀₀ = 1 := by
      rw [← h_one_sub]
      change (WeakDual.toStrongDual φ₁) (1 - p) = 1
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        TauCeti.map_one_of_mem_stateSpace hφ₁, hφ₁_p, sub_zero]
    refine DFunLike.ext _ _ fun M ↦ ?_
    have hcomp (M : CStarMatrix (Fin 2) (Fin 2) ℂ) : e₀₀ * M * e₀₀ = (M 0 0) • e₀₀ := by
      refine CStarMatrix.ext fun i j ↦ ?_
      simp_rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [e₀₀, CStarMatrix.twoByTwo_apply]
    have h1 : φ₁ M = φ₁ (e₀₀ * M) := by
      rw [← h_one_sub, sub_mul, one_mul]
      change φ₁ M = (WeakDual.toStrongDual φ₁) (M - p * M)
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hφ₁_pmul M, sub_zero]
    have h2 : φ₁ (e₀₀ * M) = φ₁ (e₀₀ * M * e₀₀) := by
      rw [← h_one_sub, mul_sub, mul_one]
      change φ₁ ((1 - p) * M) = (WeakDual.toStrongDual φ₁) ((1 - p) * M - (1 - p) * M * p)
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        hφ₁_mulp ((1 - p) * M), sub_zero]
    rw [h1, h2, hcomp M]
    change (WeakDual.toStrongDual φ₁) ((M 0 0) • e₀₀) = f M
    rw [map_smul, WeakDual.toStrongDual_apply, hφ₁_e00, smul_eq_mul, mul_one, hf_apply]
  refine ⟨f, fun _ ↦ e₀₀, hf_pure, ⟨fun _ ↦ ⟨he00_nonneg, he00_norm⟩, fun M ↦ ?_⟩⟩
  have hzero : e₀₀ * M * e₀₀ - f M • (e₀₀ * e₀₀) = 0 := by
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [CStarMatrix.sub_apply, CStarMatrix.zero_apply, CStarMatrix.smul_apply]
    simp_rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [e₀₀, CStarMatrix.twoByTwo_apply, hf_apply]
  simp [hzero]

end Witness

end CStarAlgebra
