module

public import PaperLib.Algebra.Coalgebra.Duality
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.Defs
public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.Algebra.Frobenius.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Connected Hopf Algebra Self-Duality, Hit Actions, and Suspended Duals

This module develops operator and representation transport across self-duality isomorphisms
(`AlgebraicTopology.transportDualOp` and `AlgebraicTopology.transportDualAct`), antipode-twisted
hit-action identities on linear duals of algebras via `Algebra.dualLeftHit` and
`Algebra.dualRightHit`, truncation-free suspended duals `AlgebraicTopology.SuspendedDual` and
short exact functoriality, and Margolis self-duality of connected finite-dimensional graded Hopf
algebras with a one-dimensional top socle (`AlgebraicTopology.IsConnectedHopfSocle`), together with
the Frobenius functional bridge
(`AlgebraicTopology.IsConnectedHopfSocle.isFrobeniusFunctional_socleDual`).

## Main declarations

- `AlgebraicTopology.transportDualOp`, `AlgebraicTopology.transportDualAct`: operator and
  representation transport across $\theta : M \simeq_R M^*$.
- `AlgebraicTopology.SuspendedDual`, `AlgebraicTopology.IsShortExactLinear.suspendedDual`:
  truncation-free $N$-suspended duals $(\Sigma^N DV)_k$ and short exact functoriality.
- `AlgebraicTopology.IsConnectedHopfSocle`, `AlgebraicTopology.margolisThetaLinearEquiv`,
  `AlgebraicTopology.margolisThetaRightLinearEquiv`,
  `AlgebraicTopology.IsConnectedHopfSocle.isFrobeniusFunctional_socleDual`: connected Hopf socle
  predicate, Margolis self-duality equivalences, Frobenius functional bridge, `HopfAlgebra`
  specialization, and the exterior model $E(1)$.
-/

@[expose] public section

/-! ### Part 1: Operator Transport and Antipode Hit-Action Identities -/

namespace AlgebraicTopology

section DualAlgebraAntiHomomorphism

variable {R H M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Bundled $R$-linear operator transport across $\theta : M \simeq_R M^*$, sending
$T \in \mathrm{End}_R(M)$ to $T^\theta = \theta^{-1} \circ T^* \circ \theta$. -/
def transportDualOp (θ : M ≃ₗ[R] (M →ₗ[R] R)) : Module.End R M →ₗ[R] Module.End R M where
  toFun T := θ.symm.toLinearMap.comp (T.dualMap.comp θ.toLinearMap)
  map_add' _ _ := by ext x; apply θ.injective; ext y; simp
  map_smul' _ _ := by ext x; apply θ.injective; ext y; simp

/-- Pointwise evaluation of `AlgebraicTopology.transportDualOp`. -/
@[simp, grind =]
lemma transportDualOp_apply (θ : M ≃ₗ[R] (M →ₗ[R] R)) (T : Module.End R M) (x : M) :
    transportDualOp θ T x = θ.symm (T.dualMap (θ x)) := rfl

/-- Pairing characterization $\theta(T^\theta x)(y) = \theta(x)(T y)$ of
`AlgebraicTopology.transportDualOp`. -/
theorem theta_transportDualOp_apply (θ : M ≃ₗ[R] (M →ₗ[R] R)) (T : Module.End R M) (x y : M) :
    θ (transportDualOp θ T x) y = θ x (T y) := by simp

/-- Transporting `LinearMap.id` across $\theta$ yields `LinearMap.id`. -/
@[simp] theorem transportDualOp_id (θ : M ≃ₗ[R] (M →ₗ[R] R)) :
    transportDualOp θ LinearMap.id = LinearMap.id := by ext x; apply θ.injective; ext y; simp

/-- Transporting $1 \in \mathrm{End}_R(M)$ across $\theta$ yields $1$. -/
@[simp] theorem transportDualOp_one (θ : M ≃ₗ[R] (M →ₗ[R] R)) : transportDualOp θ 1 = 1 :=
  transportDualOp_id θ

/-- `AlgebraicTopology.transportDualOp` reverses composition in $\mathrm{End}_R(M)$. -/
@[simp] theorem transportDualOp_comp (θ : M ≃ₗ[R] (M →ₗ[R] R)) (f g : Module.End R M) :
    transportDualOp θ (f ∘ₗ g) = transportDualOp θ g ∘ₗ transportDualOp θ f := by
  ext x; apply θ.injective; ext y; simp

/-- `AlgebraicTopology.transportDualOp` reverses multiplication in $\mathrm{End}_R(M)$. -/
@[simp] theorem transportDualOp_mul (θ : M ≃ₗ[R] (M →ₗ[R] R)) (f g : Module.End R M) :
    transportDualOp θ (f * g) = transportDualOp θ g * transportDualOp θ f :=
  transportDualOp_comp θ f g

/-- Whenever $\theta : M \simeq_R M^*$ is symmetric ($\theta(x)(y) = \theta(y)(x)$ for all
$x, y \in M$), `AlgebraicTopology.transportDualOp` is involutive. -/
theorem transportDualOp_involutive_of_symm (θ : M ≃ₗ[R] (M →ₗ[R] R))
    (hsymm : ∀ x y : M, θ x y = θ y x) (T : Module.End R M) :
    transportDualOp θ (transportDualOp θ T) = T := by
  ext x; apply θ.injective; ext y
  rw [theta_transportDualOp_apply, hsymm x _, theta_transportDualOp_apply, hsymm y (T x)]

/-- Bundled $R$-linear transport $\rho^{\theta,\chi} = \Phi_\theta \circ \rho \circ \chi$ of
$\rho : H \to_R \mathrm{End}_R(M)$ along $\theta : M \simeq_R M^*$ and $\chi : H \to_R H$. -/
def transportDualAct [AddCommMonoid H] [Module R H] (χ : H →ₗ[R] H) (θ : M ≃ₗ[R] (M →ₗ[R] R))
    (ρ : H →ₗ[R] Module.End R M) : H →ₗ[R] Module.End R M :=
  (transportDualOp θ).comp (ρ.comp χ)

/-- Definitional unfolding of `AlgebraicTopology.transportDualAct`. -/
lemma transportDualAct_def [AddCommMonoid H] [Module R H] (χ : H →ₗ[R] H)
    (θ : M ≃ₗ[R] (M →ₗ[R] R)) (ρ : H →ₗ[R] Module.End R M) :
    transportDualAct χ θ ρ = (transportDualOp θ).comp (ρ.comp χ) := rfl

/-- Evaluation of `AlgebraicTopology.transportDualAct` at an element $a \in H$. -/
@[simp, grind =] lemma transportDualAct_apply [AddCommMonoid H] [Module R H] (χ : H →ₗ[R] H)
    (θ : M ≃ₗ[R] (M →ₗ[R] R)) (ρ : H →ₗ[R] Module.End R M) (a : H) :
    transportDualAct χ θ ρ a = transportDualOp θ (ρ (χ a)) := rfl

/-- Applying `AlgebraicTopology.transportDualAct` twice along symmetric $\theta$ gives
$\rho(\chi(\chi(a)))$. -/
theorem transportDualAct_twice_apply [AddCommMonoid H] [Module R H] (χ : H →ₗ[R] H)
    (θ : M ≃ₗ[R] (M →ₗ[R] R)) (hsymm : ∀ x y : M, θ x y = θ y x) (ρ : H →ₗ[R] Module.End R M)
    (a : H) :
    transportDualAct χ θ (transportDualAct χ θ ρ) a = ρ (χ (χ a)) := by
  simp [transportDualOp_involutive_of_symm θ hsymm]

/-- When $\theta$ is symmetric and $\chi^2 = \mathrm{id}_H$, `AlgebraicTopology.transportDualAct`
is involutive. -/
theorem transportDualAct_involutive [AddCommMonoid H] [Module R H] (χ : H →ₗ[R] H)
    (hinv : ∀ a : H, χ (χ a) = a) (θ : M ≃ₗ[R] (M →ₗ[R] R)) (hsymm : ∀ x y : M, θ x y = θ y x)
    (ρ : H →ₗ[R] Module.End R M) :
    transportDualAct χ θ (transportDualAct χ θ ρ) = ρ := by
  ext a x; rw [transportDualAct_twice_apply χ θ hsymm ρ a, hinv a]

/-- If $\chi(1) = 1$, then $1 \in H$ acts trivially on $H^*$ under $f \leftharpoonup \chi(1)$. -/
theorem rightHit_antipode_one [Semiring H] [Algebra R H] (χ : H →ₗ[R] H) (h1 : χ 1 = 1)
    (f : Module.Dual R H) : Algebra.dualRightHit R H (MulOpposite.op (χ 1)) f = f := by
  ext y; simp [h1]

/-- Anti-multiplicative $\chi : H \to_R H$ satisfies
$f \leftharpoonup \chi(a b) = (f \leftharpoonup \chi(b)) \leftharpoonup \chi(a)$. -/
theorem rightHit_antipode_mul [Semiring H] [Algebra R H] (χ : H →ₗ[R] H)
    (hmul : ∀ a b : H, χ (a * b) = χ b * χ a) (a b : H) (f : Module.Dual R H) :
    Algebra.dualRightHit R H (MulOpposite.op (χ (a * b))) f =
      Algebra.dualRightHit R H (MulOpposite.op (χ a))
        (Algebra.dualRightHit R H (MulOpposite.op (χ b)) f) := by
  ext y; simp [hmul]

/-- Canonical double-dual evaluation identity
$\mathrm{ev}_H(x)(f \leftharpoonup \chi(\chi(a))) = \mathrm{ev}_H(\chi(\chi(a)) x)(f)$. -/
theorem doubleDualEval_rightHit_antipode [Semiring H] [Algebra R H] (χ : H →ₗ[R] H) (a x : H)
    (f : Module.Dual R H) :
    Module.Dual.eval R H x (Algebra.dualRightHit R H (MulOpposite.op (χ (χ a))) f) =
      Module.Dual.eval R H (χ (χ a) * x) f := by simp

/-- For involutive anti-multiplicative $\chi : H \to_R H$, $\chi^*$ intertwines
`Algebra.dualLeftHit` with the antipode-twisted `Algebra.dualRightHit`:
$\chi^*(a \rightharpoonup f) = \chi^*(f) \leftharpoonup \chi(a)$. -/
theorem dualMap_leftHit [Semiring H] [Algebra R H] (χ : H →ₗ[R] H)
    (hmul : ∀ x y : H, χ (x * y) = χ y * χ x) (hinv : ∀ x : H, χ (χ x) = x) (a : H)
    (f : Module.Dual R H) :
    χ.dualMap (Algebra.dualLeftHit R H a f) =
      Algebra.dualRightHit R H (MulOpposite.op (χ a)) (χ.dualMap f) := by
  ext y
  simp only [LinearMap.dualMap_apply, Algebra.dualLeftHit_apply_apply,
    Algebra.dualRightHit_apply_apply]
  rw [hmul (χ a) y, hinv a]

end DualAlgebraAntiHomomorphism

/-! ### Part 2: Truncation-Free Suspended Duals and Short Exact Functoriality -/

section ShortExactSuspendedDual

universe u

/-- Truncation-free degree-$k$ component of the $N$-suspended linear dual $(\Sigma^N DV)_k$ of a
graded $\mathbb{F}_2$-module $V = (V_m)_{m \in \mathbb{N}}$, indexed over $\{m \mid m + k = N\}$. -/
abbrev SuspendedDual (V : ℕ → Type u) [∀ n, AddCommGroup (V n)] [∀ n, Module (ZMod 2) (V n)]
    (N k : ℕ) : Type u :=
  ∀ p : {m : ℕ // m + k = N}, Module.Dual (ZMod 2) (V p.val)

/-- Canonical $\mathbb{F}_2$-linear equivalence $(\Sigma^N DV)_k \simeq_{\mathbb{F}_2} V_m^*$
whenever $m + k = N$. -/
def suspendedDualEquiv {V : ℕ → Type u} [∀ n, AddCommGroup (V n)] [∀ n, Module (ZMod 2) (V n)]
    {m N k : ℕ} (hm : m + k = N) :
    SuspendedDual V N k ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (V m) where
  toFun α := α ⟨m, hm⟩
  invFun φ p := (Nat.add_right_cancel (p.property.trans hm.symm)) ▸ φ
  left_inv α := by funext ⟨m', hm'⟩; cases Nat.add_right_cancel (hm'.trans hm.symm); rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `AlgebraicTopology.suspendedDualEquiv` at the witness index $m$. -/
@[simp, grind =] lemma suspendedDualEquiv_apply {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [∀ n, Module (ZMod 2) (V n)] {m N k : ℕ} (hm : m + k = N) (α : SuspendedDual V N k) :
    suspendedDualEquiv hm α = α ⟨m, hm⟩ := rfl

/-- Evaluation of `(AlgebraicTopology.suspendedDualEquiv hm).symm` at the witness index $m$. -/
@[simp, grind =] lemma suspendedDualEquiv_symm_apply_self {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [∀ n, Module (ZMod 2) (V n)] {m N k : ℕ} (hm : m + k = N) (φ : Module.Dual (ZMod 2) (V m)) :
    (suspendedDualEquiv hm).symm φ ⟨m, hm⟩ = φ := rfl

/-- Above the suspension shift ($N < k$), `AlgebraicTopology.SuspendedDual` is a subsingleton. -/
theorem subsingleton_suspendedDual_of_gt {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [∀ n, Module (ZMod 2) (V n)] {N k : ℕ} (hk : N < k) :
    Subsingleton (SuspendedDual V N k) :=
  ⟨fun _ _ ↦ funext fun ⟨_, hm⟩ ↦ absurd hm (by omega)⟩

/-- Induced $\mathbb{F}_2$-linear map $(\Sigma^N DW)_{n'} \to_{\mathbb{F}_2} (\Sigma^{M'} DV)_n$ on
suspended duals associated to $f : V_m \to_{\mathbb{F}_2} W_r$ for $m + n = M'$ and $r + n' = N$. -/
def suspendedDualMap {V W : ℕ → Type u} [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module (ZMod 2) (W k)] {m r M' N n n' : ℕ} (hm : m + n = M')
    (hr : r + n' = N) (f : V m →ₗ[ZMod 2] W r) :
    SuspendedDual W N n' →ₗ[ZMod 2] SuspendedDual V M' n :=
  (suspendedDualEquiv hm).symm.toLinearMap.comp
    (f.dualMap.comp (suspendedDualEquiv hr).toLinearMap)

/-- Evaluation of `AlgebraicTopology.suspendedDualMap` at the witness index $m$. -/
@[simp, grind =] lemma suspendedDualMap_apply {V W : ℕ → Type u} [∀ k, AddCommGroup (V k)]
    [∀ k, Module (ZMod 2) (V k)] [∀ k, AddCommGroup (W k)] [∀ k, Module (ZMod 2) (W k)]
    {m r M' N n n' : ℕ} (hm : m + n = M') (hr : r + n' = N) (f : V m →ₗ[ZMod 2] W r)
    (α : SuspendedDual W N n') :
    suspendedDualMap hm hr f α ⟨m, hm⟩ = f.dualMap (α ⟨r, hr⟩) := by simp [suspendedDualMap]

/-- Contravariant exactness of suspended duality on short exact sequences of graded
$\mathbb{F}_2$-modules: if $0 \to S_m \xrightarrow{\iota} A_r \xrightarrow{\pi} Q_r \to 0$
satisfies `AlgebraicTopology.IsShortExactLinear` with $m + n = M'$ and $r + n = N$, then
$0 \to (\Sigma^N DQ)_n \to (\Sigma^N DA)_n \to (\Sigma^{M'} DS)_n \to 0$ also satisfies
`AlgebraicTopology.IsShortExactLinear`. -/
theorem IsShortExactLinear.suspendedDual {S A Q : ℕ → Type u} [∀ k, AddCommGroup (S k)]
    [∀ k, Module (ZMod 2) (S k)] [∀ k, AddCommGroup (A k)] [∀ k, Module (ZMod 2) (A k)]
    [∀ k, AddCommGroup (Q k)] [∀ k, Module (ZMod 2) (Q k)] {m r M' N n : ℕ} (hm : m + n = M')
    (hr : r + n = N) {ι : S m →ₗ[ZMod 2] A r} {π : A r →ₗ[ZMod 2] Q r}
    (h : IsShortExactLinear ι π) :
    IsShortExactLinear (suspendedDualMap hr hr π) (suspendedDualMap hm hr ι) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd := h.dual_transpose
  have hrk : LinearMap.range π.dualMap = LinearMap.ker ι.dualMap := hd.range_eq_ker
  rw [IsShortExactLinear.iff_range_eq_ker]
  refine ⟨fun x y hxy ↦ (suspendedDualEquiv hr).injective
      (hd.injective (by simpa using congrArg (suspendedDualEquiv hr) hxy)),
    fun z ↦ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw⟩ := hd.surjective (suspendedDualEquiv hm z)
    exact ⟨(suspendedDualEquiv hr).symm w, (suspendedDualEquiv hm).injective (by simpa using hw)⟩
  · rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; apply (suspendedDualEquiv hm).injective
    simpa using LinearMap.mem_ker.mp
      (hrk ▸ LinearMap.mem_range_self π.dualMap (suspendedDualEquiv hr x))
  · intro y hy; rw [LinearMap.mem_ker] at hy
    obtain ⟨q, hq⟩ := hrk ▸ (by
      rw [LinearMap.mem_ker]; simpa using congrArg (suspendedDualEquiv hm) hy :
        suspendedDualEquiv hr y ∈ LinearMap.ker ι.dualMap)
    exact ⟨(suspendedDualEquiv hr).symm q, (suspendedDualEquiv hr).injective (by simpa using hq)⟩

end ShortExactSuspendedDual

/-! ### Part 3: Margolis Self-Duality of Connected Finite-Dimensional Hopf Algebras -/

section ConnectedHopfAlgebraSelfDuality

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

/-- The augmentation ideal $I(H) = \ker(\epsilon) \subseteq H$ of an $R$-algebra $H$ equipped with
an augmentation $R$-algebra homomorphism $\epsilon : H \to_{\mathrm{Alg}} R$. -/
def hopfAugIdeal (counit : H →ₐ[R] R) : Submodule R H :=
  LinearMap.ker counit.toLinearMap

/-- Definitional unfolding of `AlgebraicTopology.hopfAugIdeal`. -/
lemma hopfAugIdeal_def (counit : H →ₐ[R] R) :
    hopfAugIdeal counit = LinearMap.ker counit.toLinearMap := rfl

/-- Membership characterization for `AlgebraicTopology.hopfAugIdeal`. -/
@[simp, grind =] lemma mem_hopfAugIdeal_iff (counit : H →ₐ[R] R) (x : H) :
    x ∈ hopfAugIdeal counit ↔ counit x = 0 :=
  LinearMap.mem_ker

/-- Predicate characterizing a connected graded Hopf algebra $H$ over $R$ of top degree $N$ with a
one-dimensional top socle: involutive anti-multiplicative antipode $\chi : H \to_R H$ compatible
with the augmentation $\epsilon : H \to_{\mathrm{Alg}} R$, connected bounded multiplicative grading
$(H_n)_{n \in \mathbb{N}}$, normalized top-degree socle pair $(s, s^*)$, and the left socle property
that every nonzero left $H$-submodule contains $s$. -/
structure IsConnectedHopfSocle (N : ℕ) (counit : H →ₐ[R] R) (degSubmodule : ℕ → Submodule R H)
    (antipode : H →ₗ[R] H) (socleGen : H) (socleDual : H →ₗ[R] R) : Prop where
  /-- Normalization $\chi(1) = 1$. -/
  antipode_one : antipode 1 = 1
  /-- Anti-multiplicativity $\chi(x y) = \chi(y) \chi(x)$. -/
  antipode_mul : ∀ x y : H, antipode (x * y) = antipode y * antipode x
  /-- Involutivity $\chi(\chi(x)) = x$. -/
  antipode_antipode : ∀ x : H, antipode (antipode x) = x
  /-- Counit compatibility $\epsilon \circ \chi = \epsilon$. -/
  counit_comp_antipode : counit.toLinearMap.comp antipode = counit.toLinearMap
  /-- Degree-$0$ membership $1 \in H_0$. -/
  one_mem_deg_zero : (1 : H) ∈ degSubmodule 0
  /-- Top-degree membership $s \in H_N$. -/
  socleGen_mem_top : socleGen ∈ degSubmodule N
  /-- Connectedness $H_n \subseteq I(H)$ for $n > 0$. -/
  le_augIdeal_of_pos : ∀ {n : ℕ}, 0 < n → degSubmodule n ≤ hopfAugIdeal counit
  /-- Multiplicativity $H_i \cdot H_j \subseteq H_{i+j}$. -/
  mul_mem_deg : ∀ {i j : ℕ} {x y : H},
    x ∈ degSubmodule i → y ∈ degSubmodule j → x * y ∈ degSubmodule (i + j)
  /-- Degree preservation $\chi(H_n) \subseteq H_n$. -/
  antipode_mem_deg : ∀ {n : ℕ} {x : H}, x ∈ degSubmodule n → antipode x ∈ degSubmodule n
  /-- Vanishing $H_n = \perp$ for $n > N$. -/
  deg_eq_bot_of_gt : ∀ {n : ℕ}, N < n → degSubmodule n = ⊥
  /-- Pairing normalization $s^*(s) = 1$. -/
  socleDual_socleGen : socleDual socleGen = 1
  /-- Antipode invariance $\chi(s) = s$. -/
  antipode_socleGen : antipode socleGen = socleGen
  /-- Vanishing $s^*(x) = 0$ on $x \in H_n$ for $n \neq N$. -/
  socleDual_zero : ∀ {n : ℕ}, n ≠ N → ∀ {x : H}, x ∈ degSubmodule n → socleDual x = 0
  /-- Every nonzero left $H$-submodule $I \subseteq H$ contains $s$. -/
  mem_of_left_ideal :
    ∀ I : Submodule R H, (∀ a : H, ∀ x ∈ I, a * x ∈ I) → I ≠ ⊥ → socleGen ∈ I

/-- Axiomatic characterization of `AlgebraicTopology.IsConnectedHopfSocle`. -/
@[grind =] lemma isConnectedHopfSocle_iff (N : ℕ) (counit : H →ₐ[R] R)
    (degSubmodule : ℕ → Submodule R H)
    (antipode : H →ₗ[R] H) (socleGen : H) (socleDual : H →ₗ[R] R) :
    IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual ↔
      antipode 1 = 1 ∧ (∀ x y : H, antipode (x * y) = antipode y * antipode x) ∧
      (∀ x : H, antipode (antipode x) = x) ∧
      counit.toLinearMap.comp antipode = counit.toLinearMap ∧
      (1 : H) ∈ degSubmodule 0 ∧ socleGen ∈ degSubmodule N ∧
      (∀ n : ℕ, 0 < n → degSubmodule n ≤ hopfAugIdeal counit) ∧
      (∀ i j : ℕ, ∀ x ∈ degSubmodule i, ∀ y ∈ degSubmodule j, x * y ∈ degSubmodule (i + j)) ∧
      (∀ n : ℕ, ∀ x ∈ degSubmodule n, antipode x ∈ degSubmodule n) ∧
      (∀ n : ℕ, N < n → degSubmodule n = ⊥) ∧ socleDual socleGen = 1 ∧
      antipode socleGen = socleGen ∧
      (∀ n : ℕ, n ≠ N → ∀ x ∈ degSubmodule n, socleDual x = 0) ∧
      (∀ I : Submodule R H, (∀ a : H, ∀ x ∈ I, a * x ∈ I) → I ≠ ⊥ → socleGen ∈ I) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, fun _ ↦ h7, fun _ _ _ hx _ hy ↦ h8 hx hy, fun _ _ ↦ h9,
      fun _ ↦ h10, h11, h12, fun _ hn _ ↦ h13 hn, h14⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7 _, fun hx hy ↦ h8 _ _ _ hx _ hy, h9 _ _, h10 _,
      h11, h12, fun {_} hn {_} hx ↦ h13 _ hn _ hx, h14⟩

section WithConnectedHopfSocle

variable {N : ℕ} {counit : H →ₐ[R] R} {degSubmodule : ℕ → Submodule R H}
  {antipode : H →ₗ[R] H} {socleGen : H} {socleDual : H →ₗ[R] R}

/-- Every homogeneous element $x \in H_n$ in degree $n > N$ vanishes. -/
theorem eq_zero_of_mem_deg_of_gt
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    {n : ℕ} (hn : N < n) {x : H} (hx : x ∈ degSubmodule n) : x = 0 := by
  rwa [h.deg_eq_bot_of_gt hn, Submodule.mem_bot] at hx

/-- Products of homogeneous elements $x \in H_i$ and $y \in H_j$ with $i + j > N$ vanish. -/
theorem mul_eq_zero_of_mem_deg_of_add_gt
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    {i j : ℕ} (hij : N < i + j) {x y : H} (hx : x ∈ degSubmodule i) (hy : y ∈ degSubmodule j) :
    x * y = 0 :=
  eq_zero_of_mem_deg_of_gt h hij (h.mul_mem_deg hx hy)

/-- In positive top degree $N > 0$, the socle generator $s$ lies in `hopfAugIdeal counit`. -/
theorem socleGen_mem_augIdeal_of_pos
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (hN : 0 < N) :
    socleGen ∈ hopfAugIdeal counit :=
  h.le_augIdeal_of_pos hN h.socleGen_mem_top

/-- In positive top degree $N > 0$, $\epsilon(s) = 0$. -/
theorem counit_socleGen_of_pos
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (hN : 0 < N) :
    counit socleGen = 0 :=
  (mem_hopfAugIdeal_iff counit socleGen).mp (socleGen_mem_augIdeal_of_pos h hN)

/-- In positive top degree $N > 0$, $s^*(1) = 0$. -/
theorem socleDual_one_of_pos
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (hN : 0 < N) :
    socleDual 1 = 0 :=
  h.socleDual_zero hN.ne h.one_mem_deg_zero

/-- Over a nontrivial commutative semiring $R$, the augmentation ideal `hopfAugIdeal counit` is
nonzero whenever $N > 0$. -/
theorem augIdeal_ne_bot_of_pos [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (hN : 0 < N) :
    hopfAugIdeal counit ≠ ⊥ := fun hbot ↦ by
  have hmem := socleGen_mem_augIdeal_of_pos h hN
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (h.socleDual_socleGen.symm.trans (by rw [hmem, map_zero]))

end WithConnectedHopfSocle

/-- Margolis left-translation self-duality map $\theta(x) = s^* \leftharpoonup \chi(x)$, sending
$x \in H$ to $y \mapsto s^*(\chi(x) y)$. -/
def margolisTheta (antipode : H →ₗ[R] H) (socleDual : H →ₗ[R] R) : H →ₗ[R] Module.Dual R H where
  toFun x := Algebra.dualRightHit R H (MulOpposite.op (antipode x)) socleDual
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

/-- Pointwise pairing formula $\theta(x)(y) = s^*(\chi(x) y)$ for
`AlgebraicTopology.margolisTheta`. -/
@[simp, grind =]
lemma margolisTheta_apply (antipode : H →ₗ[R] H) (socleDual : H →ₗ[R] R) (x y : H) :
    margolisTheta antipode socleDual x y = socleDual (antipode x * y) :=
  Algebra.dualRightHit_apply_apply R H (antipode x) socleDual y

/-- Any $R$-linear map $\phi : H \to_R H^*$ intertwining left multiplication in $H$ with the
$\chi$-twisted right hit action satisfies $\phi(x) = \phi(1) \leftharpoonup \chi(x)$. -/
theorem eq_rightHit_apply_one (antipode : H →ₗ[R] H) (ϕ : H →ₗ[R] Module.Dual R H)
    (hϕ : ∀ a x : H, ϕ (a * x) = Algebra.dualRightHit R H (MulOpposite.op (antipode a)) (ϕ x))
    (x : H) :
    ϕ x = Algebra.dualRightHit R H (MulOpposite.op (antipode x)) (ϕ 1) := by
  conv_lhs => rw [← mul_one x]
  exact hϕ x 1

/-- Uniqueness of `AlgebraicTopology.margolisTheta`: any $R$-linear map $\phi : H \to_R H^*$
satisfying $\phi(a x) = \phi(x) \leftharpoonup \chi(a)$ and $\phi(1) = s^*$ equals
`margolisTheta antipode socleDual`. -/
theorem eq_margolisTheta_of_intertwine_of_apply_one (antipode : H →ₗ[R] H)
    (socleDual : H →ₗ[R] R) (ϕ : H →ₗ[R] Module.Dual R H)
    (hϕ : ∀ a x : H, ϕ (a * x) = Algebra.dualRightHit R H (MulOpposite.op (antipode a)) (ϕ x))
    (h1 : ϕ 1 = socleDual) :
    ϕ = margolisTheta antipode socleDual := by
  ext x y
  rw [eq_rightHit_apply_one antipode ϕ hϕ x, h1, Algebra.dualRightHit_apply_apply,
    margolisTheta_apply]

/-- Right-translation Margolis self-duality map $\theta_R(x) = x \rightharpoonup s^*$, sending
$x \in H$ to $y \mapsto s^*(y x)$. -/
def margolisThetaRight (socleDual : H →ₗ[R] R) : H →ₗ[R] Module.Dual R H where
  toFun x := Algebra.dualLeftHit R H x socleDual
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

/-- Pointwise pairing formula $\theta_R(x)(y) = s^*(y x)$ for
`AlgebraicTopology.margolisThetaRight`. -/
@[simp, grind =] lemma margolisThetaRight_apply (socleDual : H →ₗ[R] R) (x y : H) :
    margolisThetaRight socleDual x y = socleDual (y * x) :=
  Algebra.dualLeftHit_apply_apply R H x socleDual y

/-- At $1 \in H$, $\theta_R(1) = s^*$. -/
@[simp] theorem margolisThetaRight_one (socleDual : H →ₗ[R] R) :
    margolisThetaRight socleDual (1 : H) = socleDual := by ext y; simp

/-- Left $H$-module linearity of `AlgebraicTopology.margolisThetaRight` with respect to
`Algebra.dualLeftHit`: $\theta_R(a x) = a \rightharpoonup \theta_R(x)$. -/
theorem margolisThetaRight_smul (socleDual : H →ₗ[R] R) (a x : H) :
    margolisThetaRight socleDual (a * x) =
      Algebra.dualLeftHit R H a (margolisThetaRight socleDual x) := by ext y; simp [mul_assoc]

section ThetaProperties

variable {N : ℕ} {counit : H →ₐ[R] R} {degSubmodule : ℕ → Submodule R H}
  {antipode : H →ₗ[R] H} {socleGen : H} {socleDual : H →ₗ[R] R}

/-- At $1 \in H$, $\theta(1) = s^*$ under `IsConnectedHopfSocle`. -/
theorem margolisTheta_one
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) :
    margolisTheta antipode socleDual 1 = socleDual := by ext y; simp [h.antipode_one]

/-- Left $H$-module linearity of `AlgebraicTopology.margolisTheta`:
$\theta(a x) = \theta(x) \leftharpoonup \chi(a)$. -/
theorem margolisTheta_smul
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (a x : H) :
    margolisTheta antipode socleDual (a * x) =
      Algebra.dualRightHit R H (MulOpposite.op (antipode a))
        (margolisTheta antipode socleDual x) := by
  ext y; simp [h.antipode_mul, mul_assoc]

/-- Graded degree orthogonality $\theta(x)(y) = 0$ for $x \in H_i$, $y \in H_j$ with
$i + j \neq N$. -/
theorem margolisTheta_eq_zero_of_add_ne
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    {i j : ℕ} (hij : i + j ≠ N) {x y : H} (hx : x ∈ degSubmodule i) (hy : y ∈ degSubmodule j) :
    margolisTheta antipode socleDual x y = 0 :=
  (margolisTheta_apply antipode socleDual x y).trans
    (h.socleDual_zero hij (h.mul_mem_deg (h.antipode_mem_deg hx) hy))

/-- Over a nontrivial commutative semiring $R$, $\theta(s) \neq 0$. -/
theorem margolisTheta_socleGen_ne_zero [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) :
    margolisTheta antipode socleDual socleGen ≠ 0 := fun h0 ↦
  one_ne_zero (by
    rw [← h.socleDual_socleGen, ← h.antipode_socleGen, ← mul_one (antipode socleGen),
      ← margolisTheta_apply, h0, LinearMap.zero_apply] : (1 : R) = 0)

/-- Socle proof that $\ker(\theta) = \perp$ over any nontrivial commutative semiring $R$. -/
theorem ker_margolisTheta_eq_bot [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) :
    LinearMap.ker (margolisTheta antipode socleDual) = ⊥ := by
  by_contra hne
  exact margolisTheta_socleGen_ne_zero h (LinearMap.mem_ker.mp (h.mem_of_left_ideal
    (LinearMap.ker (margolisTheta antipode socleDual))
    (fun a _ hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; rw [margolisTheta_smul h a _, hx]; ext; simp) hne))

/-- Graded degree orthogonality $\theta_R(x)(y) = 0$ for $x \in H_i$, $y \in H_j$ with
$i + j \neq N$. -/
theorem margolisThetaRight_eq_zero_of_add_ne
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    {i j : ℕ} (hij : i + j ≠ N) {x y : H} (hx : x ∈ degSubmodule i) (hy : y ∈ degSubmodule j) :
    margolisThetaRight socleDual x y = 0 :=
  (margolisThetaRight_apply socleDual x y).trans
    (h.socleDual_zero (by omega : j + i ≠ N) (h.mul_mem_deg hy hx))

/-- Intertwining identity $\chi^*(\theta_R(x)) = \theta(x)$ whenever $s^* \circ \chi = s^*$. -/
theorem dualMap_margolisThetaRight
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    (hs : ∀ z : H, socleDual (antipode z) = socleDual z) (x : H) :
    antipode.dualMap (margolisThetaRight socleDual x) = margolisTheta antipode socleDual x := by
  ext y
  simp only [LinearMap.dualMap_apply, margolisThetaRight_apply, margolisTheta_apply]
  rw [← hs (antipode x * y), h.antipode_mul (antipode x) y, h.antipode_antipode x]

end ThetaProperties

end ConnectedHopfAlgebraSelfDuality

section ConnectedHopfSocleRing

variable {R H : Type*} [CommRing R] [Ring H] [Algebra R H]

section WithSocle

variable {N : ℕ} {counit : H →ₐ[R] R} {degSubmodule : ℕ → Submodule R H}
  {antipode : H →ₗ[R] H} {socleGen : H} {socleDual : H →ₗ[R] R}

/-- Injectivity of `AlgebraicTopology.margolisTheta` over any nontrivial commutative ring $R$. -/
theorem margolisTheta_injective [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) :
    Function.Injective (margolisTheta antipode socleDual) :=
  LinearMap.ker_eq_bot.mp (ker_margolisTheta_eq_bot h)

/-- Left nondegeneracy of the top-socle multiplication pairing: if $s^*(x y) = 0$ for all
$y \in H$, then $x = 0$. -/
theorem eq_zero_of_forall_socleDual_mul_eq_zero [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    {x : H} (hx : ∀ y : H, socleDual (x * y) = 0) : x = 0 := by
  have hθ : margolisTheta antipode socleDual (antipode x) = 0 := by
    ext y; rw [margolisTheta_apply, h.antipode_antipode, hx y, LinearMap.zero_apply]
  rw [← h.antipode_antipode x,
    (margolisTheta_injective h (by rw [hθ, map_zero]) : antipode x = 0), map_zero]

/-- Characterization of $x = 0$ via the top-socle multiplication pairing:
$(\forall y \in H,\; s^*(x y) = 0) \iff x = 0$. -/
theorem forall_socleDual_mul_eq_zero_iff [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (x : H) :
    (∀ y : H, socleDual (x * y) = 0) ↔ x = 0 :=
  ⟨eq_zero_of_forall_socleDual_mul_eq_zero h, fun hx y ↦ by rw [hx, zero_mul, map_zero]⟩

/-- Injectivity of `AlgebraicTopology.margolisThetaRight` over a nontrivial commutative ring $R$
whenever $s^* \circ \chi = s^*$. -/
theorem margolisThetaRight_injective [Nontrivial R]
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    (hs : ∀ z : H, socleDual (antipode z) = socleDual z) :
    Function.Injective (margolisThetaRight socleDual) :=
  fun x₁ x₂ hx ↦ margolisTheta_injective h
    (by rw [← dualMap_margolisThetaRight h hs x₁, ← dualMap_margolisThetaRight h hs x₂, hx])

end WithSocle

/-- Dual basis characterization for $\theta(b_i) = b_k^*$ on a finite $R$-basis $b$ of $H$. -/
theorem margolisTheta_basis_eq_dualBasis_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (antipode : H →ₗ[R] H) (socleDual : H →ₗ[R] R) (b : Module.Basis ι R H) (i k : ι) :
    margolisTheta antipode socleDual (b i) = b.dualBasis k ↔
      ∀ j : ι, socleDual (antipode (b i) * b j) = if j = k then 1 else 0 :=
  ⟨fun h j ↦ by
    have hj := LinearMap.congr_fun h (b j); rwa [margolisTheta_apply, b.dualBasis_apply_self] at hj,
   fun h ↦ b.ext fun j ↦ by rw [margolisTheta_apply, b.dualBasis_apply_self, h j]⟩

/-- Permuted dual basis characterization for $\theta(b_i) = b_{\tau(i)}^*$ along a map
$\tau : \iota \to \iota$. -/
theorem margolisTheta_basis_eq_dualBasis_perm_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (antipode : H →ₗ[R] H) (socleDual : H →ₗ[R] R) (b : Module.Basis ι R H) (τ : ι → ι) :
    (∀ i : ι, margolisTheta antipode socleDual (b i) = b.dualBasis (τ i)) ↔
      ∀ i j : ι, socleDual (antipode (b i) * b j) = if j = τ i then 1 else 0 := by
  simp only [margolisTheta_basis_eq_dualBasis_iff antipode socleDual b]

end ConnectedHopfSocleRing

section ConnectedHopfSocleField

variable {K H : Type*} [Field K] [Ring H] [Algebra K H] [FiniteDimensional K H]
  {N : ℕ} {counit : H →ₐ[K] K} {degSubmodule : ℕ → Submodule K H}
  {antipode : H →ₗ[K] H} {socleGen : H} {socleDual : H →ₗ[K] K}

/-- Margolis self-duality $K$-linear isomorphism $\theta : H \simeq_K \mathrm{Hom}_K(H, K)$ for a
finite-dimensional connected graded Hopf algebra $H$ over $K$ with one-dimensional top socle. -/
noncomputable def margolisThetaLinearEquiv
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) :
    H ≃ₗ[K] Module.Dual K H :=
  LinearEquiv.ofBijective (margolisTheta antipode socleDual) ⟨margolisTheta_injective h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := H)).symm).mp (margolisTheta_injective h)⟩

/-- Forward application of `AlgebraicTopology.margolisThetaLinearEquiv` agrees with
`AlgebraicTopology.margolisTheta`. -/
@[simp, grind =] lemma margolisThetaLinearEquiv_apply
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) (x : H) :
    margolisThetaLinearEquiv h x = margolisTheta antipode socleDual x := rfl

/-- Right-translation Margolis self-duality $K$-linear isomorphism
$\theta_R : H \simeq_K \mathrm{Hom}_K(H, K)$ whenever $s^* \circ \chi = s^*$. -/
noncomputable def margolisThetaRightLinearEquiv
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    (hs : ∀ z : H, socleDual (antipode z) = socleDual z) :
    H ≃ₗ[K] Module.Dual K H :=
  LinearEquiv.ofBijective (margolisThetaRight socleDual) ⟨margolisThetaRight_injective h hs,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := H)).symm).mp (margolisThetaRight_injective h hs)⟩

/-- Forward application of `AlgebraicTopology.margolisThetaRightLinearEquiv` agrees with
`AlgebraicTopology.margolisThetaRight`. -/
@[simp, grind =] lemma margolisThetaRightLinearEquiv_apply
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    (hs : ∀ z : H, socleDual (antipode z) = socleDual z) (x : H) :
    margolisThetaRightLinearEquiv h hs x = margolisThetaRight socleDual x := rfl

/-- Explicit inverse formula $\theta_R^{-1}(f) = \theta^{-1}(\chi^*(f))$ relating
`AlgebraicTopology.margolisThetaRightLinearEquiv` and
`AlgebraicTopology.margolisThetaLinearEquiv`. -/
@[simp] theorem margolisThetaRightLinearEquiv_symm_apply
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual)
    (hs : ∀ z : H, socleDual (antipode z) = socleDual z) (f : Module.Dual K H) :
    (margolisThetaRightLinearEquiv h hs).symm f =
      (margolisThetaLinearEquiv h).symm (antipode.dualMap f) :=
  (margolisThetaLinearEquiv h).injective (by
    rw [LinearEquiv.apply_symm_apply, margolisThetaLinearEquiv_apply,
      ← dualMap_margolisThetaRight h hs ((margolisThetaRightLinearEquiv h hs).symm f)]
    exact congrArg antipode.dualMap ((margolisThetaRightLinearEquiv h hs).apply_symm_apply f))

/-- For a finite-dimensional connected graded Hopf algebra $H$ over a field $K$ satisfying
`AlgebraicTopology.IsConnectedHopfSocle`, the top-socle functional `socleDual` is a Frobenius
functional (`LinearMap.IsFrobeniusFunctional`). -/
theorem IsConnectedHopfSocle.isFrobeniusFunctional_socleDual
    (h : IsConnectedHopfSocle N counit degSubmodule antipode socleGen socleDual) :
    socleDual.IsFrobeniusFunctional :=
  LinearMap.IsFrobeniusFunctional.of_left fun _ hx ↦
    eq_zero_of_forall_socleDual_mul_eq_zero h hx

end ConnectedHopfSocleField

section ConnectedHopfSocleHopfAlgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- Specialization of `AlgebraicTopology.IsConnectedHopfSocle` to a Mathlib `HopfAlgebra` $H$ over
$R$ using `Bialgebra.counitAlgHom R H` and `HopfAlgebra.antipode R`, discharging $\chi(1) = 1$ and
$\epsilon \circ \chi = \epsilon$ automatically. -/
theorem isConnectedHopfSocle_of_hopfAlgebra_iff (N : ℕ) (degSubmodule : ℕ → Submodule R H)
    (socleGen : H) (socleDual : H →ₗ[R] R) :
    IsConnectedHopfSocle N (Bialgebra.counitAlgHom R H) degSubmodule (HopfAlgebra.antipode R)
      socleGen socleDual ↔
      (∀ x y : H, HopfAlgebra.antipode R (x * y) =
        HopfAlgebra.antipode R y * HopfAlgebra.antipode R x) ∧
      (∀ x : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R x) = x) ∧
      (1 : H) ∈ degSubmodule 0 ∧ socleGen ∈ degSubmodule N ∧
      (∀ n : ℕ, 0 < n → degSubmodule n ≤ hopfAugIdeal (Bialgebra.counitAlgHom R H)) ∧
      (∀ i j : ℕ, ∀ x ∈ degSubmodule i, ∀ y ∈ degSubmodule j, x * y ∈ degSubmodule (i + j)) ∧
      (∀ n : ℕ, ∀ x ∈ degSubmodule n, HopfAlgebra.antipode R x ∈ degSubmodule n) ∧
      (∀ n : ℕ, N < n → degSubmodule n = ⊥) ∧ socleDual socleGen = 1 ∧
      HopfAlgebra.antipode R socleGen = socleGen ∧
      (∀ n : ℕ, n ≠ N → ∀ x ∈ degSubmodule n, socleDual x = 0) ∧
      (∀ I : Submodule R H, (∀ a : H, ∀ x ∈ I, a * x ∈ I) → I ≠ ⊥ → socleGen ∈ I) := by
  have hcounit :
      (Bialgebra.counitAlgHom R H).toLinearMap.comp (HopfAlgebra.antipode R) =
        (Bialgebra.counitAlgHom R H).toLinearMap :=
    HopfAlgebra.counit_comp_antipode
  simp only [isConnectedHopfSocle_iff, HopfAlgebra.antipode_one, hcounit, true_and]

end ConnectedHopfSocleHopfAlgebra

/-! ### Part 4: Exterior Hopf Algebra Model $E(1) = R[\varepsilon]/(\varepsilon^2)$ -/

section ExteriorHopfSocle

open TrivSqZeroExt

/-- Homogeneous degree-$n$ $R$-submodules for the exterior model
$E(1) = R[\varepsilon]/(\varepsilon^2)$ (`DualNumber R`), placing scalars in degree $0$,
$R \cdot \varepsilon$ in degree $1$, and $0$ in degrees $n \ge 2$. -/
def exteriorDegSubmodule (R : Type*) [CommRing R] : ℕ → Submodule R (DualNumber R)
  | 0 => LinearMap.range (Algebra.linearMap R (DualNumber R))
  | 1 => Submodule.span R {DualNumber.eps}
  | _ + 2 => ⊥

/-- Over any nontrivial commutative ring $R$, the augmentation ideal of
`TrivSqZeroExt.fstHom R R R` on `DualNumber R` is nonzero. -/
theorem exteriorHopfAugIdeal_ne_bot (R : Type*) [CommRing R] [Nontrivial R] :
    hopfAugIdeal (TrivSqZeroExt.fstHom R R R : DualNumber R →ₐ[R] R) ≠ ⊥ := fun h ↦ by
  have heps : (DualNumber.eps : DualNumber R) ∈
      hopfAugIdeal (TrivSqZeroExt.fstHom R R R : DualNumber R →ₐ[R] R) := rfl
  rw [h, Submodule.mem_bot] at heps
  exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd heps : (1 : R) = 0)

/-- Graded multiplicativity $H_i \cdot H_j \subseteq H_{i+j}$ of
`AlgebraicTopology.exteriorDegSubmodule` on `DualNumber R`. -/
theorem mul_mem_exteriorDegSubmodule (R : Type*) [CommRing R] {i j : ℕ} {x y : DualNumber R}
    (hx : x ∈ exteriorDegSubmodule R i) (hy : y ∈ exteriorDegSubmodule R j) :
    x * y ∈ exteriorDegSubmodule R (i + j) := by
  match i, j with
  | 0, 0 => rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
  | 0, 1 =>
    rcases hx with ⟨a, rfl⟩; dsimp [exteriorDegSubmodule] at hy ⊢
    rw [Submodule.mem_span_singleton] at hy ⊢; rcases hy with ⟨b, rfl⟩
    exact ⟨a * b, by ext <;> simp [Algebra.algebraMap_eq_smul_one, mul_comm]⟩
  | 1, 0 =>
    rcases hy with ⟨b, rfl⟩; dsimp [exteriorDegSubmodule] at hx ⊢
    rw [Submodule.mem_span_singleton] at hx ⊢; rcases hx with ⟨a, rfl⟩
    exact ⟨a * b, by ext <;> simp [Algebra.algebraMap_eq_smul_one, mul_comm]⟩
  | 1, 1 =>
    dsimp [exteriorDegSubmodule] at hx hy ⊢; rw [Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; rw [Submodule.mem_bot]; ext <;> simp
  | _ + 2, _ => dsimp [exteriorDegSubmodule] at hx ⊢; rw [Submodule.mem_bot] at hx; simp [hx]
  | 0, _ + 2 | 1, _ + 2 =>
    dsimp [exteriorDegSubmodule] at hy ⊢; rw [Submodule.mem_bot] at hy; simp [hy]

/-- Over any field $K$, the exterior algebra $E(1) = K[\varepsilon]/(\varepsilon^2)$
(`DualNumber K`) in top degree $N = 1$ with counit `TrivSqZeroExt.fstHom K K K`, identity antipode,
socle generator $\varepsilon$, and dual functional `TrivSqZeroExt.sndHom K K` satisfies
`AlgebraicTopology.IsConnectedHopfSocle`. -/
theorem isConnectedHopfSocle_dualNumber (K : Type*) [Field K] :
    IsConnectedHopfSocle 1 (TrivSqZeroExt.fstHom K K K : DualNumber K →ₐ[K] K)
      (exteriorDegSubmodule K) LinearMap.id DualNumber.eps
      (TrivSqZeroExt.sndHom K K : DualNumber K →ₗ[K] K) where
  antipode_one := rfl
  antipode_mul x y := mul_comm x y
  antipode_antipode _ := rfl
  counit_comp_antipode := rfl
  one_mem_deg_zero := ⟨1, rfl⟩
  socleGen_mem_top := Submodule.mem_span_singleton_self DualNumber.eps
  le_augIdeal_of_pos {n} _ x hx := by
    match n with
    | 1 =>
      dsimp [exteriorDegSubmodule] at hx; rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      exact Submodule.smul_mem _ c
        (rfl : (DualNumber.eps : DualNumber K) ∈
          hopfAugIdeal (TrivSqZeroExt.fstHom K K K : DualNumber K →ₐ[K] K))
    | _ + 2 => dsimp [exteriorDegSubmodule] at hx; simp_all
  mul_mem_deg hx hy := mul_mem_exteriorDegSubmodule K hx hy
  antipode_mem_deg hx := hx
  deg_eq_bot_of_gt {n} hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
    rw [add_comm 2 m]; rfl
  socleDual_socleGen := rfl
  antipode_socleGen := rfl
  socleDual_zero {n} hn {x} hx := by
    match n with
    | 0 => rcases hx with ⟨a, rfl⟩; rfl
    | 1 => exact absurd rfl hn
    | _ + 2 => dsimp [exteriorDegSubmodule] at hx; simp_all
  mem_of_left_ideal I hI hne := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_cases hfst : x.fst = 0
    · have hsnd : x.snd ≠ 0 := fun hsnd ↦ hx0 (TrivSqZeroExt.ext hfst hsnd)
      have hmul : (inl x.snd⁻¹ : DualNumber K) * x = DualNumber.eps := by
        ext <;> simp [hfst, inv_mul_cancel₀ hsnd]
      exact hmul ▸ hI (inl x.snd⁻¹) x hxI
    · have hmul : (inr x.fst⁻¹ : DualNumber K) * x = DualNumber.eps := by
        ext <;> simp [inv_mul_cancel₀ hfst]
      exact hmul ▸ hI (inr x.fst⁻¹) x hxI

/-- Replacing the antipode on `DualNumber R` over a nontrivial commutative ring $R$ by the zero
endomorphism violates $\chi(1) = 1$ and hence fails `AlgebraicTopology.IsConnectedHopfSocle`. -/
theorem not_isConnectedHopfSocle_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsConnectedHopfSocle 1 (TrivSqZeroExt.fstHom R R R : DualNumber R →ₐ[R] R)
      (exteriorDegSubmodule R) 0 0 0 :=
  fun h ↦ zero_ne_one (h.antipode_one : (0 : DualNumber R) = 1)

/-- Non-vacuity witness for `AlgebraicTopology.IsConnectedHopfSocle` on `DualNumber (ZMod 2)`. -/
theorem exists_isConnectedHopfSocle :
    ∃ (counit : DualNumber (ZMod 2) →ₐ[ZMod 2] ZMod 2) (degSub : ℕ → Submodule (ZMod 2) _)
      (χ : Module.End (ZMod 2) _) (s : DualNumber (ZMod 2)) (sDual : Module.Dual (ZMod 2) _),
      IsConnectedHopfSocle 1 counit degSub χ s sDual := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨TrivSqZeroExt.fstHom _ _ _, exteriorDegSubmodule (ZMod 2), LinearMap.id, DualNumber.eps,
    TrivSqZeroExt.sndHom _ _, isConnectedHopfSocle_dualNumber (ZMod 2)⟩

/-- Non-tautology witness for `AlgebraicTopology.IsConnectedHopfSocle` on `DualNumber (ZMod 2)`. -/
theorem exists_not_isConnectedHopfSocle :
    ∃ (counit : DualNumber (ZMod 2) →ₐ[ZMod 2] ZMod 2) (degSub : ℕ → Submodule (ZMod 2) _)
      (χ : Module.End (ZMod 2) _) (s : DualNumber (ZMod 2)) (sDual : Module.Dual (ZMod 2) _),
      ¬ IsConnectedHopfSocle 1 counit degSub χ s sDual :=
  ⟨TrivSqZeroExt.fstHom _ _ _, exteriorDegSubmodule (ZMod 2), 0, 0, 0,
    not_isConnectedHopfSocle_zero (ZMod 2)⟩

end ExteriorHopfSocle

end AlgebraicTopology
