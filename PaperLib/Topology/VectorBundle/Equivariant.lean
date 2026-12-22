module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.FiberBundle.Constructions

/-!
# Equivariant Fiber Families and Equivariant Topological Bundle Actions

This module develops two complementary layers of $\Gamma$-equivariant vector-bundle theory:

1. **Equivariant submodule fiber families**: Given a group $\Gamma$ acting on a base type $B$ and
   distributively on an ambient $R$-module $H$, a family $V : B \to \mathrm{Submodule}_R(H)$ is
   $\Gamma$-equivariant (`Bundle.IsEquivariantFiberFamily`) if $\gamma \cdot V_x \subseteq
   V_{\gamma \cdot x}$ for all $\gamma \in \Gamma$ and $x \in B$. We establish complete lattice
   closure ($\bot$, $\top$, binary and indexed intersections and sums) and equivariant pullback,
   induced stabilizer actions, exact submodule transport $\gamma \cdot V_x = V_{\gamma \cdot x}$,
   functorial $R$-linear fiber equivalences (`fiberEquiv`), orbit invariance of cardinal and finite
   ranks, restricted stabilizer endomorphisms (`fiberEnd`), and $\Gamma$-conjugation invariance of
   traces and generalized $\mu$-eigenspaces, together with positive and negative witnesses on
   $\mathbb{Q} \times \mathbb{Q}$ under $\mathrm{GL}_2(\mathbb{Q})$.
2. **Equivariant topological bundle actions**: For a family of topological $\mathbb{K}$-modules
   $E : B \to \mathrm{Type}^*$ with model fiber $F$, `Bundle.EquivariantBundleAction` bundles
   fiberwise continuous $\mathbb{K}$-linear equivalences $E_x \simeq_L E_{\gamma \cdot x}$ inducing
   continuous group-action maps on `Bundle.TotalSpace F E`. We construct total-space homeomorphisms
   (`totalSpaceHomeomorph`), the left $\Gamma$-action on the total space (`toMulActionTotalSpace`),
   stabilizer automorphisms (`stabilizerCLE`), the translated action on global sections
   (`smulSection`) preserving section continuity, the $\mathbb{K}$-submodule of $\Gamma$-equivariant
   sections (`IsEquivariantSection`, `equivariantSectionSubmodule`) closed under $\Gamma$-invariant
   scalar functions, and the canonical diagonal action on `Bundle.Trivial B F` (`trivial`) with
   nontrivial positive and negative continuous section witnesses on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `Bundle.IsEquivariantFiberFamily`, `Bundle.isEquivariantFiberFamily_bot`,
  `Bundle.isEquivariantFiberFamily_top`, `Bundle.smul_conj_eq`
- `Bundle.IsEquivariantFiberFamily.inf`, `Bundle.IsEquivariantFiberFamily.sup`,
  `Bundle.IsEquivariantFiberFamily.iInf`, `Bundle.IsEquivariantFiberFamily.iSup`,
  `Bundle.IsEquivariantFiberFamily.comp_mulActionHom`
- `Bundle.IsEquivariantFiberFamily.stabilizerDistribMulAction`,
  `Bundle.IsEquivariantFiberFamily.stabilizerSMulCommClass`,
  `Bundle.IsEquivariantFiberFamily.map_toLinearMap_eq`,
  `Bundle.IsEquivariantFiberFamily.fiberEquiv`,
  `Bundle.IsEquivariantFiberFamily.rank_fiber_eq_of_orbit`,
  `Bundle.IsEquivariantFiberFamily.finrank_fiber_eq_of_orbit`
- `Bundle.IsEquivariantFiberFamily.fiberEnd`,
  `Bundle.IsEquivariantFiberFamily.fiberEquiv_conj_fiberEnd`,
  `Bundle.IsEquivariantFiberFamily.trace_fiberEnd_conj`,
  `Bundle.IsEquivariantFiberFamily.genEigenspaceFiberEndConjEquiv`,
  `Bundle.IsEquivariantFiberFamily.eigenspaceFiberEndConjEquiv`,
  `Bundle.IsEquivariantFiberFamily.rank_genEigenspace_fiberEnd_conj`,
  `Bundle.IsEquivariantFiberFamily.finrank_genEigenspace_fiberEnd_conj`,
  `Bundle.IsEquivariantFiberFamily.rank_eigenspace_fiberEnd_conj`,
  `Bundle.IsEquivariantFiberFamily.finrank_eigenspace_fiberEnd_conj`
- `Bundle.isEquivariantFiberFamily_span_singleton`,
  `Bundle.isEquivariantFiberFamily_span_singleton_rat_prod`,
  `Bundle.not_isEquivariantFiberFamily_const_ker_snd_rat_prod`
- `Bundle.EquivariantBundleAction`, `Bundle.EquivariantBundleAction.totalSpaceHomeomorph`,
  `Bundle.EquivariantBundleAction.toMulActionTotalSpace`,
  `Bundle.EquivariantBundleAction.stabilizerCLE`, `Bundle.EquivariantBundleAction.smulSection`,
  `Bundle.EquivariantBundleAction.IsEquivariantSection`,
  `Bundle.EquivariantBundleAction.equivariantSectionSubmodule`,
  `Bundle.EquivariantBundleAction.trivial`
-/

@[expose] public section

namespace Bundle

section ConjugationFixedPoint

variable {Γ B : Type*} [Group Γ] [MulAction Γ B]

/-- If $\tau \in \Gamma$ fixes $x \in B$, then the conjugate $\gamma \tau \gamma^{-1}$ fixes
$\gamma \cdot x$. -/
lemma smul_conj_eq {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) :
    (γ * τ * γ⁻¹) • (γ • x) = γ • x := by
  rw [mul_smul, mul_smul, inv_smul_smul, hx]

end ConjugationFixedPoint

section EquivariantFiberFamilySemiring

variable (Γ : Type*) [Group Γ] {R B H : Type*} [Semiring R] [MulAction Γ B]
  [AddCommMonoid H] [Module R H] [DistribMulAction Γ H]

/-- A family of $R$-submodules $V : B \to \mathrm{Submodule}_R(H)$ over a $\Gamma$-set $B$ is
$\Gamma$-equivariant if $\gamma \cdot v \in V_{\gamma \cdot x}$ for all $\gamma \in \Gamma$,
$x \in B$, and $v \in V_x$. -/
def IsEquivariantFiberFamily (V : B → Submodule R H) : Prop :=
  ∀ (γ : Γ) (x : B) {v : H}, v ∈ V x → γ • v ∈ V (γ • x)

variable {Γ}

/-- Characterization of `IsEquivariantFiberFamily Γ V` by elementwise transport
$\gamma \cdot v \in V_{\gamma \cdot x}$. -/
@[simp, grind =]
lemma isEquivariantFiberFamily_iff {V : B → Submodule R H} :
    IsEquivariantFiberFamily Γ V ↔ ∀ (γ : Γ) (x : B) {v : H}, v ∈ V x → γ • v ∈ V (γ • x) :=
  Iff.rfl

/-- The constant zero submodule family $x \mapsto \bot$ is $\Gamma$-equivariant. -/
theorem isEquivariantFiberFamily_bot :
    IsEquivariantFiberFamily Γ (Function.const B (⊥ : Submodule R H)) := by
  intro γ _ v hv; simp only [Function.const_apply, Submodule.mem_bot] at hv ⊢; rw [hv, smul_zero]

/-- The constant full submodule family $x \mapsto \top$ is $\Gamma$-equivariant. -/
theorem isEquivariantFiberFamily_top :
    IsEquivariantFiberFamily Γ (Function.const B (⊤ : Submodule R H)) :=
  fun _ _ _ _ ↦ Submodule.mem_top

namespace IsEquivariantFiberFamily

/-- Pointwise intersection of $\Gamma$-equivariant submodule families is $\Gamma$-equivariant. -/
theorem inf {V₁ V₂ : B → Submodule R H}
    (hV₁ : IsEquivariantFiberFamily Γ V₁) (hV₂ : IsEquivariantFiberFamily Γ V₂) :
    IsEquivariantFiberFamily Γ (fun x ↦ V₁ x ⊓ V₂ x) :=
  fun γ x _ hv ↦ ⟨hV₁ γ x hv.1, hV₂ γ x hv.2⟩

/-- Pointwise sum of $\Gamma$-equivariant submodule families is $\Gamma$-equivariant. -/
theorem sup {V₁ V₂ : B → Submodule R H}
    (hV₁ : IsEquivariantFiberFamily Γ V₁) (hV₂ : IsEquivariantFiberFamily Γ V₂) :
    IsEquivariantFiberFamily Γ (fun x ↦ V₁ x ⊔ V₂ x) := by
  intro γ x v hv
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
  rw [smul_add]; exact Submodule.add_mem_sup (hV₁ γ x hu) (hV₂ γ x hw)

/-- Pointwise arbitrary intersection of $\Gamma$-equivariant submodule families is
$\Gamma$-equivariant. -/
theorem iInf {ι : Sort*} {V : ι → B → Submodule R H}
    (hV : ∀ i, IsEquivariantFiberFamily Γ (V i)) :
    IsEquivariantFiberFamily Γ (fun x ↦ ⨅ i, V i x) := by
  intro γ x v hv; rw [Submodule.mem_iInf] at hv ⊢; exact fun i ↦ hV i γ x (hv i)

/-- Pointwise arbitrary sum of $\Gamma$-equivariant submodule families is $\Gamma$-equivariant. -/
theorem iSup {ι : Sort*} {V : ι → B → Submodule R H}
    (hV : ∀ i, IsEquivariantFiberFamily Γ (V i)) :
    IsEquivariantFiberFamily Γ (fun x ↦ ⨆ i, V i x) := by
  intro γ x v hv
  refine Submodule.iSup_induction (fun i ↦ V i x) (motive := fun u ↦ γ • u ∈ ⨆ i, V i (γ • x)) hv
    (fun i u hu ↦ Submodule.mem_iSup_of_mem i (hV i γ x hu)) ?_ ?_
  · rw [smul_zero]; exact Submodule.zero_mem _
  · intro u₁ u₂ ih₁ ih₂; rw [smul_add]; exact Submodule.add_mem _ ih₁ ih₂

/-- Pulling back a $\Gamma$-equivariant submodule family along a $\Gamma$-equivariant map
$f : B' \to_{[\Gamma]} B$ yields a $\Gamma$-equivariant family on $B'$. -/
theorem comp_mulActionHom {B' : Type*} [MulAction Γ B'] {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) (f : B' →[Γ] B) :
    IsEquivariantFiberFamily Γ (fun x' ↦ V (f x')) :=
  fun γ x' _ hv ↦ by simpa only [map_smul] using hV γ (f x') hv

/-- If $V$ is $\Gamma$-equivariant and $\gamma \cdot x = x$, then $V_x$ is $\gamma$-invariant. -/
lemma smul_mem_of_smul_eq {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {γ : Γ} {x : B} (hx : γ • x = x) {v : H} (hv : v ∈ V x) : γ • v ∈ V x := by
  simpa only [hx] using hV γ x hv

/-- If $V$ is $\Gamma$-equivariant and $w \in V_{\gamma \cdot x}$, then
$\gamma^{-1} \cdot w \in V_x$. -/
lemma inv_smul_mem_of_mem {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) {w : H} (hw : w ∈ V (γ • x)) : γ⁻¹ • w ∈ V x :=
  inv_smul_smul γ x ▸ hV γ⁻¹ (γ • x) hw

/-- Induced distributive action of the stabilizer subgroup $\mathrm{Stab}_\Gamma(x)$ on $V_x$. -/
@[instance_reducible]
def stabilizerDistribMulAction {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (x : B) : DistribMulAction (MulAction.stabilizer Γ x) (V x) where
  smul g v := ⟨(g : Γ) • (v : H), hV.smul_mem_of_smul_eq g.property v.property⟩
  one_smul v := Subtype.ext (one_smul Γ (v : H))
  mul_smul g₁ g₂ v := Subtype.ext (mul_smul (g₁ : Γ) (g₂ : Γ) (v : H))
  smul_zero g := Subtype.ext (smul_zero (g : Γ))
  smul_add g v₁ v₂ := Subtype.ext (smul_add (g : Γ) (v₁ : H) (v₂ : H))

/-- The induced stabilizer action of $\mathrm{Stab}_\Gamma(x)$ on $V_x$ coerces to the ambient
$\Gamma$-action on $H$. -/
@[simp, grind =]
lemma coe_stabilizer_smul {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (x : B) (g : MulAction.stabilizer Γ x) (v : V x) :
    ((@SMul.smul _ _ (hV.stabilizerDistribMulAction x).toSMul g v : V x) : H) =
      (g : Γ) • (v : H) := rfl

variable [SMulCommClass Γ R H]

/-- The induced action of $\mathrm{Stab}_\Gamma(x)$ on $V_x$ commutes with scalars in $R$. -/
lemma stabilizerSMulCommClass {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (x : B) : @SMulCommClass (MulAction.stabilizer Γ x) R (V x)
      (hV.stabilizerDistribMulAction x).toSMul _ :=
  @SMulCommClass.mk (MulAction.stabilizer Γ x) R (V x) (hV.stabilizerDistribMulAction x).toSMul _
    (fun g c v ↦ Subtype.ext (smul_comm (g : Γ) c (v : H)))

/-- For a $\Gamma$-equivariant family $V$, the submodule image of $V_x$ under $\gamma \in \Gamma$
equals $V_{\gamma \cdot x}$. -/
theorem map_toLinearMap_eq {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) :
    (V x).map (DistribSMul.toLinearMap R H γ) = V (γ • x) := by
  ext w
  simp only [Submodule.mem_map, DistribSMul.toLinearMap_apply]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hV γ x hv,
    fun hw ↦ ⟨γ⁻¹ • w, hV.inv_smul_mem_of_mem γ x hw, smul_inv_smul γ w⟩⟩

/-- Canonical $R$-linear fiber transport equivalence $V_x \simeq_R V_{\gamma \cdot x}$ induced by
the action of $\gamma \in \Gamma$. -/
def fiberEquiv {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V) (γ : Γ) (x : B) :
    V x ≃ₗ[R] V (γ • x) where
  toFun v := ⟨γ • (v : H), hV γ x v.property⟩
  map_add' v₁ v₂ := Subtype.ext (smul_add γ (v₁ : H) (v₂ : H))
  map_smul' c v := Subtype.ext (smul_comm γ c (v : H))
  invFun w := ⟨γ⁻¹ • (w : H), hV.inv_smul_mem_of_mem γ x w.property⟩
  left_inv v := Subtype.ext (inv_smul_smul γ (v : H))
  right_inv w := Subtype.ext (smul_inv_smul γ (w : H))

/-- Definitional formula for the $R$-linear fiber transport equivalence `fiberEquiv`. -/
lemma fiberEquiv_def {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) (v : V x) :
    hV.fiberEquiv γ x v = ⟨γ • (v : H), hV γ x v.property⟩ := rfl

/-- Applying `fiberEquiv γ x` coerces to the ambient action $\gamma \cdot v$ in $H$. -/
@[simp, grind =]
lemma coe_fiberEquiv_apply {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) (v : V x) :
    (hV.fiberEquiv γ x v : H) = γ • (v : H) := rfl

/-- Applying `(fiberEquiv γ x).symm` coerces to the ambient inverse action $\gamma^{-1} \cdot w$
in $H$. -/
@[simp, grind =]
lemma coe_fiberEquiv_symm_apply {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) (w : V (γ • x)) :
    ((hV.fiberEquiv γ x).symm w : H) = γ⁻¹ • (w : H) := rfl

/-- At $1 \in \Gamma$, `fiberEquiv` acts as the identity on underlying ambient vectors. -/
theorem fiberEquiv_one {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V) (x : B)
    (v : V x) : (hV.fiberEquiv (1 : Γ) x v : H) = v :=
  one_smul Γ (v : H)

/-- Functoriality on ambient vectors: `fiberEquiv` for $\gamma_1 \gamma_2$ composes `fiberEquiv`
for $\gamma_2$ followed by `fiberEquiv` for $\gamma_1$. -/
theorem fiberEquiv_mul {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ₁ γ₂ : Γ) (x : B) (v : V x) :
    (hV.fiberEquiv (γ₁ * γ₂) x v : H) = hV.fiberEquiv γ₁ (γ₂ • x) (hV.fiberEquiv γ₂ x v) :=
  mul_smul γ₁ γ₂ (v : H)

/-- Cardinal module ranks of fibers are invariant along $\Gamma$-orbits. -/
theorem rank_fiber_eq_of_orbit {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) : Module.rank R (V (γ • x)) = Module.rank R (V x) :=
  (hV.fiberEquiv γ x).symm.rank_eq

/-- Finite module ranks of fibers are invariant along $\Gamma$-orbits. -/
theorem finrank_fiber_eq_of_orbit {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    (γ : Γ) (x : B) : Module.finrank R (V (γ • x)) = Module.finrank R (V x) :=
  (hV.fiberEquiv γ x).symm.finrank_eq

/-- Restricted $R$-linear endomorphism $\tau|_{V_x} : V_x \to_R V_x$ for $\tau \in \Gamma$ fixing
$x \in B$. -/
def fiberEnd {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) : V x →ₗ[R] V x :=
  (DistribSMul.toLinearMap R H τ).restrict (fun _ hv ↦ hV.smul_mem_of_smul_eq hx hv)

/-- Definitional formula for the restricted fiber endomorphism `fiberEnd` on $V_x$. -/
lemma fiberEnd_def {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (v : V x) :
    hV.fiberEnd hx v = ⟨τ • (v : H), hV.smul_mem_of_smul_eq hx v.property⟩ := rfl

/-- Applying `fiberEnd hx` to $v \in V_x$ coerces to $\tau \cdot v$ in $H$. -/
@[simp, grind =]
lemma coe_fiberEnd_apply {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (v : V x) :
    (hV.fiberEnd hx v : H) = τ • (v : H) := rfl

/-- At $1 \in \Gamma$, the restricted fiber endomorphism on $V_x$ is the identity map. -/
@[simp]
theorem fiberEnd_one {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {x : B} (hx : (1 : Γ) • x = x) :
    hV.fiberEnd hx = LinearMap.id := by ext v; simp

/-- For $\tau_1, \tau_2 \in \Gamma$ fixing $x \in B$, the restricted fiber endomorphism of
$\tau_1 \tau_2$ equals $\tau_1|_{V_x} \circ \tau_2|_{V_x}$. -/
theorem fiberEnd_mul {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ₁ τ₂ : Γ} {x : B} (hx₁ : τ₁ • x = x) (hx₂ : τ₂ • x = x) (hx₁₂ : (τ₁ * τ₂) • x = x) :
    hV.fiberEnd hx₁₂ = hV.fiberEnd hx₁ ∘ₗ hV.fiberEnd hx₂ := by ext v; simp [mul_smul]

/-- If $\tau^2 = 1$ in $\Gamma$ and $\tau \cdot x = x$, then $(\tau|_{V_x})^2 = 1$ in
$\mathrm{End}_R(V_x)$. -/
theorem fiberEnd_sq_eq_one {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (hτ : τ ^ 2 = 1) :
    hV.fiberEnd hx ^ 2 = 1 := by ext v; simp [sq, ← mul_smul, ← sq τ, hτ]

/-- If $\tau^2 = 1$ in $\Gamma$ and $\tau \cdot x = x$, then composing `fiberEnd` with itself gives
`LinearMap.id`. -/
theorem fiberEnd_comp_fiberEnd_eq_id {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (hτ : τ ^ 2 = 1) :
    hV.fiberEnd hx ∘ₗ hV.fiberEnd hx = LinearMap.id :=
  hV.fiberEnd_sq_eq_one hx hτ

/-- Equal group elements fixing $x \in B$ induce equal restricted fiber endomorphisms on $V_x$. -/
lemma fiberEnd_congr {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ₁ τ₂ : Γ} {x : B} (hx₁ : τ₁ • x = x) (hx₂ : τ₂ • x = x) (h : τ₁ = τ₂) :
    hV.fiberEnd hx₁ = hV.fiberEnd hx₂ := by ext v; simp [h]

/-- Over any semiring $R$, `fiberEquiv` intertwines `fiberEnd` for $\tau$ at $x$ with `fiberEnd`
for $\gamma \tau \gamma^{-1}$ at $\gamma \cdot x$. -/
theorem fiberEquiv_comp_fiberEnd {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) :
    (hV.fiberEquiv γ x : V x →ₗ[R] V (γ • x)) ∘ₗ hV.fiberEnd hx =
      hV.fiberEnd (smul_conj_eq hx γ) ∘ₗ (hV.fiberEquiv γ x : V x →ₗ[R] V (γ • x)) := by
  ext v; simp [mul_smul]

end IsEquivariantFiberFamily

end EquivariantFiberFamilySemiring

section EquivariantFiberFamilyCommSemiring

namespace IsEquivariantFiberFamily

variable {Γ R B H : Type*} [Group Γ] [CommSemiring R] [MulAction Γ B]
  [AddCommMonoid H] [Module R H] [DistribMulAction Γ H] [SMulCommClass Γ R H]

/-- Conjugating the restricted fiber endomorphism $\tau|_{V_x}$ by `fiberEquiv` yields the
restricted fiber endomorphism $(\gamma \tau \gamma^{-1})|_{V_{\gamma \cdot x}}$. -/
theorem fiberEquiv_conj_fiberEnd {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) :
    (hV.fiberEquiv γ x).conj (hV.fiberEnd hx) = hV.fiberEnd (smul_conj_eq hx γ) := by
  ext w; simp [LinearEquiv.conj_apply, mul_smul]

end IsEquivariantFiberFamily

end EquivariantFiberFamilyCommSemiring

section EquivariantFiberFamilyCommRing

namespace IsEquivariantFiberFamily

variable {Γ R B H : Type*} [Group Γ] [CommRing R] [MulAction Γ B]
  [AddCommGroup H] [Module R H] [DistribMulAction Γ H] [SMulCommClass Γ R H]

/-- The $R$-linear trace of `fiberEnd` is invariant under conjugation by $\gamma \in \Gamma$. -/
theorem trace_fiberEnd_conj {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) :
    LinearMap.trace R (V (γ • x)) (hV.fiberEnd (smul_conj_eq hx γ)) =
      LinearMap.trace R (V x) (hV.fiberEnd hx) := by
  rw [← hV.fiberEquiv_conj_fiberEnd hx γ, LinearMap.trace_conj']

/-- Canonical $R$-linear equivalence between generalized $\mu$-eigenspaces of `fiberEnd` at $x$ and
of its $\gamma$-conjugate at $\gamma \cdot x$ for any $\mu \in R$ and $k \in \mathbb{N} \cup
\{\infty\}$. -/
def genEigenspaceFiberEndConjEquiv {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R) (k : ℕ∞) :
    Module.End.genEigenspace (hV.fiberEnd hx) μ k ≃ₗ[R]
      Module.End.genEigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ k where
  toFun v := ⟨hV.fiberEquiv γ x v.val,
    Module.End.mapsTo_genEigenspace_of_comp (hV.fiberEquiv γ x).toLinearMap
      (hV.fiberEquiv_comp_fiberEnd hx γ).symm μ k v.property⟩
  map_add' v₁ v₂ := Subtype.ext (map_add (hV.fiberEquiv γ x) v₁.val v₂.val)
  map_smul' c v := Subtype.ext (map_smul (hV.fiberEquiv γ x) c v.val)
  invFun w := ⟨(hV.fiberEquiv γ x).symm w.val,
    Module.End.mapsTo_genEigenspace_of_comp (hV.fiberEquiv γ x).symm.toLinearMap
      (by rw [← hV.fiberEquiv_conj_fiberEnd hx γ]; ext u; simp
        [LinearEquiv.conj_apply]) μ k w.property⟩
  left_inv v := Subtype.ext ((hV.fiberEquiv γ x).symm_apply_apply v.val)
  right_inv w := Subtype.ext ((hV.fiberEquiv γ x).apply_symm_apply w.val)

/-- Applying `genEigenspaceFiberEndConjEquiv` coerces to `fiberEquiv γ x` in
$V_{\gamma \cdot x}$. -/
@[simp, grind =]
lemma coe_genEigenspaceFiberEndConjEquiv_apply {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R)
    (k : ℕ∞) (v : Module.End.genEigenspace (hV.fiberEnd hx) μ k) :
    (hV.genEigenspaceFiberEndConjEquiv hx γ μ k v : V (γ • x)) = hV.fiberEquiv γ x v.val := rfl

/-- Applying the inverse of `genEigenspaceFiberEndConjEquiv` coerces to `(fiberEquiv γ x).symm`
in $V_x$. -/
@[simp, grind =]
lemma coe_genEigenspaceFiberEndConjEquiv_symm_apply {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R)
    (k : ℕ∞) (w : Module.End.genEigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ k) :
    ((hV.genEigenspaceFiberEndConjEquiv hx γ μ k).symm w : V x) =
      (hV.fiberEquiv γ x).symm w.val := rfl

/-- Canonical $R$-linear equivalence between $\mu$-eigenspaces of `fiberEnd` at $x$ and of its
$\gamma$-conjugate at $\gamma \cdot x$ for any $\mu \in R$. -/
def eigenspaceFiberEndConjEquiv {V : B → Submodule R H} (hV : IsEquivariantFiberFamily Γ V)
    {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R) :
    Module.End.eigenspace (hV.fiberEnd hx) μ ≃ₗ[R]
      Module.End.eigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ :=
  hV.genEigenspaceFiberEndConjEquiv hx γ μ 1

/-- `eigenspaceFiberEndConjEquiv` is the $k = 1$ specialization of
`genEigenspaceFiberEndConjEquiv`. -/
lemma eigenspaceFiberEndConjEquiv_def {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R) :
    hV.eigenspaceFiberEndConjEquiv hx γ μ = hV.genEigenspaceFiberEndConjEquiv hx γ μ 1 := rfl

/-- Applying `eigenspaceFiberEndConjEquiv` coerces to `fiberEquiv γ x` in
$V_{\gamma \cdot x}$. -/
@[simp, grind =]
lemma coe_eigenspaceFiberEndConjEquiv_apply {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R)
    (v : Module.End.eigenspace (hV.fiberEnd hx) μ) :
    (hV.eigenspaceFiberEndConjEquiv hx γ μ v : V (γ • x)) = hV.fiberEquiv γ x v.val := rfl

/-- Applying the inverse of `eigenspaceFiberEndConjEquiv` coerces to `(fiberEquiv γ x).symm` in
$V_x$. -/
@[simp, grind =]
lemma coe_eigenspaceFiberEndConjEquiv_symm_apply {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R)
    (w : Module.End.eigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ) :
    ((hV.eigenspaceFiberEndConjEquiv hx γ μ).symm w : V x) = (hV.fiberEquiv γ x).symm w.val := rfl

/-- Cardinal rank of the generalized $\mu$-eigenspace of `fiberEnd` is invariant under
$\Gamma$-conjugation. -/
theorem rank_genEigenspace_fiberEnd_conj {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R)
    (k : ℕ∞) :
    Module.rank R (Module.End.genEigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ k) =
      Module.rank R (Module.End.genEigenspace (hV.fiberEnd hx) μ k) :=
  (hV.genEigenspaceFiberEndConjEquiv hx γ μ k).symm.rank_eq

/-- Finite rank of the generalized $\mu$-eigenspace of `fiberEnd` is invariant under
$\Gamma$-conjugation. -/
theorem finrank_genEigenspace_fiberEnd_conj {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R)
    (k : ℕ∞) :
    Module.finrank R (Module.End.genEigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ k) =
      Module.finrank R (Module.End.genEigenspace (hV.fiberEnd hx) μ k) :=
  (hV.genEigenspaceFiberEndConjEquiv hx γ μ k).symm.finrank_eq

/-- Cardinal rank of the $\mu$-eigenspace of `fiberEnd` is invariant under
$\Gamma$-conjugation. -/
theorem rank_eigenspace_fiberEnd_conj {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R) :
    Module.rank R (Module.End.eigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ) =
      Module.rank R (Module.End.eigenspace (hV.fiberEnd hx) μ) :=
  (hV.eigenspaceFiberEndConjEquiv hx γ μ).symm.rank_eq

/-- Finite rank of the $\mu$-eigenspace of `fiberEnd` is invariant under $\Gamma$-conjugation. -/
theorem finrank_eigenspace_fiberEnd_conj {V : B → Submodule R H}
    (hV : IsEquivariantFiberFamily Γ V) {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) (μ : R) :
    Module.finrank R (Module.End.eigenspace (hV.fiberEnd (smul_conj_eq hx γ)) μ) =
      Module.finrank R (Module.End.eigenspace (hV.fiberEnd hx) μ) :=
  (hV.eigenspaceFiberEndConjEquiv hx γ μ).symm.finrank_eq

end IsEquivariantFiberFamily

end EquivariantFiberFamilyCommRing

section EquivariantFiberFamilyWitnesses

/-- For any $R$-linear $\Gamma$-action on $H$, the tautological cyclic submodule family
$x \mapsto R \cdot x$ over $B = H$ is $\Gamma$-equivariant. -/
theorem isEquivariantFiberFamily_span_singleton {Γ R H : Type*} [Group Γ] [Semiring R]
    [AddCommMonoid H] [Module R H] [DistribMulAction Γ H] [SMulCommClass Γ R H] :
    IsEquivariantFiberFamily Γ (fun x : H ↦ Submodule.span R ({x} : Set H)) := by
  intro γ x v hv
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  rw [smul_comm]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- On $\mathbb{Q} \times \mathbb{Q}$, the tautological line family $x \mapsto \mathbb{Q} \cdot x$
is equivariant under $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem isEquivariantFiberFamily_span_singleton_rat_prod :
    IsEquivariantFiberFamily (LinearMap.GeneralLinearGroup ℚ (ℚ × ℚ))
      (fun x : ℚ × ℚ ↦ Submodule.span ℚ ({x} : Set (ℚ × ℚ))) :=
  isEquivariantFiberFamily_span_singleton

/-- The tautological fiber $\mathbb{Q} \cdot (1, 0)$ in $\mathbb{Q} \times \mathbb{Q}$ is
nonzero. -/
theorem span_singleton_one_zero_ne_bot :
    Submodule.span ℚ ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) ≠ ⊥ := by
  intro h
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) :=
    h ▸ Submodule.mem_span_singleton_self _
  exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).mp hmem))

/-- The tautological fiber $\mathbb{Q} \cdot (1, 0)$ in $\mathbb{Q} \times \mathbb{Q}$ is a proper
submodule. -/
theorem span_singleton_one_zero_ne_top :
    Submodule.span ℚ ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) ≠ ⊤ := by
  intro h
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) :=
    h.symm ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h2 := congrArg Prod.snd hc; simp at h2

/-- The tautological line family $x \mapsto \mathbb{Q} \cdot x$ on $\mathbb{Q} \times \mathbb{Q}$
is genuinely non-constant: its fibers at $(1, 0)$ and $(0, 1)$ are distinct. -/
theorem span_singleton_one_zero_ne_zero_one :
    Submodule.span ℚ ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) ≠
      Submodule.span ℚ ({((0 : ℚ), (1 : ℚ))} : Set (ℚ × ℚ)) := by
  intro h
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) :=
    h.symm ▸ Submodule.mem_span_singleton_self _
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h2 := congrArg Prod.snd hc; simp at h2

/-- On $\mathbb{Q} \times \mathbb{Q}$, the constant horizontal-axis family
$x \mapsto \ker(\mathrm{pr}_2) = \mathbb{Q} \times \{0\}$ is not equivariant under
$\mathrm{GL}_2(\mathbb{Q})$. -/
theorem not_isEquivariantFiberFamily_const_ker_snd_rat_prod :
    ¬ IsEquivariantFiberFamily (LinearMap.GeneralLinearGroup ℚ (ℚ × ℚ))
      (Function.const (ℚ × ℚ) (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))) := by
  rw [isEquivariantFiberFamily_iff]; push Not
  exact ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.prodComm ℚ ℚ ℚ),
    (1, 0), (1, 0), by simp, by simp⟩

/-- Combined non-vacuity and non-tautology witness for `IsEquivariantFiberFamily` on
$\mathbb{Q} \times \mathbb{Q}$ under $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_isEquivariantFiberFamily_and_not_rat_prod :
    (∃ V : ℚ × ℚ → Submodule ℚ (ℚ × ℚ),
      IsEquivariantFiberFamily (LinearMap.GeneralLinearGroup ℚ (ℚ × ℚ)) V ∧
        V (1, 0) ≠ ⊥ ∧ V (1, 0) ≠ ⊤ ∧ V (1, 0) ≠ V (0, 1)) ∧
      ∃ W : ℚ × ℚ → Submodule ℚ (ℚ × ℚ),
        ¬ IsEquivariantFiberFamily (LinearMap.GeneralLinearGroup ℚ (ℚ × ℚ)) W :=
  ⟨⟨_, isEquivariantFiberFamily_span_singleton_rat_prod, span_singleton_one_zero_ne_bot,
    span_singleton_one_zero_ne_top, span_singleton_one_zero_ne_zero_one⟩,
   ⟨_, not_isEquivariantFiberFamily_const_ker_snd_rat_prod⟩⟩

end EquivariantFiberFamilyWitnesses

section EquivariantBundleActionSection

/-- An equivariant topological bundle action of a group $\Gamma$ on a family of topological
$\mathbb{K}$-modules $E : B \to \mathrm{Type}^*$ with model fiber $F$ consists of fiberwise
continuous $\mathbb{K}$-linear equivalences $E_x \simeq_L E_{\gamma \cdot x}$ whose induced maps on
the total space `TotalSpace F E` are continuous and obey the identity and group-action laws. -/
structure EquivariantBundleAction (Γ : Type*) (𝕜 : Type*) (F : Type*) {B : Type*}
    (E : B → Type*) [Group Γ] [Semiring 𝕜] [TopologicalSpace B] [MulAction Γ B]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] where
  /-- Fiberwise continuous $\mathbb{K}$-linear equivalence $E_x \simeq_L E_{\gamma \cdot x}$. -/
  fiberEquiv (γ : Γ) (x : B) : E x ≃L[𝕜] E (γ • x)
  /-- Identity action law in the total space at $1 \in \Gamma$. -/
  mk_fiberEquiv_one (x : B) (v : E x) :
    (⟨(1 : Γ) • x, fiberEquiv 1 x v⟩ : TotalSpace F E) = ⟨x, v⟩
  /-- Multiplicative group-action law in the total space for $\gamma_1, \gamma_2 \in \Gamma$. -/
  mk_fiberEquiv_mul (γ₁ γ₂ : Γ) (x : B) (v : E x) :
    (⟨(γ₁ * γ₂) • x, fiberEquiv (γ₁ * γ₂) x v⟩ : TotalSpace F E) =
      ⟨γ₁ • (γ₂ • x), fiberEquiv γ₁ (γ₂ • x) (fiberEquiv γ₂ x v)⟩
  /-- Continuity of the induced total-space map for each $\gamma \in \Gamma$. -/
  continuous_totalSpace (γ : Γ) :
    Continuous fun p : TotalSpace F E ↦ (⟨γ • p.proj, fiberEquiv γ p.proj p.snd⟩ : TotalSpace F E)

namespace EquivariantBundleAction

section GeneralBundle

variable {Γ 𝕜 F B : Type*} {E : B → Type*} [Group Γ] [Semiring 𝕜]
  [TopologicalSpace B] [MulAction Γ B]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- Two equivariant bundle actions agree when their fiberwise equivalences agree pointwise. -/
@[ext]
theorem ext {A₁ A₂ : EquivariantBundleAction Γ 𝕜 F E}
    (h : ∀ (γ : Γ) (x : B) (v : E x), A₁.fiberEquiv γ x v = A₂.fiberEquiv γ x v) :
    A₁ = A₂ := by
  cases A₁; cases A₂; simp only [mk.injEq]; funext γ x; ext v; exact h γ x v

/-- Total-space homeomorphism $\widetilde{\alpha}_\gamma : \mathcal{E} \simeq_t \mathcal{E}$
induced by $\gamma \in \Gamma$, with explicit inverse $\widetilde{\alpha}_{\gamma^{-1}}$. -/
def totalSpaceHomeomorph (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) :
    TotalSpace F E ≃ₜ TotalSpace F E where
  toFun p := ⟨γ • p.proj, A.fiberEquiv γ p.proj p.snd⟩
  invFun p := ⟨γ⁻¹ • p.proj, A.fiberEquiv γ⁻¹ p.proj p.snd⟩
  left_inv := by
    rintro ⟨x, v⟩
    calc
      (⟨γ⁻¹ • (γ • x), A.fiberEquiv γ⁻¹ (γ • x) (A.fiberEquiv γ x v)⟩ : TotalSpace F E)
        = ⟨(γ⁻¹ * γ) • x, A.fiberEquiv (γ⁻¹ * γ) x v⟩ := (A.mk_fiberEquiv_mul γ⁻¹ γ x v).symm
      _ = ⟨(1 : Γ) • x, A.fiberEquiv 1 x v⟩ :=
          congrArg (fun g : Γ ↦ (⟨g • x, A.fiberEquiv g x v⟩ : TotalSpace F E)) (inv_mul_cancel γ)
      _ = ⟨x, v⟩ := A.mk_fiberEquiv_one x v
  right_inv := by
    rintro ⟨x, v⟩
    calc
      (⟨γ • (γ⁻¹ • x), A.fiberEquiv γ (γ⁻¹ • x) (A.fiberEquiv γ⁻¹ x v)⟩ : TotalSpace F E)
        = ⟨(γ * γ⁻¹) • x, A.fiberEquiv (γ * γ⁻¹) x v⟩ := (A.mk_fiberEquiv_mul γ γ⁻¹ x v).symm
      _ = ⟨(1 : Γ) • x, A.fiberEquiv 1 x v⟩ :=
          congrArg (fun g : Γ ↦ (⟨g • x, A.fiberEquiv g x v⟩ : TotalSpace F E)) (mul_inv_cancel γ)
      _ = ⟨x, v⟩ := A.mk_fiberEquiv_one x v
  continuous_toFun := A.continuous_totalSpace γ
  continuous_invFun := A.continuous_totalSpace γ⁻¹

/-- Evaluation formula for `totalSpaceHomeomorph γ` on `TotalSpace F E`. -/
@[simp, grind =]
lemma totalSpaceHomeomorph_apply (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ)
    (p : TotalSpace F E) :
    A.totalSpaceHomeomorph γ p = ⟨γ • p.proj, A.fiberEquiv γ p.proj p.snd⟩ := rfl

/-- Evaluation formula for the inverse of `totalSpaceHomeomorph γ` on `TotalSpace F E`. -/
@[simp, grind =]
lemma totalSpaceHomeomorph_symm_apply (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ)
    (p : TotalSpace F E) :
    (A.totalSpaceHomeomorph γ).symm p = ⟨γ⁻¹ • p.proj, A.fiberEquiv γ⁻¹ p.proj p.snd⟩ := rfl

/-- The inverse of `totalSpaceHomeomorph γ` is `totalSpaceHomeomorph γ⁻¹`. -/
lemma totalSpaceHomeomorph_symm (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) :
    (A.totalSpaceHomeomorph γ).symm = A.totalSpaceHomeomorph γ⁻¹ := by
  ext p : 1; rfl

/-- The bundle projection $\pi : \mathcal{E} \to B$ intertwines `totalSpaceHomeomorph` with the base
$\Gamma$-action. -/
theorem proj_totalSpaceHomeomorph (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ)
    (p : TotalSpace F E) :
    (A.totalSpaceHomeomorph γ p).proj = γ • p.proj := rfl

/-- At $1 \in \Gamma$, `totalSpaceHomeomorph` is the identity homeomorphism of the total space. -/
@[simp, grind =]
theorem totalSpaceHomeomorph_one (A : EquivariantBundleAction Γ 𝕜 F E) :
    A.totalSpaceHomeomorph (1 : Γ) = Homeomorph.refl (TotalSpace F E) := by
  ext ⟨x, v⟩ : 1; exact A.mk_fiberEquiv_one x v

/-- Group-action law for `totalSpaceHomeomorph`: $\widetilde{\alpha}_{\gamma_1 \gamma_2} =
\widetilde{\alpha}_{\gamma_1} \circ \widetilde{\alpha}_{\gamma_2}$. -/
theorem totalSpaceHomeomorph_mul (A : EquivariantBundleAction Γ 𝕜 F E) (γ₁ γ₂ : Γ) :
    A.totalSpaceHomeomorph (γ₁ * γ₂) =
      (A.totalSpaceHomeomorph γ₂).trans (A.totalSpaceHomeomorph γ₁) := by
  ext ⟨x, v⟩ : 1; exact A.mk_fiberEquiv_mul γ₁ γ₂ x v

/-- Pointwise group-action law for `totalSpaceHomeomorph` on `TotalSpace F E`. -/
theorem totalSpaceHomeomorph_mul_apply (A : EquivariantBundleAction Γ 𝕜 F E) (γ₁ γ₂ : Γ)
    (p : TotalSpace F E) :
    A.totalSpaceHomeomorph (γ₁ * γ₂) p =
      A.totalSpaceHomeomorph γ₁ (A.totalSpaceHomeomorph γ₂ p) :=
  A.mk_fiberEquiv_mul γ₁ γ₂ p.proj p.snd

/-- Induced left `MulAction` of $\Gamma$ on `TotalSpace F E` via `totalSpaceHomeomorph`. -/
@[instance_reducible]
def toMulActionTotalSpace (A : EquivariantBundleAction Γ 𝕜 F E) :
    MulAction Γ (TotalSpace F E) where
  smul γ p := A.totalSpaceHomeomorph γ p
  one_smul p := by change A.totalSpaceHomeomorph 1 p = p; simp
  mul_smul γ₁ γ₂ p := A.totalSpaceHomeomorph_mul_apply γ₁ γ₂ p

/-- Scalar multiplication in `toMulActionTotalSpace` is given by `totalSpaceHomeomorph`. -/
lemma toMulActionTotalSpace_smul (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ)
    (p : TotalSpace F E) :
    @SMul.smul _ _ A.toMulActionTotalSpace.toSMul γ p = A.totalSpaceHomeomorph γ p := rfl

omit [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] in
private lemma mk_ndrec_refl {x x' : B} (h : x = x') (v : E x) :
    (⟨x', (Eq.ndrec (motive := fun y ↦ E x ≃L[𝕜] E y)
      (ContinuousLinearEquiv.refl 𝕜 (E x)) h) v⟩ : TotalSpace F E) = ⟨x, v⟩ := by
  subst h; rfl

/-- Stabilizer representation on the fiber $E_x$ for $\tau \in \Gamma$ fixing $x \in B$, obtained by
transporting `A.fiberEquiv τ x` along `hx : τ • x = x`. -/
def stabilizerCLE (A : EquivariantBundleAction Γ 𝕜 F E) {τ : Γ} {x : B} (hx : τ • x = x) :
    E x ≃L[𝕜] E x :=
  (A.fiberEquiv τ x).trans
    (Eq.ndrec (motive := fun y ↦ E (τ • x) ≃L[𝕜] E y)
      (ContinuousLinearEquiv.refl 𝕜 (E (τ • x))) hx)

/-- Definitional formula for `stabilizerCLE hx` via transport of `A.fiberEquiv τ x` along
`hx : τ • x = x`. -/
lemma stabilizerCLE_def (A : EquivariantBundleAction Γ 𝕜 F E) {τ : Γ} {x : B} (hx : τ • x = x) :
    A.stabilizerCLE hx =
      (A.fiberEquiv τ x).trans
        (Eq.ndrec (motive := fun y ↦ E (τ • x) ≃L[𝕜] E y)
          (ContinuousLinearEquiv.refl 𝕜 (E (τ • x))) hx) := rfl

/-- In the total space, `A.stabilizerCLE hx v` over $x$ coincides with
`A.totalSpaceHomeomorph τ ⟨x, v⟩`. -/
@[simp, grind =]
lemma mk_stabilizerCLE (A : EquivariantBundleAction Γ 𝕜 F E) {τ : Γ} {x : B} (hx : τ • x = x)
    (v : E x) :
    (⟨x, A.stabilizerCLE hx v⟩ : TotalSpace F E) = A.totalSpaceHomeomorph τ ⟨x, v⟩ :=
  mk_ndrec_refl hx (A.fiberEquiv τ x v)

/-- At $1 \in \Gamma$, the stabilizer automorphism on $E_x$ is the identity continuous linear
equivalence. -/
@[simp, grind =]
theorem stabilizerCLE_one (A : EquivariantBundleAction Γ 𝕜 F E) {x : B} (hx : (1 : Γ) • x = x) :
    A.stabilizerCLE hx = ContinuousLinearEquiv.refl 𝕜 (E x) := by
  ext v
  apply (TotalSpace.mk_inj (F := F)).mp
  rw [TotalSpace.mk', A.mk_stabilizerCLE hx v, A.totalSpaceHomeomorph_one]; rfl

/-- Group homomorphism law for `stabilizerCLE`: for $\tau_1, \tau_2 \in \mathrm{Stab}_\Gamma(x)$,
$\alpha_{\tau_1 \tau_2}|_{E_x} = \alpha_{\tau_1}|_{E_x} \circ \alpha_{\tau_2}|_{E_x}$. -/
theorem stabilizerCLE_mul (A : EquivariantBundleAction Γ 𝕜 F E)
    {τ₁ τ₂ : Γ} {x : B} (hx₁ : τ₁ • x = x) (hx₂ : τ₂ • x = x) (hx₁₂ : (τ₁ * τ₂) • x = x) :
    A.stabilizerCLE hx₁₂ = (A.stabilizerCLE hx₂).trans (A.stabilizerCLE hx₁) := by
  ext v
  apply (TotalSpace.mk_inj (F := F)).mp
  change (⟨x, A.stabilizerCLE hx₁₂ v⟩ : TotalSpace F E) =
    ⟨x, A.stabilizerCLE hx₁ (A.stabilizerCLE hx₂ v)⟩
  rw [A.mk_stabilizerCLE, A.mk_stabilizerCLE, A.mk_stabilizerCLE,
    A.totalSpaceHomeomorph_mul_apply]

/-- Pointwise group homomorphism law for `stabilizerCLE` on $E_x$. -/
theorem stabilizerCLE_mul_apply (A : EquivariantBundleAction Γ 𝕜 F E)
    {τ₁ τ₂ : Γ} {x : B} (hx₁ : τ₁ • x = x) (hx₂ : τ₂ • x = x) (hx₁₂ : (τ₁ * τ₂) • x = x)
    (v : E x) :
    A.stabilizerCLE hx₁₂ v = A.stabilizerCLE hx₁ (A.stabilizerCLE hx₂ v) :=
  DFunLike.congr_fun (A.stabilizerCLE_mul hx₁ hx₂ hx₁₂) v

/-- Conjugation intertwining of `stabilizerCLE` with `fiberEquiv` as continuous linear maps:
$\alpha_{\gamma, x} \circ \alpha_\tau|_{E_x} =
\alpha_{\gamma \tau \gamma^{-1}}|_{E_{\gamma \cdot x}} \circ \alpha_{\gamma, x}$. -/
theorem fiberEquiv_comp_stabilizerCLE (A : EquivariantBundleAction Γ 𝕜 F E)
    {τ : Γ} {x : B} (hx : τ • x = x) (γ : Γ) :
    (A.fiberEquiv γ x : E x →L[𝕜] E (γ • x)) ∘L (A.stabilizerCLE hx : E x →L[𝕜] E x) =
      (A.stabilizerCLE (smul_conj_eq hx γ) : E (γ • x) →L[𝕜] E (γ • x)) ∘L
        (A.fiberEquiv γ x : E x →L[𝕜] E (γ • x)) := by
  ext v
  apply (TotalSpace.mk_inj (F := F)).mp
  change (⟨γ • x, A.fiberEquiv γ x (A.stabilizerCLE hx v)⟩ : TotalSpace F E) =
    ⟨γ • x, A.stabilizerCLE (smul_conj_eq hx γ) (A.fiberEquiv γ x v)⟩
  calc
    (⟨γ • x, A.fiberEquiv γ x (A.stabilizerCLE hx v)⟩ : TotalSpace F E)
      = A.totalSpaceHomeomorph γ ⟨x, A.stabilizerCLE hx v⟩ := rfl
    _ = A.totalSpaceHomeomorph γ (A.totalSpaceHomeomorph τ ⟨x, v⟩) := by rw [A.mk_stabilizerCLE]
    _ = A.totalSpaceHomeomorph (γ * τ) ⟨x, v⟩ :=
          (A.totalSpaceHomeomorph_mul_apply γ τ ⟨x, v⟩).symm
    _ = A.totalSpaceHomeomorph (γ * τ * γ⁻¹ * γ) ⟨x, v⟩ := by rw [inv_mul_cancel_right]
    _ = A.totalSpaceHomeomorph (γ * τ * γ⁻¹) (A.totalSpaceHomeomorph γ ⟨x, v⟩) :=
          A.totalSpaceHomeomorph_mul_apply (γ * τ * γ⁻¹) γ ⟨x, v⟩
    _ = ⟨γ • x, A.stabilizerCLE (smul_conj_eq hx γ) (A.fiberEquiv γ x v)⟩ :=
          (A.mk_stabilizerCLE (smul_conj_eq hx γ) (A.fiberEquiv γ x v)).symm

/-- Induced action of $\gamma \in \Gamma$ on global sections $s : \prod_{x \in B} E_x$, defined by
transporting `A.fiberEquiv γ (γ⁻¹ • x) (s (γ⁻¹ • x))` along `smul_inv_smul γ x`. -/
def smulSection (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) (s : ∀ x, E x) (x : B) : E x :=
  (Eq.ndrec (motive := fun y ↦ E (γ • (γ⁻¹ • x)) ≃L[𝕜] E y)
    (ContinuousLinearEquiv.refl 𝕜 (E (γ • (γ⁻¹ • x)))) (smul_inv_smul γ x))
    (A.fiberEquiv γ (γ⁻¹ • x) (s (γ⁻¹ • x)))

/-- Definitional formula for the translated section `A.smulSection γ s` evaluated at $x \in B$. -/
lemma smulSection_def (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) (s : ∀ x, E x) (x : B) :
    A.smulSection γ s x =
      (Eq.ndrec (motive := fun y ↦ E (γ • (γ⁻¹ • x)) ≃L[𝕜] E y)
        (ContinuousLinearEquiv.refl 𝕜 (E (γ • (γ⁻¹ • x)))) (smul_inv_smul γ x))
        (A.fiberEquiv γ (γ⁻¹ • x) (s (γ⁻¹ • x))) := rfl

/-- Total-space characterization of `smulSection`: the pair `(x, A.smulSection γ s x)` equals the
image of `(γ⁻¹ • x, s (γ⁻¹ • x))` under `A.totalSpaceHomeomorph γ`. -/
@[simp, grind =]
theorem mk_smulSection (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) (s : ∀ x, E x) (x : B) :
    (⟨x, A.smulSection γ s x⟩ : TotalSpace F E) =
      A.totalSpaceHomeomorph γ ⟨γ⁻¹ • x, s (γ⁻¹ • x)⟩ :=
  mk_ndrec_refl (smul_inv_smul γ x) (A.fiberEquiv γ (γ⁻¹ • x) (s (γ⁻¹ • x)))

/-- When $\Gamma$ acts continuously on $B$, `smulSection` preserves continuity of global sections
into `TotalSpace F E`. -/
theorem continuous_smulSection [ContinuousConstSMul Γ B] (A : EquivariantBundleAction Γ 𝕜 F E)
    (γ : Γ) {s : ∀ x, E x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    Continuous fun x ↦ TotalSpace.mk' F x (A.smulSection γ s x) := by
  have h_eq : (fun x ↦ TotalSpace.mk' F x (A.smulSection γ s x)) =
      fun x ↦ A.totalSpaceHomeomorph γ (TotalSpace.mk' F (γ⁻¹ • x) (s (γ⁻¹ • x))) :=
    funext (A.mk_smulSection γ s)
  rw [h_eq]
  exact (A.totalSpaceHomeomorph γ).continuous.comp (hs.comp (continuous_const_smul γ⁻¹))

/-- Identity action law for `smulSection` at $1 \in \Gamma$. -/
@[simp, grind =]
theorem smulSection_one (A : EquivariantBundleAction Γ 𝕜 F E) (s : ∀ x, E x) :
    A.smulSection (1 : Γ) s = s := by
  funext x; apply (TotalSpace.mk_inj (F := F)).mp
  change (⟨x, A.smulSection 1 s x⟩ : TotalSpace F E) = ⟨x, s x⟩
  rw [A.mk_smulSection, A.totalSpaceHomeomorph_one, inv_one, one_smul]; rfl

/-- Multiplicative group-action law for `smulSection`. -/
theorem smulSection_mul (A : EquivariantBundleAction Γ 𝕜 F E) (γ₁ γ₂ : Γ) (s : ∀ x, E x) :
    A.smulSection (γ₁ * γ₂) s = A.smulSection γ₁ (A.smulSection γ₂ s) := by
  funext x; apply (TotalSpace.mk_inj (F := F)).mp
  change (⟨x, A.smulSection (γ₁ * γ₂) s x⟩ : TotalSpace F E) =
    ⟨x, A.smulSection γ₁ (A.smulSection γ₂ s) x⟩
  rw [A.mk_smulSection, A.mk_smulSection, A.mk_smulSection, A.totalSpaceHomeomorph_mul_apply,
    mul_inv_rev, mul_smul]

/-- `smulSection` maps the zero section to the zero section. -/
@[simp, grind =]
theorem smulSection_zero (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) :
    A.smulSection γ (0 : ∀ x, E x) = 0 := by funext x; simp [smulSection]

/-- `smulSection` distributes over pointwise section addition. -/
@[simp, grind =]
theorem smulSection_add (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) (s₁ s₂ : ∀ x, E x) :
    A.smulSection γ (s₁ + s₂) = A.smulSection γ s₁ + A.smulSection γ s₂ := by
  funext x; simp [smulSection]

/-- `smulSection` commutes with scalar multiplication by constants $c \in \mathbb{K}$. -/
@[simp, grind =]
theorem smulSection_smul (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ) (c : 𝕜) (s : ∀ x, E x) :
    A.smulSection γ (c • s) = c • A.smulSection γ s := by funext x; simp [smulSection]

/-- Induced `DistribMulAction` of $\Gamma$ on the dependent section module $\prod_{x \in B} E_x$. -/
@[instance_reducible]
def toDistribMulActionSection (A : EquivariantBundleAction Γ 𝕜 F E) :
    DistribMulAction Γ (∀ x, E x) where
  smul := A.smulSection
  one_smul := A.smulSection_one
  mul_smul := A.smulSection_mul
  smul_zero := A.smulSection_zero
  smul_add := A.smulSection_add

/-- Scalar multiplication in `toDistribMulActionSection` is given by `smulSection`. -/
lemma toDistribMulActionSection_smul (A : EquivariantBundleAction Γ 𝕜 F E) (γ : Γ)
    (s : ∀ x, E x) :
    @SMul.smul _ _ A.toDistribMulActionSection.toSMul γ s = A.smulSection γ s := rfl

/-- A global section $s : \prod_{x \in B} E_x$ is $\Gamma$-equivariant under `A` if
$\alpha_{\gamma, x}(s(x)) = s(\gamma \cdot x)$ in $E_{\gamma \cdot x}$ for all $\gamma \in \Gamma$
and $x \in B$. -/
def IsEquivariantSection (A : EquivariantBundleAction Γ 𝕜 F E) (s : ∀ x, E x) : Prop :=
  ∀ (γ : Γ) (x : B), A.fiberEquiv γ x (s x) = s (γ • x)

/-- Pointwise characterization of `A.IsEquivariantSection s` by
`A.fiberEquiv γ x (s x) = s (γ • x)`. -/
@[simp, grind =]
lemma isEquivariantSection_iff (A : EquivariantBundleAction Γ 𝕜 F E) {s : ∀ x, E x} :
    A.IsEquivariantSection s ↔ ∀ (γ : Γ) (x : B), A.fiberEquiv γ x (s x) = s (γ • x) :=
  Iff.rfl

/-- Total-space characterization of $\Gamma$-equivariant sections via `totalSpaceHomeomorph`. -/
theorem isEquivariantSection_iff_totalSpaceHomeomorph (A : EquivariantBundleAction Γ 𝕜 F E)
    {s : ∀ x, E x} :
    A.IsEquivariantSection s ↔
      ∀ (γ : Γ) (x : B), A.totalSpaceHomeomorph γ ⟨x, s x⟩ = ⟨γ • x, s (γ • x)⟩ := by
  simp [isEquivariantSection_iff]

/-- A section $s$ is $\Gamma$-equivariant if and only if it is fixed by `smulSection γ` for every
$\gamma \in \Gamma$. -/
theorem isEquivariantSection_iff_smulSection (A : EquivariantBundleAction Γ 𝕜 F E)
    {s : ∀ x, E x} :
    A.IsEquivariantSection s ↔ ∀ γ : Γ, A.smulSection γ s = s := by
  constructor
  · intro hs γ; funext x; apply (TotalSpace.mk_inj (F := F)).mp
    change (⟨x, A.smulSection γ s x⟩ : TotalSpace F E) = ⟨x, s x⟩
    rw [A.mk_smulSection]
    change (⟨γ • (γ⁻¹ • x), A.fiberEquiv γ (γ⁻¹ • x) (s (γ⁻¹ • x))⟩ : TotalSpace F E) = ⟨x, s x⟩
    rw [hs γ (γ⁻¹ • x)]
    exact congrArg (fun y ↦ (⟨y, s y⟩ : TotalSpace F E)) (smul_inv_smul γ x)
  · intro hs γ x; apply (TotalSpace.mk_inj (F := F)).mp
    change A.totalSpaceHomeomorph γ ⟨x, s x⟩ = ⟨γ • x, s (γ • x)⟩
    have hx : (⟨γ • x, A.smulSection γ s (γ • x)⟩ : TotalSpace F E) = ⟨γ • x, s (γ • x)⟩ := by
      rw [hs γ]
    rw [← hx, A.mk_smulSection]
    exact congrArg (fun y ↦ A.totalSpaceHomeomorph γ ⟨y, s y⟩) (inv_smul_smul γ x).symm

/-- The zero section is $\Gamma$-equivariant. -/
theorem isEquivariantSection_zero (A : EquivariantBundleAction Γ 𝕜 F E) :
    A.IsEquivariantSection 0 :=
  fun _ _ ↦ map_zero _

/-- Pointwise sum of two $\Gamma$-equivariant sections is $\Gamma$-equivariant. -/
theorem IsEquivariantSection.add {A : EquivariantBundleAction Γ 𝕜 F E} {s₁ s₂ : ∀ x, E x}
    (hs₁ : A.IsEquivariantSection s₁) (hs₂ : A.IsEquivariantSection s₂) :
    A.IsEquivariantSection (s₁ + s₂) := by intro γ x; simp [hs₁ γ x, hs₂ γ x]

/-- Constant scalar multiple of a $\Gamma$-equivariant section is $\Gamma$-equivariant. -/
theorem IsEquivariantSection.smul {A : EquivariantBundleAction Γ 𝕜 F E} {s : ∀ x, E x}
    (c : 𝕜) (hs : A.IsEquivariantSection s) :
    A.IsEquivariantSection (c • s) := by intro γ x; simp [hs γ x]

/-- Multiplying a $\Gamma$-equivariant section pointwise by a $\Gamma$-invariant scalar function
$f : B \to \mathbb{K}$ preserves $\Gamma$-equivariance. -/
theorem IsEquivariantSection.smul_of_invariant {A : EquivariantBundleAction Γ 𝕜 F E}
    {f : B → 𝕜} (hf : ∀ (γ : Γ) (x : B), f (γ • x) = f x) {s : ∀ x, E x}
    (hs : A.IsEquivariantSection s) :
    A.IsEquivariantSection (fun x ↦ f x • s x) := by
  intro γ x; simp only [map_smul, hs γ x, hf γ x]

/-- The $\mathbb{K}$-submodule of $\Gamma$-equivariant global sections inside
$\prod_{x \in B} E_x$. -/
def equivariantSectionSubmodule (A : EquivariantBundleAction Γ 𝕜 F E) :
    Submodule 𝕜 (∀ x, E x) where
  carrier := {s | A.IsEquivariantSection s}
  zero_mem' := A.isEquivariantSection_zero
  add_mem' hs₁ hs₂ := hs₁.add hs₂
  smul_mem' c _ hs := hs.smul c

/-- Membership in `A.equivariantSectionSubmodule` is equivalent to `A.IsEquivariantSection`. -/
@[simp, grind =]
lemma mem_equivariantSectionSubmodule_iff (A : EquivariantBundleAction Γ 𝕜 F E) {s : ∀ x, E x} :
    s ∈ A.equivariantSectionSubmodule ↔ A.IsEquivariantSection s := Iff.rfl

/-- `equivariantSectionSubmodule` is closed under pointwise multiplication by $\Gamma$-invariant
scalar functions $f : B \to \mathbb{K}$. -/
theorem smul_mem_equivariantSectionSubmodule_of_invariant (A : EquivariantBundleAction Γ 𝕜 F E)
    {f : B → 𝕜} (hf : ∀ (γ : Γ) (x : B), f (γ • x) = f x) {s : ∀ x, E x}
    (hs : s ∈ A.equivariantSectionSubmodule) :
    (fun x ↦ f x • s x) ∈ A.equivariantSectionSubmodule :=
  hs.smul_of_invariant hf

end GeneralBundle

section TrivialBundle

/-- Canonical diagonal equivariant bundle action $(x, v) \mapsto (\gamma \cdot x, \gamma \cdot v)$
on the trivial bundle `Bundle.Trivial B F` when $\Gamma$ acts continuously on $B$ and continuously
and $\mathbb{K}$-linearly on $F$. -/
def trivial (Γ : Type*) (𝕜 : Type*) (B : Type*) (F : Type*) [Group Γ] [Semiring 𝕜]
    [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B] [TopologicalSpace F]
    [AddCommMonoid F] [Module 𝕜 F] [DistribMulAction Γ F] [SMulCommClass Γ 𝕜 F]
    [ContinuousConstSMul Γ F] :
    EquivariantBundleAction Γ 𝕜 F (Bundle.Trivial B F) where
  fiberEquiv γ _ :=
    { toFun := fun v ↦ γ • v
      map_add' := smul_add γ
      map_smul' := smul_comm γ
      invFun := fun v ↦ γ⁻¹ • v
      left_inv := inv_smul_smul γ
      right_inv := smul_inv_smul γ
      continuous_toFun := continuous_const_smul γ
      continuous_invFun := continuous_const_smul γ⁻¹ }
  mk_fiberEquiv_one x v :=
    (TotalSpace.toProd B F).injective (Prod.ext (one_smul Γ x) (one_smul Γ v))
  mk_fiberEquiv_mul γ₁ γ₂ x v :=
    (TotalSpace.toProd B F).injective (Prod.ext (mul_smul γ₁ γ₂ x) (mul_smul γ₁ γ₂ v))
  continuous_totalSpace γ :=
    (Bundle.Trivial.homeomorphProd B F).symm.continuous.comp
      ((((continuous_const_smul γ).comp continuous_fst).prodMk
        ((continuous_const_smul γ).comp continuous_snd)).comp
          (Bundle.Trivial.homeomorphProd B F).continuous)

/-- On `Bundle.Trivial B F`, the diagonal action `(trivial Γ 𝕜 B F).fiberEquiv γ x` acts on
fibers by `γ • v`. -/
@[simp, grind =]
lemma trivial_fiberEquiv_apply {Γ 𝕜 B F : Type*} [Group Γ] [Semiring 𝕜] [TopologicalSpace B]
    [MulAction Γ B] [ContinuousConstSMul Γ B] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [DistribMulAction Γ F] [SMulCommClass Γ 𝕜 F] [ContinuousConstSMul Γ F]
    (γ : Γ) (x : B) (v : Bundle.Trivial B F x) :
    (trivial Γ 𝕜 B F).fiberEquiv γ x v = γ • v := rfl

/-- On `Bundle.Trivial B F`, the inverse of `(trivial Γ 𝕜 B F).fiberEquiv γ x` acts on fibers by
`γ⁻¹ • v`. -/
@[simp, grind =]
lemma trivial_fiberEquiv_symm_apply {Γ 𝕜 B F : Type*} [Group Γ] [Semiring 𝕜] [TopologicalSpace B]
    [MulAction Γ B] [ContinuousConstSMul Γ B] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [DistribMulAction Γ F] [SMulCommClass Γ 𝕜 F] [ContinuousConstSMul Γ F]
    (γ : Γ) (x : B) (v : Bundle.Trivial B F (γ • x)) :
    ((trivial Γ 𝕜 B F).fiberEquiv γ x).symm v = γ⁻¹ • v := rfl

/-- Positive witness: under $\mathbb{Z}^\times = \{\pm 1\}$ acting simultaneously by sign on base
and fiber of `Bundle.Trivial ℝ ℝ`, the diagonal section $s(x) = x$ is equivariant. -/
theorem isEquivariantSection_trivial_diag_real :
    (trivial ℤˣ ℝ ℝ ℝ).IsEquivariantSection (fun x : ℝ ↦ (x : Bundle.Trivial ℝ ℝ x)) :=
  fun _ _ ↦ rfl

/-- Negative witness: under $\mathbb{Z}^\times = \{\pm 1\}$ acting simultaneously by sign on base
and fiber of `Bundle.Trivial ℝ ℝ`, the constant section $s(x) = 1$ is not equivariant. -/
theorem not_isEquivariantSection_trivial_const_one_real :
    ¬ (trivial ℤˣ ℝ ℝ ℝ).IsEquivariantSection (Function.const ℝ (1 : ℝ)) := by
  rw [isEquivariantSection_iff]; push Not
  refine ⟨-1, 0, ?_⟩
  simp only [Function.const_apply, trivial_fiberEquiv_apply, Units.smul_def]
  norm_num

/-- Non-vacuity and non-tautology witness on `Bundle.Trivial ℝ ℝ` under $\mathbb{Z}^\times$:
the diagonal section $s(x) = x$ is continuous, nonzero, and equivariant, while the constant
section $s(x) = 1$ is continuous and not equivariant. -/
theorem exists_continuous_isEquivariantSection_and_not_real :
    (∃ s : ∀ x : ℝ, Bundle.Trivial ℝ ℝ x,
      Continuous (fun x ↦ TotalSpace.mk' ℝ x (s x)) ∧ s ≠ 0 ∧
        (trivial ℤˣ ℝ ℝ ℝ).IsEquivariantSection s) ∧
      ∃ s : ∀ x : ℝ, Bundle.Trivial ℝ ℝ x,
        Continuous (fun x ↦ TotalSpace.mk' ℝ x (s x)) ∧
          ¬ (trivial ℤˣ ℝ ℝ ℝ).IsEquivariantSection s :=
  ⟨⟨fun x ↦ x,
    (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_id),
    fun h ↦ one_ne_zero (congrFun h 1),
    isEquivariantSection_trivial_diag_real⟩,
   ⟨fun _ ↦ 1,
    (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const),
    not_isEquivariantSection_trivial_const_one_real⟩⟩

/-- Non-vacuity witness: the $\mathbb{R}$-submodule of $\mathbb{Z}^\times$-equivariant sections of
`Bundle.Trivial ℝ ℝ` under simultaneous sign reversal is nontrivial, since it contains both the
diagonal section $s(x) = x$ and the zero section. -/
theorem nontrivial_equivariantSectionSubmodule_trivial_real :
    Nontrivial (trivial ℤˣ ℝ ℝ ℝ).equivariantSectionSubmodule :=
  ⟨⟨⟨fun x : ℝ ↦ (x : Bundle.Trivial ℝ ℝ x), isEquivariantSection_trivial_diag_real⟩, 0,
    fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 1)⟩⟩

end TrivialBundle

end EquivariantBundleAction

end EquivariantBundleActionSection

end Bundle
