module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.BalancedProduct
public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.Commuting
public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.Schreier
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.Topology.Homotopy.Quotient
public import TauCeti.Topology.Homotopy.SerreFibration.Section

import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Borel Homotopy Quotients, Structural Identifications, and Homotopy Exact Sequences

For a group $G$ and a $G$-space $X$, the Borel homotopy quotient $X_{hG} := EG \times_G X$ is the
balanced product of `TauCeti.universalGSpace G` with $X$. Building on
`PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct`, this module develops:

1. **Borel homotopy quotients, functoriality, sections, and structural identifications**:
   `TauCeti.homotopyQuotient G X`, `homotopyQuotientProj`, `homotopyQuotientFiberIncl`,
   `homotopyQuotientMap`, `homotopyQuotientSection`, local trivializations, fiber homeomorphisms,
   and canonical homeomorphisms $*_{hG} \simeq BG$, $X_{hG} \simeq BG \times X$ over $BG$ (trivial
   action), and $(G_{\mathrm{disc}})_{hG} \simeq EG$ over $BG$ (hence `ContractibleSpace`).
2. **Fiberwise homotopy invariance, weak equivalence invariance, and free-quotient comparison**:
   equivariant homotopy descent over $B\varphi$ (`TauCeti.homotopyQuotientHomotopy`), homotopy
   equivalences over $BG$ (`TauCeti.homotopyQuotientHomotopyEquiv`), weak equivalence invariance,
   weak contractibility of fibers (`isWeakHomotopyEquivalence_homotopyQuotientProj_of_const`), and
   free quotient-covering weak equivalence (`isWeakHomotopyEquivalence_homotopyQuotientToOrbit`).
3. **Homotopy exact sequence, fixed-point splitting, and witnesses**: `homotopyQuotientBoundary`,
   higher homotopy isomorphisms $\pi_{m+2}(X, x_0) \simeq^* \pi_{m+2}(X_{hG}, u_0)$, full
   low-degree exactness at $\pi_1(X, x_0)$, $\pi_1(X_{hG}, u_0)$, $\pi_1(BG, *_G)$, $\pi_0(X)$, and
   $\pi_0(X_{hG})$ (yielding short exactness on $\pi_1$ when $X$ is path-connected), explicit
   right-inverse splitting at $x_0 \in X^G$, and `Nontrivial` contrast witnesses.

## Main declarations

- `TauCeti.homotopyQuotient`, `TauCeti.homotopyQuotientMk`, `TauCeti.homotopyQuotientProj`,
  `TauCeti.homotopyQuotientFiberIncl`, `TauCeti.homotopyQuotientMap`,
  `TauCeti.homotopyQuotientSection`, `TauCeti.homotopyQuotientTrivialization`,
  `TauCeti.mem_serreFibrations_homotopyQuotientProj`, `TauCeti.homotopyQuotientFiberHomeomorph`,
  `TauCeti.homotopyQuotientUniqueHomeomorph`, `TauCeti.homotopyQuotientOfTrivialActionHomeomorph`,
  `TauCeti.homotopyQuotientSelfHomeomorph`, `TauCeti.instContractibleSpaceHomotopyQuotientSelf`
- `TauCeti.homotopyQuotientHomotopy`, `TauCeti.homotopyQuotientHomotopyEquiv`,
  `TauCeti.isWeakHomotopyEquivalence_homotopyQuotientMap`,
  `TauCeti.isWeakHomotopyEquivalence_homotopyQuotientProj_of_const`,
  `TauCeti.isWeakHomotopyEquivalence_homotopyQuotientProj_of_subsingleton_homotopyGroup`,
  `TauCeti.isWeakHomotopyEquivalence_homotopyQuotientProj`, `TauCeti.homotopyQuotientToOrbit`,
  `TauCeti.isWeakHomotopyEquivalence_homotopyQuotientToOrbit`
- `TauCeti.homotopyQuotientBoundary`, `TauCeti.homotopyQuotientFiberInclHomotopyGroupMulEquiv`,
  `TauCeti.injective_fundamentalGroupMap_homotopyQuotientFiberIncl`,
  `TauCeti.mem_range_fundamentalGroupMap_homotopyQuotientFiberIncl_iff`,
  `TauCeti.mem_range_homotopyGroupMap_homotopyQuotientProj_iff`,
  `TauCeti.joined_homotopyQuotientFiberIncl_iff_mem_range_boundary`,
  `TauCeti.exists_joined_homotopyQuotientFiberIncl`,
  `TauCeti.surjective_fundamentalGroupMap_homotopyQuotientProj`,
  `TauCeti.homotopyGroupMap_homotopyQuotientProj_section`,
  `TauCeti.fundamentalGroupMap_homotopyQuotientProj_comp_section`,
  `TauCeti.borel_fixed_point_and_free_quotient_witness`

## References

* Jaesung Kwon, *Non-vanishing mod $p$ of derived Hecke algebras of multiplicative groups over
  number fields, II*, arXiv:2610.21278 (2026) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Topology
open scoped ContinuousMap Topology.Homotopy unitInterval

namespace TauCeti
noncomputable section

/-! ### Borel homotopy quotient, projection, fiber inclusion, functoriality, and sections -/

section HomotopyQuotientBasic
/-- The **Borel homotopy quotient** `X_{hG} := EG ×_G X` of a `G`-set `X`. -/
@[expose] def homotopyQuotient (G X : Type*) [Group G] [MulAction G X] : Type _ :=
  BalancedProduct G (universalGSpace G) X

/-- Defining expression for `TauCeti.homotopyQuotient`. -/
theorem homotopyQuotient_def (G X : Type*) [Group G] [MulAction G X] :
    homotopyQuotient G X = BalancedProduct G (universalGSpace G) X := by rfl

/-- Quotient topology on `TauCeti.homotopyQuotient G X` inherited from `universalGSpace G × X`. -/
instance instTopologicalSpaceHomotopyQuotient (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] : TopologicalSpace (homotopyQuotient G X) :=
  inferInstanceAs (TopologicalSpace (BalancedProduct G (universalGSpace G) X))

/-- Equivalence class `[e, x]_G` in the Borel homotopy quotient `homotopyQuotient G X`. -/
@[expose] def homotopyQuotientMk (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (e : universalGSpace G) (x : X) : homotopyQuotient G X := BalancedProduct.mk G e x

/-- Defining expression for `TauCeti.homotopyQuotientMk`. -/
lemma homotopyQuotientMk_def (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (e : universalGSpace G) (x : X) : homotopyQuotientMk G e x = BalancedProduct.mk G e x := by rfl

/-- Balancing relation in `TauCeti.homotopyQuotient`: `[g • e, x]_G = [e, g⁻¹ • x]_G`. -/
@[simp, grind =] theorem homotopyQuotientMk_smul_left {G X : Type*} [Group G] [MulAction G X]
    (g : G) (e : universalGSpace G) (x : X) :
    homotopyQuotientMk G (g • e) x = homotopyQuotientMk G e (g⁻¹ • x) :=
  BalancedProduct.mk_smul_left g e x

/-- Two pairs represent the same point in `homotopyQuotient G X` iff they lie in one `G`-orbit. -/
theorem homotopyQuotientMk_eq_iff {G X : Type*} [Group G] [MulAction G X]
    {e e' : universalGSpace G} {x x' : X} :
    homotopyQuotientMk G e x = homotopyQuotientMk G e' x' ↔ ∃ g : G, g • e' = e ∧ g • x' = x :=
  BalancedProduct.mk_eq_mk_iff

/-- Uncurried `homotopyQuotientMk G` is surjective. -/
theorem homotopyQuotientMk_surjective (G X : Type*) [Group G] [MulAction G X] :
    Function.Surjective (Function.uncurry (homotopyQuotientMk G (X := X))) :=
  Quotient.mk''_surjective

/-- `homotopyQuotient G X` is nonempty whenever `X` is nonempty. -/
instance instNonemptyHomotopyQuotient {G X : Type*} [Group G] [MulAction G X] [Nonempty X] :
    Nonempty (homotopyQuotient G X) :=
  ⟨homotopyQuotientMk G (universalGSpaceBasepoint G) (Classical.arbitrary X)⟩
section Topological
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
/-- The uncurried quotient map `universalGSpace G × X → homotopyQuotient G X` is a quotient map. -/
theorem isQuotientMap_homotopyQuotientMk :
    IsQuotientMap (Function.uncurry (homotopyQuotientMk G (X := X))) := isQuotientMap_quot_mk

/-- The uncurried quotient map `universalGSpace G × X → homotopyQuotient G X` is continuous. -/
@[fun_prop] lemma continuous_uncurry_homotopyQuotientMk :
    Continuous (Function.uncurry (homotopyQuotientMk G (X := X))) :=
  (isQuotientMap_homotopyQuotientMk G X).continuous

/-- For `[ContinuousConstSMul G X]`, `uncurry (homotopyQuotientMk G)` is a quotient covering map. -/
theorem isQuotientCoveringMap_homotopyQuotientMk [ContinuousConstSMul G X] :
    IsQuotientCoveringMap (Function.uncurry (homotopyQuotientMk G (X := X))) G :=
  BalancedProduct.isQuotientCoveringMap_mk X (isQuotientCoveringMap_classifyingSpaceProj G)

/-- The canonical Borel projection `homotopyQuotient G X → classifyingSpace G`. -/
def homotopyQuotientProj : C(homotopyQuotient G X, classifyingSpace G) :=
  ⟨BalancedProduct.proj X (fun g e ↦ classifyingSpaceProj_smul g e),
    BalancedProduct.continuous_proj X _ (continuous_classifyingSpaceProj G)⟩

/-- Defining formula for the underlying function of `TauCeti.homotopyQuotientProj`. -/
lemma homotopyQuotientProj_def :
    (homotopyQuotientProj G X : homotopyQuotient G X → classifyingSpace G) =
      BalancedProduct.proj X (fun g e ↦ classifyingSpaceProj_smul g e) := by rfl

/-- When `X` is nonempty, `homotopyQuotientProj G X` is surjective onto `classifyingSpace G`. -/
theorem homotopyQuotientProj_surjective [Nonempty X] :
    Function.Surjective (homotopyQuotientProj G X) := fun b ↦
  let ⟨e, he⟩ := classifyingSpaceProj_surjective G b
  ⟨homotopyQuotientMk G e (Classical.arbitrary X), (BalancedProduct.proj_mk X _ e _).trans he⟩
end Topological

/-- Composing continuous maps into `universalGSpace G` and `X` with `TauCeti.homotopyQuotientMk`
yields a continuous map into `TauCeti.homotopyQuotient G X`. -/
@[fun_prop] lemma continuous_homotopyQuotientMk {G X Z : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Z] [MulAction G X] {f : Z → universalGSpace G} {k : Z → X}
    (hf : Continuous f) (hk : Continuous k) :
    Continuous (fun z ↦ homotopyQuotientMk G (f z) (k z)) :=
  (continuous_uncurry_homotopyQuotientMk G X).comp (hf.prodMk hk)

/-- Continuous maps out of `homotopyQuotient G X` agree once they agree on `homotopyQuotientMk`. -/
theorem homotopyQuotient_continuousMap_ext {G X Z : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Z] [MulAction G X] {f₁ f₂ : C(homotopyQuotient G X, Z)}
    (h : ∀ (e : universalGSpace G) (x : X),
      f₁ (homotopyQuotientMk G e x) = f₂ (homotopyQuotientMk G e x)) : f₁ = f₂ :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun ⟨e, x⟩ ↦ h e x

/-- `homotopyQuotient G X` is path-connected whenever `X` is path-connected. -/
instance instPathConnectedSpaceHomotopyQuotient {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [PathConnectedSpace X] : PathConnectedSpace (homotopyQuotient G X) :=
  (homotopyQuotientMk_surjective G X).pathConnectedSpace (continuous_uncurry_homotopyQuotientMk G X)

/-- `TauCeti.homotopyQuotientProj G X` sends `[e, x]_G` to `classifyingSpaceProj G e`. -/
@[simp, grind =] theorem homotopyQuotientProj_mk (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] (e : universalGSpace G) (x : X) :
    homotopyQuotientProj G X (homotopyQuotientMk G e x) = classifyingSpaceProj G e :=
  BalancedProduct.proj_mk X _ e x
section FiberIncl
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
/-- Canonical inclusion `X → homotopyQuotient G X` of the basepoint fiber. -/
def homotopyQuotientFiberIncl : C(X, homotopyQuotient G X) :=
  ⟨fun x ↦ homotopyQuotientMk G (universalGSpaceBasepoint G) x,
    continuous_homotopyQuotientMk continuous_const continuous_id⟩

/-- Defining evaluation formula for `TauCeti.homotopyQuotientFiberIncl`. -/
lemma homotopyQuotientFiberIncl_def (x : X) :
    homotopyQuotientFiberIncl G X x = homotopyQuotientMk G (universalGSpaceBasepoint G) x := by rfl

/-- The basepoint fiber inclusion lands in the fiber over `classifyingSpaceBasepoint G`. -/
@[simp, grind =] theorem homotopyQuotientProj_fiberIncl (x : X) :
    homotopyQuotientProj G X (homotopyQuotientFiberIncl G X x) = classifyingSpaceBasepoint G := by
  rw [homotopyQuotientFiberIncl_def, homotopyQuotientProj_mk,
    classifyingSpaceProj_universalGSpaceBasepoint]

/-- Composing `TauCeti.homotopyQuotientProj` with `TauCeti.homotopyQuotientFiberIncl` gives the
constant map at `classifyingSpaceBasepoint G`. -/
@[simp] theorem homotopyQuotientProj_comp_fiberIncl :
    (homotopyQuotientProj G X).comp (homotopyQuotientFiberIncl G X) =
      ContinuousMap.const X (classifyingSpaceBasepoint G) :=
  ContinuousMap.ext (homotopyQuotientProj_fiberIncl G X)

/-- Because `G` acts freely on `universalGSpace G`, `homotopyQuotientFiberIncl G X` is injective. -/
theorem homotopyQuotientFiberIncl_injective : Function.Injective (homotopyQuotientFiberIncl G X) :=
  fun _ _ h ↦ by
    rw [homotopyQuotientFiberIncl_def, homotopyQuotientFiberIncl_def] at h
    obtain ⟨g, hge, rfl⟩ := homotopyQuotientMk_eq_iff.mp h.symm
    rw [IsCancelSMul.eq_one_of_smul hge, one_smul]
end FiberIncl

/-- For any group `G` and nontrivial `G`-set `X`, `homotopyQuotient G X` is nontrivial. -/
instance instNontrivialHomotopyQuotient {G X : Type*} [Group G] [MulAction G X] [Nontrivial X] :
    Nontrivial (homotopyQuotient G X) :=
  let _ : TopologicalSpace X := ⊥; (homotopyQuotientFiberIncl_injective G X).nontrivial
end HomotopyQuotientBasic

section FunctorialityAndSections
section Map
variable {G H X Y : Type*} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction H Y]
/-- Equivariant functoriality of the Borel homotopy quotient along `(φ : G →* H, f : C(X, Y))`. -/
def homotopyQuotientMap (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) :
    C(homotopyQuotient G X, homotopyQuotient H Y) :=
  ⟨BalancedProduct.map φ φ.universalGSpaceMap f φ.universalGSpaceMap_smul hf,
    BalancedProduct.continuous_map φ φ.universalGSpaceMap f φ.universalGSpaceMap_smul hf
      φ.universalGSpaceMap.continuous f.continuous⟩

/-- Defining formula for the underlying function of `TauCeti.homotopyQuotientMap`. -/
lemma homotopyQuotientMap_def (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) :
    (homotopyQuotientMap φ f hf : homotopyQuotient G X → homotopyQuotient H Y) =
      BalancedProduct.map φ φ.universalGSpaceMap f φ.universalGSpaceMap_smul hf := by rfl

/-- `TauCeti.homotopyQuotientMap φ f hf` sends `[e, x]_G` to `[Eφ(e), f(x)]_H`. -/
@[simp, grind =] theorem homotopyQuotientMap_mk (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) (e : universalGSpace G) (x : X) :
    homotopyQuotientMap φ f hf (homotopyQuotientMk G e x) =
      homotopyQuotientMk H (φ.universalGSpaceMap e) (f x) :=
  BalancedProduct.map_mk φ φ.universalGSpaceMap f φ.universalGSpaceMap_smul hf e x

/-- `TauCeti.homotopyQuotientMap` sends the identity pair `(MonoidHom.id G, ContinuousMap.id X)`
to the identity map on `homotopyQuotient G X`. -/
@[simp] theorem homotopyQuotientMap_id :
    homotopyQuotientMap (MonoidHom.id G) (ContinuousMap.id X)
      (fun (g : G) (x : X) ↦ (rfl : ContinuousMap.id X (g • x) = MonoidHom.id G g • x)) =
      ContinuousMap.id (homotopyQuotient G X) :=
  homotopyQuotient_continuousMap_ext fun e x ↦ (homotopyQuotientMap_mk _ _ _ e x).trans (by simp)

/-- `TauCeti.homotopyQuotientMap` respects composition of homomorphisms and equivariant maps. -/
theorem homotopyQuotientMap_comp {K Z : Type*} [Group K] [TopologicalSpace Z] [MulAction K Z]
    (ψ : H →* K) (g : C(Y, Z)) (hg : ∀ (h : H) (y : Y), g (h • y) = ψ h • g y)
    (φ : G →* H) (f : C(X, Y)) (hf : ∀ (γ : G) (x : X), f (γ • x) = φ γ • f x) :
    homotopyQuotientMap (ψ.comp φ) (g.comp f)
        (fun γ x ↦ by simp only [ContinuousMap.comp_apply, MonoidHom.comp_apply, hf, hg]) =
      (homotopyQuotientMap ψ g hg).comp (homotopyQuotientMap φ f hf) :=
  homotopyQuotient_continuousMap_ext fun _ _ ↦ by simp

/-- `TauCeti.homotopyQuotientMap` lies over `φ.classifyingSpaceMap` pointwise. -/
@[simp, grind =] theorem homotopyQuotientProj_map (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) (z : homotopyQuotient G X) :
    homotopyQuotientProj H Y (homotopyQuotientMap φ f hf z) =
      φ.classifyingSpaceMap (homotopyQuotientProj G X z) :=
  Quotient.inductionOn z fun ⟨e, x⟩ ↦ by
    change homotopyQuotientProj H Y (homotopyQuotientMap φ f hf (homotopyQuotientMk G e x)) =
      φ.classifyingSpaceMap (homotopyQuotientProj G X (homotopyQuotientMk G e x)); simp

/-- Naturality square relating `TauCeti.homotopyQuotientMap` and `TauCeti.homotopyQuotientProj`
as continuous maps. -/
@[simp] theorem homotopyQuotientProj_comp_map (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) :
    (homotopyQuotientProj H Y).comp (homotopyQuotientMap φ f hf) =
      φ.classifyingSpaceMap.comp (homotopyQuotientProj G X) :=
  ContinuousMap.ext (homotopyQuotientProj_map φ f hf)

/-- `TauCeti.homotopyQuotientMap` intertwines the basepoint fiber inclusions pointwise. -/
@[simp, grind =] theorem homotopyQuotientMap_fiberIncl (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) (x : X) :
    homotopyQuotientMap φ f hf (homotopyQuotientFiberIncl G X x) =
      homotopyQuotientFiberIncl H Y (f x) := by simp [homotopyQuotientFiberIncl_def]

/-- Naturality square relating `TauCeti.homotopyQuotientMap` and
`TauCeti.homotopyQuotientFiberIncl` as continuous maps. -/
@[simp] theorem homotopyQuotientMap_comp_fiberIncl (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) :
    (homotopyQuotientMap φ f hf).comp (homotopyQuotientFiberIncl G X) =
      (homotopyQuotientFiberIncl H Y).comp f :=
  ContinuousMap.ext (homotopyQuotientMap_fiberIncl φ f hf)
end Map

section Section
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {x₀ : X}
/-- Any `G`-fixed point `x₀` induces a global continuous section of `homotopyQuotientProj G X`. -/
def homotopyQuotientSection (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    C(classifyingSpace G, homotopyQuotient G X) :=
  classifyingSpaceLift ⟨fun e ↦ homotopyQuotientMk G e x₀,
    continuous_homotopyQuotientMk continuous_id continuous_const⟩
    fun g e ↦ by dsimp; rw [homotopyQuotientMk_smul_left, hx₀ g⁻¹]

/-- Defining expression for `TauCeti.homotopyQuotientSection`. -/
lemma homotopyQuotientSection_def (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    homotopyQuotientSection hx₀ = classifyingSpaceLift ⟨fun e ↦ homotopyQuotientMk G e x₀,
      continuous_homotopyQuotientMk continuous_id continuous_const⟩
      (fun g e ↦ by dsimp; rw [homotopyQuotientMk_smul_left, hx₀ g⁻¹]) := by rfl

/-- Evaluating `TauCeti.homotopyQuotientSection` on `classifyingSpaceProj G e` yields
`[e, x₀]_G`. -/
@[simp, grind =] theorem homotopyQuotientSection_proj (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (e : universalGSpace G) :
    homotopyQuotientSection hx₀ (classifyingSpaceProj G e) = homotopyQuotientMk G e x₀ :=
  classifyingSpaceLift_apply _ _ e

/-- `TauCeti.homotopyQuotientSection` is a right inverse to `TauCeti.homotopyQuotientProj`
pointwise. -/
@[simp, grind =] theorem homotopyQuotientProj_section (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (b : classifyingSpace G) : homotopyQuotientProj G X (homotopyQuotientSection hx₀ b) = b := by
  obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G b
  rw [homotopyQuotientSection_proj, homotopyQuotientProj_mk]

/-- `TauCeti.homotopyQuotientSection` is a right inverse to `TauCeti.homotopyQuotientProj` as a
continuous map. -/
@[simp, grind =] theorem homotopyQuotientProj_comp_section (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    (homotopyQuotientProj G X).comp (homotopyQuotientSection hx₀) =
      ContinuousMap.id (classifyingSpace G) := ContinuousMap.ext (homotopyQuotientProj_section hx₀)

/-- `TauCeti.homotopyQuotientSection` sends `classifyingSpaceBasepoint G` to
`homotopyQuotientFiberIncl G X x₀`. -/
@[simp, grind =] theorem homotopyQuotientSection_basepoint (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    homotopyQuotientSection hx₀ (classifyingSpaceBasepoint G) =
      homotopyQuotientFiberIncl G X x₀ := by
  rw [← classifyingSpaceProj_universalGSpaceBasepoint, homotopyQuotientSection_proj,
    homotopyQuotientFiberIncl_def]
end Section
end FunctorialityAndSections

/-! ### Borel fibration structure, fiber homeomorphisms, and structural identifications -/

section BorelFibrationAndIdentifications
section FiberAndTrivialization
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
/-- Local trivialization of `homotopyQuotientProj G X` around `classifyingSpaceProj G e₀`. -/
def homotopyQuotientTrivialization (e₀ : universalGSpace G) :
    Bundle.Trivialization X (homotopyQuotientProj G X) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).balancedProductTrivialization X e₀

/-- `classifyingSpaceProj G e₀` lies in the base set of `homotopyQuotientTrivialization G X e₀`. -/
theorem mem_homotopyQuotientTrivialization_baseSet_self (e₀ : universalGSpace G) :
    classifyingSpaceProj G e₀ ∈ (homotopyQuotientTrivialization G X e₀).baseSet :=
  (isQuotientCoveringMap_classifyingSpaceProj G).mem_balancedProductTrivialization_baseSet_self X e₀

/-- Every `b : classifyingSpace G` lies in a local trivialization of `homotopyQuotientProj G X`. -/
theorem exists_homotopyQuotientTrivialization (b : classifyingSpace G) :
    ∃ t : Bundle.Trivialization X (homotopyQuotientProj G X), b ∈ t.baseSet :=
  (isQuotientCoveringMap_classifyingSpaceProj G).exists_balancedProductTrivialization X b

/-- `homotopyQuotientProj G X` satisfies the homotopy lifting property for every cube `κ → I`. -/
theorem hasHomotopyLiftingProperty_homotopyQuotientProj_cube (κ : Type*) [Finite κ] :
    HasHomotopyLiftingProperty (homotopyQuotientProj G X) (κ → I) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).hasHomotopyLiftingProperty_balancedProductProj_cube
    X κ

/-- Canonical homeomorphism `X ≃ₜ homotopyQuotientProj G X ⁻¹' {classifyingSpaceProj G e}`. -/
def homotopyQuotientFiberHomeomorphAt (e : universalGSpace G) :
    X ≃ₜ homotopyQuotientProj G X ⁻¹' {classifyingSpaceProj G e} :=
  (isQuotientCoveringMap_classifyingSpaceProj G).balancedProductFiberHomeomorph X e

/-- Defining formula for the underlying point of `TauCeti.homotopyQuotientFiberHomeomorphAt`. -/
lemma homotopyQuotientFiberHomeomorphAt_def (e : universalGSpace G) (x : X) :
    (homotopyQuotientFiberHomeomorphAt G X e x : homotopyQuotient G X) =
      homotopyQuotientMk G e x :=
  (isQuotientCoveringMap_classifyingSpaceProj G).balancedProductFiberHomeomorph_apply_coe X e x

/-- Coercing `TauCeti.homotopyQuotientFiberHomeomorphAt` at `x` to `homotopyQuotient G X` yields
`[e, x]_G`. -/
@[simp, grind =] theorem homotopyQuotientFiberHomeomorphAt_apply_coe (e : universalGSpace G)
    (x : X) : (homotopyQuotientFiberHomeomorphAt G X e x : homotopyQuotient G X) =
      homotopyQuotientMk G e x := homotopyQuotientFiberHomeomorphAt_def G X e x

/-- The inverse of `TauCeti.homotopyQuotientFiberHomeomorphAt` sends `[e, x]_G` back to `x`. -/
@[simp, grind =] theorem homotopyQuotientFiberHomeomorphAt_symm_mk (e : universalGSpace G) (x : X) :
    (homotopyQuotientFiberHomeomorphAt G X e).symm
      ⟨homotopyQuotientMk G e x, homotopyQuotientProj_mk G e x⟩ = x :=
  (homotopyQuotientFiberHomeomorphAt G X e).symm_apply_eq.mpr
    (Subtype.ext (homotopyQuotientFiberHomeomorphAt_apply_coe G X e x).symm)

/-- Canonical homeomorphism `X ≃ₜ homotopyQuotientProj G X ⁻¹' {classifyingSpaceBasepoint G}`. -/
def homotopyQuotientFiberHomeomorph :
    X ≃ₜ homotopyQuotientProj G X ⁻¹' {classifyingSpaceBasepoint G} :=
  have hmem : ∀ z : homotopyQuotientProj G X ⁻¹' {classifyingSpaceBasepoint G},
      z.val ∈ homotopyQuotientProj G X ⁻¹' {classifyingSpaceProj G (universalGSpaceBasepoint G)} :=
    fun _ ↦ by simp [classifyingSpaceProj_universalGSpaceBasepoint]
  { toFun := fun x ↦ ⟨homotopyQuotientFiberIncl G X x, homotopyQuotientProj_fiberIncl G X x⟩
    invFun := fun z ↦ (homotopyQuotientFiberHomeomorphAt G X (universalGSpaceBasepoint G)).symm
      ⟨z.val, hmem z⟩
    left_inv := fun x ↦ homotopyQuotientFiberHomeomorphAt_symm_mk G X (universalGSpaceBasepoint G) x
    right_inv := fun z ↦ Subtype.ext <| by
      have hval := congrArg Subtype.val
        ((homotopyQuotientFiberHomeomorphAt G X (universalGSpaceBasepoint G)).apply_symm_apply
          ⟨z.val, hmem z⟩)
      rwa [homotopyQuotientFiberHomeomorphAt_apply_coe, ← homotopyQuotientFiberIncl_def] at hval
    continuous_toFun := Continuous.subtype_mk (homotopyQuotientFiberIncl G X).continuous _
    continuous_invFun :=
      (homotopyQuotientFiberHomeomorphAt G X (universalGSpaceBasepoint G)).symm.continuous.comp
        (Continuous.subtype_mk continuous_subtypeVal _) }

/-- Defining formula for the underlying point of `TauCeti.homotopyQuotientFiberHomeomorph`. -/
lemma homotopyQuotientFiberHomeomorph_def (x : X) :
    (homotopyQuotientFiberHomeomorph G X x : homotopyQuotient G X) =
      homotopyQuotientFiberIncl G X x := by rfl

/-- Coercing `TauCeti.homotopyQuotientFiberHomeomorph` at `x` to `homotopyQuotient G X` yields
`homotopyQuotientFiberIncl G X x`. -/
@[simp, grind =] theorem homotopyQuotientFiberHomeomorph_apply_coe (x : X) :
    (homotopyQuotientFiberHomeomorph G X x : homotopyQuotient G X) =
      homotopyQuotientFiberIncl G X x := by rfl

/-- The inverse of `TauCeti.homotopyQuotientFiberHomeomorph` sends
`homotopyQuotientFiberIncl G X x` back to `x`. -/
@[simp, grind =] theorem homotopyQuotientFiberHomeomorph_symm_fiberIncl (x : X) :
    (homotopyQuotientFiberHomeomorph G X).symm
      ⟨homotopyQuotientFiberIncl G X x, homotopyQuotientProj_fiberIncl G X x⟩ = x :=
  (homotopyQuotientFiberHomeomorph G X).symm_apply_eq.mpr (Subtype.ext (by rfl))
end FiberAndTrivialization

/-- For `G, X : Type u` with `[ContinuousConstSMul G X]`, `homotopyQuotientProj G X` is Serre. -/
theorem mem_serreFibrations_homotopyQuotientProj.{u} (G X : Type u) [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    TauCeti.TopCat.serreFibrations
      (_root_.TopCat.ofHom (homotopyQuotientProj G X) :
        _root_.TopCat.of (homotopyQuotient G X) ⟶ _root_.TopCat.of (classifyingSpace G)) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).mem_serreFibrations_balancedProductProj X
section StructuralHomeomorphisms
section UniqueFiber
variable (G P : Type*) [Group G] [TopologicalSpace P] [MulAction G P] [Unique P]
/-- For any `Unique` topological space `P`, `homotopyQuotient G P ≃ₜ classifyingSpace G`. -/
def homotopyQuotientUniqueHomeomorph : homotopyQuotient G P ≃ₜ classifyingSpace G :=
  have hdef : (default : P) ∈ MulAction.fixedPoints G P := fun _ ↦ Subsingleton.elim _ _
  { toFun := homotopyQuotientProj G P, invFun := homotopyQuotientSection hdef
    left_inv := fun z ↦ Quotient.inductionOn z fun ⟨e, p⟩ ↦ by
      change homotopyQuotientSection hdef (homotopyQuotientProj G P (homotopyQuotientMk G e p)) =
        homotopyQuotientMk G e p
      rw [homotopyQuotientProj_mk, homotopyQuotientSection_proj, Subsingleton.elim (default : P) p]
    right_inv := homotopyQuotientProj_section hdef
    continuous_toFun := (homotopyQuotientProj G P).continuous
    continuous_invFun := (homotopyQuotientSection hdef).continuous }

/-- Defining evaluation formula for `TauCeti.homotopyQuotientUniqueHomeomorph`. -/
lemma homotopyQuotientUniqueHomeomorph_def (z : homotopyQuotient G P) :
    homotopyQuotientUniqueHomeomorph G P z = homotopyQuotientProj G P z := by rfl

/-- `TauCeti.homotopyQuotientUniqueHomeomorph` sends `[e, p]_G` to `classifyingSpaceProj G e`. -/
@[simp, grind =] theorem homotopyQuotientUniqueHomeomorph_mk (e : universalGSpace G) (p : P) :
    homotopyQuotientUniqueHomeomorph G P (homotopyQuotientMk G e p) = classifyingSpaceProj G e :=
  homotopyQuotientProj_mk G e p

/-- The inverse of `TauCeti.homotopyQuotientUniqueHomeomorph` sends `classifyingSpaceProj G e`
to `[e, default]_G`. -/
@[simp, grind =] theorem homotopyQuotientUniqueHomeomorph_symm_proj (e : universalGSpace G) :
    (homotopyQuotientUniqueHomeomorph G P).symm (classifyingSpaceProj G e) =
      homotopyQuotientMk G e default := homotopyQuotientSection_proj _ e

/-- The inverse of `TauCeti.homotopyQuotientUniqueHomeomorph` sends `classifyingSpaceBasepoint G`
to `homotopyQuotientFiberIncl G P default`. -/
@[simp, grind =] theorem homotopyQuotientUniqueHomeomorph_symm_basepoint :
    (homotopyQuotientUniqueHomeomorph G P).symm (classifyingSpaceBasepoint G) =
      homotopyQuotientFiberIncl G P default := homotopyQuotientSection_basepoint _
end UniqueFiber

section TrivialAction
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  (htriv : ∀ (g : G) (x : X), g • x = x)
/-- When `G` acts trivially on `X`, `homotopyQuotient G X ≃ₜ classifyingSpace G × X`. -/
def homotopyQuotientOfTrivialActionHomeomorph : homotopyQuotient G X ≃ₜ classifyingSpace G × X :=
  have hinv (e : universalGSpace G) (x : X) :
      homotopyQuotientMk G
        (Function.surjInv (classifyingSpaceProj_surjective G) (classifyingSpaceProj G e)) x =
        homotopyQuotientMk G e x := by
    have hp := Function.surjInv_eq (classifyingSpaceProj_surjective G) (classifyingSpaceProj G e)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (classifyingSpaceProj_eq_iff.mp hp)
    rw [← hg, homotopyQuotientMk_smul_left, htriv]
  { toFun := Quotient.lift (fun p : universalGSpace G × X ↦ (classifyingSpaceProj G p.1, p.2))
      fun ⟨_, _⟩ ⟨_, _⟩ ⟨g, hg⟩ ↦ by
        dsimp at hg ⊢; injection hg with he hx; subst he hx; rw [classifyingSpaceProj_smul, htriv]
    invFun := fun bx ↦
      homotopyQuotientMk G (Function.surjInv (classifyingSpaceProj_surjective G) bx.1) bx.2
    left_inv := fun z ↦ Quotient.inductionOn z fun ⟨e, x⟩ ↦ hinv e x
    right_inv := fun ⟨b, _⟩ ↦
      Prod.ext (Function.surjInv_eq (classifyingSpaceProj_surjective G) b) rfl
    continuous_toFun := ((continuous_classifyingSpaceProj G).prodMap continuous_id).quotient_lift _
    continuous_invFun :=
      (((isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.prodMap
        (IsOpenQuotientMap.id (X := X))).isQuotientMap).continuous_iff.mpr
        ((continuous_uncurry_homotopyQuotientMk G X).congr fun ⟨e, x⟩ ↦ (hinv e x).symm) }

/-- Defining evaluation formula for `TauCeti.homotopyQuotientOfTrivialActionHomeomorph`. -/
lemma homotopyQuotientOfTrivialActionHomeomorph_def (e : universalGSpace G) (x : X) :
    homotopyQuotientOfTrivialActionHomeomorph htriv (homotopyQuotientMk G e x) =
      (classifyingSpaceProj G e, x) := by rfl

/-- `TauCeti.homotopyQuotientOfTrivialActionHomeomorph` sends `[e, x]_G` to
`(classifyingSpaceProj G e, x)`. -/
@[simp, grind =] theorem homotopyQuotientOfTrivialActionHomeomorph_mk (e : universalGSpace G)
    (x : X) : homotopyQuotientOfTrivialActionHomeomorph htriv (homotopyQuotientMk G e x) =
      (classifyingSpaceProj G e, x) := by rfl

/-- The inverse of `TauCeti.homotopyQuotientOfTrivialActionHomeomorph` sends
`(classifyingSpaceProj G e, x)` to `[e, x]_G`. -/
@[simp, grind =] theorem homotopyQuotientOfTrivialActionHomeomorph_symm_mk (e : universalGSpace G)
    (x : X) : (homotopyQuotientOfTrivialActionHomeomorph htriv).symm (classifyingSpaceProj G e, x) =
      homotopyQuotientMk G e x :=
  (homotopyQuotientOfTrivialActionHomeomorph htriv).symm_apply_eq.mpr (by rfl)

/-- The first coordinate of `TauCeti.homotopyQuotientOfTrivialActionHomeomorph` agrees with
`TauCeti.homotopyQuotientProj`. -/
@[simp, grind =] theorem homotopyQuotientOfTrivialActionHomeomorph_fst (z : homotopyQuotient G X) :
    (homotopyQuotientOfTrivialActionHomeomorph htriv z).1 = homotopyQuotientProj G X z :=
  Quotient.inductionOn z fun ⟨e, x⟩ ↦
    (congrArg Prod.fst (homotopyQuotientOfTrivialActionHomeomorph_mk htriv e x)).trans
      (homotopyQuotientProj_mk G e x).symm
end TrivialAction

section SelfTorsor
variable (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
/-- For discrete `G`, `homotopyQuotient G G ≃ₜ universalGSpace G` via `[e, g]_G ↦ g⁻¹ • e`. -/
def homotopyQuotientSelfHomeomorph : homotopyQuotient G G ≃ₜ universalGSpace G :=
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (universalGSpace G) :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  BalancedProduct.homeomorphSelf

/-- Defining expression for `TauCeti.homotopyQuotientSelfHomeomorph`. -/
lemma homotopyQuotientSelfHomeomorph_def :
    homotopyQuotientSelfHomeomorph G = @BalancedProduct.homeomorphSelf (universalGSpace G) G _ _ _ _
      ⟨continuous_of_discreteTopology⟩
      ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩ := by rfl

/-- `TauCeti.homotopyQuotientSelfHomeomorph` sends `[e, g]_G` to `g⁻¹ • e`. -/
@[simp, grind =] theorem homotopyQuotientSelfHomeomorph_mk (e : universalGSpace G) (g : G) :
    homotopyQuotientSelfHomeomorph G (homotopyQuotientMk G e g) = g⁻¹ • e :=
  @BalancedProduct.homeomorphSelf_mk (universalGSpace G) G _ _ _ _ ⟨continuous_of_discreteTopology⟩
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩ e g

/-- The inverse of `TauCeti.homotopyQuotientSelfHomeomorph` sends `e : universalGSpace G` to
`[e, 1]_G`. -/
@[simp, grind =] theorem homotopyQuotientSelfHomeomorph_symm_apply (e : universalGSpace G) :
    (homotopyQuotientSelfHomeomorph G).symm e = homotopyQuotientMk G e 1 :=
  @BalancedProduct.homeomorphSelf_symm_apply (universalGSpace G) G _ _ _ _
    ⟨continuous_of_discreteTopology⟩
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩ e

/-- `TauCeti.homotopyQuotientSelfHomeomorph` sends `[e₀, 1]_G` to `universalGSpaceBasepoint G`. -/
@[simp, grind =] theorem homotopyQuotientSelfHomeomorph_fiberIncl_one :
    homotopyQuotientSelfHomeomorph G (homotopyQuotientFiberIncl G G 1) =
      universalGSpaceBasepoint G := by
  rw [homotopyQuotientFiberIncl_def, homotopyQuotientSelfHomeomorph_mk, inv_one, one_smul]

/-- `(homotopyQuotientSelfHomeomorph G).symm` sends `universalGSpaceBasepoint G` to `[e₀, 1]_G`. -/
@[grind =] theorem homotopyQuotientSelfHomeomorph_symm_basepoint :
    (homotopyQuotientSelfHomeomorph G).symm (universalGSpaceBasepoint G) =
      homotopyQuotientFiberIncl G G 1 := by
  rw [homotopyQuotientSelfHomeomorph_symm_apply, homotopyQuotientFiberIncl_def]

/-- `TauCeti.homotopyQuotientSelfHomeomorph` intertwines `homotopyQuotientProj G G` with
`classifyingSpaceProj G`. -/
@[simp, grind =] theorem classifyingSpaceProj_homotopyQuotientSelfHomeomorph
    (z : homotopyQuotient G G) :
    classifyingSpaceProj G (homotopyQuotientSelfHomeomorph G z) = homotopyQuotientProj G G z :=
  Quotient.inductionOn z fun ⟨e, g⟩ ↦ by
    change classifyingSpaceProj G (homotopyQuotientSelfHomeomorph G (homotopyQuotientMk G e g)) =
      homotopyQuotientProj G G (homotopyQuotientMk G e g)
    rw [homotopyQuotientSelfHomeomorph_mk, classifyingSpaceProj_smul, homotopyQuotientProj_mk]

/-- For any discrete group `G`, `homotopyQuotient G G` is contractible. -/
instance instContractibleSpaceHomotopyQuotientSelf : ContractibleSpace (homotopyQuotient G G) :=
  (homotopyQuotientSelfHomeomorph G).contractibleSpace
end SelfTorsor
end StructuralHomeomorphisms
end BorelFibrationAndIdentifications

/-! ### Equivariant homotopy invariance, weak equivalence invariance, and exactness -/

section HomotopyInvariance
variable {G G' X Y : Type*} [Group G] [Group G'] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G' Y] (φ : G →* G') {f₀ f₁ : C(X, Y)}
  (hf₀ : ∀ (g : G) (x : X), f₀ (g • x) = φ g • f₀ x)
  (hf₁ : ∀ (g : G) (x : X), f₁ (g • x) = φ g • f₁ x)
/-- Descent of a `φ`-equivariant homotopy `H : f₀.Homotopy f₁` via `IsQuotientMap.liftHomotopy`. -/
def homotopyQuotientHomotopy (H : f₀.Homotopy f₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = φ g • H (t, x)) :
    (homotopyQuotientMap φ f₀ hf₀).Homotopy (homotopyQuotientMap φ f₁ hf₁) :=
  let up (f : C(X, Y)) : C(universalGSpace G × X, homotopyQuotient G' Y) :=
    ⟨fun p ↦ homotopyQuotientMk G' (φ.universalGSpaceMap p.1) (f p.2),
      continuous_homotopyQuotientMk (φ.universalGSpaceMap.continuous.comp continuous_fst)
        (f.continuous.comp continuous_snd)⟩
  let F : (up f₀).Homotopy (up f₁) :=
    { toFun := fun tp ↦ homotopyQuotientMk G' (φ.universalGSpaceMap tp.2.1) (H (tp.1, tp.2.2))
      continuous_toFun := continuous_homotopyQuotientMk
        (φ.universalGSpaceMap.continuous.comp (continuous_fst.comp continuous_snd))
        (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨_, _⟩ ↦ by simp [up], map_one_left := fun ⟨_, _⟩ ↦ by simp [up] }
  (isQuotientMap_homotopyQuotientMk G X).liftHomotopy F
    (fun t ⟨_, _⟩ ⟨e₂, x₂⟩ hq ↦ by
      obtain ⟨g, rfl, rfl⟩ := homotopyQuotientMk_eq_iff.mp hq
      change homotopyQuotientMk G' (φ.universalGSpaceMap (g • e₂)) (H (t, g • x₂)) =
        homotopyQuotientMk G' (φ.universalGSpaceMap e₂) (H (t, x₂))
      rw [φ.universalGSpaceMap_smul, hH, homotopyQuotientMk_smul_left, inv_smul_smul])
    (fun ⟨e, x⟩ ↦ homotopyQuotientMap_mk φ f₀ hf₀ e x)
    (fun ⟨e, x⟩ ↦ homotopyQuotientMap_mk φ f₁ hf₁ e x)

/-- Defining evaluation formula for `TauCeti.homotopyQuotientHomotopy`. -/
lemma homotopyQuotientHomotopy_def (H : f₀.Homotopy f₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = φ g • H (t, x))
    (t : I) (e : universalGSpace G) (x : X) :
    homotopyQuotientHomotopy φ hf₀ hf₁ H hH (t, homotopyQuotientMk G e x) =
      homotopyQuotientMk G' (φ.universalGSpaceMap e) (H (t, x)) :=
  (isQuotientMap_homotopyQuotientMk G X).liftHomotopy_apply _ _ _ _ t (e, x)

/-- Evaluating `TauCeti.homotopyQuotientHomotopy` on `(t, [e, x]_G)` yields
`[Eφ(e), H(t, x)]_{G'}`. -/
@[simp, grind =] theorem homotopyQuotientHomotopy_mk (H : f₀.Homotopy f₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = φ g • H (t, x))
    (t : I) (e : universalGSpace G) (x : X) :
    homotopyQuotientHomotopy φ hf₀ hf₁ H hH (t, homotopyQuotientMk G e x) =
      homotopyQuotientMk G' (φ.universalGSpaceMap e) (H (t, x)) :=
  homotopyQuotientHomotopy_def φ hf₀ hf₁ H hH t e x

/-- `TauCeti.homotopyQuotientHomotopy` is a fiberwise homotopy lying over
`φ.classifyingSpaceMap`. -/
@[simp, grind =] theorem homotopyQuotientProj_homotopyQuotientHomotopy (H : f₀.Homotopy f₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = φ g • H (t, x))
    (t : I) (z : homotopyQuotient G X) :
    homotopyQuotientProj G' Y (homotopyQuotientHomotopy φ hf₀ hf₁ H hH (t, z)) =
      φ.classifyingSpaceMap (homotopyQuotientProj G X z) :=
  Quotient.inductionOn z fun ⟨e, x⟩ ↦ by
    change homotopyQuotientProj G' Y
        (homotopyQuotientHomotopy φ hf₀ hf₁ H hH (t, homotopyQuotientMk G e x)) =
      φ.classifyingSpaceMap (homotopyQuotientProj G X (homotopyQuotientMk G e x)); simp

/-- `φ`-equivariant maps joined by a `φ`-equivariant homotopy induce homotopic Borel maps. -/
theorem homotopyQuotientMap_homotopic (H : f₀.Homotopy f₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = φ g • H (t, x)) :
    (homotopyQuotientMap φ f₀ hf₀).Homotopic (homotopyQuotientMap φ f₁ hf₁) :=
  ⟨homotopyQuotientHomotopy φ hf₀ hf₁ H hH⟩
end HomotopyInvariance

section HomotopyEquivInvariance
variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
  (f' : C(Y, X)) (hf' : ∀ (g : G) (y : Y), f' (g • y) = g • f' y)
  (H₁ : (f'.comp f).Homotopy (ContinuousMap.id X))
  (hH₁ : ∀ (t : I) (g : G) (x : X), H₁ (t, g • x) = g • H₁ (t, x))
  (H₂ : (f.comp f').Homotopy (ContinuousMap.id Y))
  (hH₂ : ∀ (t : I) (g : G) (y : Y), H₂ (t, g • y) = g • H₂ (t, y))
/-- A `G`-equivariant homotopy equivalence gives `homotopyQuotient G X ≃ₕ homotopyQuotient G Y`. -/
def homotopyQuotientHomotopyEquiv : homotopyQuotient G X ≃ₕ homotopyQuotient G Y where
  toFun := homotopyQuotientMap (MonoidHom.id G) f hf
  invFun := homotopyQuotientMap (MonoidHom.id G) f' hf'
  left_inv := by
    rw [← homotopyQuotientMap_comp (MonoidHom.id G) f' hf' (MonoidHom.id G) f hf,
      ← homotopyQuotientMap_id (G := G) (X := X)]
    exact homotopyQuotientMap_homotopic (MonoidHom.id G) _ _ H₁ hH₁
  right_inv := by
    rw [← homotopyQuotientMap_comp (MonoidHom.id G) f hf (MonoidHom.id G) f' hf',
      ← homotopyQuotientMap_id (G := G) (X := Y)]
    exact homotopyQuotientMap_homotopic (MonoidHom.id G) _ _ H₂ hH₂

/-- Defining formula for the forward map of `TauCeti.homotopyQuotientHomotopyEquiv`. -/
lemma homotopyQuotientHomotopyEquiv_def :
    (homotopyQuotientHomotopyEquiv f hf f' hf' H₁ hH₁ H₂ hH₂).toFun =
      homotopyQuotientMap (MonoidHom.id G) f hf := by rfl

/-- The forward map of `TauCeti.homotopyQuotientHomotopyEquiv` is
`homotopyQuotientMap (MonoidHom.id G) f hf`. -/
@[simp] theorem homotopyQuotientHomotopyEquiv_toFun :
    (homotopyQuotientHomotopyEquiv f hf f' hf' H₁ hH₁ H₂ hH₂).toFun =
      homotopyQuotientMap (MonoidHom.id G) f hf := by rfl

/-- The inverse map of `TauCeti.homotopyQuotientHomotopyEquiv` is
`homotopyQuotientMap (MonoidHom.id G) f' hf'`. -/
@[simp] theorem homotopyQuotientHomotopyEquiv_invFun :
    (homotopyQuotientHomotopyEquiv f hf f' hf' H₁ hH₁ H₂ hH₂).invFun =
      homotopyQuotientMap (MonoidHom.id G) f' hf' := by rfl

/-- The forward map of `homotopyQuotientHomotopyEquiv` commutes with `homotopyQuotientProj`. -/
@[grind =] theorem homotopyQuotientProj_homotopyQuotientHomotopyEquiv
    (z : homotopyQuotient G X) :
    homotopyQuotientProj G Y (homotopyQuotientHomotopyEquiv f hf f' hf' H₁ hH₁ H₂ hH₂ z) =
      homotopyQuotientProj G X z := by
  change homotopyQuotientProj G Y (homotopyQuotientMap (MonoidHom.id G) f hf z) = _
  rw [homotopyQuotientProj_map, MonoidHom.classifyingSpaceMap_id, ContinuousMap.id_apply]

/-- The inverse map of `TauCeti.homotopyQuotientHomotopyEquiv` commutes with
`TauCeti.homotopyQuotientProj`. -/
@[simp, grind =] theorem homotopyQuotientProj_homotopyQuotientHomotopyEquiv_symm
    (w : homotopyQuotient G Y) :
    homotopyQuotientProj G X ((homotopyQuotientHomotopyEquiv f hf f' hf' H₁ hH₁ H₂ hH₂).symm w) =
      homotopyQuotientProj G Y w := by
  change homotopyQuotientProj G X (homotopyQuotientMap (MonoidHom.id G) f' hf' w) = _
  rw [homotopyQuotientProj_map, MonoidHom.classifyingSpaceMap_id, ContinuousMap.id_apply]
end HomotopyEquivInvariance

section WeakEquivalenceInvariance
universe u
/-- **Equivariant weak-equivalence invariance**: for `G, X, Y : Type u` with continuous
`G`-translations, any `G`-equivariant weak homotopy equivalence `f : C(X, Y)` induces a weak
homotopy equivalence `homotopyQuotientMap (MonoidHom.id G) f hf`. -/
theorem isWeakHomotopyEquivalence_homotopyQuotientMap {G X Y : Type u} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hf_whe : f.IsWeakHomotopyEquivalence) :
    (homotopyQuotientMap (MonoidHom.id G) f hf).IsWeakHomotopyEquivalence := by
  let pX : _root_.TopCat.of (homotopyQuotient G X) ⟶ _root_.TopCat.of (classifyingSpace G) :=
    _root_.TopCat.ofHom (homotopyQuotientProj G X)
  let pY : _root_.TopCat.of (homotopyQuotient G Y) ⟶ _root_.TopCat.of (classifyingSpace G) :=
    _root_.TopCat.ofHom (homotopyQuotientProj G Y)
  let F : _root_.TopCat.of (homotopyQuotient G X) ⟶ _root_.TopCat.of (homotopyQuotient G Y) :=
    _root_.TopCat.ofHom (homotopyQuotientMap (MonoidHom.id G) f hf)
  have hsq_eq : F ≫ pY = pX ≫ 𝟙 (_root_.TopCat.of (classifyingSpace G)) := by
    ext z; change homotopyQuotientProj G Y (homotopyQuotientMap (MonoidHom.id G) f hf z) =
      homotopyQuotientProj G X z
    rw [homotopyQuotientProj_map, MonoidHom.classifyingSpaceMap_id, ContinuousMap.id_apply]
  let sq : CommSq F pX pY (𝟙 (_root_.TopCat.of (classifyingSpace G))) := ⟨hsq_eq⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq
    (mem_serreFibrations_homotopyQuotientProj G X) (mem_serreFibrations_homotopyQuotientProj G Y)
    sq ContinuousMap.IsWeakHomotopyEquivalence.id fun b ↦ ?_
  obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G b
  let φX := homotopyQuotientFiberHomeomorphAt G X e
  let φY := homotopyQuotientFiberHomeomorphAt G Y e
  let jY : C(Y,
      pY.fiber ((𝟙 (_root_.TopCat.of (classifyingSpace G))) (classifyingSpaceProj G e))) :=
    ⟨fun y ↦ φY y, φY.continuous⟩
  let iX : C(pX.fiber (classifyingSpaceProj G e), X) := ⟨fun z ↦ φX.symm z, φX.symm.continuous⟩
  have hfib_eq : (sq.fiberMap (classifyingSpaceProj G e)).hom = (jY.comp f).comp iX := by
    ext z; obtain ⟨x, rfl⟩ := φX.surjective z
    rw [CommSq.fiberMap_apply_coe, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      show iX (φX x) = x from φX.symm_apply_apply x,
      show (jY (f x)).val = homotopyQuotientMk G e (f x) from
        homotopyQuotientFiberHomeomorphAt_apply_coe G Y e (f x)]
    change homotopyQuotientMap (MonoidHom.id G) f hf (φX x).val = homotopyQuotientMk G e (f x)
    rw [homotopyQuotientFiberHomeomorphAt_apply_coe, homotopyQuotientMap_mk]; simp
  exact hfib_eq ▸ ((φY.toHomotopyEquiv.isWeakHomotopyEquivalence.comp hf_whe).comp
    φX.symm.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- When `ContinuousMap.const X PUnit.unit` is a weak homotopy equivalence (`X` weakly
contractible), `homotopyQuotientProj G X` is a weak homotopy equivalence onto `classifyingSpace G`,
factoring through `homotopyQuotientUniqueHomeomorph G PUnit`. -/
theorem isWeakHomotopyEquivalence_homotopyQuotientProj_of_const.{v} {G X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hc : (ContinuousMap.const X PUnit.unit.{v + 1}).IsWeakHomotopyEquivalence) :
    (homotopyQuotientProj G X).IsWeakHomotopyEquivalence := by
  have hc' : (ContinuousMap.const X PUnit.unit.{u + 1}).IsWeakHomotopyEquivalence :=
    ⟨fun _ ↦ ⟨(hc.exists_joined PUnit.unit).choose, Joined.refl _⟩, fun n x ↦
      have : Subsingleton (π_ n X x) := (hc.bijective n x).injective.subsingleton
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ b⟩⟩⟩
  let hp := (homotopyQuotientUniqueHomeomorph G PUnit.{u + 1}).toHomotopyEquiv
  have hfac : homotopyQuotientProj G X = hp.toFun.comp
      (homotopyQuotientMap (MonoidHom.id G) (ContinuousMap.const X PUnit.unit.{u + 1})
        fun _ _ ↦ rfl) :=
    homotopyQuotient_continuousMap_ext fun e x ↦ by
      change homotopyQuotientProj G X (homotopyQuotientMk G e x) =
        homotopyQuotientUniqueHomeomorph G PUnit.{u + 1}
          (homotopyQuotientMap (MonoidHom.id G) _ _ (homotopyQuotientMk G e x))
      rw [homotopyQuotientMap_mk, MonoidHom.universalGSpaceMap_id, ContinuousMap.id_apply,
        homotopyQuotientUniqueHomeomorph_mk, homotopyQuotientProj_mk]
  exact hfac ▸ hp.isWeakHomotopyEquivalence.comp
    (isWeakHomotopyEquivalence_homotopyQuotientMap _ _ hc')

/-- When `X` is nonempty and `∀ n x, Subsingleton (π_ n X x)`, `homotopyQuotientProj G X` is a weak
homotopy equivalence onto `classifyingSpace G`. -/
theorem isWeakHomotopyEquivalence_homotopyQuotientProj_of_subsingleton_homotopyGroup
    (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [Nonempty X] (hX : ∀ (n : ℕ) (x : X), Subsingleton (π_ n X x)) :
    (homotopyQuotientProj G X).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_homotopyQuotientProj_of_const.{u, 0} (G := G) (X := X)
    ⟨fun _ ↦ ⟨Classical.arbitrary X, Joined.refl PUnit.unit⟩, fun n x ↦
      have := hX n x
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ b⟩⟩⟩

/-- When `X` is contractible (`G, X : Type u`, `[ContinuousConstSMul G X]`),
`homotopyQuotientProj G X` is a weak homotopy equivalence onto `classifyingSpace G`. -/
theorem isWeakHomotopyEquivalence_homotopyQuotientProj (G X : Type u) [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [ContractibleSpace X] :
    (homotopyQuotientProj G X).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_homotopyQuotientProj_of_const.{u, 0} (G := G) (X := X)
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)
end WeakEquivalenceInvariance

section FreeQuotientEquivalence
section ArbitraryUniverse
variable {G X Q : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Q] [MulAction G X]
  {q : X → Q}
/-- For `hq : IsQuotientCoveringMap q G`, the orbit map `[e, x]_G ↦ q x` into `Q`. -/
def homotopyQuotientToOrbit (hq : IsQuotientCoveringMap q G) : C(homotopyQuotient G X, Q) :=
  ⟨BalancedProduct.proj (universalGSpace G) (fun g _ ↦ hq.map_smul g) ∘
      BalancedProduct.homeomorphComm,
    (BalancedProduct.continuous_proj (universalGSpace G) _ hq.continuous).comp
      BalancedProduct.homeomorphComm.continuous⟩

/-- Defining formula for the underlying function of `TauCeti.homotopyQuotientToOrbit`. -/
lemma homotopyQuotientToOrbit_def (hq : IsQuotientCoveringMap q G) :
    (homotopyQuotientToOrbit hq : homotopyQuotient G X → Q) =
      BalancedProduct.proj (universalGSpace G) (fun g _ ↦ hq.map_smul g) ∘
        BalancedProduct.homeomorphComm := by rfl

/-- `TauCeti.homotopyQuotientToOrbit hq` sends `[e, x]_G` to `q x`. -/
@[simp, grind =] theorem homotopyQuotientToOrbit_mk (hq : IsQuotientCoveringMap q G)
    (e : universalGSpace G) (x : X) : homotopyQuotientToOrbit hq (homotopyQuotientMk G e x) = q x :=
  by change BalancedProduct.proj (universalGSpace G) (fun g _ ↦ hq.map_smul g)
       (BalancedProduct.homeomorphComm (BalancedProduct.mk G e x)) = q x
     rw [BalancedProduct.homeomorphComm_mk, BalancedProduct.proj_mk]

/-- `homotopyQuotientToOrbit hq` satisfies the homotopy lifting property for every cube `κ → I`. -/
theorem hasHomotopyLiftingProperty_homotopyQuotientToOrbit_cube (hq : IsQuotientCoveringMap q G)
    (κ : Type*) [Finite κ] : HasHomotopyLiftingProperty (homotopyQuotientToOrbit hq) (κ → I) := by
  refine TauCeti.hasHomotopyLiftingProperty_cube_of_exists_trivialization
    (F := universalGSpace G) (fun y ↦ ?_) κ
  obtain ⟨t, ht⟩ := hq.exists_balancedProductTrivialization (universalGSpace G) y
  exact ⟨t.compHomeomorph (BalancedProduct.homeomorphComm (G := G)), ht⟩

/-- Canonical homeomorphism `universalGSpace G ≃ₜ homotopyQuotientToOrbit hq ⁻¹' {q x₀}`. -/
def homotopyQuotientToOrbitFiberHomeomorph (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    universalGSpace G ≃ₜ (homotopyQuotientToOrbit hq : homotopyQuotient G X → Q) ⁻¹' {q x₀} :=
  let comm : homotopyQuotient G X ≃ₜ BalancedProduct G X (universalGSpace G) :=
    BalancedProduct.homeomorphComm
  let φ := hq.balancedProductFiberHomeomorph (universalGSpace G) x₀
  { toFun := fun e ↦ ⟨homotopyQuotientMk G e x₀, homotopyQuotientToOrbit_mk hq e x₀⟩
    invFun := fun z ↦ φ.symm ⟨comm z.val, z.property⟩
    left_inv := fun e ↦ by
      change φ.symm ⟨BalancedProduct.homeomorphComm (BalancedProduct.mk G e x₀), _⟩ = e
      simp only [BalancedProduct.homeomorphComm_mk]
      exact hq.balancedProductFiberHomeomorph_symm_mk (universalGSpace G) x₀ e
    right_inv := fun z ↦ Subtype.ext <| comm.injective <|
      (BalancedProduct.homeomorphComm_mk _ x₀).trans
        ((hq.balancedProductFiberHomeomorph_apply_coe _ x₀ _).symm.trans
          (congrArg Subtype.val (φ.apply_symm_apply ⟨comm z.val, z.property⟩)))
    continuous_toFun :=
      Continuous.subtype_mk (continuous_homotopyQuotientMk continuous_id continuous_const) _
    continuous_invFun := φ.symm.continuous.comp
      (Continuous.subtype_mk (comm.continuous.comp continuous_subtypeVal) _) }

/-- Defining formula for the underlying point of
`TauCeti.homotopyQuotientToOrbitFiberHomeomorph`. -/
lemma homotopyQuotientToOrbitFiberHomeomorph_def (hq : IsQuotientCoveringMap q G) (x₀ : X)
    (e : universalGSpace G) : (homotopyQuotientToOrbitFiberHomeomorph hq x₀ e :
      homotopyQuotient G X) = homotopyQuotientMk G e x₀ := by rfl

/-- Coercing `TauCeti.homotopyQuotientToOrbitFiberHomeomorph` at `e` to `homotopyQuotient G X`
yields `[e, x₀]_G`. -/
@[simp, grind =] theorem homotopyQuotientToOrbitFiberHomeomorph_apply_coe
    (hq : IsQuotientCoveringMap q G) (x₀ : X) (e : universalGSpace G) :
    (homotopyQuotientToOrbitFiberHomeomorph hq x₀ e : homotopyQuotient G X) =
      homotopyQuotientMk G e x₀ := by rfl

/-- The inverse of `TauCeti.homotopyQuotientToOrbitFiberHomeomorph` sends `[e, x₀]_G` back to
`e`. -/
@[simp, grind =] theorem homotopyQuotientToOrbitFiberHomeomorph_symm_mk
    (hq : IsQuotientCoveringMap q G) (x₀ : X) (e : universalGSpace G) :
    (homotopyQuotientToOrbitFiberHomeomorph hq x₀).symm
      ⟨homotopyQuotientMk G e x₀, homotopyQuotientToOrbit_mk hq e x₀⟩ = e :=
  (homotopyQuotientToOrbitFiberHomeomorph hq x₀).symm_apply_eq.mpr (Subtype.ext (by rfl))

/-- Every fiber of `homotopyQuotientToOrbit hq` is contractible. -/
theorem contractibleSpace_fiber_homotopyQuotientToOrbit (hq : IsQuotientCoveringMap q G) (y : Q) :
    ContractibleSpace (homotopyQuotientToOrbit hq ⁻¹' {y}) :=
  let ⟨x₀, hx₀⟩ := hq.surjective y
  hx₀ ▸ (homotopyQuotientToOrbitFiberHomeomorph hq x₀).symm.contractibleSpace
end ArbitraryUniverse

section SameUniverse
universe u
/-- For `G, X, Q : Type u`, `homotopyQuotientToOrbit hq` is a Serre fibration in `TopCat.{u}`. -/
theorem mem_serreFibrations_homotopyQuotientToOrbit {G X Q : Type u} [Group G]
    [TopologicalSpace X] [TopologicalSpace Q] [MulAction G X] {q : X → Q}
    (hq : IsQuotientCoveringMap q G) : TauCeti.TopCat.serreFibrations
      (_root_.TopCat.ofHom (homotopyQuotientToOrbit hq) :
        _root_.TopCat.of (homotopyQuotient G X) ⟶ _root_.TopCat.of Q) :=
  TauCeti.TopCat.mem_serreFibrations_iff_cube.mpr fun n ↦
    hasHomotopyLiftingProperty_homotopyQuotientToOrbit_cube hq (Fin n)

/-- **Free quotient-covering equivalence**: `homotopyQuotientToOrbit hq` is a weak equivalence. -/
theorem isWeakHomotopyEquivalence_homotopyQuotientToOrbit {G X Q : Type u} [Group G]
    [TopologicalSpace X] [TopologicalSpace Q] [MulAction G X] {q : X → Q}
    (hq : IsQuotientCoveringMap q G) : (homotopyQuotientToOrbit hq).IsWeakHomotopyEquivalence :=
  TopCat.isWeakHomotopyEquivalence_of_contractible_fiber
    (mem_serreFibrations_homotopyQuotientToOrbit hq)
    (contractibleSpace_fiber_homotopyQuotientToOrbit hq)
end SameUniverse
end FreeQuotientEquivalence

/-! ### Homotopy group exactness consequences for the Borel fibration -/

section HomotopyGroupExactness
universe u
section FiberInclExactness
variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
/-- Connecting map `π_{N+1}(BG, *_G) → π_N(X, x₀)` of the Borel Serre fibration, read in `X`. -/
def homotopyQuotientBoundary (N : Type*) [Finite N] (x₀ : X) :
    HomotopyGroup (Option N) (classifyingSpace G) (classifyingSpaceBasepoint G) →
      HomotopyGroup N X x₀ :=
  TauCeti.TopCat.fibrationBoundaryOfHomeomorph N
    (mem_serreFibrations_homotopyQuotientProj G X) (homotopyQuotientFiberHomeomorph G X).symm
    ((homotopyQuotientFiberHomeomorph G X).symm_apply_apply x₀)

/-- Defining expression for `TauCeti.homotopyQuotientBoundary`. -/
lemma homotopyQuotientBoundary_def (N : Type*) [Finite N] (x₀ : X) :
    homotopyQuotientBoundary (G := G) (X := X) N x₀ =
      TauCeti.TopCat.fibrationBoundaryOfHomeomorph N
        (mem_serreFibrations_homotopyQuotientProj G X) (homotopyQuotientFiberHomeomorph G X).symm
        ((homotopyQuotientFiberHomeomorph G X).symm_apply_apply x₀) := by rfl

/-- `TauCeti.homotopyQuotientBoundary` sends the constant loop class to the constant loop class. -/
@[simp, grind =] theorem homotopyQuotientBoundary_const (N : Type*) [Finite N] (x₀ : X) :
    homotopyQuotientBoundary (G := G) (X := X) N x₀ ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ :=
  TauCeti.TopCat.fibrationBoundaryOfHomeomorph_const _ _ _

/-- Exactness at `π_N(X, x₀)`: `c ∈ range (homotopyQuotientBoundary N x₀)` iff `(ι_{G, X})_* c` is
trivial. -/
theorem mem_range_homotopyQuotientBoundary_iff {N : Type*} [Finite N] {x₀ : X}
    {c : HomotopyGroup N X x₀} :
    c ∈ Set.range (homotopyQuotientBoundary (G := G) (X := X) N x₀) ↔
      HomotopyGroup.map (homotopyQuotientFiberIncl G X)
        (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀) c =
        ⟦GenLoop.const⟧ := by
  exact TauCeti.TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff
    (mem_serreFibrations_homotopyQuotientProj G X)
    ((homotopyQuotientFiberHomeomorph G X).symm_apply_apply x₀)
    (fun x ↦ (homotopyQuotientFiberHomeomorph_apply_coe G X x).symm) rfl

/-- Exactness at `π_N(X_{hG}, u₀)`: `d ∈ range (homotopyQuotientFiberIncl G X)_*` iff
`(homotopyQuotientProj G X)_* d` is trivial. -/
theorem mem_range_homotopyGroupMap_homotopyQuotientFiberIncl_iff {N : Type*} [Finite N] {x₀ : X}
    {d : HomotopyGroup N (homotopyQuotient G X) (homotopyQuotientFiberIncl G X x₀)} :
    d ∈ Set.range (HomotopyGroup.map (N := N) (homotopyQuotientFiberIncl G X)
        (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)) ↔
      HomotopyGroup.map (homotopyQuotientProj G X) (homotopyQuotientProj_fiberIncl G X x₀) d =
        ⟦GenLoop.const⟧ := by
  exact TauCeti.TopCat.mem_range_homotopyGroupMap_of_homeomorph_iff
    (mem_serreFibrations_homotopyQuotientProj G X)
    ((homotopyQuotientFiberHomeomorph G X).symm_apply_apply x₀)
    (fun x ↦ (homotopyQuotientFiberHomeomorph_apply_coe G X x).symm) rfl

/-- Exactness at `π_1(X_{hG}, u₀)` on `FundamentalGroup`: `γ` lies in the range of
`FundamentalGroup.mapOfEq (homotopyQuotientFiberIncl G X) rfl` iff `(p_{G, X})_* γ = 1`. -/
theorem mem_range_fundamentalGroupMap_homotopyQuotientFiberIncl_iff {x₀ : X}
    {γ : FundamentalGroup (homotopyQuotient G X) (homotopyQuotientFiberIncl G X x₀)} :
    γ ∈ (FundamentalGroup.mapOfEq (homotopyQuotientFiberIncl G X)
        (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)).range ↔
      FundamentalGroup.mapOfEq (homotopyQuotientProj G X)
        (homotopyQuotientProj_fiberIncl G X x₀) γ = 1 := by
  let e₁ := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := homotopyQuotient G X) (x := homotopyQuotientFiberIncl G X x₀)
  let eB := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := classifyingSpace G) (x := classifyingSpaceBasepoint G)
  obtain ⟨d, rfl⟩ := e₁.surjective γ
  have h1 : e₁ d ∈ (FundamentalGroup.mapOfEq (homotopyQuotientFiberIncl G X) rfl).range ↔
      d ∈ Set.range (HomotopyGroup.map (N := Fin 1) (homotopyQuotientFiberIncl G X)
        (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)) :=
    ⟨fun ⟨α, hα⟩ ↦
      let ⟨c, hc⟩ := HomotopyGroup.pi1EquivFundamentalGroup.surjective α
      ⟨c, HomotopyGroup.pi1EquivFundamentalGroup.injective
        ((HomotopyGroup.pi1EquivFundamentalGroup_map _ rfl c).trans (hc.symm ▸ hα))⟩,
      fun ⟨c, hc⟩ ↦ ⟨HomotopyGroup.pi1EquivFundamentalGroup c,
        (HomotopyGroup.pi1EquivFundamentalGroup_map _ rfl c).symm.trans (congrArg e₁ hc)⟩⟩
  rw [h1, mem_range_homotopyGroupMap_homotopyQuotientFiberIncl_iff,
    show e₁ d = HomotopyGroup.pi1EquivFundamentalGroup d from rfl,
    ← HomotopyGroup.pi1EquivFundamentalGroup_map, HomotopyGroup.mk_const_eq_one,
    show ∀ x, HomotopyGroup.pi1EquivFundamentalGroup x = eB x from fun _ ↦ rfl]
  exact (MulEquiv.map_eq_one_iff eB).symm

/-- Exactness at `π_{n+1}(BG, *_G)` (including `π_1(BG, *_G)` for `N = Fin 0`): `a` lifts to
`homotopyQuotient G X` iff `homotopyQuotientBoundary N x₀ a` is trivial. -/
theorem mem_range_homotopyGroupMap_homotopyQuotientProj_iff {N : Type*} [Finite N] (x₀ : X)
    {a : HomotopyGroup (Option N) (classifyingSpace G) (classifyingSpaceBasepoint G)} :
    a ∈ Set.range (HomotopyGroup.map (N := Option N) (homotopyQuotientProj G X)
        (homotopyQuotientProj_fiberIncl G X x₀)) ↔
      homotopyQuotientBoundary (G := G) (X := X) N x₀ a = ⟦GenLoop.const⟧ := by
  exact TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundaryOfHomeomorph_eq
    (mem_serreFibrations_homotopyQuotientProj G X)
    ((homotopyQuotientFiberHomeomorph G X).symm_apply_apply x₀)

/-- Exactness at `π_0(X)`: `Joined (homotopyQuotientFiberIncl G X x₀)
(homotopyQuotientFiberIncl G X x)` iff the point loop at `x` lies in `range` of
`homotopyQuotientBoundary (Fin 0) x₀`. -/
theorem joined_homotopyQuotientFiberIncl_iff_mem_range_boundary (x₀ x : X) :
    Joined (homotopyQuotientFiberIncl G X x₀) (homotopyQuotientFiberIncl G X x) ↔
      (⟦(genLoopHomeoOfIsEmpty (Fin 0) x₀).symm x⟧ : π_ 0 X x₀) ∈
        Set.range (homotopyQuotientBoundary (G := G) (X := X) (Fin 0) x₀) := by
  refine Iff.trans ?_ (mem_range_homotopyQuotientBoundary_iff (N := Fin 0) (x₀ := x₀)).symm
  rw [HomotopyGroup.map_mk]
  refine Iff.trans ?_ HomotopyGroup.mk_eq_mk_iff_joined.symm
  rw [GenLoop.map_apply, genLoopHomeoOfIsEmpty_symm_apply, GenLoop.const_apply]
  exact ⟨Joined.symm, Joined.symm⟩

/-- Because `π_{m+2}(classifyingSpace G, *_G)` vanishes for every `m : ℕ`,
`homotopyQuotientFiberIncl G X` induces an injection on `π_{m+1}` for every `m : ℕ`. -/
theorem injective_homotopyGroupMap_homotopyQuotientFiberIncl_succ (m : ℕ) (x₀ : X) :
    Function.Injective (HomotopyGroup.map (N := Fin (m + 1)) (homotopyQuotientFiberIncl G X)
      (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)) := by
  have hsub : Subsingleton
      (HomotopyGroup (Option (Fin (m + 1))) (classifyingSpace G) (classifyingSpaceBasepoint G)) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv (m + 1)).symm).subsingleton_congr.mpr
      (subsingleton_homotopyGroup_classifyingSpace G m (classifyingSpaceBasepoint G))
  refine (injective_iff_map_eq_one
    (HomotopyGroup.mapHom (N := Fin (m + 1)) (homotopyQuotientFiberIncl G X) rfl)).mpr fun c hc ↦ ?_
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at hc
  obtain ⟨a, rfl⟩ := mem_range_homotopyQuotientBoundary_iff.mpr hc
  rw [Subsingleton.elim a ⟦GenLoop.const⟧, homotopyQuotientBoundary_const,
    HomotopyGroup.mk_const_eq_one]

/-- `homotopyQuotientFiberIncl G X` induces an injection on `π_1`. -/
theorem injective_homotopyGroupMap_homotopyQuotientFiberIncl_one (x₀ : X) :
    Function.Injective (HomotopyGroup.map (N := Fin 1) (homotopyQuotientFiberIncl G X)
      (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)) :=
  injective_homotopyGroupMap_homotopyQuotientFiberIncl_succ 0 x₀

/-- Equivalently on `FundamentalGroup`, `homotopyQuotientFiberIncl G X` induces an injection. -/
theorem injective_fundamentalGroupMap_homotopyQuotientFiberIncl (x₀ : X) :
    Function.Injective (FundamentalGroup.mapOfEq (homotopyQuotientFiberIncl G X)
      (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)) := fun a b h ↦ by
  obtain ⟨a', rfl⟩ := HomotopyGroup.pi1EquivFundamentalGroup.surjective a
  obtain ⟨b', rfl⟩ := HomotopyGroup.pi1EquivFundamentalGroup.surjective b
  rw [← HomotopyGroup.pi1EquivFundamentalGroup_map,
    ← HomotopyGroup.pi1EquivFundamentalGroup_map] at h
  exact congrArg _ (injective_homotopyGroupMap_homotopyQuotientFiberIncl_one x₀
    (HomotopyGroup.pi1EquivFundamentalGroup.injective h))

/-- `homotopyQuotientFiberIncl G X` induces a bijection on `π_{m+2}` for every `m : ℕ`. -/
theorem bijective_homotopyGroupMap_homotopyQuotientFiberIncl_add_two (m : ℕ) (x₀ : X) :
    Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) (homotopyQuotientFiberIncl G X)
      (rfl : homotopyQuotientFiberIncl G X x₀ = homotopyQuotientFiberIncl G X x₀)) :=
  have : Subsingleton (π_ (m + 2) (classifyingSpace G) (classifyingSpaceBasepoint G)) :=
    subsingleton_homotopyGroup_classifyingSpace G m (classifyingSpaceBasepoint G)
  ⟨injective_homotopyGroupMap_homotopyQuotientFiberIncl_succ (m + 1) x₀, fun _ ↦
    mem_range_homotopyGroupMap_homotopyQuotientFiberIncl_iff.mpr (Subsingleton.elim _ _)⟩

/-- Canonical group isomorphism `π_{m+2}(X, x₀) ≃* π_{m+2}(homotopyQuotient G X, [e₀, x₀]_G)`. -/
def homotopyQuotientFiberInclHomotopyGroupMulEquiv (m : ℕ) (x₀ : X) :
    π_ (m + 2) X x₀ ≃* π_ (m + 2) (homotopyQuotient G X) (homotopyQuotientFiberIncl G X x₀) :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom (N := Fin (m + 2)) (homotopyQuotientFiberIncl G X) rfl)
    (bijective_homotopyGroupMap_homotopyQuotientFiberIncl_add_two m x₀)

/-- `TauCeti.homotopyQuotientFiberInclHomotopyGroupMulEquiv` acts on `π_{m+2}(X, x₀)` as the map
induced by `TauCeti.homotopyQuotientFiberIncl G X`. -/
@[simp] theorem homotopyQuotientFiberInclHomotopyGroupMulEquiv_apply (m : ℕ) (x₀ : X)
    (c : π_ (m + 2) X x₀) : homotopyQuotientFiberInclHomotopyGroupMulEquiv m x₀ c =
      HomotopyGroup.map (homotopyQuotientFiberIncl G X) rfl c := by rfl

/-- When `X` is path-connected, `(homotopyQuotientProj G X)_*` is surjective on `π_1`, completing
the short exact sequence `1 → π_1(X, x₀) → π_1(X_{hG}, u₀) → π_1(BG, *_G) → 1`. -/
theorem surjective_homotopyGroupMap_homotopyQuotientProj_one [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (HomotopyGroup.map (N := Fin 1) (homotopyQuotientProj G X)
      (homotopyQuotientProj_fiberIncl G X x₀)) := by
  have : Subsingleton (π_ 0 X x₀) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mp inferInstance
  let φ := (finSuccEquiv 0).symm
  intro c
  obtain ⟨a, ha⟩ := (mem_range_homotopyGroupMap_homotopyQuotientProj_iff x₀
    (a := (HomotopyGroup.congrEquiv φ).symm c)).mpr (Subsingleton.elim _ _)
  exact ⟨HomotopyGroup.congrEquiv φ a,
    (HomotopyGroup.map_congrEquiv _ _ φ a).trans ((Equiv.eq_symm_apply _).mp ha)⟩

/-- When `X` is path-connected, `FundamentalGroup.mapOfEq (homotopyQuotientProj G X) _` is
surjective onto `FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)`. -/
theorem surjective_fundamentalGroupMap_homotopyQuotientProj [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (FundamentalGroup.mapOfEq (homotopyQuotientProj G X)
      (homotopyQuotientProj_fiberIncl G X x₀)) := fun γ ↦ by
  obtain ⟨c, rfl⟩ := HomotopyGroup.pi1EquivFundamentalGroup.surjective γ
  obtain ⟨d, rfl⟩ := surjective_homotopyGroupMap_homotopyQuotientProj_one x₀ c
  exact ⟨HomotopyGroup.pi1EquivFundamentalGroup d,
    (HomotopyGroup.pi1EquivFundamentalGroup_map _ _ d).symm⟩
end FiberInclExactness

/-- Surjectivity on `π_0`: every `z : homotopyQuotient G X` is joined to some `[e₀, x]_G`. -/
theorem exists_joined_homotopyQuotientFiberIncl {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (z : homotopyQuotient G X) :
    ∃ x : X, Joined (homotopyQuotientFiberIncl G X x) z :=
  Quotient.inductionOn z fun ⟨e, x⟩ ↦
    ⟨x, (PathConnectedSpace.joined (universalGSpaceBasepoint G) e).map
      (continuous_homotopyQuotientMk continuous_id continuous_const)⟩
section FixedPointSplitting
variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X] {x₀ : X}
/-- Explicit right-inverse `(p_{G, X})_* ∘ (s_{x₀})_* = id` on `HomotopyGroup N` at `x₀ ∈ X^G`. -/
@[grind =] theorem homotopyGroupMap_homotopyQuotientProj_section
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (N : Type*)
    (γ : HomotopyGroup N (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    HomotopyGroup.map (homotopyQuotientProj G X) (homotopyQuotientProj_fiberIncl G X x₀)
      (HomotopyGroup.map (homotopyQuotientSection hx₀)
        (homotopyQuotientSection_basepoint hx₀) γ) = γ :=
  HomotopyGroup.map_map_of_comp_eq_id (homotopyQuotientProj G X) (homotopyQuotientSection hx₀)
    (homotopyQuotientSection_basepoint hx₀) (homotopyQuotientProj_fiberIncl G X x₀)
    (homotopyQuotientProj_comp_section hx₀) γ

/-- Explicit right-inverse `(p_{G, X})_* ∘ (s_{x₀})_* = id` on `FundamentalGroup` at `x₀ ∈ X^G`. -/
@[simp, grind =] theorem fundamentalGroupMap_homotopyQuotientProj_comp_section
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    (FundamentalGroup.mapOfEq (homotopyQuotientProj G X)
        (homotopyQuotientProj_fiberIncl G X x₀)).comp
      (FundamentalGroup.mapOfEq (homotopyQuotientSection hx₀)
        (homotopyQuotientSection_basepoint hx₀)) =
      MonoidHom.id (FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) := by
  ext γ; obtain ⟨a, rfl⟩ := HomotopyGroup.pi1EquivFundamentalGroup.surjective γ
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
    ← HomotopyGroup.pi1EquivFundamentalGroup_map, homotopyGroupMap_homotopyQuotientProj_section]

/-- When `x₀ ∈ MulAction.fixedPoints G X`, `homotopyQuotientProj G X` is surjective on
`HomotopyGroup N` for every index type `N` (hence on `π_m` in every degree `m : ℕ`). -/
theorem surjective_homotopyGroupMap_homotopyQuotientProj_of_mem_fixedPoints
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (N : Type*) :
    Function.Surjective (HomotopyGroup.map (N := N) (homotopyQuotientProj G X)
      (homotopyQuotientProj_fiberIncl G X x₀)) := fun γ ↦
  ⟨HomotopyGroup.map (homotopyQuotientSection hx₀) (homotopyQuotientSection_basepoint hx₀) γ,
    homotopyGroupMap_homotopyQuotientProj_section hx₀ N γ⟩
end FixedPointSplitting
end HomotopyGroupExactness

/-! ### Nontrivial witnesses: sign action with fixed point vs. free integer translation -/

section Witnesses
attribute [local instance] intTranslationMulAction
/-- `homotopyQuotientToOrbit` gives a weak equivalence `(Multiplicative ℤ)_{h} ℝ → AddCircle 1`. -/
theorem isWeakHomotopyEquivalence_intTranslation_homotopyQuotientToOrbit :
    (homotopyQuotientToOrbit
      isQuotientCoveringMap_intTranslation_addCircle).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_homotopyQuotientToOrbit isQuotientCoveringMap_intTranslation_addCircle

/-- **Nontrivial contrast witness for Borel homotopy quotients**: contrasting the sign action
`ℤˣ ↷ ℝ` (nontrivial homotopy quotient, fixed point `0`, global section, weak equivalence to
`classifyingSpace ℤˣ`) with free integer translation `Multiplicative ℤ ↷ ℝ` (nontrivial homotopy
quotient, empty fixed-point set, weak equivalence to `AddCircle (1 : ℝ)`). -/
theorem borel_fixed_point_and_free_quotient_witness :
    Nontrivial (homotopyQuotient ℤˣ ℝ) ∧
      (0 : ℝ) ∈ MulAction.fixedPoints ℤˣ ℝ ∧ (1 : ℝ) ∉ MulAction.fixedPoints ℤˣ ℝ ∧
      (∃ s : C(classifyingSpace ℤˣ, homotopyQuotient ℤˣ ℝ),
        (homotopyQuotientProj ℤˣ ℝ).comp s = ContinuousMap.id (classifyingSpace ℤˣ)) ∧
      (homotopyQuotientProj ℤˣ ℝ).IsWeakHomotopyEquivalence ∧
      Nontrivial (homotopyQuotient (Multiplicative ℤ) ℝ) ∧
      MulAction.fixedPoints (Multiplicative ℤ) ℝ = ∅ ∧
      (homotopyQuotientToOrbit
        isQuotientCoveringMap_intTranslation_addCircle).IsWeakHomotopyEquivalence :=
  ⟨inferInstance, zero_mem_and_one_notMem_fixedPoints_intUnits_real.1,
    zero_mem_and_one_notMem_fixedPoints_intUnits_real.2,
    ⟨homotopyQuotientSection zero_mem_and_one_notMem_fixedPoints_intUnits_real.1,
      homotopyQuotientProj_comp_section _⟩,
    isWeakHomotopyEquivalence_homotopyQuotientProj ℤˣ ℝ, inferInstance,
    fixedPoints_intTranslation_real_eq_empty,
    isWeakHomotopyEquivalence_intTranslation_homotopyQuotientToOrbit⟩
end Witnesses
end
end TauCeti
