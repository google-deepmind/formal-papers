module

public import Mathlib.Algebra.Exact.Basic

/-!
# Module Inverse Limits, Hom–Colimit Duality, and Exact Diagram Chasing

This module develops the reusable algebraic infrastructure for inverse limits of modules over
arbitrary preorders, direct cocones, Rotman's Hom–colimit duality isomorphism
$\mathrm{Hom}_R(\varinjlim_i A_i, G) \simeq_R \varprojlim_i \mathrm{Hom}_R(A_i, G)$,
short exact sequences of linear maps, and the general Four and Five Lemmas for $R$-modules.

## Main definitions

* **Inverse limits of $R$-modules**: `PaperLib.AlgebraicTopology.InverseLimit`,
  `PaperLib.AlgebraicTopology.inverseLimitMk`, `PaperLib.AlgebraicTopology.inverseLimitProj`,
  `PaperLib.AlgebraicTopology.InverseLimit.lift`, `PaperLib.AlgebraicTopology.InverseLimit.map`,
  `PaperLib.AlgebraicTopology.InverseLimit.equivOfEquiv`.
* **Direct cocones and Hom–colimit duality**: `PaperLib.AlgebraicTopology.dualTransition`,
  `PaperLib.AlgebraicTopology.DirectCocone`,
  `PaperLib.AlgebraicTopology.directCoconeLinearEquivInverseLimit`,
  `PaperLib.AlgebraicTopology.IsDirectColimitOn`,
  `PaperLib.AlgebraicTopology.IsDirectColimitOn.desc`,
  `PaperLib.AlgebraicTopology.IsDirectColimitOn.homLinearEquivInverseLimit`.
* **Short exact sequences and equivalences**: `PaperLib.AlgebraicTopology.IsShortExact`,
  `PaperLib.AlgebraicTopology.linearEquivOfExactZero`,
  `PaperLib.AlgebraicTopology.linearEquivOfExactSubsingleton`,
  `PaperLib.AlgebraicTopology.IsShortExact.linearEquivOfSubsingletonLeft`,
  `PaperLib.AlgebraicTopology.IsShortExact.linearEquivOfSubsingletonRight`,
  `PaperLib.AlgebraicTopology.IsShortExact.linearEquivOfZeroLeft`,
  `PaperLib.AlgebraicTopology.fiveLemmaLinearEquiv`.

## Main results

* **Inverse limit universal property**: `PaperLib.AlgebraicTopology.mem_inverseLimit_iff`,
  `PaperLib.AlgebraicTopology.inverseLimit_ext`,
  `PaperLib.AlgebraicTopology.transition_inverseLimitProj`,
  `PaperLib.AlgebraicTopology.InverseLimit.inverseLimitProj_comp_lift`,
  `PaperLib.AlgebraicTopology.InverseLimit.eq_lift_of_proj_comp`.
* **Rotman's Hom–colimit duality**:
  `PaperLib.AlgebraicTopology.IsDirectColimitOn.of_linearEquiv_colim`,
  `PaperLib.AlgebraicTopology.IsDirectColimitOn.of_linearEquiv_target`,
  `PaperLib.AlgebraicTopology.IsDirectColimitOn.desc_comp_colimMap`,
  `PaperLib.AlgebraicTopology.IsDirectColimitOn.hom_ext`.
* **Exact sequence algebra and the Four and Five Lemmas**:
  `PaperLib.AlgebraicTopology.injective_of_exact_of_eq_zero`,
  `PaperLib.AlgebraicTopology.injective_of_exact_of_subsingleton`,
  `PaperLib.AlgebraicTopology.surjective_of_exact_of_eq_zero`,
  `PaperLib.AlgebraicTopology.surjective_of_exact_of_subsingleton`,
  `PaperLib.AlgebraicTopology.bijective_of_exact_of_eq_zero`,
  `PaperLib.AlgebraicTopology.bijective_of_exact_of_subsingleton`,
  `PaperLib.AlgebraicTopology.eq_zero_of_exact_of_flanking_zero`,
  `PaperLib.AlgebraicTopology.subsingleton_of_exact_of_flanking_subsingleton`,
  `PaperLib.AlgebraicTopology.isShortExact_iff`,
  `PaperLib.AlgebraicTopology.fourLemma_injective`,
  `PaperLib.AlgebraicTopology.fourLemma_surjective`,
  `PaperLib.AlgebraicTopology.fiveLemma_bijective`.

## References

* J. J. Rotman, *An Introduction to Homological Algebra*, 2nd ed., Springer, 2008,
  doi:10.1007/b98977.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136, ISBN 0-521-43500-5.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, doi:10.1515/9781400877492.
-/

public section

namespace PaperLib.AlgebraicTopology

/-! ### Part 1: Inverse Limits of `R`-Modules -/

section InverseLimit

variable {R I : Type*} [Semiring R] [Preorder I]
variable {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The inverse limit $\varprojlim_{i \in I} M_i$ of an inverse system of $R$-modules over a
preorder $(I, \le)$ with transition maps $\pi_{i, j} : M_j \to_R M_i$, realized as the submodule
of compatible families in $\prod_i M_i$. -/
@[expose] def InverseLimit (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) : Submodule R (∀ i, M i) where
  carrier := { x | ∀ ⦃i j : I⦄ (h : i ≤ j), π h (x j) = x i }
  zero_mem' := fun _ _ h ↦ by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun hx hy _ _ h ↦ by simp only [Pi.add_apply, map_add, hx h, hy h]
  smul_mem' := fun r _ hx _ _ h ↦ by simp only [Pi.smul_apply, map_smul, hx h]

lemma mem_inverseLimit_iff (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (x : ∀ i, M i) :
    x ∈ InverseLimit π ↔ ∀ ⦃i j : I⦄ (h : i ≤ j), π h (x j) = x i :=
  Iff.rfl

/-- Constructor for elements of `PaperLib.AlgebraicTopology.InverseLimit` from a compatible
family. -/
def inverseLimitMk (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (x : ∀ i, M i)
    (hx : ∀ ⦃i j : I⦄ (h : i ≤ j), π h (x j) = x i) : InverseLimit π :=
  ⟨x, hx⟩

lemma inverseLimitMk_def (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (x : ∀ i, M i)
    (hx : ∀ ⦃i j : I⦄ (h : i ≤ j), π h (x j) = x i) :
    inverseLimitMk π x hx = ⟨x, hx⟩ := by
  rfl

@[simp, grind =]
lemma inverseLimitMk_val (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (x : ∀ i, M i)
    (hx : ∀ ⦃i j : I⦄ (h : i ≤ j), π h (x j) = x i) (i : I) :
    (inverseLimitMk π x hx).val i = x i := by
  rfl

/-- The canonical $i$-th projection $\varprojlim_k M_k \to_R M_i$. -/
@[expose] def inverseLimitProj (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (i : I) :
    InverseLimit π →ₗ[R] M i where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inverseLimitProj_def (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (i : I) :
    inverseLimitProj π i = (LinearMap.proj i).comp (InverseLimit π).subtype := by
  rfl

@[simp, grind =]
lemma inverseLimitProj_apply (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (i : I)
    (x : InverseLimit π) :
    inverseLimitProj π i x = x.val i := by
  rfl

/-- Compatibility of coordinate projections with the inverse-system transition maps. -/
lemma transition_inverseLimitProj (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i)
    {i j : I} (h : i ≤ j) (x : InverseLimit π) :
    π h (inverseLimitProj π j x) = inverseLimitProj π i x :=
  x.property h

/-- Composition form of transition compatibility for
`PaperLib.AlgebraicTopology.inverseLimitProj`. -/
lemma transition_comp_inverseLimitProj (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i)
    {i j : I} (h : i ≤ j) :
    (π h).comp (inverseLimitProj π j) = inverseLimitProj π i :=
  LinearMap.ext fun x ↦ transition_inverseLimitProj π h x

/-- Extensionality for elements of `PaperLib.AlgebraicTopology.InverseLimit` via projections. -/
@[ext]
lemma inverseLimit_ext {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i} {x y : InverseLimit π}
    (h : ∀ i, inverseLimitProj π i x = inverseLimitProj π i y) : x = y :=
  Subtype.ext (funext h)

namespace InverseLimit

/-- Universal cone lift into `PaperLib.AlgebraicTopology.InverseLimit` from a compatible family of
$R$-linear maps $p_i : X \to_R M_i$. -/
def lift {X : Type*} [AddCommMonoid X] [Module R X]
    (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (p : ∀ i, X →ₗ[R] M i)
    (hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (p j) = p i) :
    X →ₗ[R] InverseLimit π where
  toFun x := ⟨fun i ↦ p i x, fun _ _ h ↦ DFunLike.congr_fun (hp h) x⟩
  map_add' x y := by ext i; exact map_add (p i) x y
  map_smul' r x := by ext i; exact map_smul (p i) r x

lemma lift_def {X : Type*} [AddCommMonoid X] [Module R X]
    (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (p : ∀ i, X →ₗ[R] M i)
    (hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (p j) = p i) :
    lift π p hp =
      { toFun := fun x ↦ ⟨fun i ↦ p i x, fun _ _ h ↦ DFunLike.congr_fun (hp h) x⟩
        map_add' := fun x y ↦ by ext i; exact map_add (p i) x y
        map_smul' := fun r x ↦ by ext i; exact map_smul (p i) r x } := by
  rfl

@[simp, grind =]
lemma lift_val {X : Type*} [AddCommMonoid X] [Module R X]
    (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (p : ∀ i, X →ₗ[R] M i)
    (hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (p j) = p i) (x : X) (i : I) :
    (lift π p hp x).val i = p i x := by
  rfl

/-- Composition identity $p_i^{\lim} \circ \mathrm{lift}(p) = p_i$. -/
lemma inverseLimitProj_comp_lift {X : Type*} [AddCommMonoid X] [Module R X]
    (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (p : ∀ i, X →ₗ[R] M i)
    (hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (p j) = p i) (i : I) :
    (inverseLimitProj π i).comp (lift π p hp) = p i :=
  LinearMap.ext fun _ ↦ rfl

/-- Uniqueness of cone lifts into `PaperLib.AlgebraicTopology.InverseLimit`. -/
theorem eq_lift_of_proj_comp {X : Type*} [AddCommMonoid X] [Module R X]
    (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) (p : ∀ i, X →ₗ[R] M i)
    (hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (p j) = p i)
    (φ : X →ₗ[R] InverseLimit π) (hφ : ∀ i, (inverseLimitProj π i).comp φ = p i) :
    φ = lift π p hp := by
  ext x i
  exact DFunLike.congr_fun (hφ i) x

variable {N : I → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
variable {P : I → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]

/-- Functoriality of `PaperLib.AlgebraicTopology.InverseLimit` under a compatible family of
$R$-linear maps $f_i : M_i \to_R N_i$. -/
def map {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    (f : ∀ i, M i →ₗ[R] N i)
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), (f i).comp (π h) = (σ h).comp (f j)) :
    InverseLimit π →ₗ[R] InverseLimit σ where
  toFun x := ⟨fun i ↦ f i (x.val i), fun _ _ h ↦ by
    have hcomm := DFunLike.congr_fun (hf h) (x.val _)
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, x.property h]⟩
  map_add' x y := by ext i; exact map_add (f i) (x.val i) (y.val i)
  map_smul' r x := by ext i; exact map_smul (f i) r (x.val i)

@[simp, grind =]
lemma map_val {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    (f : ∀ i, M i →ₗ[R] N i)
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), (f i).comp (π h) = (σ h).comp (f j))
    (x : InverseLimit π) (i : I) :
    (map f hf x).val i = f i (x.val i) := by
  rfl

@[simp]
lemma map_id (π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i) :
    map (π := π) (σ := π) (fun _ ↦ LinearMap.id) (fun _ _ _ ↦ rfl) = LinearMap.id := by
  ext x i
  rfl

/-- `PaperLib.AlgebraicTopology.InverseLimit.map` preserves composition of compatible families. -/
lemma map_comp {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    {τ : ∀ ⦃i j : I⦄, i ≤ j → P j →ₗ[R] P i}
    (f : ∀ i, M i →ₗ[R] N i)
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), (f i).comp (π h) = (σ h).comp (f j))
    (g : ∀ i, N i →ₗ[R] P i)
    (hg : ∀ ⦃i j : I⦄ (h : i ≤ j), (g i).comp (σ h) = (τ h).comp (g j)) :
    map (fun i ↦ (g i).comp (f i))
      (fun _ _ h ↦ by
        rw [LinearMap.comp_assoc, hf h, ← LinearMap.comp_assoc, hg h, LinearMap.comp_assoc]) =
      (map g hg).comp (map f hf) := by
  ext x i
  rfl

/-- An $R$-linear equivalence between inverse limits induced by a compatible family of $R$-linear
equivalences $e_i : M_i \simeq_R N_i$. -/
def equivOfEquiv {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    (e : ∀ i, M i ≃ₗ[R] N i)
    (he : ∀ ⦃i j : I⦄ (h : i ≤ j), (e i : M i →ₗ[R] N i).comp (π h) =
      (σ h).comp (e j : M j →ₗ[R] N j)) :
    InverseLimit π ≃ₗ[R] InverseLimit σ :=
  LinearEquiv.ofLinearMap
    (map (fun i ↦ (e i : M i →ₗ[R] N i)) he)
    (map (fun i ↦ ((e i).symm : N i →ₗ[R] M i)) fun i j h ↦ by
      ext y
      have hcomm := DFunLike.congr_fun (he h) ((e j).symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        at hcomm ⊢
      exact (e i).injective (by simp only [LinearEquiv.apply_symm_apply, hcomm]))
    (by ext y i; exact (e i).apply_symm_apply (y.val i))
    (by ext x i; exact (e i).symm_apply_apply (x.val i))

lemma equivOfEquiv_def {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    (e : ∀ i, M i ≃ₗ[R] N i)
    (he : ∀ ⦃i j : I⦄ (h : i ≤ j), (e i : M i →ₗ[R] N i).comp (π h) =
      (σ h).comp (e j : M j →ₗ[R] N j))
    (x : InverseLimit π) (i : I) :
    (equivOfEquiv e he x).val i = e i (x.val i) := by
  rfl

@[simp, grind =]
lemma equivOfEquiv_apply {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    (e : ∀ i, M i ≃ₗ[R] N i)
    (he : ∀ ⦃i j : I⦄ (h : i ≤ j), (e i : M i →ₗ[R] N i).comp (π h) =
      (σ h).comp (e j : M j →ₗ[R] N j))
    (x : InverseLimit π) (i : I) :
    (equivOfEquiv e he x).val i = e i (x.val i) := by
  rfl

@[simp, grind =]
lemma equivOfEquiv_symm_apply {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → N j →ₗ[R] N i}
    (e : ∀ i, M i ≃ₗ[R] N i)
    (he : ∀ ⦃i j : I⦄ (h : i ≤ j), (e i : M i →ₗ[R] N i).comp (π h) =
      (σ h).comp (e j : M j →ₗ[R] N j))
    (y : InverseLimit σ) (i : I) :
    ((equivOfEquiv e he).symm y).val i = (e i).symm (y.val i) := by
  rfl

end InverseLimit

end InverseLimit

/-! ### Part 2: Direct Cocones and Rotman's Hom–Colimit Duality -/

section HomColimitDuality

variable {R I : Type*} [Semiring R] [Preorder I]
variable {A : I → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]

/-- Precomposition transition map $(A_j \to_R G) \to_R (A_i \to_R G)$ dual to a direct-system
transition map $\iota_{i,j} : A_i \to_R A_j$ into an $R$-module $G$ with commuting scalar action. -/
@[expose] def dualTransition (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    ⦃i j : I⦄ (h : i ≤ j) : (A j →ₗ[R] G) →ₗ[R] (A i →ₗ[R] G) where
  toFun ψ := ψ.comp (ι h)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma dualTransition_def (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    ⦃i j : I⦄ (h : i ≤ j) (ψ : A j →ₗ[R] G) :
    dualTransition ι G h ψ = ψ.comp (ι h) := by
  rfl

@[simp, grind =]
lemma dualTransition_apply (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    {i j : I} (h : i ≤ j) (ψ : A j →ₗ[R] G) (a : A i) :
    dualTransition ι G h ψ a = ψ (ι h a) := by
  rfl

/-- The submodule of direct cocones from a direct system $(A_i, \iota_{i,j})$ into an $R$-module
$G$, consisting of families $f_i : A_i \to_R G$ satisfying $f_j \circ \iota_{i,j} = f_i$. -/
@[expose] def DirectCocone (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G] :
    Submodule R (∀ i, A i →ₗ[R] G) where
  carrier := { f | ∀ ⦃i j : I⦄ (h : i ≤ j), (f j).comp (ι h) = f i }
  zero_mem' := fun _ _ _ ↦ by
    ext
    simp only [Pi.zero_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  add_mem' := fun hf hg _ _ h ↦ by
    ext a
    have hfa := DFunLike.congr_fun (hf h) a
    have hga := DFunLike.congr_fun (hg h) a
    simp only [Pi.add_apply, LinearMap.comp_apply, LinearMap.add_apply] at hfa hga ⊢
    rw [hfa, hga]
  smul_mem' := fun r _ hf _ _ h ↦ by
    ext a
    have hfa := DFunLike.congr_fun (hf h) a
    simp only [Pi.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hfa ⊢
    rw [hfa]

lemma mem_directCocone_iff (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (f : ∀ i, A i →ₗ[R] G) :
    f ∈ DirectCocone ι G ↔ ∀ ⦃i j : I⦄ (h : i ≤ j), (f j).comp (ι h) = f i :=
  Iff.rfl

/-- Canonical $R$-linear equivalence identifying `PaperLib.AlgebraicTopology.DirectCocone` with
`PaperLib.AlgebraicTopology.InverseLimit (PaperLib.AlgebraicTopology.dualTransition ι G)`. -/
def directCoconeLinearEquivInverseLimit (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G] :
    DirectCocone ι G ≃ₗ[R] InverseLimit (dualTransition ι G) where
  toFun f := ⟨f.val, f.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma directCoconeLinearEquivInverseLimit_def (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (f : DirectCocone ι G) (i : I) :
    (directCoconeLinearEquivInverseLimit ι G f).val i = f.val i := by
  rfl

@[simp, grind =]
lemma directCoconeLinearEquivInverseLimit_apply (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (f : DirectCocone ι G) (i : I) :
    (directCoconeLinearEquivInverseLimit ι G f).val i = f.val i := by
  rfl

@[simp, grind =]
lemma directCoconeLinearEquivInverseLimit_symm_apply (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (G : Type*) [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (x : InverseLimit (dualTransition ι G)) (i : I) :
    ((directCoconeLinearEquivInverseLimit ι G).symm x).val i = x.val i := by
  rfl

/-- Universal direct-colimit predicate for a cocone `colimMap : ∀ i, A i →ₗ[R] C` over a direct
system `(A_i, ι)` with respect to a target $R$-module $G$. -/
@[expose] def IsDirectColimitOn {C : Type*} [AddCommMonoid C] [Module R C]
    (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (colimMap : ∀ i, A i →ₗ[R] C)
    (G : Type*) [AddCommMonoid G] [Module R G] : Prop :=
  (∀ ⦃i j : I⦄ (h : i ≤ j), (colimMap j).comp (ι h) = colimMap i) ∧
    ∀ f : ∀ i, A i →ₗ[R] G,
      (∀ ⦃i j : I⦄ (h : i ≤ j), (f j).comp (ι h) = f i) →
        ∃! φ : C →ₗ[R] G, ∀ i, φ.comp (colimMap i) = f i

lemma isDirectColimitOn_iff {C : Type*} [AddCommMonoid C] [Module R C]
    (ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j)
    (colimMap : ∀ i, A i →ₗ[R] C)
    (G : Type*) [AddCommMonoid G] [Module R G] :
    IsDirectColimitOn ι colimMap G ↔
      (∀ ⦃i j : I⦄ (h : i ≤ j), (colimMap j).comp (ι h) = colimMap i) ∧
        ∀ f : ∀ i, A i →ₗ[R] G,
          (∀ ⦃i j : I⦄ (h : i ≤ j), (f j).comp (ι h) = f i) →
            ∃! φ : C →ₗ[R] G, ∀ i, φ.comp (colimMap i) = f i :=
  Iff.rfl

namespace IsDirectColimitOn

section General

variable {C G : Type*} [AddCommMonoid C] [Module R C] [AddCommMonoid G] [Module R G]
variable {ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j} {colimMap : ∀ i, A i →ₗ[R] C}

/-- Compatibility of the colimit cocone maps with direct-system transitions. -/
lemma colimMap_comp_transition (hC : IsDirectColimitOn ι colimMap G) {i j : I} (h : i ≤ j) :
    (colimMap j).comp (ι h) = colimMap i :=
  hC.1 h

/-- Preservation of `PaperLib.AlgebraicTopology.IsDirectColimitOn` along an $R$-linear equivalence
$e : C \simeq_R C'$ of colimit objects. -/
theorem of_linearEquiv_colim {C' : Type*} [AddCommMonoid C'] [Module R C']
    (hC : IsDirectColimitOn ι colimMap G) (e : C ≃ₗ[R] C') :
    IsDirectColimitOn ι (fun i ↦ (e : C →ₗ[R] C').comp (colimMap i)) G := by
  refine ⟨fun _ _ hij ↦ by rw [LinearMap.comp_assoc, hC.1 hij], fun f hf ↦ ?_⟩
  obtain ⟨φ, hφ, huniq⟩ := hC.2 f hf
  refine ⟨φ.comp (e.symm : C' →ₗ[R] C), fun i ↦ ?_, fun ψ hψ ↦ ?_⟩
  · ext a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (hφ i) a
  · have hψe : ψ.comp (e : C →ₗ[R] C') = φ :=
      huniq (ψ.comp (e : C →ₗ[R] C')) fun i ↦ by rw [LinearMap.comp_assoc]; exact hψ i
    ext c'
    have hval := DFunLike.congr_fun hψe (e.symm c')
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using hval

/-- Preservation of `PaperLib.AlgebraicTopology.IsDirectColimitOn` along an $R$-linear equivalence
$e : G \simeq_R G'$ of target modules. -/
theorem of_linearEquiv_target {G' : Type*} [AddCommMonoid G'] [Module R G']
    (hC : IsDirectColimitOn ι colimMap G) (e : G ≃ₗ[R] G') :
    IsDirectColimitOn ι colimMap G' := by
  refine ⟨hC.1, fun f hf ↦ ?_⟩
  have hf' : ∀ ⦃i j : I⦄ (h : i ≤ j),
      (((e.symm : G' →ₗ[R] G).comp (f j)).comp (ι h)) = (e.symm : G' →ₗ[R] G).comp (f i) :=
    fun _ _ h ↦ by rw [LinearMap.comp_assoc, hf h]
  obtain ⟨φ, hφ, huniq⟩ := hC.2 (fun i ↦ (e.symm : G' →ₗ[R] G).comp (f i)) hf'
  refine ⟨(e : G →ₗ[R] G').comp φ, fun i ↦ ?_, fun ψ hψ ↦ ?_⟩
  · ext a
    have hval := DFunLike.congr_fun (hφ i) a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hval ⊢
    rw [hval, LinearEquiv.apply_symm_apply]
  · have hψe : (e.symm : G' →ₗ[R] G).comp ψ = φ :=
      huniq ((e.symm : G' →ₗ[R] G).comp ψ) fun i ↦ by rw [LinearMap.comp_assoc, hψ i]
    ext c
    have hval := DFunLike.congr_fun hψe c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hval ⊢
    exact e.symm.injective (by simp only [LinearEquiv.symm_apply_apply, hval])

end General

section Duality

variable {C G : Type*} [AddCommMonoid C] [Module R C]
variable [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
variable {ι : ∀ ⦃i j : I⦄, i ≤ j → A i →ₗ[R] A j} {colimMap : ∀ i, A i →ₗ[R] C}

/-- Unique descent morphism $C \to_R G$ induced by a compatible family in the dual inverse limit. -/
noncomputable def desc (hC : IsDirectColimitOn ι colimMap G)
    (x : InverseLimit (dualTransition ι G)) : C →ₗ[R] G :=
  Classical.choose (hC.2 x.val x.property)

/-- Characterization of `PaperLib.AlgebraicTopology.IsDirectColimitOn.desc` on each stage
$A_i$. -/
lemma desc_comp_colimMap (hC : IsDirectColimitOn ι colimMap G)
    (x : InverseLimit (dualTransition ι G)) (i : I) :
    (hC.desc x).comp (colimMap i) = inverseLimitProj (dualTransition ι G) i x :=
  (Classical.choose_spec (hC.2 x.val x.property)).1 i

@[simp, grind =]
lemma desc_apply_colimMap (hC : IsDirectColimitOn ι colimMap G)
    (x : InverseLimit (dualTransition ι G)) (i : I) (a : A i) :
    hC.desc x (colimMap i a) = x.val i a :=
  DFunLike.congr_fun (hC.desc_comp_colimMap x i) a

/-- Uniqueness of the descent morphism for a compatible family in the dual inverse limit. -/
theorem eq_desc_of_comp_colimMap (hC : IsDirectColimitOn ι colimMap G)
    (x : InverseLimit (dualTransition ι G)) (φ : C →ₗ[R] G)
    (hφ : ∀ i, φ.comp (colimMap i) = inverseLimitProj (dualTransition ι G) i x) :
    φ = hC.desc x :=
  (Classical.choose_spec (hC.2 x.val x.property)).2 φ hφ

/-- Uniqueness of morphisms out of a universal direct colimit from their restrictions to each
stage $A_i$. -/
theorem hom_ext (hC : IsDirectColimitOn ι colimMap G) {φ ψ : C →ₗ[R] G}
    (h : ∀ i, φ.comp (colimMap i) = ψ.comp (colimMap i)) : φ = ψ := by
  let x : InverseLimit (dualTransition ι G) :=
    ⟨fun i ↦ ψ.comp (colimMap i), fun _ _ hij ↦ by
      rw [dualTransition_def, LinearMap.comp_assoc, hC.1 hij]⟩
  exact (hC.eq_desc_of_comp_colimMap x φ h).trans
    (hC.eq_desc_of_comp_colimMap x ψ (fun _ ↦ rfl)).symm

/-- Rotman's Hom–colimit duality isomorphism:
$\mathrm{Hom}_R(C, G) \simeq_R \varprojlim_i \mathrm{Hom}_R(A_i, G)$. -/
noncomputable def homLinearEquivInverseLimit (hC : IsDirectColimitOn ι colimMap G) :
    (C →ₗ[R] G) ≃ₗ[R] InverseLimit (dualTransition ι G) where
  toFun φ := ⟨fun i ↦ φ.comp (colimMap i), fun _ _ hij ↦ by
    rw [dualTransition_def, LinearMap.comp_assoc, hC.1 hij]⟩
  invFun := hC.desc
  left_inv φ := (hC.eq_desc_of_comp_colimMap _ φ (fun _ ↦ rfl)).symm
  right_inv x := Subtype.ext (funext (hC.desc_comp_colimMap x))
  map_add' _ _ := by ext i a; rfl
  map_smul' _ _ := by ext i a; rfl

lemma homLinearEquivInverseLimit_def (hC : IsDirectColimitOn ι colimMap G)
    (φ : C →ₗ[R] G) (i : I) :
    (hC.homLinearEquivInverseLimit φ).val i = φ.comp (colimMap i) := by
  rfl

@[simp, grind =]
lemma homLinearEquivInverseLimit_apply (hC : IsDirectColimitOn ι colimMap G)
    (φ : C →ₗ[R] G) (i : I) :
    (hC.homLinearEquivInverseLimit φ).val i = φ.comp (colimMap i) := by
  rfl

@[simp, grind =]
lemma homLinearEquivInverseLimit_symm_apply (hC : IsDirectColimitOn ι colimMap G)
    (x : InverseLimit (dualTransition ι G)) :
    hC.homLinearEquivInverseLimit.symm x = hC.desc x := by
  rfl

end Duality

end IsDirectColimitOn

end HomColimitDuality

/-! ### Part 3: Exact Sequences, Short Exactness, and the Four and Five Lemmas -/

section ExactAlgebra

variable {R : Type*} [Semiring R]

/-- If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact and $f = 0$, then $g$ is injective. -/
theorem injective_of_exact_of_eq_zero {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g) (hf : f = 0) :
    Function.Injective g := by
  intro b₁ b₂ hb
  obtain ⟨a, ha⟩ := (hfg (b₁ - b₂)).mp (by rw [map_sub, hb, sub_self])
  rw [hf, LinearMap.zero_apply] at ha
  exact sub_eq_zero.mp ha.symm

/-- If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact and $A$ is subsingleton, then $g$ is
injective. -/
theorem injective_of_exact_of_subsingleton {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Subsingleton A] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g) :
    Function.Injective g :=
  injective_of_exact_of_eq_zero hfg (Subsingleton.elim _ _)

/-- If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact and $g = 0$, then $f$ is surjective. -/
theorem surjective_of_exact_of_eq_zero {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g) (hg : g = 0) :
    Function.Surjective f :=
  fun b ↦ (hfg b).mp (by rw [hg, LinearMap.zero_apply])

/-- If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact and $C$ is subsingleton, then $f$ is
surjective. -/
theorem surjective_of_exact_of_subsingleton {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    [Subsingleton C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g) :
    Function.Surjective f :=
  surjective_of_exact_of_eq_zero hfg (Subsingleton.elim _ _)

/-- If $A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D$ is exact at $B$ and $C$ with
$f = 0$ and $h = 0$, then $g$ is bijective. -/
theorem bijective_of_exact_of_eq_zero {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommMonoid D] [Module R D]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hf : f = 0) (hh : h = 0) :
    Function.Bijective g :=
  ⟨injective_of_exact_of_eq_zero hfg hf, surjective_of_exact_of_eq_zero hgh hh⟩

/-- If $A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D$ is exact at $B$ and $C$ with
$A$ and $D$ subsingleton, then $g$ is bijective. -/
theorem bijective_of_exact_of_subsingleton {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommMonoid D] [Module R D]
    [Subsingleton A] [Subsingleton D]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) :
    Function.Bijective g :=
  ⟨injective_of_exact_of_subsingleton hfg, surjective_of_exact_of_subsingleton hgh⟩

/-- If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact and $f = 0$, $g = 0$, then every $b \in B$
equals $0$. -/
theorem eq_zero_of_exact_of_flanking_zero {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g) (hf : f = 0) (hg : g = 0) (b : B) :
    b = 0 := by
  obtain ⟨a, ha⟩ := surjective_of_exact_of_eq_zero hfg hg b
  rw [← ha, hf, LinearMap.zero_apply]

/-- If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact and $A$, $C$ are subsingleton, then $B$ is
subsingleton. -/
theorem subsingleton_of_exact_of_flanking_subsingleton {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    [Subsingleton A] [Subsingleton C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g) :
    Subsingleton B :=
  ⟨fun b₁ b₂ ↦ by
    have hb₁ := eq_zero_of_exact_of_flanking_zero hfg (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) b₁
    have hb₂ := eq_zero_of_exact_of_flanking_zero hfg (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) b₂
    exact hb₁.trans hb₂.symm⟩

/-- The $R$-linear equivalence $B \simeq_R C$ induced by $g$ in an exact sequence
$A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D$ when $f = 0$ and $h = 0$. -/
noncomputable def linearEquivOfExactZero {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommMonoid D] [Module R D]
    {f : A →ₗ[R] B} (g : B →ₗ[R] C) {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hf : f = 0) (hh : h = 0) :
    B ≃ₗ[R] C :=
  LinearEquiv.ofBijective g (bijective_of_exact_of_eq_zero hfg hgh hf hh)

@[simp, grind =]
lemma linearEquivOfExactZero_apply {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommMonoid D] [Module R D]
    {f : A →ₗ[R] B} (g : B →ₗ[R] C) {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hf : f = 0) (hh : h = 0) (b : B) :
    linearEquivOfExactZero g hfg hgh hf hh b = g b := by
  rfl

/-- The $R$-linear equivalence $B \simeq_R C$ induced by $g$ in an exact sequence
$A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D$ when $A$ and $D$ are subsingleton. -/
noncomputable def linearEquivOfExactSubsingleton {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommMonoid D] [Module R D]
    [Subsingleton A] [Subsingleton D]
    {f : A →ₗ[R] B} (g : B →ₗ[R] C) {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) :
    B ≃ₗ[R] C :=
  LinearEquiv.ofBijective g (bijective_of_exact_of_subsingleton hfg hgh)

@[simp, grind =]
lemma linearEquivOfExactSubsingleton_apply {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommMonoid D] [Module R D]
    [Subsingleton A] [Subsingleton D]
    {f : A →ₗ[R] B} (g : B →ₗ[R] C) {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (b : B) :
    linearEquivOfExactSubsingleton g hfg hgh b = g b := by
  rfl

/-- A composable pair of $R$-linear maps $A \xrightarrow{f} B \xrightarrow{g} C$ is short exact if
$f$ is injective, $(f, g)$ is exact at $B$, and $g$ is surjective. -/
@[expose] def IsShortExact {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

lemma isShortExact_iff {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    IsShortExact f g ↔ Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g :=
  Iff.rfl

namespace IsShortExact

/-- In a short exact sequence $(f, g)$, the composite $g \circ f$ is zero. -/
lemma comp_eq_zero {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) : g.comp f = 0 :=
  h.2.1.linearMap_comp_eq_zero

/-- If $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ is short exact and $f = 0$, then $g$
induces an $R$-linear equivalence $B \simeq_R C$. -/
noncomputable def linearEquivOfZeroLeft {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) (hf : f = 0) :
    B ≃ₗ[R] C :=
  LinearEquiv.ofBijective g ⟨injective_of_exact_of_eq_zero h.2.1 hf, h.2.2⟩

@[simp, grind =]
lemma linearEquivOfZeroLeft_apply {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) (hf : f = 0) (b : B) :
    h.linearEquivOfZeroLeft hf b = g b := by
  rfl

/-- If $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ is short exact and $A$ is subsingleton,
then $g$ induces an $R$-linear equivalence $B \simeq_R C$. -/
noncomputable def linearEquivOfSubsingletonLeft {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Subsingleton A] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) :
    B ≃ₗ[R] C :=
  h.linearEquivOfZeroLeft (Subsingleton.elim _ _)

@[simp, grind =]
lemma linearEquivOfSubsingletonLeft_apply {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Subsingleton A] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) (b : B) :
    h.linearEquivOfSubsingletonLeft b = g b := by
  rfl

/-- If $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ is short exact and $C$ is subsingleton,
then $f$ induces an $R$-linear equivalence $A \simeq_R B$. -/
noncomputable def linearEquivOfSubsingletonRight {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    [Subsingleton C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) :
    A ≃ₗ[R] B :=
  LinearEquiv.ofBijective f ⟨h.1, surjective_of_exact_of_subsingleton h.2.1⟩

@[simp, grind =]
lemma linearEquivOfSubsingletonRight_apply {A B C : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    [Subsingleton C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) (a : A) :
    h.linearEquivOfSubsingletonRight a = f a := by
  rfl

end IsShortExact

section FiveLemma

variable {M₁ M₂ M₃ M₄ M₅ N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄] [AddCommGroup M₅] [Module R M₅]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃] [AddCommGroup N₄] [Module R N₄] [AddCommGroup N₅] [Module R N₅]

private lemma comp_square_apply {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    {g : C →ₗ[R] D} {α : A →ₗ[R] C} {β : B →ₗ[R] D} {f : A →ₗ[R] B}
    (hc : g.comp α = β.comp f) (x : A) : g (α x) = β (f x) :=
  DFunLike.congr_fun hc x

/-- Injective Four Lemma for $R$-modules: in a commutative ladder with exactness at $M_2, M_3$
and $N_2$, if $\alpha_1$ is surjective and $\alpha_2, \alpha_4$ are injective, then $\alpha_3$ is
injective. -/
theorem fourLemma_injective
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄}
    {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃} {g₃ : N₃ →ₗ[R] N₄}
    {α₁ : M₁ →ₗ[R] N₁} {α₂ : M₂ →ₗ[R] N₂} {α₃ : M₃ →ₗ[R] N₃} {α₄ : M₄ →ₗ[R] N₄}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hg₁₂ : Function.Exact g₁ g₂)
    (hc₁ : g₁.comp α₁ = α₂.comp f₁) (hc₂ : g₂.comp α₂ = α₃.comp f₂) (hc₃ : g₃.comp α₃ = α₄.comp f₃)
    (hα₁ : Function.Surjective α₁) (hα₂ : Function.Injective α₂) (hα₄ : Function.Injective α₄) :
    Function.Injective α₃ := by
  rw [injective_iff_map_eq_zero]
  intro x₃ hx₃
  have h4 : α₄ (f₃ x₃) = 0 := by rw [← comp_square_apply hc₃, hx₃, map_zero]
  obtain ⟨x₂, hx₂⟩ := (hf₂₃ x₃).mp (hα₄ (by rw [h4, map_zero]))
  obtain ⟨y₁, hy₁⟩ := (hg₁₂ (α₂ x₂)).mp (by rw [comp_square_apply hc₂, hx₂, hx₃])
  obtain ⟨x₁, hx₁⟩ := hα₁ y₁
  have hf1x : f₁ x₁ = x₂ := hα₂ (by rw [← comp_square_apply hc₁, hx₁, hy₁])
  rw [← hx₂, ← hf1x]
  exact hf₁₂.apply_apply_eq_zero x₁

/-- Surjective Four Lemma for $R$-modules: in a commutative ladder with exactness at $M_4$ and
$N_3, N_4$, if $\alpha_2, \alpha_4$ are surjective and $\alpha_5$ is injective, then $\alpha_3$ is
surjective. -/
theorem fourLemma_surjective
    {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {g₂ : N₂ →ₗ[R] N₃} {g₃ : N₃ →ₗ[R] N₄} {g₄ : N₄ →ₗ[R] N₅}
    {α₂ : M₂ →ₗ[R] N₂} {α₃ : M₃ →ₗ[R] N₃} {α₄ : M₄ →ₗ[R] N₄} {α₅ : M₅ →ₗ[R] N₅}
    (hf₃₄ : Function.Exact f₃ f₄) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hc₂ : g₂.comp α₂ = α₃.comp f₂) (hc₃ : g₃.comp α₃ = α₄.comp f₃) (hc₄ : g₄.comp α₄ = α₅.comp f₄)
    (hα₂ : Function.Surjective α₂) (hα₄ : Function.Surjective α₄) (hα₅ : Function.Injective α₅) :
    Function.Surjective α₃ := by
  intro y₃
  obtain ⟨x₄, hx₄⟩ := hα₄ (g₃ y₃)
  have h5 : α₅ (f₄ x₄) = 0 := by
    rw [← comp_square_apply hc₄, hx₄, hg₃₄.apply_apply_eq_zero y₃]
  obtain ⟨x₃, hx₃⟩ := (hf₃₄ x₄).mp (hα₅ (by rw [h5, map_zero]))
  obtain ⟨y₂, hy₂⟩ := (hg₂₃ (y₃ - α₃ x₃)).mp
    (by rw [map_sub, comp_square_apply hc₃, hx₃, hx₄, sub_self])
  obtain ⟨x₂, hx₂⟩ := hα₂ y₂
  refine ⟨x₃ + f₂ x₂, ?_⟩
  rw [map_add, ← comp_square_apply hc₂, hx₂, hy₂, add_sub_cancel]

/-- Five Lemma for $R$-modules: in a commutative 5-term ladder with exact rows, if $\alpha_1$ is
surjective, $\alpha_2$ and $\alpha_4$ are bijective, and $\alpha_5$ is injective, then $\alpha_3$
is bijective. -/
theorem fiveLemma_bijective
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃} {g₃ : N₃ →ₗ[R] N₄} {g₄ : N₄ →ₗ[R] N₅}
    {α₁ : M₁ →ₗ[R] N₁} {α₂ : M₂ →ₗ[R] N₂} {α₃ : M₃ →ₗ[R] N₃}
    {α₄ : M₄ →ₗ[R] N₄} {α₅ : M₅ →ₗ[R] N₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hc₁ : g₁.comp α₁ = α₂.comp f₁) (hc₂ : g₂.comp α₂ = α₃.comp f₂)
    (hc₃ : g₃.comp α₃ = α₄.comp f₃) (hc₄ : g₄.comp α₄ = α₅.comp f₄)
    (hα₁ : Function.Surjective α₁) (hα₂ : Function.Bijective α₂)
    (hα₄ : Function.Bijective α₄) (hα₅ : Function.Injective α₅) :
    Function.Bijective α₃ :=
  ⟨fourLemma_injective hf₁₂ hf₂₃ hg₁₂ hc₁ hc₂ hc₃ hα₁ hα₂.1 hα₄.1,
    fourLemma_surjective hf₃₄ hg₂₃ hg₃₄ hc₂ hc₃ hc₄ hα₂.2 hα₄.2 hα₅⟩

/-- The $R$-linear equivalence $M_3 \simeq_R N_3$ from
`PaperLib.AlgebraicTopology.fiveLemma_bijective`. -/
noncomputable def fiveLemmaLinearEquiv
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃} {g₃ : N₃ →ₗ[R] N₄} {g₄ : N₄ →ₗ[R] N₅}
    {α₁ : M₁ →ₗ[R] N₁} {α₂ : M₂ →ₗ[R] N₂} (α₃ : M₃ →ₗ[R] N₃)
    {α₄ : M₄ →ₗ[R] N₄} {α₅ : M₅ →ₗ[R] N₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hc₁ : g₁.comp α₁ = α₂.comp f₁) (hc₂ : g₂.comp α₂ = α₃.comp f₂)
    (hc₃ : g₃.comp α₃ = α₄.comp f₃) (hc₄ : g₄.comp α₄ = α₅.comp f₄)
    (hα₁ : Function.Surjective α₁) (hα₂ : Function.Bijective α₂)
    (hα₄ : Function.Bijective α₄) (hα₅ : Function.Injective α₅) :
    M₃ ≃ₗ[R] N₃ :=
  LinearEquiv.ofBijective α₃
    (fiveLemma_bijective hf₁₂ hf₂₃ hf₃₄ hg₁₂ hg₂₃ hg₃₄ hc₁ hc₂ hc₃ hc₄ hα₁ hα₂ hα₄ hα₅)

@[simp, grind =]
lemma fiveLemmaLinearEquiv_apply
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃} {g₃ : N₃ →ₗ[R] N₄} {g₄ : N₄ →ₗ[R] N₅}
    {α₁ : M₁ →ₗ[R] N₁} {α₂ : M₂ →ₗ[R] N₂} (α₃ : M₃ →ₗ[R] N₃)
    {α₄ : M₄ →ₗ[R] N₄} {α₅ : M₅ →ₗ[R] N₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hc₁ : g₁.comp α₁ = α₂.comp f₁) (hc₂ : g₂.comp α₂ = α₃.comp f₂)
    (hc₃ : g₃.comp α₃ = α₄.comp f₃) (hc₄ : g₄.comp α₄ = α₅.comp f₄)
    (hα₁ : Function.Surjective α₁) (hα₂ : Function.Bijective α₂)
    (hα₄ : Function.Bijective α₄) (hα₅ : Function.Injective α₅) (x : M₃) :
    fiveLemmaLinearEquiv α₃ hf₁₂ hf₂₃ hf₃₄ hg₁₂ hg₂₃ hg₃₄ hc₁ hc₂ hc₃ hc₄ hα₁ hα₂ hα₄ hα₅ x =
      α₃ x := by
  rfl

end FiveLemma

end ExactAlgebra

/-! ### Part 4: Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `PaperLib.AlgebraicTopology.InverseLimit`: the constant
`ℤ`-system over `ℕ` has a nontrivial inverse limit containing both `0` and the constant `1` thread.
-/
theorem exists_nontrivial_inverseLimit_int :
    ∃ x y : InverseLimit (R := ℤ) (I := ℕ) (M := fun _ ↦ ℤ)
      (fun _ _ _ ↦ LinearMap.id), x ≠ y := by
  refine ⟨inverseLimitMk _ (fun _ ↦ 0) (fun _ _ _ ↦ rfl),
    inverseLimitMk _ (fun _ ↦ 1) (fun _ _ _ ↦ rfl), ?_⟩
  intro h
  have h0 := congrArg (inverseLimitProj (R := ℤ) (I := ℕ) (M := fun _ ↦ ℤ)
    (fun _ _ _ ↦ LinearMap.id) 0) h
  simp only [inverseLimitProj_apply, inverseLimitMk_val] at h0
  omega

/-- Negative witness for `PaperLib.AlgebraicTopology.InverseLimit`: the non-constant thread
`n ↦ (n : ℤ)` does not belong to the inverse limit of the constant `ℤ`-system over `ℕ`. -/
theorem exists_not_mem_inverseLimit_int :
    ∃ x : ℕ → ℤ, x ∉ InverseLimit (R := ℤ) (I := ℕ) (M := fun _ ↦ ℤ)
      (fun _ _ _ ↦ LinearMap.id) := by
  refine ⟨fun n ↦ (n : ℤ), fun h ↦ ?_⟩
  have h01 := h (Nat.zero_le 1)
  simp only [LinearMap.id_apply] at h01
  omega

/-- Positive `[Nontrivial]` witness for `PaperLib.AlgebraicTopology.IsDirectColimitOn`: the
constant `ℤ`-system over `ℕ` with identity cocone maps is a universal direct colimit with respect to
`ℤ`. -/
theorem isDirectColimitOn_const_int :
    IsDirectColimitOn (R := ℤ) (I := ℕ) (A := fun _ ↦ ℤ)
      (fun _ _ _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id) ℤ := by
  refine ⟨fun _ _ _ ↦ rfl, fun f hf ↦ ?_⟩
  refine ⟨f 0, fun i ↦ ?_, fun φ hφ ↦ ?_⟩
  · have h0i := hf (Nat.zero_le i)
    simpa only [LinearMap.comp_id] using h0i.symm
  · simpa only [LinearMap.comp_id] using hφ 0

/-- Negative witness for `PaperLib.AlgebraicTopology.IsDirectColimitOn`: the zero cocone into `ℤ`
fails to be a universal direct colimit for the constant `ℤ`-system over `ℕ`. -/
theorem not_isDirectColimitOn_zero_int :
    ¬ IsDirectColimitOn (R := ℤ) (I := ℕ) (A := fun _ ↦ ℤ)
      (fun _ _ _ ↦ LinearMap.id) (fun _ ↦ (0 : ℤ →ₗ[ℤ] ℤ)) ℤ := by
  intro hC
  obtain ⟨φ, hφ, _⟩ := hC.2 (fun _ ↦ LinearMap.id) (fun _ _ _ ↦ rfl)
  have h0 := DFunLike.congr_fun (hφ 0) (1 : ℤ)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.id_apply] at h0
  omega

/-- Positive `[Nontrivial]` witness for `PaperLib.AlgebraicTopology.IsShortExact`: the split short
exact sequence $0 \to \mathbb{Z} \xrightarrow{\mathrm{inl}} \mathbb{Z} \times \mathbb{Z}
\xrightarrow{\mathrm{snd}} \mathbb{Z} \to 0$. -/
theorem isShortExact_inl_snd_int :
    IsShortExact (LinearMap.inl ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) :=
  ⟨LinearMap.inl_injective, Function.Exact.inl_snd, Prod.snd_surjective⟩

/-- Negative witness for `PaperLib.AlgebraicTopology.IsShortExact`: the pair `(0, LinearMap.snd)` on
`ℤ × ℤ` is not short exact because `0 : ℤ →ₗ[ℤ] ℤ × ℤ` is not injective. -/
theorem not_isShortExact_zero_snd_int :
    ¬ IsShortExact (0 : ℤ →ₗ[ℤ] ℤ × ℤ) (LinearMap.snd ℤ ℤ ℤ) := by
  intro h
  have h01 : (0 : ℤ) = 1 := h.1 (by simp only [LinearMap.zero_apply])
  omega

/-- Positive `[Nontrivial]` witness exercising `PaperLib.AlgebraicTopology.fiveLemmaLinearEquiv` on
the nontrivial shear automorphism $(x, y) \mapsto (x + y, y)$ of `ℤ × ℤ`. -/
theorem exists_nontrivial_fiveLemmaLinearEquiv_int :
    ∃ e : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ), e (0, 1) = (1, 1) := by
  let shear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)
  have hc₁ : (0 : (0 : Submodule ℤ ℤ) →ₗ[ℤ] ℤ).comp LinearMap.id =
      LinearMap.id.comp (0 : (0 : Submodule ℤ ℤ) →ₗ[ℤ] ℤ) := rfl
  have hc₂ : (LinearMap.inl ℤ ℤ ℤ).comp LinearMap.id = shear.comp (LinearMap.inl ℤ ℤ ℤ) := by
    ext <;> simp [shear]
  have hc₃ : (LinearMap.snd ℤ ℤ ℤ).comp shear = LinearMap.id.comp (LinearMap.snd ℤ ℤ ℤ) := by
    ext <;> rfl
  have hc₄ : (0 : ℤ →ₗ[ℤ] (0 : Submodule ℤ ℤ)).comp LinearMap.id =
      LinearMap.id.comp (0 : ℤ →ₗ[ℤ] (0 : Submodule ℤ ℤ)) := rfl
  have h0_inl : Function.Exact (0 : (0 : Submodule ℤ ℤ) →ₗ[ℤ] ℤ) (LinearMap.inl ℤ ℤ ℤ) :=
    (LinearMap.exact_zero_iff_injective _ _).mpr LinearMap.inl_injective
  have hsnd_0 : Function.Exact (LinearMap.snd ℤ ℤ ℤ) (0 : ℤ →ₗ[ℤ] (0 : Submodule ℤ ℤ)) :=
    (LinearMap.exact_zero_iff_surjective _ _).mpr Prod.snd_surjective
  refine ⟨fiveLemmaLinearEquiv shear h0_inl Function.Exact.inl_snd hsnd_0
    h0_inl Function.Exact.inl_snd hsnd_0 hc₁ hc₂ hc₃ hc₄
    Function.surjective_id Function.bijective_id Function.bijective_id Function.injective_id, ?_⟩
  simp [shear]

end Witnesses

end PaperLib.AlgebraicTopology
