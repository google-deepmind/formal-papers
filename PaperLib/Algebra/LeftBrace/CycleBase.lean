module

public import PaperLib.Algebra.LeftBrace.PermGroupBrace
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Tactic.Abel

/-!
# Cycle Bases and Rump's Ideal–Congruence Correspondence

This module develops the theory of cycle bases and transitive cycle bases in left braces,
Rump's correspondence between ideals of a left brace and congruences of a cycle base, minimal
ideals of left braces, and the canonical embedding of an irretractable indecomposable cycle set
into its permutation group left brace.

## Main declarations

- `LeftBrace.IsLambdaInvariant`, `LeftBrace.instCycleSetLambdaInvariant`,
  `LeftBrace.instIsNondegenerateLambdaInvariant`: $\lambda$-invariant subsets of a left brace and
  their inherited non-degenerate cycle set structure.
- `LeftBrace.IsCycleBase`, `LeftBrace.IsTransitiveCycleBase`,
  `LeftBrace.IsCycleBase.subgroup_closure_eq_top`,
  `LeftBrace.IsTransitiveCycleBase.isIndecomposable`,
  `LeftBrace.IsTransitiveCycleBase.nontrivial_of_socle_eq_bot`: cycle bases and transitive cycle
  bases of a left brace.
- `LeftBrace.IdealActsTransitively`, `LeftBrace.idealOrbitSetoid`,
  `LeftBrace.isCongruence_idealOrbitSetoid`, `LeftBrace.congruenceAddSubgroup`,
  `LeftBrace.congruenceIdeal`, `LeftBrace.isIdeal_congruenceIdeal`,
  `LeftBrace.idealOrbitSetoid_congruenceIdeal_le`: Rump's correspondence between ideals of a finite
  left brace and congruences of a cycle base.
- `LeftBrace.IsMinimalIdeal`, `LeftBrace.exists_isMinimalIdeal_le`: minimal ideals of left braces.
- `YangBaxter.CycleSet.isTransitiveCycleBase_range_ofSigmaInv`,
  `YangBaxter.CycleSet.equivRangeOfSigmaInv`: embedding an indecomposable irretractable cycle set
  as a transitive cycle base of its associated permutation group left brace.

## References

- W. Rump, *A decomposition theorem for square-free unitary solutions of the quantum Yang–Baxter
  equation*, Adv. Math. 193 (2005), 40–55.
- W. Rump, *Classification of cyclic braces*, J. Pure Appl. Algebra 209 (2007), 671–685.
- F. Cedó, E. Jespers, J. Okniński, *Braces and the Yang–Baxter equation*, Comm. Math. Phys. 327
  (2014), 101–116.
- M. Castelli, M. Mazzotta, P. Stefanelli, *Indecomposable involutive set-theoretic solutions of
  the Yang–Baxter equation and left nilpotent left braces*, J. Algebra 604 (2022), 205–231.
* Marco Castelli, *A characterization of finite simple set-theoretic solutions of the
  Yang-Baxter equation*, arXiv:2203.16693 (2023) (source licensed under CC BY 4.0).
-/

/-! ### Cycle Bases and Sub-Cycle-Sets of Left Braces -/

public section

namespace LeftBrace

section CycleBaseDefs

variable {A : Type*} [LeftBrace A]

/-- A subset $X \subseteq A$ of a left brace $A$ is **$\lambda$-invariant** (a union of
$\lambda$-orbits) if $\lambda_a(x) \in X$ for all $a \in A$ and $x \in X$. -/
class IsLambdaInvariant (X : Set A) : Prop where
  /-- Closure of `X` under `LeftBrace.lambda a` for all `a : A`. -/
  lambda_mem : ∀ a : A, ∀ {x : A}, x ∈ X → lambda a x ∈ X

/-- Pointwise characterization of `LeftBrace.IsLambdaInvariant`. -/
theorem isLambdaInvariant_iff {X : Set A} :
    IsLambdaInvariant X ↔ ∀ a : A, ∀ x ∈ X, lambda a x ∈ X :=
  ⟨fun h a _ hx ↦ h.lambda_mem a hx, fun h ↦ ⟨fun a {_} hx ↦ h a _ hx⟩⟩

/-- Restriction of $\lambda_a$ to a $\lambda$-invariant subset $X$ as a permutation of $X$. -/
def lambdaRestrictPerm (X : Set A) [IsLambdaInvariant X] (a : A) : Equiv.Perm X where
  toFun x := ⟨lambda a x.val, IsLambdaInvariant.lambda_mem a x.property⟩
  invFun x := ⟨lambda a⁻¹ x.val, IsLambdaInvariant.lambda_mem a⁻¹ x.property⟩
  left_inv x := Subtype.ext (lambda_inv_self_apply a x.val)
  right_inv x := Subtype.ext (apply_lambda_inv_self a x.val)

/-- Evaluation of `lambdaRestrictPerm`. -/
@[simp]
theorem lambdaRestrictPerm_apply (X : Set A) [IsLambdaInvariant X] (a : A) (x : X) :
    (lambdaRestrictPerm X a x).val = lambda a x.val := by rfl

/-- Evaluation of the inverse of `lambdaRestrictPerm`. -/
@[simp]
theorem lambdaRestrictPerm_symm_apply (X : Set A) [IsLambdaInvariant X] (a : A) (x : X) :
    ((lambdaRestrictPerm X a).symm x).val = lambda a⁻¹ x.val := by rfl

/-- The canonical cycle set structure on a $\lambda$-invariant subset $X \subseteq A$, given by
$x \cdot y = \lambda_x^{-1}(y)$. -/
instance instCycleSetLambdaInvariant (X : Set A) [IsLambdaInvariant X] :
    YangBaxter.CycleSet X where
  sigma x := lambdaRestrictPerm X x.val⁻¹
  cycle_eq x y z := by
    apply Subtype.ext
    simpa [lambdaRestrictPerm_apply] using LeftBrace.cycle_eq_sigmaPerm x.val y.val z.val

/-- Explicit formula for `sigma` on a $\lambda$-invariant subset $X \subseteq A$. -/
@[simp]
theorem sub_sigma_apply (X : Set A) [IsLambdaInvariant X] (x y : X) :
    (YangBaxter.CycleSet.sigma x y).val = lambda x.val⁻¹ y.val := by rfl

/-- Explicit formula for `(sigma x).symm` on a $\lambda$-invariant subset $X \subseteq A$. -/
@[simp]
theorem sub_sigma_symm_apply (X : Set A) [IsLambdaInvariant X] (x y : X) :
    ((YangBaxter.CycleSet.sigma x).symm y).val = lambda x.val y.val := by
  change ((lambdaRestrictPerm X x.val⁻¹).symm y).val = lambda x.val y.val
  rw [lambdaRestrictPerm_symm_apply, inv_inv]

/-- The inclusion $X \hookrightarrow A$ of a $\lambda$-invariant subset is a cycle set
homomorphism. -/
def subtypeCycleSetHom (X : Set A) [IsLambdaInvariant X] : YangBaxter.CycleSetHom X A where
  toFun := Subtype.val
  map_sigma' x y := by
    rw [sub_sigma_apply, LeftBrace.sigma_apply]

/-- Evaluation of `subtypeCycleSetHom`. -/
@[simp]
theorem subtypeCycleSetHom_apply (X : Set A) [IsLambdaInvariant X] (x : X) :
    subtypeCycleSetHom X x = x.val := by rfl

/-- Every finite $\lambda$-invariant subset of a left brace is a non-degenerate cycle set. -/
instance instIsNondegenerateLambdaInvariant (X : Set A) [IsLambdaInvariant X] [Finite X] :
    YangBaxter.CycleSet.IsNondegenerate X := by
  refine ⟨Finite.injective_iff_bijective.mp ?_⟩
  intro x y hxy
  apply Subtype.ext
  have h1 : YangBaxter.CycleSet.sqMap A x.val = YangBaxter.CycleSet.sqMap A y.val := by
    have hval := congrArg Subtype.val hxy
    simpa [YangBaxter.CycleSet.sqMap_apply, LeftBrace.sigma_apply] using hval
  exact (LeftBrace.isNondegenerate_cycleSet (A := A)).bijective_sqMap.injective h1

/-- A subset $X \subseteq A$ of a left brace $A$ is a **cycle base** if it is $\lambda$-invariant
and generates the additive group $(A, +)$. -/
def IsCycleBase (X : Set A) : Prop :=
  IsLambdaInvariant X ∧ AddSubgroup.closure X = ⊤

/-- Definitional equality for `LeftBrace.IsCycleBase`. -/
theorem isCycleBase_def (X : Set A) :
    IsCycleBase X = (IsLambdaInvariant X ∧ AddSubgroup.closure X = ⊤) := by rfl

/-- Unfolding characterization of `LeftBrace.IsCycleBase`. -/
@[simp]
theorem isCycleBase_iff {X : Set A} :
    IsCycleBase X ↔ IsLambdaInvariant X ∧ AddSubgroup.closure X = ⊤ := Iff.rfl

/-- A subset $X \subseteq A$ of a left brace $A$ is a **transitive cycle base** if it is a
nonempty cycle base on which $(A, \cdot)$ acts transitively via $\lambda$. -/
def IsTransitiveCycleBase (X : Set A) : Prop :=
  IsCycleBase X ∧ X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ a : A, lambda a x = y

/-- Definitional equality for `LeftBrace.IsTransitiveCycleBase`. -/
theorem isTransitiveCycleBase_def (X : Set A) :
    IsTransitiveCycleBase X =
      (IsCycleBase X ∧ X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ a : A, lambda a x = y) := by rfl

/-- Unfolding characterization of `LeftBrace.IsTransitiveCycleBase`. -/
@[simp]
theorem isTransitiveCycleBase_iff {X : Set A} :
    IsTransitiveCycleBase X ↔
      IsCycleBase X ∧ X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ a : A, lambda a x = y := Iff.rfl

/-- A finite cycle base of a left brace generates the multiplicative group $(A, \cdot)$ as well as
the additive group $(A, +)$. -/
theorem IsCycleBase.subgroup_closure_eq_top [Finite A] {X : Set A} (hX : IsCycleBase X) :
    Subgroup.closure X = ⊤ := by
  have : IsLambdaInvariant X := hX.1
  have : Finite X := Subtype.finite
  let H := Subgroup.closure X
  have hneg_mem : ∀ x ∈ X, -x ∈ H := by
    intro x hx
    rcases (YangBaxter.CycleSet.IsNondegenerate.bijective_sqMap (X := X)).surjective ⟨x, hx⟩ with
      ⟨⟨y, hy⟩, hyx⟩
    have hsq : -y⁻¹ = x := by
      have h1 := congrArg Subtype.val hyx
      change YangBaxter.CycleSet.sqMap A y = x at h1
      rw [LeftBrace.sqMap_eq_neg_inv] at h1
      exact h1
    have hneg : -x = y⁻¹ := by
      rw [← hsq, neg_neg]
    rw [hneg]
    exact H.inv_mem (Subgroup.subset_closure hy)
  have hadd_pos : ∀ u ∈ H, ∀ x ∈ X, u + x ∈ H := by
    intro u hu x hx
    rw [add_eq_mul_lambda_inv]
    exact H.mul_mem hu (Subgroup.subset_closure (IsLambdaInvariant.lambda_mem u⁻¹ hx))
  have hadd_neg : ∀ u ∈ H, ∀ x ∈ X, u + (-x) ∈ H := by
    intro u hu x hx
    rw [add_eq_mul_lambda_inv, map_neg]
    exact H.mul_mem hu (hneg_mem _ (IsLambdaInvariant.lambda_mem u⁻¹ hx))
  have hboth : ∀ a : A, a ∈ AddSubgroup.closure X → ∀ u ∈ H, u + a ∈ H ∧ u + (-a) ∈ H := by
    intro a ha
    refine AddSubgroup.closure_induction
      (p := fun a _ ↦ ∀ u ∈ H, u + a ∈ H ∧ u + (-a) ∈ H) ?_ ?_ ?_ ?_ ha
    · intro x hx u hu
      exact ⟨hadd_pos u hu x hx, hadd_neg u hu x hx⟩
    · intro u hu
      simpa using hu
    · intro b c _ _ ihb ihc u hu
      refine ⟨?_, ?_⟩
      · rw [← add_assoc]
        exact (ihc (u + b) (ihb u hu).1).1
      · rw [neg_add, ← add_assoc]
        exact (ihc (u + -b) (ihb u hu).2).2
    · intro b _ ihb u hu
      rw [neg_neg]
      exact ⟨(ihb u hu).2, (ihb u hu).1⟩
  rw [eq_top_iff]
  intro a _
  have ha : a ∈ AddSubgroup.closure X := by
    rw [hX.2]
    exact True.intro
  have h0 : (0 : A) ∈ H := by
    rw [← one_eq_zero]
    exact H.one_mem
  simpa using (hboth a ha 0 h0).1

/-- Every finite transitive cycle base of a left brace is an indecomposable cycle set. -/
theorem IsTransitiveCycleBase.isIndecomposable [Finite A] {X : Set A} [IsLambdaInvariant X]
    (hX : IsTransitiveCycleBase X) : YangBaxter.CycleSet.IsIndecomposable X := by
  rw [YangBaxter.CycleSet.isIndecomposable_iff]
  refine ⟨⟨⟨hX.2.1.choose, hX.2.1.choose_spec⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  rcases hX.2.2 x.val x.property y.val y.property with ⟨a, ha⟩
  have hmem : a ∈ Subgroup.closure X := by
    rw [hX.1.subgroup_closure_eq_top]
    exact True.intro
  have hperm_mem : lambdaRestrictPerm X a ∈ YangBaxter.CycleSet.permGroup X := by
    refine Subgroup.closure_induction
      (p := fun b _ ↦ lambdaRestrictPerm X b ∈ YangBaxter.CycleSet.permGroup X) ?_ ?_ ?_ ?_ hmem
    · intro z hz
      have hinv : lambdaRestrictPerm X z = (YangBaxter.CycleSet.sigma (⟨z, hz⟩ : X))⁻¹ := by
        ext w
        rw [lambdaRestrictPerm_apply, Equiv.Perm.inv_def, sub_sigma_symm_apply]
      rw [hinv]
      exact (YangBaxter.CycleSet.permGroup X).inv_mem
        (YangBaxter.CycleSet.sigma_mem_permGroup (⟨z, hz⟩ : X))
    · have h1 : lambdaRestrictPerm X (1 : A) = 1 := by
        ext w
        rw [lambdaRestrictPerm_apply, lambda_one_apply]
        rfl
      rw [h1]
      exact (YangBaxter.CycleSet.permGroup X).one_mem
    · intro b c _ _ ihb ihc
      have hmul : lambdaRestrictPerm X (b * c) =
          lambdaRestrictPerm X b * lambdaRestrictPerm X c := by
        ext w
        rw [lambdaRestrictPerm_apply, lambda_mul_apply]
        rfl
      rw [hmul]
      exact (YangBaxter.CycleSet.permGroup X).mul_mem ihb ihc
    · intro b _ ihb
      have hinv : lambdaRestrictPerm X b⁻¹ = (lambdaRestrictPerm X b)⁻¹ := by
        ext w
        rw [lambdaRestrictPerm_apply, Equiv.Perm.inv_def, lambdaRestrictPerm_symm_apply]
      rw [hinv]
      exact (YangBaxter.CycleSet.permGroup X).inv_mem ihb
  refine ⟨⟨lambdaRestrictPerm X a, hperm_mem⟩, ?_⟩
  apply Subtype.ext
  exact ha

/-- If $A$ is a nontrivial left brace with $\mathrm{Soc}(A) = \{0\}$ and $X$ is a transitive cycle
base of $A$, then $X$ has at least two elements. -/
theorem IsTransitiveCycleBase.nontrivial_of_socle_eq_bot [Nontrivial A] {X : Set A}
    (hsoc : socle A = ⊥) (hX : IsTransitiveCycleBase X) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hfix : ∀ a : A, ∀ x ∈ X, lambda a x = x := by
    intro a x hx
    have hmem : lambda a x ∈ X := hX.1.1.lambda_mem a hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨lambda a x, hmem⟩ : X) ⟨x, hx⟩)
  have htriv : ∀ a : A, a ∈ socle A := by
    intro a
    rw [mem_socle_iff_lambda_apply]
    intro b
    have hb : b ∈ AddSubgroup.closure X := by
      rw [hX.1.2]
      exact True.intro
    refine AddSubgroup.closure_induction (p := fun c _ ↦ lambda a c = c) ?_ ?_ ?_ ?_ hb
    · intro x hx
      exact hfix a x hx
    · exact map_zero (lambda a).toAdd
    · intro c d _ _ ihc ihd
      rw [map_add, ihc, ihd]
    · intro c _ ihc
      rw [map_neg, ihc]
  rcases exists_ne (1 : A) with ⟨a, ha⟩
  have hbot : a ∈ (⊥ : Subgroup A) := hsoc ▸ htriv a
  exact ha (Subgroup.mem_bot.mp hbot)

end CycleBaseDefs

/-! ### Rump's Correspondence Between Ideals and Congruences -/

section IdealCongruence

variable {A : Type*} [LeftBrace A]

/-- A subgroup $I \le (A, \cdot)$ **acts transitively** on $X \subseteq A$ via $\lambda$ if for
all $x, y \in X$ there exists $u \in I$ with $\lambda_u(x) = y$. -/
def IdealActsTransitively (I : Subgroup A) (X : Set A) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ u ∈ I, lambda u x = y

/-- Definitional equality for `LeftBrace.IdealActsTransitively`. -/
theorem idealActsTransitively_def (I : Subgroup A) (X : Set A) :
    IdealActsTransitively I X = (∀ x ∈ X, ∀ y ∈ X, ∃ u ∈ I, lambda u x = y) := by rfl

/-- Unfolding characterization of `LeftBrace.IdealActsTransitively`. -/
@[simp]
theorem idealActsTransitively_iff {I : Subgroup A} {X : Set A} :
    IdealActsTransitively I X ↔ ∀ x ∈ X, ∀ y ∈ X, ∃ u ∈ I, lambda u x = y := Iff.rfl

/-- The orbit equivalence relation on a subset $X \subseteq A$ induced by the $\lambda$-action of
a subgroup $I \le (A, \cdot)$. -/
def idealOrbitSetoid (I : Subgroup A) (X : Set A) : Setoid X where
  r x y := ∃ u ∈ I, lambda u x.val = y.val
  iseqv :=
    { refl := fun x ↦ ⟨1, I.one_mem, lambda_one_apply x.val⟩
      symm := fun ⟨u, hu, hux⟩ ↦
        ⟨u⁻¹, I.inv_mem hu, by rw [← hux, lambda_inv_self_apply]⟩
      trans := fun ⟨u, hu, hux⟩ ⟨v, hv, hvy⟩ ↦
        ⟨v * u, I.mul_mem hv hu, by rw [lambda_mul_apply, hux, hvy]⟩ }

/-- Unfolding the relation of `LeftBrace.idealOrbitSetoid`. -/
@[simp]
theorem idealOrbitSetoid_rel (I : Subgroup A) (X : Set A) (x y : X) :
    idealOrbitSetoid I X x y ↔ ∃ u ∈ I, lambda u x.val = y.val := Iff.rfl

/-- `idealOrbitSetoid I X = ⊤` if and only if $I$ acts transitively on $X$. -/
theorem idealOrbitSetoid_eq_top_iff (I : Subgroup A) (X : Set A) :
    idealOrbitSetoid I X = ⊤ ↔ IdealActsTransitively I X := by
  constructor
  · intro h x hx y hy
    have hrel : idealOrbitSetoid I X ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [h]
      exact True.intro
    exact hrel
  · intro h
    ext x y
    simp only [Setoid.top_def]
    exact iff_true_intro (h x.val x.property y.val y.property)

/-- If `idealOrbitSetoid I X = ⊥` for a cycle base $X$, then $I \subseteq \mathrm{Soc}(A)$. -/
theorem le_socle_of_idealOrbitSetoid_eq_bot {I : Subgroup A} {X : Set A}
    (hX : IsCycleBase X) (hbot : idealOrbitSetoid I X = ⊥) : I ≤ socle A := by
  intro u hu
  rw [mem_socle_iff_lambda_apply]
  intro b
  have hb : b ∈ AddSubgroup.closure X := by
    rw [hX.2]
    exact True.intro
  refine AddSubgroup.closure_induction (p := fun c _ ↦ lambda u c = c) ?_ ?_ ?_ ?_ hb
  · intro x hx
    have hrel : idealOrbitSetoid I X ⟨x, hx⟩ ⟨lambda u x, hX.1.lambda_mem u hx⟩ := ⟨u, hu, rfl⟩
    rw [hbot] at hrel
    exact (congrArg Subtype.val hrel).symm
  · exact map_zero (lambda u).toAdd
  · intro c d _ _ ihc ihd
    rw [map_add, ihc, ihd]
  · intro c _ ihc
    rw [map_neg, ihc]

/-- Rump's correspondence (Part 1): for any ideal $I$ of a left brace $A$ and any
$\lambda$-invariant subset $X \subseteq A$, the $I$-orbit equivalence relation is a congruence of
the cycle set $X$. -/
theorem isCongruence_idealOrbitSetoid (I : Subgroup A) [hI : IsIdeal I]
    (X : Set A) [IsLambdaInvariant X] :
    YangBaxter.CycleSet.IsCongruence X (idealOrbitSetoid I X) := by
  refine ⟨fun x y x' y' ⟨u, hu, hxy⟩ ⟨v, hv, hx'y'⟩ ↦ ?_,
    fun x y x' y' ⟨u, hu, hxy⟩ ⟨v, hv, hx'y'⟩ ↦ ?_⟩
  · have hsub : y.val - x.val ∈ I := by
      rw [← hxy]
      exact (IsLeftIdeal.isIdeal_iff_lambda_sub_mem I).mp hI u hu x.val
    have hw : x.val⁻¹ * y.val ∈ I := by
      rw [inv_mul_mem_iff_neg_add_mem, neg_add_eq_sub]
      exact hsub
    set w := x.val⁻¹ * y.val
    have hy_eq : y.val = x.val * w := by simp [w]
    have hconj : x.val⁻¹ * v * x.val ∈ I := by
      have h1 := hI.toNormal.conj_mem v hv x.val⁻¹
      simpa [inv_inv] using h1
    refine ⟨w⁻¹ * (x.val⁻¹ * v * x.val), I.mul_mem (I.inv_mem hw) hconj, ?_⟩
    rw [sub_sigma_apply, sub_sigma_apply, ← hx'y', hy_eq]
    have hmul : w⁻¹ * (x.val⁻¹ * v * x.val) * x.val⁻¹ = (x.val * w)⁻¹ * v := by
      simp [mul_assoc]
    rw [← lambda_mul_apply, hmul, lambda_mul_apply]
  · have hsub : y.val - x.val ∈ I := by
      rw [← hxy]
      exact (IsLeftIdeal.isIdeal_iff_lambda_sub_mem I).mp hI u hu x.val
    have hw : x.val⁻¹ * y.val ∈ I := by
      rw [inv_mul_mem_iff_neg_add_mem, neg_add_eq_sub]
      exact hsub
    set w := x.val⁻¹ * y.val
    have hy_eq : y.val = x.val * w := by simp [w]
    have hconj : x.val * (w * v) * x.val⁻¹ ∈ I :=
      hI.toNormal.conj_mem (w * v) (I.mul_mem hw hv) x.val
    refine ⟨x.val * (w * v) * x.val⁻¹, hconj, ?_⟩
    rw [sub_sigma_symm_apply, sub_sigma_symm_apply, ← hx'y', hy_eq]
    have hmul : x.val * (w * v) * x.val⁻¹ * x.val = x.val * w * v := by
      simp [mul_assoc]
    rw [← lambda_mul_apply, hmul, lambda_mul_apply]

/-- The additive subgroup of $A$ generated by $\{x - y \mid x, y \in X,\; x \sim_c y\}$ for a
setoid $c$ on $X \subseteq A$. -/
def congruenceAddSubgroup (X : Set A) (c : Setoid X) : AddSubgroup A :=
  AddSubgroup.closure {a : A | ∃ x y : X, c x y ∧ a = x.val - y.val}

/-- Definitional equality for `LeftBrace.congruenceAddSubgroup`. -/
theorem congruenceAddSubgroup_def (X : Set A) (c : Setoid X) :
    congruenceAddSubgroup X c =
      AddSubgroup.closure {a : A | ∃ x y : X, c x y ∧ a = x.val - y.val} := by rfl

private lemma congruence_lambda_rel [Finite A] {X : Set A} [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [hc : YangBaxter.CycleSet.IsCongruence X c]
    (a : A) {x y : X} (hxy : c x y) :
    c (lambdaRestrictPerm X a x) (lambdaRestrictPerm X a y) := by
  have ha : a ∈ Subgroup.closure X := by
    rw [hX.subgroup_closure_eq_top]
    exact True.intro
  refine Subgroup.closure_induction
    (p := fun b _ ↦ ∀ {u v : X}, c u v →
      c (lambdaRestrictPerm X b u) (lambdaRestrictPerm X b v)) ?_ ?_ ?_ ?_ ha hxy
  · intro z hz u v huv
    have h1 : lambdaRestrictPerm X z u = (YangBaxter.CycleSet.sigma (⟨z, hz⟩ : X)).symm u := by
      apply Subtype.ext
      rw [lambdaRestrictPerm_apply, sub_sigma_symm_apply]
    have h2 : lambdaRestrictPerm X z v = (YangBaxter.CycleSet.sigma (⟨z, hz⟩ : X)).symm v := by
      apply Subtype.ext
      rw [lambdaRestrictPerm_apply, sub_sigma_symm_apply]
    rw [h1, h2]
    exact hc.sigma_symm_rel (c.refl ⟨z, hz⟩) huv
  · intro u v huv
    have h1 : lambdaRestrictPerm X (1 : A) u = u := Subtype.ext (lambda_one_apply u.val)
    have h2 : lambdaRestrictPerm X (1 : A) v = v := Subtype.ext (lambda_one_apply v.val)
    rwa [h1, h2]
  · intro b d _ _ ihb ihd u v huv
    have h1 : lambdaRestrictPerm X (b * d) u =
        lambdaRestrictPerm X b (lambdaRestrictPerm X d u) :=
      Subtype.ext (lambda_mul_apply b d u.val)
    have h2 : lambdaRestrictPerm X (b * d) v =
        lambdaRestrictPerm X b (lambdaRestrictPerm X d v) :=
      Subtype.ext (lambda_mul_apply b d v.val)
    rw [h1, h2]
    exact ihb (ihd huv)
  · intro b _ ihb u v huv
    have : Finite X := Subtype.finite
    let g : _root_.Quotient c → _root_.Quotient c :=
      _root_.Quotient.lift (fun w : X ↦ _root_.Quotient.mk c (lambdaRestrictPerm X b w))
        (fun _ _ hw ↦ _root_.Quotient.sound (ihb hw))
    have hg_surj : Function.Surjective g := by
      intro q
      refine _root_.Quotient.inductionOn q fun w ↦ ?_
      refine ⟨_root_.Quotient.mk c (lambdaRestrictPerm X b⁻¹ w), ?_⟩
      change _root_.Quotient.mk c (lambdaRestrictPerm X b (lambdaRestrictPerm X b⁻¹ w)) = _
      have heq : lambdaRestrictPerm X b (lambdaRestrictPerm X b⁻¹ w) = w :=
        Subtype.ext (apply_lambda_inv_self b w.val)
      rw [heq]
    have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
    apply _root_.Quotient.exact
    apply hg_inj
    change _root_.Quotient.mk c (lambdaRestrictPerm X b (lambdaRestrictPerm X b⁻¹ u)) =
      _root_.Quotient.mk c (lambdaRestrictPerm X b (lambdaRestrictPerm X b⁻¹ v))
    have hu : lambdaRestrictPerm X b (lambdaRestrictPerm X b⁻¹ u) = u :=
      Subtype.ext (apply_lambda_inv_self b u.val)
    have hv : lambdaRestrictPerm X b (lambdaRestrictPerm X b⁻¹ v) = v :=
      Subtype.ext (apply_lambda_inv_self b v.val)
    rw [hu, hv]
    exact _root_.Quotient.sound huv

/-- `congruenceAddSubgroup X c` is $\lambda$-invariant for every congruence $c$ of a finite
cycle base $X$. -/
theorem lambda_mem_congruenceAddSubgroup [Finite A] (X : Set A) [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [YangBaxter.CycleSet.IsCongruence X c]
    (a : A) {u : A} (hu : u ∈ congruenceAddSubgroup X c) :
    lambda a u ∈ congruenceAddSubgroup X c := by
  refine AddSubgroup.closure_induction
    (p := fun v _ ↦ lambda a v ∈ congruenceAddSubgroup X c) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, y, hxy, rfl⟩
    rw [map_sub]
    exact AddSubgroup.subset_closure
      ⟨lambdaRestrictPerm X a x, lambdaRestrictPerm X a y,
        congruence_lambda_rel hX c a hxy, rfl⟩
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro v w _ _ ihv ihw
    rw [map_add]
    exact AddSubgroup.add_mem _ ihv ihw
  · intro v _ ihv
    rw [map_neg]
    exact AddSubgroup.neg_mem _ ihv

/-- The subgroup of $(A, \cdot)$ associated to a congruence $c$ of a finite cycle base $X$,
whose underlying additive subgroup is generated by $\{x - y \mid x, y \in X,\; x \sim_c y\}$. -/
def congruenceIdeal [Finite A] (X : Set A) [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [YangBaxter.CycleSet.IsCongruence X c] : Subgroup A :=
  toSubgroupOfLambdaInvariant (congruenceAddSubgroup X c)
    (fun a _ hu ↦ lambda_mem_congruenceAddSubgroup X hX c a hu)

/-- Membership in `LeftBrace.congruenceIdeal`. -/
@[simp]
theorem mem_congruenceIdeal_iff [Finite A] (X : Set A) [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [YangBaxter.CycleSet.IsCongruence X c] {u : A} :
    u ∈ congruenceIdeal X hX c ↔ u ∈ congruenceAddSubgroup X c := Iff.rfl

private lemma congruenceIdeal_action_rel [Finite A] (X : Set A) [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [hc : YangBaxter.CycleSet.IsCongruence X c]
    {u : A} (hu : u ∈ congruenceAddSubgroup X c) (z : X) :
    c (lambdaRestrictPerm X u z) z := by
  have : Finite X := Subtype.finite
  let K : Set A := {v : A | ∀ w : X, c (lambdaRestrictPerm X v w) w}
  have hK_one : (1 : A) ∈ K := fun w ↦ by
    have h1 : lambdaRestrictPerm X (1 : A) w = w := Subtype.ext (lambda_one_apply w.val)
    rw [h1]
  have hK_mul : ∀ {v₁ v₂ : A}, v₁ ∈ K → v₂ ∈ K → v₁ * v₂ ∈ K := fun {v₁ v₂} hv₁ hv₂ w ↦ by
    have h1 : lambdaRestrictPerm X (v₁ * v₂) w =
        lambdaRestrictPerm X v₁ (lambdaRestrictPerm X v₂ w) :=
      Subtype.ext (lambda_mul_apply v₁ v₂ w.val)
    rw [h1]
    exact c.trans (hv₁ (lambdaRestrictPerm X v₂ w)) (hv₂ w)
  have hK_inv_mul : ∀ {x y : X}, c x y → x.val⁻¹ * y.val ∈ K := by
    intro x y hxy w
    let w' : X := lambdaRestrictPerm X y.val w
    have hstep : c (YangBaxter.CycleSet.sigma x w') (YangBaxter.CycleSet.sigma y w') :=
      hc.sigma_rel hxy (c.refl w')
    have hlhs : YangBaxter.CycleSet.sigma x w' = lambdaRestrictPerm X (x.val⁻¹ * y.val) w := by
      apply Subtype.ext
      rw [sub_sigma_apply, lambdaRestrictPerm_apply, lambdaRestrictPerm_apply, lambda_mul_apply]
    have hrhs : YangBaxter.CycleSet.sigma y w' = w := by
      apply Subtype.ext
      rw [sub_sigma_apply]
      exact lambda_inv_self_apply y.val w.val
    rwa [hlhs, hrhs] at hstep
  have hS_mem : ∀ {x y : X}, c x y → x.val - y.val ∈ K := by
    intro x y hxy
    rcases (YangBaxter.CycleSet.IsNondegenerate.bijective_sqMap (X := X)).surjective y with
      ⟨a, ha⟩
    have h_y : lambda a.val⁻¹ a.val = y.val := congrArg Subtype.val ha
    have ha_lam : lambdaRestrictPerm X a.val y = a := by
      apply Subtype.ext
      rw [lambdaRestrictPerm_apply, ← h_y, apply_lambda_inv_self]
    let b : X := lambdaRestrictPerm X a.val x
    have hab : c a b := by
      rw [← ha_lam]
      exact congruence_lambda_rel hX c a.val (c.symm hxy)
    have heq : a.val⁻¹ * b.val = x.val - y.val := by
      rw [inv_mul_eq_lambda_inv_neg_add, neg_add_eq_sub]
      change lambda a.val⁻¹ (lambda a.val x.val - a.val) = x.val - y.val
      rw [map_sub, lambda_inv_self_apply, h_y]
    rw [← heq]
    exact hK_inv_mul hab
  have hadd_K : ∀ w ∈ congruenceAddSubgroup X c, ∀ u' ∈ K, u' + w ∈ K ∧ u' + (-w) ∈ K := by
    intro w hw
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ ∀ u' ∈ K, u' + w ∈ K ∧ u' + (-w) ∈ K) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨x, y, hxy, rfl⟩ u' hu'
      refine ⟨?_, ?_⟩
      · have hstep : u' + (x.val - y.val) =
            u' * ((lambdaRestrictPerm X u'⁻¹ x).val - (lambdaRestrictPerm X u'⁻¹ y).val) := by
          rw [add_eq_mul_lambda_inv, map_sub]
          rfl
        rw [hstep]
        exact hK_mul hu' (hS_mem (congruence_lambda_rel hX c u'⁻¹ hxy))
      · have hstep : u' + -(x.val - y.val) =
            u' * ((lambdaRestrictPerm X u'⁻¹ y).val - (lambdaRestrictPerm X u'⁻¹ x).val) := by
          rw [neg_sub, add_eq_mul_lambda_inv, map_sub]
          rfl
        rw [hstep]
        exact hK_mul hu' (hS_mem (congruence_lambda_rel hX c u'⁻¹ (c.symm hxy)))
    · intro u' hu'
      simpa using hu'
    · intro w₁ w₂ _ _ ihw₁ ihw₂ u' hu'
      refine ⟨?_, ?_⟩
      · rw [← add_assoc]
        exact (ihw₂ (u' + w₁) (ihw₁ u' hu').1).1
      · rw [neg_add, ← add_assoc]
        exact (ihw₂ (u' + -w₁) (ihw₁ u' hu').2).2
    · intro w₁ _ ihw₁ u' hu'
      rw [neg_neg]
      exact ⟨(ihw₁ u' hu').2, (ihw₁ u' hu').1⟩
  have h0 : (0 : A) ∈ K := by
    rw [← one_eq_zero]
    exact hK_one
  have hu_mem : u ∈ K := by
    simpa using (hadd_K u hu 0 h0).1
  exact hu_mem z

/-- Rump's correspondence (Part 2a): for any finite left brace $A$, cycle base $X$, and congruence
$c$ of $X$, `congruenceIdeal X hX c` is a two-sided ideal of $A$. -/
theorem isIdeal_congruenceIdeal [Finite A] (X : Set A) [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [YangBaxter.CycleSet.IsCongruence X c] :
    IsIdeal (congruenceIdeal X hX c) := by
  refine isIdeal_toSubgroupOfLambdaInvariant (congruenceAddSubgroup X c) _ ?_
  intro u hu a
  have ha : a ∈ AddSubgroup.closure X := by
    rw [hX.2]
    exact True.intro
  refine AddSubgroup.closure_induction
    (p := fun b _ ↦ lambda u b - b ∈ congruenceAddSubgroup X c) ?_ ?_ ?_ ?_ ha
  · intro x hx
    have hrel := congruenceIdeal_action_rel X hX c hu ⟨x, hx⟩
    exact AddSubgroup.subset_closure ⟨lambdaRestrictPerm X u ⟨x, hx⟩, ⟨x, hx⟩, hrel, rfl⟩
  · rw [map_zero, sub_zero]
    exact AddSubgroup.zero_mem _
  · intro b d _ _ ihb ihd
    have hsplit : lambda u (b + d) - (b + d) = (lambda u b - b) + (lambda u d - d) := by
      rw [map_add]
      abel
    rw [hsplit]
    exact AddSubgroup.add_mem _ ihb ihd
  · intro b _ ihb
    have hsplit : lambda u (-b) - (-b) = -(lambda u b - b) := by
      rw [map_neg]
      abel
    rw [hsplit]
    exact AddSubgroup.neg_mem _ ihb

/-- Rump's correspondence (Part 2b): the orbit congruence on $X$ induced by
`congruenceIdeal X hX c` is a refinement of $c$. -/
theorem idealOrbitSetoid_congruenceIdeal_le [Finite A] (X : Set A) [IsLambdaInvariant X]
    (hX : IsCycleBase X) (c : Setoid X) [YangBaxter.CycleSet.IsCongruence X c] :
    idealOrbitSetoid (congruenceIdeal X hX c) X ≤ c := by
  intro x y ⟨u, hu, hux⟩
  have hrel := congruenceIdeal_action_rel X hX c hu x
  have heq : lambdaRestrictPerm X u x = y := Subtype.ext hux
  rw [heq] at hrel
  exact c.symm hrel

/-- A **minimal ideal** of a left brace $A$ is a non-trivial ideal $I \ne \bot$ that contains no
strictly smaller non-trivial ideal. -/
def IsMinimalIdeal (I : Subgroup A) : Prop :=
  IsIdeal I ∧ I ≠ ⊥ ∧ ∀ J : Subgroup A, IsIdeal J → J ≠ ⊥ → J ≤ I → J = I

/-- Definitional equality for `LeftBrace.IsMinimalIdeal`. -/
theorem isMinimalIdeal_def (I : Subgroup A) :
    IsMinimalIdeal I =
      (IsIdeal I ∧ I ≠ ⊥ ∧ ∀ J : Subgroup A, IsIdeal J → J ≠ ⊥ → J ≤ I → J = I) := by rfl

/-- Unfolding characterization of `LeftBrace.IsMinimalIdeal`. -/
@[simp]
theorem isMinimalIdeal_iff {I : Subgroup A} :
    IsMinimalIdeal I ↔
      IsIdeal I ∧ I ≠ ⊥ ∧ ∀ J : Subgroup A, IsIdeal J → J ≠ ⊥ → J ≤ I → J = I := Iff.rfl

/-- Every non-trivial ideal of a finite left brace contains a minimal ideal. -/
theorem exists_isMinimalIdeal_le [Finite A] {J : Subgroup A} (hJ : IsIdeal J) (hJne : J ≠ ⊥) :
    ∃ I : Subgroup A, IsMinimalIdeal I ∧ I ≤ J := by
  have haux : ∀ n : ℕ, ∀ K : Subgroup A, Nat.card K ≤ n → IsIdeal K → K ≠ ⊥ →
      ∃ I : Subgroup A, IsMinimalIdeal I ∧ I ≤ K := by
    intro n
    induction n with
    | zero =>
      intro K hK _ _
      have hpos : 0 < Nat.card K := Nat.card_pos
      omega
    | succ n ih =>
      intro K hK hKi hKne
      by_cases hmin : ∀ L : Subgroup A, IsIdeal L → L ≠ ⊥ → L ≤ K → L = K
      · exact ⟨K, ⟨hKi, hKne, hmin⟩, le_rfl⟩
      · push Not at hmin
        rcases hmin with ⟨L, hLi, hLne, hLle, hLneq⟩
        have hlt : Nat.card L < Nat.card K := by
          let : Fintype A := Fintype.ofFinite A
          classical
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card (Set.ssubset_iff_subset_ne.mpr
            ⟨hLle, fun heq ↦ hLneq (Subgroup.ext fun a ↦ by
              exact Set.ext_iff.mp heq a)⟩)
        rcases ih L (by omega) hLi hLne with ⟨I, hImin, hIL⟩
        exact ⟨I, hImin, hIL.trans hLle⟩
  exact haux (Nat.card J) J le_rfl hJ hJne

end IdealCongruence

end LeftBrace

/-! ### Cycle Base Embedding, Simplicity, and Prime-Size Classification -/

namespace YangBaxter.CycleSet

section EmbeddingIntoPermGroupBrace

variable {X : Type*} [CycleSet X] [IsNondegenerate X]

/-- `Set.range (PermGroupBrace.ofSigmaInv)` is $\lambda$-invariant in `PermGroupBrace X`. -/
instance instIsLambdaInvariantRangeOfSigmaInv :
    LeftBrace.IsLambdaInvariant (Set.range (PermGroupBrace.ofSigmaInv (X := X))) where
  lambda_mem g := by
    rintro _ ⟨y, rfl⟩
    exact ⟨g.toPerm y, (PermGroupBrace.lambda_ofSigmaInv g y).symm⟩

/-- If $X$ is an indecomposable non-degenerate cycle set, then
$\{\sigma_x^{-1} \mid x \in X\}$ is a transitive cycle base of $\mathcal{G}(X)$. -/
theorem isTransitiveCycleBase_range_ofSigmaInv (hind : IsIndecomposable X) :
    LeftBrace.IsTransitiveCycleBase (Set.range (PermGroupBrace.ofSigmaInv (X := X))) := by
  rw [isIndecomposable_iff] at hind
  rcases hind with ⟨⟨x₀⟩, htrans⟩
  refine ⟨⟨instIsLambdaInvariantRangeOfSigmaInv,
    PermGroupBrace.addSubgroup_closure_range_ofSigmaInv⟩, ⟨_, ⟨x₀, rfl⟩⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rcases htrans.exists_smul_eq x y with ⟨g, hg⟩
  refine ⟨PermGroupBrace.ofPermGroup g, ?_⟩
  rw [PermGroupBrace.lambda_ofSigmaInv]
  exact congrArg PermGroupBrace.ofSigmaInv hg

/-- If $X$ is an irretractable non-degenerate cycle set, then $x \mapsto \sigma_x^{-1}$ induces
a cycle set isomorphism $X \xrightarrow{\sim} \{\sigma_x^{-1} \mid x \in X\} \subseteq
\mathcal{G}(X)$. -/
noncomputable def equivRangeOfSigmaInv
    (hirr : PaperLib.YangBaxter.CycleSet.IsIrretractable X) :
    CycleSetEquiv X (Set.range (PermGroupBrace.ofSigmaInv (X := X))) := by
  have hinj : Function.Injective (PermGroupBrace.ofSigmaInv (X := X)) := by
    intro x y hxy
    have h1 := congrArg (fun g : PermGroupBrace X ↦ g.toPerm⁻¹) hxy
    have hinv : ∀ z : X, (PermGroupBrace.ofSigmaInv z).toPerm⁻¹ = sigma z := fun z ↦ by
      rw [PermGroupBrace.toPerm_ofSigmaInv]
      exact Equiv.symm_symm (sigma z)
    rw [hinv, hinv] at h1
    exact hirr h1
  refine
    { toEquiv := Equiv.ofBijective
        (fun x : X ↦ (⟨PermGroupBrace.ofSigmaInv x, ⟨x, rfl⟩⟩ :
          Set.range (PermGroupBrace.ofSigmaInv (X := X))))
        ⟨fun x y h ↦ hinj (congrArg Subtype.val h), fun ⟨_, ⟨x, rfl⟩⟩ ↦ ⟨x, rfl⟩⟩
      map_sigma' := fun x y ↦ ?_ }
  apply Subtype.ext
  change PermGroupBrace.ofSigmaInv (sigma x y) =
    LeftBrace.lambda (PermGroupBrace.ofSigmaInv x)⁻¹ (PermGroupBrace.ofSigmaInv y)
  rw [PermGroupBrace.inv_ofSigmaInv, PermGroupBrace.lambda_ofSigmaInv,
    PermGroupBrace.toPerm_ofSigma]

/-- Evaluation of `equivRangeOfSigmaInv`. -/
@[simp]
theorem equivRangeOfSigmaInv_apply (hirr : PaperLib.YangBaxter.CycleSet.IsIrretractable X)
    (x : X) :
    (equivRangeOfSigmaInv hirr x).val = PermGroupBrace.ofSigmaInv x := by rfl

end EmbeddingIntoPermGroupBrace

end YangBaxter.CycleSet
