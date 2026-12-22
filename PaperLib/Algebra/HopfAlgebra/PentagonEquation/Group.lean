module

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Algebra.HopfAlgebra.PentagonEquation.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Inverse-Semigroup Pentagon Identities and the Catino--Mazzotta--Miccoli Group Classification

This module establishes the structural identities for semigroup pentagon solutions on inverse
semigroups due to Colazzo--Jespers--Kubat (2020) and completes the Catino--Mazzotta--Miccoli
(2019/2020) classification of pentagon solutions on groups directly on top of the canonical
carriers `YangBaxter.IsPentagonTheta`, `YangBaxter.groupTheta`, `YangBaxter.thetaOneKer`, and
`YangBaxter.instNormalThetaOneKer` from `PaperLib.Algebra.YangBaxter.Pentagon`:

1. **Inverse-semigroup pentagon identities**: for any `YangBaxter.IsPentagonTheta θ` on an
   `InverseSemigroup S`, every $a \in S$ satisfies $\theta_a(a^*) = (\theta_{a a^*}(a))^*$,
   $\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^* \in E(S)$, and
   $\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$.
2. **Group identities and left-coset transversal classification**: on any group $G$, every
   `YangBaxter.IsPentagonTheta θ` satisfies $(\theta_a(b))^{-1} = \theta_{a b}(b^{-1})$,
   $\theta_a(a^{-1}) = (\theta_1(a))^{-1}$, right invariance $\theta_1(a k) = \theta_1(a)$,
   $\theta_a(k) = 1$, and $\theta_{a k} = \theta_a$ for $k \in \mathrm{YangBaxter.thetaOneKer}\,
   h\theta$;
   and group pentagon solutions correspond bijectively to pairs $(N, \mu)$ of a normal subgroup
   $N \trianglelefteq G$ and a normalized left coset transversal map $\mu : G \to G$ via
   `YangBaxter.groupTheta μ`.
3. **Concrete group witnesses**: a non-homomorphic transversal pentagon solution on
   `Multiplicative (ZMod 4)` with kernel $\{0, 2\}$ and coset representatives $\{0, 1\}$, and a
   non-abelian pentagon solution on `Equiv.Perm (Fin 3)` with normal kernel
   `alternatingGroup (Fin 3)`.

## Main definitions

- `PaperLib.PentagonEquation.IsGroupTransversal`,
  `PaperLib.PentagonEquation.groupPentagonEquivNormalTransversal`: left coset transversal maps and
  the classifying bijection between `YangBaxter.IsPentagonTheta` on a group $G$ and pairs
  $(N, \mu)$ of a normal subgroup and a normalized left coset transversal map.
- `PaperLib.PentagonEquation.zmod4EvenSubgroup`, `PaperLib.PentagonEquation.zmod4Transversal`,
  `PaperLib.PentagonEquation.permFin3Transversal`: concrete subgroups and normalized transversals on
  $\mathbb{Z}/4\mathbb{Z}$ and $\mathrm{Sym}_3$.

## Main results

- `PaperLib.PentagonEquation.theta_star_self`,
  `PaperLib.PentagonEquation.theta_star_mul_self_eq`,
  `PaperLib.PentagonEquation.theta_star_mul_self_mem_idempotents`,
  `PaperLib.PentagonEquation.theta_mul_star_self_eq_comp`: inverse-semigroup pentagon identities.
- `PaperLib.PentagonEquation.theta_inv`,
  `PaperLib.PentagonEquation.theta_inv_self`,
  `PaperLib.PentagonEquation.theta_one_right_mul_of_mem_thetaOneKer`,
  `PaperLib.PentagonEquation.theta_eq_one_of_mem_thetaOneKer`,
  `PaperLib.PentagonEquation.theta_mul_mem_thetaOneKer`: group inversion and kernel invariance
  identities on `YangBaxter.thetaOneKer`.
- `PaperLib.PentagonEquation.isPentagonTheta_groupTheta_of_isGroupTransversal`,
  `PaperLib.PentagonEquation.groupTheta_one_of_map_one`,
  `PaperLib.PentagonEquation.thetaOneKer_groupTheta_of_isGroupTransversal`,
  `PaperLib.PentagonEquation.isGroupTransversal_theta_one`: Catino--Mazzotta--Miccoli left-coset
  transversal classification theorems on `YangBaxter.groupTheta`.
- `PaperLib.PentagonEquation.isPentagonTheta_zmod4`,
  `PaperLib.PentagonEquation.thetaOneKer_zmod4`,
  `PaperLib.PentagonEquation.not_mulHom_zmod4Transversal`,
  `PaperLib.PentagonEquation.not_mulHom_zmod4Theta`,
  `PaperLib.PentagonEquation.isPentagonTheta_permFin3`,
  `PaperLib.PentagonEquation.thetaOneKer_permFin3`,
  `PaperLib.PentagonEquation.exists_mul_comm_ne_permFin3`: concrete abelian non-homomorphic and
  non-abelian group pentagon witnesses.

## References

- G. Militaru, *Heisenberg double, pentagon equation, structure and classification of
  finite-dimensional Hopf algebras*, Journal of the London Mathematical Society, 2004,
  doi:10.1112/s0024610703004897.
- F. Catino, M. Mazzotta, and M. M. Miccoli, *Set-theoretical solutions of the pentagon equation
  on groups*, Communications in Algebra, 2019/2020, doi:10.1080/00927872.2019.1632331.
- Ilaria Colazzo, Eric Jespers, and Łukasz Kubat, *Set-Theoretic Solutions of the Pentagon
  Equation*, Communications in Mathematical Physics, 2020, doi:10.1007/s00220-020-03862-6.
-/

public section

namespace PaperLib.PentagonEquation

/-! ### Section 1: Inverse-Semigroup Pentagon Identities -/

section InverseSemigroup

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- On an inverse semigroup $S$, every semigroup pentagon family $\theta$ satisfies
$\theta_a(a^*) = (\theta_{a a^*}(a))^*$ for all $a \in S$. -/
theorem theta_star_self (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ a (star a) = star (θ (a * star a) a) := by
  refine (InverseSemigroup.isSemigroupInverse_iff_eq_star
    (θ (a * star a) a) (θ a (star a))).mp ?_
  rw [isSemigroupInverse_iff]
  have he : (a * star a) * (a * star a) = a * star a :=
    InverseSemigroup.mem_idempotents_iff.mp (InverseSemigroup.mul_star_self_mem_idempotents a)
  have hu : θ (a * star a) a * θ a (star a) = θ (a * star a) (a * star a) := by
    have h1 := hθ.mul_theta_mul (a * star a) a (star a)
    rwa [InverseSemigroup.mul_star_mul_self a] at h1
  have hv : θ a (star a) * θ (a * star a) a = θ a (star a * a) :=
    hθ.mul_theta_mul a (star a) a
  refine ⟨?_, ?_⟩
  · calc θ (a * star a) a * θ a (star a) * θ (a * star a) a
        = θ (a * star a) (a * star a) * θ ((a * star a) * (a * star a)) a := by
          rw [hu, he]
      _ = θ (a * star a) ((a * star a) * a) :=
          hθ.mul_theta_mul (a * star a) (a * star a) a
      _ = θ (a * star a) a := by rw [InverseSemigroup.mul_star_mul_self a]
  · calc θ a (star a) * θ (a * star a) a * θ a (star a)
        = θ a (star a * a) * θ (a * (star a * a)) (star a) := by
          rw [hv, ← mul_assoc a (star a) a, InverseSemigroup.mul_star_mul_self a]
      _ = θ a ((star a * a) * star a) := hθ.mul_theta_mul a (star a * a) (star a)
      _ = θ a (star a) := by rw [InverseSemigroup.star_mul_self_mul_star a]

/-- On an inverse semigroup $S$, every semigroup pentagon family $\theta$ satisfies
$\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^*$ for all $a \in S$. -/
theorem theta_star_mul_self_eq (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ a (star a * a) = θ a (star a) * star (θ a (star a)) := by
  have hst : star (θ a (star a)) = θ (a * star a) a := by
    rw [theta_star_self hθ a, star_star]
  rw [← hθ.mul_theta_mul a (star a) a, hst]

/-- On an inverse semigroup $S$, $\theta_a(a^* a)$ belongs to $E(S)$ for every $a \in S$. -/
theorem theta_star_mul_self_mem_idempotents
    (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ a (star a * a) ∈ InverseSemigroup.idempotents S := by
  rw [theta_star_mul_self_eq hθ a]
  exact InverseSemigroup.mul_star_self_mem_idempotents (θ a (star a))

/-- On an inverse semigroup $S$, every semigroup pentagon family $\theta$ satisfies
$\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$ for all $a \in S$. -/
theorem theta_mul_star_self_eq_comp
    (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ (a * star a) = θ (θ (star a) (a * star a)) ∘ θ (star a) := by
  funext c
  have h := hθ.theta_theta_eq (star a) (a * star a) c
  rw [← mul_assoc (star a) a (star a), InverseSemigroup.star_mul_self_mul_star a] at h
  exact h.symm

end InverseSemigroup

/-! ### Section 2: Group Identities and Left-Coset Transversal Classification -/

section GroupClassification

variable {G : Type*} [Group G] {θ : G → G → G}

/-- On a group $G$, every semigroup pentagon family $\theta$ satisfies
$(\theta_a(b))^{-1} = \theta_{a b}(b^{-1})$ for all $a, b \in G$. -/
theorem theta_inv (hθ : YangBaxter.IsPentagonTheta θ) (a b : G) :
    (θ a b)⁻¹ = θ (a * b) b⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [hθ.mul_theta_mul a b b⁻¹, mul_inv_cancel, hθ.apply_one a]

/-- On a group $G$, every semigroup pentagon family $\theta$ satisfies
$\theta_a(a^{-1}) = (\theta_1(a))^{-1}$ for all $a \in G$. -/
theorem theta_inv_self (hθ : YangBaxter.IsPentagonTheta θ) (a : G) :
    θ a a⁻¹ = (θ 1 a)⁻¹ := by
  have h := theta_inv hθ a a⁻¹
  rw [mul_inv_cancel, inv_inv] at h
  exact inv_inj.mp (h.trans (inv_inv (θ 1 a)).symm)

/-- Right invariance of $\theta_1$ under multiplication by elements
$k \in \mathrm{YangBaxter.thetaOneKer}\, h\theta$. -/
theorem theta_one_right_mul_of_mem_thetaOneKer
    (hθ : YangBaxter.IsPentagonTheta θ) (a : G) {k : G}
    (hk : k ∈ YangBaxter.thetaOneKer hθ) :
    θ 1 (a * k) = θ 1 a := by
  have hconj : θ 1 (a * k * a⁻¹) = 1 :=
    (YangBaxter.mem_thetaOneKer_iff hθ _).mp
      ((YangBaxter.instNormalThetaOneKer hθ).conj_mem k hk a)
  have hmul : (a * k * a⁻¹) * a = a * k := by group
  rw [← hmul]
  exact hθ.one_mul_of_eq_one hconj a

/-- For every $a \in G$ and $k \in \mathrm{YangBaxter.thetaOneKer}\, h\theta$,
$\theta_a(k) = 1$. -/
theorem theta_eq_one_of_mem_thetaOneKer
    (hθ : YangBaxter.IsPentagonTheta θ) (a : G) {k : G}
    (hk : k ∈ YangBaxter.thetaOneKer hθ) :
    θ a k = 1 := by
  rw [hθ.apply_eq_inv_mul a k, theta_one_right_mul_of_mem_thetaOneKer hθ a hk, inv_mul_cancel]

/-- For every $a \in G$ and $k \in \mathrm{YangBaxter.thetaOneKer}\, h\theta$,
$\theta_{a k} = \theta_a$. -/
theorem theta_mul_mem_thetaOneKer
    (hθ : YangBaxter.IsPentagonTheta θ) (a : G) {k : G}
    (hk : k ∈ YangBaxter.thetaOneKer hθ) :
    θ (a * k) = θ a := by
  funext b
  have hconj : b⁻¹ * k * b ∈ YangBaxter.thetaOneKer hθ :=
    (YangBaxter.instNormalThetaOneKer hθ).conj_mem' k hk b
  have hprod : a * k * b = (a * b) * (b⁻¹ * k * b) := by group
  rw [hθ.apply_eq_inv_mul (a * k) b, hθ.apply_eq_inv_mul a b,
    theta_one_right_mul_of_mem_thetaOneKer hθ a hk, hprod,
    theta_one_right_mul_of_mem_thetaOneKer hθ (a * b) hconj]

/-- A map $\mu : G \to G$ is a left coset transversal map for a subgroup $N \le G$ if
$\mu(x)^{-1} x \in N$ for all $x \in G$ and $\mu(x) = \mu(y)$ whenever $x^{-1} y \in N$. -/
def IsGroupTransversal (N : Subgroup G) (μ : G → G) : Prop :=
  (∀ x : G, (μ x)⁻¹ * x ∈ N) ∧ (∀ ⦃x y : G⦄, x⁻¹ * y ∈ N → μ x = μ y)

lemma isGroupTransversal_def (N : Subgroup G) (μ : G → G) :
    IsGroupTransversal N μ =
      ((∀ x : G, (μ x)⁻¹ * x ∈ N) ∧ (∀ ⦃x y : G⦄, x⁻¹ * y ∈ N → μ x = μ y)) := by rfl

@[grind =]
lemma isGroupTransversal_iff (N : Subgroup G) (μ : G → G) :
    IsGroupTransversal N μ ↔
      (∀ x : G, (μ x)⁻¹ * x ∈ N) ∧ (∀ ⦃x y : G⦄, x⁻¹ * y ∈ N → μ x = μ y) := by rfl

/-- Representative membership $\mu(x)^{-1} x \in N$ of a left coset transversal map. -/
theorem IsGroupTransversal.inv_mul_mem {N : Subgroup G} {μ : G → G}
    (hμ : IsGroupTransversal N μ) (x : G) : (μ x)⁻¹ * x ∈ N :=
  hμ.1 x

/-- Left-coset constancy of a left coset transversal map:
$x^{-1} y \in N \implies \mu(x) = \mu(y)$. -/
theorem IsGroupTransversal.eq_of_inv_mul_mem {N : Subgroup G} {μ : G → G}
    (hμ : IsGroupTransversal N μ) {x y : G} (hxy : x⁻¹ * y ∈ N) : μ x = μ y :=
  hμ.2 hxy

/-- Catino--Mazzotta--Miccoli transversal construction: for any normal subgroup
$N \trianglelefteq G$ and left coset transversal map $\mu : G \to G$ for $N$,
`YangBaxter.groupTheta μ` satisfies `YangBaxter.IsPentagonTheta`. -/
theorem isPentagonTheta_groupTheta_of_isGroupTransversal {N : Subgroup G} [hN : N.Normal]
    {μ : G → G} (hμ : IsGroupTransversal N μ) :
    YangBaxter.IsPentagonTheta (YangBaxter.groupTheta μ) := by
  have hinv : ∀ a x : G, μ ((μ a)⁻¹ * μ (a * x)) = μ x := fun a x ↦ by
    have hu : (μ a)⁻¹ * a ∈ N := hμ.inv_mul_mem a
    have hv : (μ (a * x))⁻¹ * (a * x) ∈ N := hμ.inv_mul_mem (a * x)
    have hconj : x⁻¹ * ((μ a)⁻¹ * a) * x ∈ N := hN.conj_mem' _ hu x
    have hmem : (x⁻¹ * ((μ a)⁻¹ * a) * x) * ((μ (a * x))⁻¹ * (a * x))⁻¹ ∈ N :=
      N.mul_mem hconj (N.inv_mem hv)
    have hid : x⁻¹ * ((μ a)⁻¹ * μ (a * x)) =
        (x⁻¹ * ((μ a)⁻¹ * a) * x) * ((μ (a * x))⁻¹ * (a * x))⁻¹ := by group
    exact (hμ.eq_of_inv_mul_mem (hid ▸ hmem)).symm
  rw [YangBaxter.isPentagonTheta_iff]
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [YangBaxter.groupTheta_apply]
    group
  · simp only [YangBaxter.groupTheta_apply]
    have hmul : (μ a)⁻¹ * μ (a * b) * ((μ (a * b))⁻¹ * μ (a * b * c)) =
        (μ a)⁻¹ * μ (a * (b * c)) := by group
    rw [hmul, hinv a b, hinv a (b * c)]

/-- When a map $\mu : G \to G$ is normalized ($\mu(1) = 1$), `YangBaxter.groupTheta μ 1 = μ`. -/
theorem groupTheta_one_of_map_one {μ : G → G} (hμ1 : μ 1 = 1) :
    YangBaxter.groupTheta μ 1 = μ := by
  funext b
  simp only [YangBaxter.groupTheta_apply, hμ1, inv_one, one_mul]

/-- When $\mu : G \to G$ is a normalized ($\mu(1) = 1$) left coset transversal map for a normal
subgroup $N \trianglelefteq G$, the kernel of `YangBaxter.groupTheta μ` is $N$. -/
theorem thetaOneKer_groupTheta_of_isGroupTransversal {N : Subgroup G} [N.Normal] {μ : G → G}
    (hμ : IsGroupTransversal N μ) (hμ1 : μ 1 = 1) :
    YangBaxter.thetaOneKer (isPentagonTheta_groupTheta_of_isGroupTransversal hμ) = N := by
  ext k
  rw [YangBaxter.mem_thetaOneKer_iff, groupTheta_one_of_map_one hμ1]
  constructor
  · intro hk
    have hm := hμ.inv_mul_mem k
    rwa [hk, inv_one, one_mul] at hm
  · intro hk
    have hm : (1 : G)⁻¹ * k ∈ N := by rwa [inv_one, one_mul]
    exact (hμ.eq_of_inv_mul_mem hm).symm.trans hμ1

/-- Catino--Mazzotta--Miccoli transversal characterization: for any semigroup pentagon family
$\theta$ on a group $G$, the map $\theta_1 : G \to G$ is a left coset transversal map for
`YangBaxter.thetaOneKer hθ`. -/
theorem isGroupTransversal_theta_one (hθ : YangBaxter.IsPentagonTheta θ) :
    IsGroupTransversal (YangBaxter.thetaOneKer hθ) (θ 1) := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [YangBaxter.mem_thetaOneKer_iff]
    have hval : θ (θ 1 x) ((θ 1 x)⁻¹ * x) = 1 := by
      rw [hθ.apply_eq_inv_mul (θ 1 x) ((θ 1 x)⁻¹ * x),
        hθ.theta_one_apply_theta 1 x, mul_inv_cancel_left, inv_mul_cancel]
    rw [← hθ.theta_one_apply_theta (θ 1 x) ((θ 1 x)⁻¹ * x), hval, hθ.apply_one 1]
  · have hval : θ x (x⁻¹ * y) = 1 := theta_eq_one_of_mem_thetaOneKer hθ x hxy
    rw [hθ.apply_eq_inv_mul x (x⁻¹ * y), mul_inv_cancel_left] at hval
    exact inv_mul_eq_one.mp hval

variable (G) in
/-- Bijection between semigroup pentagon families on a group $G$ and pairs $(N, \mu)$ consisting of
a normal subgroup $N \trianglelefteq G$ and a normalized ($\mu(1) = 1$) left coset transversal map
$\mu : G \to G$ for $N$. -/
def groupPentagonEquivNormalTransversal :
    {θ : G → G → G // YangBaxter.IsPentagonTheta θ} ≃
      {p : Subgroup G × (G → G) // p.1.Normal ∧ IsGroupTransversal p.1 p.2 ∧ p.2 1 = 1} where
  toFun θ := ⟨(YangBaxter.thetaOneKer θ.property, θ.val 1),
    ⟨YangBaxter.instNormalThetaOneKer θ.property, isGroupTransversal_theta_one θ.property,
        θ.property.apply_one 1⟩⟩
  invFun p := ⟨YangBaxter.groupTheta p.val.2,
    @isPentagonTheta_groupTheta_of_isGroupTransversal G _ p.val.1 p.property.1 p.val.2
        p.property.2.1⟩
  left_inv θ := Subtype.ext θ.property.eq_groupTheta_one.symm
  right_inv p := by
    rcases p with ⟨⟨N, μ⟩, hN, hμ, hμ1⟩
    exact Subtype.ext (Prod.ext
      (@thetaOneKer_groupTheta_of_isGroupTransversal G _ N hN μ hμ hμ1)
      (groupTheta_one_of_map_one hμ1))

@[simp, grind =]
theorem groupPentagonEquivNormalTransversal_apply
    (θ : {θ : G → G → G // YangBaxter.IsPentagonTheta θ}) :
    (groupPentagonEquivNormalTransversal G θ).val =
        (YangBaxter.thetaOneKer θ.property, θ.val 1) := by rfl

@[simp, grind =]
theorem groupPentagonEquivNormalTransversal_symm_apply
    (p : {p : Subgroup G × (G → G) // p.1.Normal ∧ IsGroupTransversal p.1 p.2 ∧ p.2 1 = 1}) :
    ((groupPentagonEquivNormalTransversal G).symm p).val = YangBaxter.groupTheta p.val.2 := by rfl

end GroupClassification

/-! ### Section 3: Concrete Group Pentagon Witnesses -/

section ConcreteGroupWitnesses

/-- The normal subgroup $N = \{0, 2\}$ of `Multiplicative (ZMod 4)` of order $2$. -/
def zmod4EvenSubgroup : Subgroup (Multiplicative (ZMod 4)) where
  carrier := {x | Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    revert a b
    decide
  inv_mem' {a} ha := by
    revert a
    decide

@[simp, grind =]
lemma mem_zmod4EvenSubgroup_iff {x : Multiplicative (ZMod 4)} :
    x ∈ zmod4EvenSubgroup ↔ Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 2 := Iff.rfl

/-- Normalized coset transversal map on `Multiplicative (ZMod 4)` selecting representatives
$\{0, 1\}$ for the two cosets of `zmod4EvenSubgroup`. -/
def zmod4Transversal (x : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd (((Multiplicative.toAdd x).val % 2 : ℕ) : ZMod 4)

lemma zmod4Transversal_def (x : Multiplicative (ZMod 4)) :
    zmod4Transversal x =
      Multiplicative.ofAdd (((Multiplicative.toAdd x).val % 2 : ℕ) : ZMod 4) := by rfl

@[simp]
lemma zmod4Transversal_one : zmod4Transversal 1 = 1 := by
  rw [zmod4Transversal_def]
  decide

/-- `zmod4Transversal` is a left coset transversal map for `zmod4EvenSubgroup`. -/
theorem isGroupTransversal_zmod4Transversal :
    IsGroupTransversal zmod4EvenSubgroup zmod4Transversal := by
  rw [isGroupTransversal_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [mem_zmod4EvenSubgroup_iff, zmod4Transversal_def]
    revert x
    decide
  · rw [mem_zmod4EvenSubgroup_iff, zmod4Transversal_def, zmod4Transversal_def]
    revert x y
    decide

/-- The transversal pentagon family on `Multiplicative (ZMod 4)` satisfies
`YangBaxter.IsPentagonTheta`. -/
theorem isPentagonTheta_zmod4 :
    YangBaxter.IsPentagonTheta (YangBaxter.groupTheta zmod4Transversal) :=
  isPentagonTheta_groupTheta_of_isGroupTransversal isGroupTransversal_zmod4Transversal

/-- The kernel of `YangBaxter.groupTheta zmod4Transversal` is `zmod4EvenSubgroup`. -/
theorem thetaOneKer_zmod4 :
    YangBaxter.thetaOneKer isPentagonTheta_zmod4 = zmod4EvenSubgroup :=
  thetaOneKer_groupTheta_of_isGroupTransversal isGroupTransversal_zmod4Transversal
    zmod4Transversal_one

/-- `zmod4Transversal` is not a multiplicative homomorphism on `Multiplicative (ZMod 4)`. -/
theorem not_mulHom_zmod4Transversal :
    ¬ ∀ x y : Multiplicative (ZMod 4),
      zmod4Transversal (x * y) = zmod4Transversal x * zmod4Transversal y := by
  simp only [zmod4Transversal_def]
  decide

/-- On `Multiplicative (ZMod 4)`, the component map `YangBaxter.groupTheta zmod4Transversal a` at
$a = 1 \in \mathbb{Z}/4\mathbb{Z}$ is not a group endomorphism. -/
theorem not_mulHom_zmod4Theta :
    let a := Multiplicative.ofAdd (1 : ZMod 4)
    ¬ ∀ x y : Multiplicative (ZMod 4),
      YangBaxter.groupTheta zmod4Transversal a (x * y) =
        YangBaxter.groupTheta zmod4Transversal a x *
          YangBaxter.groupTheta zmod4Transversal a y := by
  simp only [YangBaxter.groupTheta_apply, zmod4Transversal_def]
  decide

/-- Normalized left coset transversal map on `Equiv.Perm (Fin 3)` for `alternatingGroup (Fin 3)`,
sending even permutations to `1` and odd permutations to `Equiv.swap 0 1`. -/
def permFin3Transversal (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1

lemma permFin3Transversal_def (σ : Equiv.Perm (Fin 3)) :
    permFin3Transversal σ = if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1 := by rfl

@[simp]
lemma permFin3Transversal_one : permFin3Transversal 1 = 1 := by
  rw [permFin3Transversal_def]
  decide

/-- `permFin3Transversal` is a left coset transversal map for `alternatingGroup (Fin 3)`. -/
theorem isGroupTransversal_permFin3Transversal :
    IsGroupTransversal (alternatingGroup (Fin 3)) permFin3Transversal := by
  rw [isGroupTransversal_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, permFin3Transversal_def]
    revert x
    decide
  · rw [Equiv.Perm.mem_alternatingGroup, permFin3Transversal_def, permFin3Transversal_def]
    revert x y
    decide

/-- Non-abelian group pentagon solution on `Equiv.Perm (Fin 3)` associated to
`permFin3Transversal`. -/
theorem isPentagonTheta_permFin3 :
    YangBaxter.IsPentagonTheta (YangBaxter.groupTheta permFin3Transversal) :=
  isPentagonTheta_groupTheta_of_isGroupTransversal isGroupTransversal_permFin3Transversal

/-- The normal kernel of `YangBaxter.groupTheta permFin3Transversal` on `Equiv.Perm (Fin 3)` is
`alternatingGroup (Fin 3)`. -/
theorem thetaOneKer_permFin3 :
    YangBaxter.thetaOneKer isPentagonTheta_permFin3 = alternatingGroup (Fin 3) :=
  thetaOneKer_groupTheta_of_isGroupTransversal isGroupTransversal_permFin3Transversal
    permFin3Transversal_one

/-- `Equiv.Perm (Fin 3)` is non-abelian, witnessing `isPentagonTheta_permFin3` on a
non-commutative group. -/
theorem exists_mul_comm_ne_permFin3 :
    ∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩

end ConcreteGroupWitnesses

end PaperLib.PentagonEquation
