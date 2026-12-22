module

public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra
public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Finite-Group Dijkgraaf--Witten Theory, Group-Algebra Frobenius Traces, and Surface Holonomy Counts

This module formalizes the algebraic and combinatorial core of untwisted finite-group
Dijkgraaf--Witten topological gauge theory in two dimensions:

- **Group-algebra Frobenius trace and Casimir element** (`PaperLib.MonoidAlgebra.identityTrace`,
  `PaperLib.MonoidAlgebra.dijkgraafWittenCasimir`): the identity-coefficient trace
  $\tau_{R,G}\!\left(\sum_{g \in G} r_g e_g\right) = r_1$ on $R[G]$, its cyclic trace identity
  $\tau_{R,G}(xy) = \tau_{R,G}(yx)$, coefficient recovery $a_g = \tau_{R,G}(a e_{g^{-1}}) =
  \tau_{R,G}(e_{g^{-1}} a)$, the unconditional symmetric Frobenius functional property on $R[G]$
  for arbitrary (finite or infinite) groups $G$ (contrasted with failure of the augmentation
  counit for nontrivial groups), finite dual-basis expansions, $R[G]$-centrality and multiplication
  value $|G| \cdot 1_{R[G]}$ of $\Omega_{R,G} = \sum_{g \in G} e_g \otimes e_{g^{-1}}$, and
  categorical Maschke separability of $R[G]$ in $\mathrm{ModuleCat}\, R$ when $|G| \cdot 1_R$ is a
  unit (contrasted with non-separability of $\mathbb{F}_2[C_2] \cong \mathbb{F}_2[\varepsilon]$ in
  characteristic $2$).
- **Surface commutator holonomy and Dijkgraaf--Witten state sums**
  (`PaperLib.Group.surfaceHolonomy`, `PaperLib.Group.surfaceHolonomyFiber`,
  `PaperLib.Group.holonomyCount`, `PaperLib.Group.dijkgraafWittenCount`): the genus-$g$
  commutator holonomy map $H_{G,g}(a_0, b_0, \dots, a_{g-1}, b_{g-1}) = \prod_{i=0}^{g-1} [a_i,
  b_i]$, equivariance under diagonal conjugation and class-function invariance of holonomy fiber
  cardinalities $N_{G,g}(w z w^{-1}) = N_{G,g}(z)$, connected-sum multiplicativity and group
  convolution gluing $N_{G, g_1 + g_2}(z) = \sum_{x \in G} N_{G,g_1}(x) N_{G,g_2}(x^{-1} z)$,
  low-genus specializations ($g = 0$ unit delta, $g = 1$ commuting-pair count on the $2$-torus) and
  total fiber partition $\sum_{z \in G} N_{G,g}(z) = |G|^{2g}$, exact closed-form evaluation
  $Z^{\mathrm{DW}}_G(g) = |G|^{2g}$ for finite commutative groups ($4^g$ for $C_2$), and
  non-abelian separation on $S_3$ ($Z^{\mathrm{DW}}_{S_3}(1) = 18 < 36$).

## Main definitions

- `PaperLib.MonoidAlgebra.identityTrace`, `PaperLib.MonoidAlgebra.dijkgraafWittenCasimir`,
  `PaperLib.MonoidAlgebra.dijkgraafWittenCasimirElement`: the identity-coefficient linear trace
  $\tau_{R,G} : R[G] \to R$, unnormalized Casimir tensor $\Omega_{R,G} \in R[G] \otimes_R R[G]$,
  and normalized categorical Casimir element in `ModuleCat R`.
- `PaperLib.Group.surfaceHolonomy`, `PaperLib.Group.surfaceHolonomyFiber`,
  `PaperLib.Group.holonomyCount`, `PaperLib.Group.dijkgraafWittenCount`: genus-$g$ commutator
  holonomy, holonomy fibers, and unnormalized Dijkgraaf--Witten partition counts.
- `PaperLib.Group.diagConjTuple`, `PaperLib.Group.surfaceHolonomyFiberConjEquiv`: diagonal
  conjugation on holonomy tuples and the induced bijection between conjugate holonomy fibers.

## Main results

- `PaperLib.MonoidAlgebra.identityTrace_mul_comm`,
  `PaperLib.MonoidAlgebra.isFrobeniusFunctional_identityTrace`,
  `PaperLib.MonoidAlgebra.isSymmetricFrobeniusFunctional_identityTrace`,
  `PaperLib.MonoidAlgebra.not_isFrobeniusFunctional_lift_one_of_nontrivial`: traciality and
  unconditional symmetric Frobenius nondegeneracy of $\tau_{R,G}$, contrasted with degeneracy of
  the augmentation counit for nontrivial groups.
- `PaperLib.MonoidAlgebra.sum_identityTrace_mul_single_inv_smul`,
  `PaperLib.MonoidAlgebra.sum_identityTrace_single_mul_smul`,
  `PaperLib.MonoidAlgebra.sum_mul_single_tmul_single_inv`,
  `PaperLib.MonoidAlgebra.mul_dijkgraafWittenCasimir`: dual-basis expansions, Casimir centrality,
  and multiplication evaluation $\mu(\Omega_{R,G}) = |G| \cdot 1_{R[G]}$.
- `PaperLib.MonoidAlgebra.isSeparableMonObj_monoidAlgebra_of_isUnit_card`,
  `PaperLib.MonoidAlgebra.isSeparableMonObj_monoidAlgebra_rat_zmodTwo`,
  `PaperLib.MonoidAlgebra.not_isSeparableMonObj_monoidAlgebra_zmodTwo_charTwo`: Maschke
  separability in `ModuleCat R` when $|G|$ is invertible in $R$ and characteristic-$2$
  counterexample on $C_2$.
- `PaperLib.Group.surfaceHolonomy_diagConjTuple`, `PaperLib.Group.holonomyCount_conj`: diagonal
  conjugation equivariance and class-function law.
- `PaperLib.Group.surfaceHolonomy_append`, `PaperLib.Group.holonomyCount_add`,
  `PaperLib.Group.dijkgraafWittenCount_add`: connected-sum multiplicativity and sewing convolution
  formulas.
- `PaperLib.Group.dijkgraafWittenCount_one`, `PaperLib.Group.sum_holonomyCount`,
  `PaperLib.Group.dijkgraafWittenCount_of_commGroup`, `PaperLib.Group.dijkgraafWittenCount_zmodTwo`,
  `PaperLib.Group.dijkgraafWittenCount_perm_finThree_one`: torus commuting-pair identity, total
  fiber sum, finite abelian closed form, $C_2$ specialization, and non-abelian $S_3$ evaluation.

## References

- R. Dijkgraaf and E. Witten, *Topological gauge theories and group cohomology*,
  Comm. Math. Phys. **129** (1990), 393--429, `doi:10.1007/bf02096988`.
- D. S. Freed and F. Quinn, *Chern-Simons theory with finite gauge group*,
  Comm. Math. Phys. **156** (1993), 435--472, `doi:10.1007/bf02096860`.

## Tags

Dijkgraaf--Witten theory, group algebra, Frobenius algebra, Maschke theorem,
separable monoid object, surface holonomy, topological quantum field theory
-/

public section

universe u

/-! ### Part 1: Group-algebra Frobenius trace, Casimir element, and Maschke separability -/

section MonoidAlgebraTheory

open _root_.MonoidAlgebra

namespace PaperLib.MonoidAlgebra

open scoped TensorProduct

section One

/-- The Dijkgraaf--Witten identity-coefficient trace $\tau_{R,G} : R[G] \to R$ on a monoid algebra,
extracting the coefficient at the identity element $1 \in G$. -/
@[expose] def identityTrace (R G : Type*) [CommSemiring R] [One G] :
    MonoidAlgebra R G →ₗ[R] R where
  toFun x := x.coeff 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R G : Type*} [CommSemiring R] [One G]

/-- Applying `PaperLib.MonoidAlgebra.identityTrace` extracts the identity coefficient
`x.coeff 1`. -/
@[simp, grind =]
theorem identityTrace_apply (x : MonoidAlgebra R G) : identityTrace R G x = x.coeff 1 :=
  rfl

/-- `PaperLib.MonoidAlgebra.identityTrace` maps the algebra unit `1` to `1`. -/
@[simp↓ high, grind =]
theorem identityTrace_one : identityTrace R G 1 = 1 := by
  simp [identityTrace_apply]

/-- Evaluating `PaperLib.MonoidAlgebra.identityTrace` on a basis scalar `single g r` when `g = 1`
recovers `r`. -/
theorem identityTrace_single_of_eq_one {g : G} (hg : g = 1) (r : R) :
    identityTrace R G (single g r) = r := by
  subst hg
  simp

/-- Evaluating `PaperLib.MonoidAlgebra.identityTrace` on a basis scalar `single g r` when `g ≠ 1`
yields `0`. -/
theorem identityTrace_single_of_ne_one {g : G} (hg : g ≠ 1) (r : R) :
    identityTrace R G (single g r) = 0 := by
  rw [identityTrace_apply, coeff_single]
  exact Finsupp.single_eq_of_ne hg.symm

/-- Kronecker delta evaluation of `PaperLib.MonoidAlgebra.identityTrace` on `single g r`. -/
@[simp↓ high]
theorem identityTrace_single [DecidableEq G] (g : G) (r : R) :
    identityTrace R G (single g r) = if g = 1 then r else 0 := by
  split_ifs with hg
  · exact identityTrace_single_of_eq_one hg r
  · exact identityTrace_single_of_ne_one hg r

end One

section CasimirDef

/-- The unnormalized Dijkgraaf--Witten Casimir tensor
$\Omega_{R,G} = \sum_{g \in G} e_g \otimes e_{g^{-1}} \in R[G] \otimes_R R[G]$ of a finite group
$G$ over a commutative semiring $R$. -/
@[expose] noncomputable def dijkgraafWittenCasimir (R G : Type*) [CommSemiring R] [Group G]
    [Fintype G] : MonoidAlgebra R G ⊗[R] MonoidAlgebra R G :=
  ∑ g : G, single g (1 : R) ⊗ₜ[R] single g⁻¹ (1 : R)

/-- Explicit sum formula defining `PaperLib.MonoidAlgebra.dijkgraafWittenCasimir`. -/
theorem dijkgraafWittenCasimir_def (R G : Type*) [CommSemiring R] [Group G] [Fintype G] :
    dijkgraafWittenCasimir R G = ∑ g : G, single g (1 : R) ⊗ₜ[R] single g⁻¹ (1 : R) :=
  rfl

end CasimirDef

section Group

variable {R G : Type*} [CommSemiring R] [Group G]

/-- On basis elements `single g 1` and `single h 1` with `g * h = 1`, `identityTrace` evaluates
their product to `1`. -/
theorem identityTrace_single_mul_single_of_mul_eq_one {g h : G} (hg : g * h = 1) :
    identityTrace R G (single g 1 * single h 1) = 1 := by
  rw [single_mul_single, mul_one]
  exact identityTrace_single_of_eq_one hg 1

/-- On basis elements `single g 1` and `single h 1` with `g * h ≠ 1`, `identityTrace` evaluates
their product to `0`. -/
theorem identityTrace_single_mul_single_of_mul_ne_one {g h : G} (hg : g * h ≠ 1) :
    identityTrace R G (single g 1 * single h 1) = 0 := by
  rw [single_mul_single, mul_one]
  exact identityTrace_single_of_ne_one hg 1

/-- Kronecker delta formula for `identityTrace` on a product of group basis elements. -/
theorem identityTrace_single_mul_single [DecidableEq G] (g h : G) :
    identityTrace R G (single g 1 * single h 1) = if g * h = 1 then 1 else 0 := by
  rw [single_mul_single, mul_one, identityTrace_single]

/-- Cyclic symmetry $\tau_{R,G}(xy) = \tau_{R,G}(yx)$ of the identity-coefficient trace on any
group algebra $R[G]$. -/
theorem identityTrace_mul_comm (x y : MonoidAlgebra R G) :
    identityTrace R G (x * y) = identityTrace R G (y * x) := by
  rw [identityTrace_apply, identityTrace_apply, coeff_mul_apply_left, coeff_mul_apply_right]
  congr with h r
  rw [mul_one, one_mul, mul_comm]

/-- Right pairing against $e_{g^{-1}}$ under `identityTrace` recovers the $g$-th coefficient of any
element $a \in R[G]$. -/
theorem coeff_eq_identityTrace_mul_single_inv (a : MonoidAlgebra R G) (g : G) :
    a.coeff g = identityTrace R G (a * single g⁻¹ 1) := by
  simp

/-- Left pairing against $e_{g^{-1}}$ under `identityTrace` recovers the $g$-th coefficient of any
element $a \in R[G]$. -/
theorem coeff_eq_identityTrace_single_inv_mul (a : MonoidAlgebra R G) (g : G) :
    a.coeff g = identityTrace R G (single g⁻¹ 1 * a) := by
  simp

/-- The identity-coefficient trace $\tau_{R,G}$ is a Frobenius functional on the group algebra
$R[G]$ for any group $G$ (finite or infinite) over any commutative semiring $R$. -/
theorem isFrobeniusFunctional_identityTrace :
    (identityTrace R G).IsFrobeniusFunctional := by
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · ext g
    rw [coeff_eq_identityTrace_mul_single_inv, ha, coeff_zero, zero_apply]
  · ext g
    rw [coeff_eq_identityTrace_single_inv_mul, hb, coeff_zero, zero_apply]

/-- The identity-coefficient trace $\tau_{R,G}$ is a symmetric Frobenius functional on $R[G]$ for
any group $G$ (finite or infinite) over any commutative semiring $R$. -/
theorem isSymmetricFrobeniusFunctional_identityTrace :
    (identityTrace R G).IsSymmetricFrobeniusFunctional :=
  ⟨isFrobeniusFunctional_identityTrace, identityTrace_mul_comm⟩

end Group

section AugmentationCounterexample

/-- Unlike `identityTrace`, the standard group-like bialgebra counit (augmentation map)
$\sum_{g \in G} r_g e_g \mapsto \sum_{g \in G} r_g$ is **not** a Frobenius functional on $R[G]$
whenever $R$ is a nontrivial commutative ring and $G$ is a nontrivial group. -/
theorem not_isFrobeniusFunctional_lift_one_of_nontrivial {R G : Type*} [CommRing R] [Nontrivial R]
    [Group G] [Nontrivial G] :
    ¬ (MonoidAlgebra.lift R R G 1).toLinearMap.IsFrobeniusFunctional := by
  intro hFrob
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have ha_zero : single g (1 : R) - single 1 (1 : R) = 0 := by
    refine (LinearMap.isFrobeniusFunctional_iff.mp hFrob).1 _ fun b ↦ ?_
    change MonoidAlgebra.lift R R G 1 ((single g (1 : R) - single 1 (1 : R)) * b) = 0
    simp [map_mul, map_sub]
  have hcoeff := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) ha_zero
  simp only [coeff_sub, coeff_single, coeff_zero, sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hg, sub_zero, zero_apply] at hcoeff
  exact one_ne_zero hcoeff

end AugmentationCounterexample

section Fintype

variable {R G : Type*} [CommSemiring R] [Group G] [Fintype G]

/-- Right dual-basis expansion $a = \sum_{g \in G} \tau_{R,G}(a e_{g^{-1}}) \, e_g$ in $R[G]$ for
a finite group $G$. -/
theorem sum_identityTrace_mul_single_inv_smul (a : MonoidAlgebra R G) :
    ∑ g : G, identityTrace R G (a * single g⁻¹ 1) • single g (1 : R) = a := by
  have hterm : ∀ g : G,
      identityTrace R G (a * single g⁻¹ 1) • single g (1 : R) = single g (a.coeff g) := by
    intro g
    rw [← coeff_eq_identityTrace_mul_single_inv, smul_single', mul_one]
  simp_rw [hterm]
  rw [← Finsupp.sum_fintype a.coeff single (fun g ↦ single_zero g), sum_coeff_single]

/-- Left dual-basis expansion $a = \sum_{g \in G} \tau_{R,G}(e_g a) \, e_{g^{-1}}$ in $R[G]$ for a
finite group $G$. -/
theorem sum_identityTrace_single_mul_smul (a : MonoidAlgebra R G) :
    ∑ g : G, identityTrace R G (single g 1 * a) • single g⁻¹ (1 : R) = a := by
  rw [← Equiv.sum_comp (Equiv.inv G)]
  simp only [Equiv.inv_apply, inv_inv, ← coeff_eq_identityTrace_single_inv_mul,
    coeff_eq_identityTrace_mul_single_inv]
  exact sum_identityTrace_mul_single_inv_smul a

/-- $R[G]$-centrality identity $\sum_{g \in G} (a e_g) \otimes e_{g^{-1}} =
\sum_{g \in G} e_g \otimes (e_{g^{-1}} a)$ for the Dijkgraaf--Witten Casimir tensor of a finite
group $G$. -/
theorem sum_mul_single_tmul_single_inv (a : MonoidAlgebra R G) :
    ∑ g : G, (a * single g 1) ⊗ₜ[R] single g⁻¹ (1 : R) =
      ∑ g : G, single g (1 : R) ⊗ₜ[R] (single g⁻¹ 1 * a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [add_mul, mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Finset.sum_add_distrib, hx, hy]
  | single h r =>
    symm
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change single (h * g) (1 : R) ⊗ₜ[R] (single (h * g)⁻¹ (1 : R) * single h r) =
      (single h r * single g 1) ⊗ₜ[R] single g⁻¹ (1 : R)
    have hmulL : single h r * single g 1 = r • single (h * g) (1 : R) := by
      rw [single_mul_single, smul_single', mul_one]
    have hmulR : single (h * g)⁻¹ (1 : R) * single h r = r • single g⁻¹ (1 : R) := by
      rw [single_mul_single, mul_inv_rev, inv_mul_cancel_right, one_mul, smul_single', mul_one]
    rw [hmulL, hmulR, TensorProduct.smul_tmul]

/-- Applying algebra multiplication $\mu_{R[G]}$ to `dijkgraafWittenCasimir R G` yields
$|G| \cdot 1_{R[G]}$. -/
theorem mul_dijkgraafWittenCasimir :
    LinearMap.mul' R (MonoidAlgebra R G) (dijkgraafWittenCasimir R G) =
      (Fintype.card G : R) • (1 : MonoidAlgebra R G) := by
  rw [dijkgraafWittenCasimir_def, map_sum]
  have hunit : ∀ g : G,
      LinearMap.mul' R (MonoidAlgebra R G) (single g (1 : R) ⊗ₜ[R] single g⁻¹ (1 : R)) =
        (1 : MonoidAlgebra R G) := by
    intro g
    rw [LinearMap.mul'_apply, single_mul_single, mul_inv_cancel, mul_one, one_def]
  simp_rw [hunit]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]

end Fintype

end PaperLib.MonoidAlgebra

section Maschke

open _root_.MonoidAlgebra _root_.CategoryTheory MonoidalCategory
open scoped MonObj TensorProduct

attribute [local instance] PaperLib.ModuleCat.monObjOfAlgebra

namespace PaperLib.MonoidAlgebra

section GeneralMaschke

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Explicit Casimir separability element $1 \mapsto u \cdot \Omega_{R,G}$ for the group algebra
$R[G]$ in `ModuleCat R` when $u \in R^\times$ satisfies $u \cdot |G| = 1$. -/
@[expose] noncomputable def dijkgraafWittenCasimirElement (u : Rˣ)
    (hu : (u : R) * (Fintype.card G : R) = 1) :
    PaperLib.CategoryTheory.CasimirElement (ModuleCat.of R (MonoidAlgebra R G)) where
  casimir := ModuleCat.ofHom <|
    LinearMap.toSpanSingleton R (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)
      ((u : R) • dijkgraafWittenCasimir R G)
  casimir_mul := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, map_smul, PaperLib.ModuleCat.monObjOfAlgebra_mul_hom,
      PaperLib.ModuleCat.monObjOfAlgebra_one_hom, Algebra.linearMap_apply, map_one]
    rw [one_smul, mul_dijkgraafWittenCasimir, smul_smul, hu, one_smul]
  comm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((LinearMap.mul' R (MonoidAlgebra R G)).rTensor (MonoidAlgebra R G))
        ((TensorProduct.assoc R (MonoidAlgebra R G) (MonoidAlgebra R G) (MonoidAlgebra R G)).symm
          (a ⊗ₜ[R] ((1 : R) • ((u : R) • dijkgraafWittenCasimir R G)))) =
      ((LinearMap.mul' R (MonoidAlgebra R G)).lTensor (MonoidAlgebra R G))
        ((TensorProduct.assoc R (MonoidAlgebra R G) (MonoidAlgebra R G) (MonoidAlgebra R G))
          (((1 : R) • ((u : R) • dijkgraafWittenCasimir R G)) ⊗ₜ[R] a))
    rw [one_smul, dijkgraafWittenCasimir_def, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    simp only [map_smul, TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, sum_mul_single_tmul_single_inv]

/-- Underlying morphism of `PaperLib.MonoidAlgebra.dijkgraafWittenCasimirElement`. -/
@[simp]
theorem dijkgraafWittenCasimirElement_casimir (u : Rˣ)
    (hu : (u : R) * (Fintype.card G : R) = 1) :
    (dijkgraafWittenCasimirElement u hu).casimir =
      ModuleCat.ofHom
        (LinearMap.toSpanSingleton R (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)
          ((u : R) • dijkgraafWittenCasimir R G)) :=
  rfl

/-- **Maschke separability theorem for finite group algebras.** If $|G| \cdot 1_R$ is invertible in
a commutative ring $R$, then $R[G]$ is a separable internal monoid object in `ModuleCat R`. -/
theorem isSeparableMonObj_monoidAlgebra_of_isUnit_card
    (hcard : IsUnit (Fintype.card G : R)) :
    PaperLib.CategoryTheory.IsSeparableMonObj (ModuleCat.of R (MonoidAlgebra R G)) := by
  obtain ⟨v, hv⟩ := hcard
  refine PaperLib.CategoryTheory.isSeparableMonObj_iff_nonempty_casimirElement.mpr
    ⟨dijkgraafWittenCasimirElement v⁻¹ ?_⟩
  rw [← hv, Units.inv_mul]

end GeneralMaschke

section MaschkeWitnesses

/-- Active Maschke witness: in characteristic $0$, the group algebra $\mathbb{Q}[C_2]$ of the
order-$2$ cyclic group is a separable monoid object in `ModuleCat ℚ`. -/
theorem isSeparableMonObj_monoidAlgebra_rat_zmodTwo :
    PaperLib.CategoryTheory.IsSeparableMonObj
      (ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) := by
  apply isSeparableMonObj_monoidAlgebra_of_isUnit_card
  rw [Fintype.card_multiplicative, ZMod.card]
  norm_num

private def zmodTwoMulHomToDualNumber : Multiplicative (ZMod 2) →* DualNumber (ZMod 2) where
  toFun x := if x.toAdd = 0 then 1 else 1 + DualNumber.eps
  map_one' := rfl
  map_mul' x y := by
    rw [toAdd_mul]
    by_cases hx : x.toAdd = 0 <;> by_cases hy : y.toAdd = 0
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · have hx1 : x.toAdd = 1 := Fin.eq_one_of_ne_zero x.toAdd hx
      have hy1 : y.toAdd = 1 := Fin.eq_one_of_ne_zero y.toAdd hy
      have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
      rw [hx1, hy1, h11]
      simp only [ite_true, one_ne_zero, ite_false]
      calc
        (1 : DualNumber (ZMod 2)) = 1 + (0 : ZMod 2) • DualNumber.eps + 0 := by simp
        _ = 1 + ((1 : ZMod 2) + 1) • DualNumber.eps + DualNumber.eps * DualNumber.eps := by
          rw [h11, DualNumber.eps_mul_eps]
        _ = (1 + DualNumber.eps) * (1 + DualNumber.eps) := by
          rw [add_smul, one_smul]
          ring

private lemma zmodTwoMulHomToDualNumber_apply (x : Multiplicative (ZMod 2)) :
    zmodTwoMulHomToDualNumber x = if x.toAdd = 0 then 1 else 1 + DualNumber.eps :=
  rfl

private noncomputable def zmodTwoAlgEquivDualNumber :
    MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) ≃ₐ[ZMod 2] DualNumber (ZMod 2) := by
  let toDual : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) →ₐ[ZMod 2] DualNumber (ZMod 2) :=
    MonoidAlgebra.lift (ZMod 2) (DualNumber (ZMod 2)) (Multiplicative (ZMod 2))
      zmodTwoMulHomToDualNumber
  let t : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) :=
    single (Multiplicative.ofAdd 1) 1
  have ht_sq : t * t = 1 := by
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    dsimp only [t]
    rw [single_mul_single, ← ofAdd_add, h11, ofAdd_zero, mul_one, one_def]
  have he_sq : (t - 1) * (t - 1) = 0 := by
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    calc
      (t - 1) * (t - 1) = t * t - (1 : ZMod 2) • t - (1 : ZMod 2) • t + 1 := by
        simp only [one_smul]
        noncomm_ring
      _ = 1 - ((1 : ZMod 2) + 1) • t + 1 := by
        rw [ht_sq, sub_sub, ← add_smul]
      _ = (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) + 1 := by
        rw [h11, zero_smul, sub_zero]
      _ = 0 := by rw [one_def, ← single_add, h11, single_zero]
  let fromDual : DualNumber (ZMod 2) →ₐ[ZMod 2]
      MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) :=
    DualNumber.lift
      ⟨(Algebra.ofId (ZMod 2) _, t - 1), he_sq, fun a ↦ (Algebra.commutes a (t - 1)).symm⟩
  refine AlgEquiv.ofAlgHom toDual fromDual ?_ ?_
  · apply DualNumber.algHom_ext
    simp [fromDual, toDual, t, zmodTwoMulHomToDualNumber_apply]
  · refine MonoidAlgebra.algHom_ext (fun m ↦ ?_) (AlgHom.ext fun a ↦ ?_)
    · by_cases hm : m.toAdd = 0
      · obtain rfl : m = 1 := toAdd_eq_zero.mp hm
        simp [toDual, fromDual, zmodTwoMulHomToDualNumber_apply, one_def]
      · obtain rfl : m = Multiplicative.ofAdd 1 := by
          have hm1 : m.toAdd = 1 := Fin.eq_one_of_ne_zero m.toAdd hm
          rw [← ofAdd_toAdd m, hm1]
        simp [toDual, fromDual, t, zmodTwoMulHomToDualNumber_apply]
    · change fromDual (toDual (algebraMap (ZMod 2) _ a)) = algebraMap (ZMod 2) _ a
      rw [AlgHom.commutes, AlgHom.commutes]

/-- Sharpness of the Maschke invertibility hypothesis: in characteristic $2$, the group algebra
$\mathbb{F}_2[C_2]$ is isomorphic to $\mathbb{F}_2[\varepsilon] / (\varepsilon^2)$ and is therefore
**not** a separable monoid object in `ModuleCat (ZMod 2)`. -/
theorem not_isSeparableMonObj_monoidAlgebra_zmodTwo_charTwo :
    ¬ PaperLib.CategoryTheory.IsSeparableMonObj
      (ModuleCat.of (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) := by
  let e := zmodTwoAlgEquivDualNumber
  let iso :
      ModuleCat.of (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) ≅
        ModuleCat.of (ZMod 2) (DualNumber (ZMod 2)) :=
    e.toLinearEquiv.toModuleIso
  have : IsMonHom iso.hom :=
    { one_hom := ModuleCat.hom_ext <| LinearMap.ext e.commutes
      mul_hom := ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext₂ e.map_mul }
  exact (PaperLib.CategoryTheory.isSeparableMonObj_iff_of_iso iso).not.mpr
    (PaperLib.CategoryTheory.not_isSeparableMonObj_dualNumber (ZMod 2))

end MaschkeWitnesses

end PaperLib.MonoidAlgebra

end Maschke

end MonoidAlgebraTheory

/-! ### Part 2: Surface commutator holonomy and Dijkgraaf--Witten state sums -/

namespace PaperLib.Group

open scoped commutatorElement

section HolonomyDefs

/-- The genus-$g$ surface commutator holonomy map $H_{G,g} : (G \times G)^g \to G$, defined
recursively by $H_{G,0}(p) = 1$ and $H_{G,g+1}(p) = [a_0, b_0] \cdot H_{G,g}(p_{\ge 1})$. -/
@[expose] def surfaceHolonomy {G : Type*} [_root_.Group G] : ∀ g : ℕ, (Fin g → G × G) → G
  | 0, _ => 1
  | g + 1, p => ⁅(p 0).1, (p 0).2⁆ * surfaceHolonomy g (Fin.tail p)

/-- In genus `0`, `PaperLib.Group.surfaceHolonomy` evaluates to `1`. -/
@[simp, grind =]
theorem surfaceHolonomy_zero {G : Type*} [_root_.Group G] (p : Fin 0 → G × G) :
    surfaceHolonomy 0 p = 1 :=
  rfl

/-- Recursive step for `PaperLib.Group.surfaceHolonomy` on genus `g + 1`. -/
@[simp, grind =]
theorem surfaceHolonomy_succ {G : Type*} [_root_.Group G] (g : ℕ) (p : Fin (g + 1) → G × G) :
    surfaceHolonomy (g + 1) p = ⁅(p 0).1, (p 0).2⁆ * surfaceHolonomy g (Fin.tail p) :=
  rfl

/-- On a genus-$1$ surface (the punctured or closed $2$-torus), `surfaceHolonomy 1 p` is the single
group commutator $[(p(0))_1, (p(0))_2]$. -/
theorem surfaceHolonomy_one {G : Type*} [_root_.Group G] (p : Fin 1 → G × G) :
    surfaceHolonomy 1 p = ⁅(p 0).1, (p 0).2⁆ := by
  simp

/-- The genus-$g$ Dijkgraaf--Witten holonomy fiber
$\mathcal{M}_{G,g}(z) = \{ p \in (G \times G)^g \mid H_{G,g}(p) = z \}$ over a boundary holonomy
element $z \in G$. -/
@[expose] def surfaceHolonomyFiber (G : Type*) [_root_.Group G] (g : ℕ) (z : G) :
    Set (Fin g → G × G) :=
  {p | surfaceHolonomy g p = z}

/-- Set-comprehension formula defining `PaperLib.Group.surfaceHolonomyFiber`. -/
theorem surfaceHolonomyFiber_def (G : Type*) [_root_.Group G] (g : ℕ) (z : G) :
    surfaceHolonomyFiber G g z = {p | surfaceHolonomy g p = z} :=
  rfl

/-- Membership in `PaperLib.Group.surfaceHolonomyFiber G g z` is `surfaceHolonomy g p = z`. -/
@[simp, grind =]
theorem mem_surfaceHolonomyFiber {G : Type*} [_root_.Group G] {g : ℕ} {z : G}
    {p : Fin g → G × G} : p ∈ surfaceHolonomyFiber G g z ↔ surfaceHolonomy g p = z :=
  Iff.rfl

/-- The unnormalized genus-$g$ Dijkgraaf--Witten holonomy count
$N_{G,g}(z) = \lvert \mathcal{M}_{G,g}(z) \rvert$ of a finite group $G$ over $z \in G$. -/
@[expose] noncomputable def holonomyCount (G : Type*) [_root_.Group G] [Fintype G] (g : ℕ)
    (z : G) : ℕ := by
  classical
  exact Fintype.card (surfaceHolonomyFiber G g z)

/-- Explicit `Nat.card` fiber-cardinality formula for `PaperLib.Group.holonomyCount`. -/
theorem holonomyCount_def (G : Type*) [_root_.Group G] [Fintype G] (g : ℕ) (z : G) :
    holonomyCount G g z = Nat.card (surfaceHolonomyFiber G g z) := by
  classical
  exact Nat.card_eq_fintype_card.symm

/-- The unnormalized closed-surface Dijkgraaf--Witten partition count
$Z^{\mathrm{DW}}_G(g) = N_{G,g}(1)$ counting homomorphisms $\pi_1(\Sigma_g) \to G$ for a finite
group $G$. -/
@[expose] noncomputable def dijkgraafWittenCount (G : Type*) [_root_.Group G] [Fintype G]
    (g : ℕ) : ℕ :=
  holonomyCount G g 1

/-- Explicit identity-fiber formula defining `PaperLib.Group.dijkgraafWittenCount`. -/
theorem dijkgraafWittenCount_def (G : Type*) [_root_.Group G] [Fintype G] (g : ℕ) :
    dijkgraafWittenCount G g = holonomyCount G g 1 :=
  rfl

end HolonomyDefs

section ConjugacyAndGluing

variable {G : Type*} [_root_.Group G]

/-- Componentwise diagonal conjugation of a genus-$g$ holonomy tuple $p \in (G \times G)^g$ by
$w \in G$, sending $p(i) = (a_i, b_i)$ to $(w a_i w^{-1}, w b_i w^{-1})$. -/
@[expose] def diagConjTuple (w : G) {g : ℕ} (p : Fin g → G × G) : Fin g → G × G :=
  fun i ↦ (w * (p i).1 * w⁻¹, w * (p i).2 * w⁻¹)

/-- Explicit function formula defining `PaperLib.Group.diagConjTuple`. -/
theorem diagConjTuple_def (w : G) {g : ℕ} (p : Fin g → G × G) :
    diagConjTuple w p = fun i ↦ (w * (p i).1 * w⁻¹, w * (p i).2 * w⁻¹) :=
  rfl

/-- Componentwise evaluation of `PaperLib.Group.diagConjTuple`. -/
@[simp, grind =]
theorem diagConjTuple_apply (w : G) {g : ℕ} (p : Fin g → G × G) (i : Fin g) :
    diagConjTuple w p i = (w * (p i).1 * w⁻¹, w * (p i).2 * w⁻¹) :=
  rfl

/-- Diagonal conjugation by `1 : G` is the identity on holonomy tuples. -/
@[simp]
theorem diagConjTuple_one {g : ℕ} (p : Fin g → G × G) : diagConjTuple (1 : G) p = p := by
  ext i <;> simp

/-- Diagonal conjugation composes multiplicatively in `G`. -/
theorem diagConjTuple_mul (u v : G) {g : ℕ} (p : Fin g → G × G) :
    diagConjTuple (u * v) p = diagConjTuple u (diagConjTuple v p) := by
  ext i <;> dsimp only [diagConjTuple_apply] <;> group

/-- Equivariance of `surfaceHolonomy` under diagonal conjugation by $w \in G$:
$H_{G,g}(w \cdot p) = w \, H_{G,g}(p) \, w^{-1}$. -/
theorem surfaceHolonomy_diagConjTuple (w : G) {g : ℕ} (p : Fin g → G × G) :
    surfaceHolonomy g (diagConjTuple w p) = w * surfaceHolonomy g p * w⁻¹ := by
  induction g with
  | zero =>
    simp
  | succ g ih =>
    have htail : Fin.tail (diagConjTuple w p) = diagConjTuple w (Fin.tail p) := rfl
    rw [surfaceHolonomy_succ, surfaceHolonomy_succ, htail, ih, diagConjTuple_apply,
      commutatorElement_def, commutatorElement_def]
    group

variable (G) in
/-- Explicit bijection $\mathcal{M}_{G,g}(z) \simeq \mathcal{M}_{G,g}(w z w^{-1})$ between
Dijkgraaf--Witten holonomy fibers induced by diagonal conjugation by $w \in G$. -/
@[expose] def surfaceHolonomyFiberConjEquiv (w : G) (g : ℕ) (z : G) :
    surfaceHolonomyFiber G g z ≃ surfaceHolonomyFiber G g (w * z * w⁻¹) where
  toFun p :=
    ⟨diagConjTuple w p.val, by
      rw [mem_surfaceHolonomyFiber, surfaceHolonomy_diagConjTuple, p.property]⟩
  invFun q :=
    ⟨diagConjTuple w⁻¹ q.val, by
      rw [mem_surfaceHolonomyFiber, surfaceHolonomy_diagConjTuple, q.property]
      group⟩
  left_inv p := by
    ext i <;> dsimp only [diagConjTuple_apply] <;> group
  right_inv q := by
    ext i <;> dsimp only [diagConjTuple_apply] <;> group

/-- Forward evaluation of `PaperLib.Group.surfaceHolonomyFiberConjEquiv`. -/
@[simp]
theorem surfaceHolonomyFiberConjEquiv_apply (w : G) (g : ℕ) (z : G)
    (p : surfaceHolonomyFiber G g z) :
    (surfaceHolonomyFiberConjEquiv G w g z p : Fin g → G × G) = diagConjTuple w p.val :=
  rfl

/-- Inverse evaluation of `PaperLib.Group.surfaceHolonomyFiberConjEquiv`. -/
@[simp]
theorem surfaceHolonomyFiberConjEquiv_symm_apply (w : G) (g : ℕ) (z : G)
    (q : surfaceHolonomyFiber G g (w * z * w⁻¹)) :
    ((surfaceHolonomyFiberConjEquiv G w g z).symm q : Fin g → G × G) = diagConjTuple w⁻¹ q.val :=
  rfl

private lemma surfaceHolonomy_cast {g₁ g₂ : ℕ} (h : g₁ = g₂) (p : Fin g₂ → G × G) :
    surfaceHolonomy g₁ (p ∘ Fin.cast h) = surfaceHolonomy g₂ p := by
  subst h
  rfl

/-- Connected-sum multiplicativity of surface holonomy under tuple concatenation:
$H_{G, g_1 + g_2}(p_1 \oplus p_2) = H_{G,g_1}(p_1) \cdot H_{G,g_2}(p_2)$. -/
theorem surfaceHolonomy_append {g₁ g₂ : ℕ} (p₁ : Fin g₁ → G × G) (p₂ : Fin g₂ → G × G) :
    surfaceHolonomy (g₁ + g₂) (Fin.append p₁ p₂) =
      surfaceHolonomy g₁ p₁ * surfaceHolonomy g₂ p₂ := by
  induction g₁ with
  | zero =>
    rw [Fin.append_left_nil p₁ p₂ rfl, surfaceHolonomy_cast, surfaceHolonomy_zero, one_mul]
  | succ g₁ ih =>
    rw [← Fin.cons_self_tail p₁, Fin.append_cons, surfaceHolonomy_cast, surfaceHolonomy_succ,
      surfaceHolonomy_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, ih, mul_assoc]

end ConjugacyAndGluing

section FiniteGroupCounts

variable {G : Type*} [_root_.Group G] [Fintype G]

/-- Class-function invariance of Dijkgraaf--Witten holonomy counts:
$N_{G,g}(w z w^{-1}) = N_{G,g}(z)$ for every finite group $G$, genus $g \in \mathbb{N}$, and
elements $w, z \in G$. -/
theorem holonomyCount_conj (w : G) (g : ℕ) (z : G) :
    holonomyCount G g (w * z * w⁻¹) = holonomyCount G g z := by
  rw [holonomyCount_def, holonomyCount_def]
  exact (Nat.card_congr (surfaceHolonomyFiberConjEquiv G w g z)).symm

private def surfaceHolonomyFiberAddEquiv (g₁ g₂ : ℕ) (z : G) :
    surfaceHolonomyFiber G (g₁ + g₂) z ≃
      Σ x : G, surfaceHolonomyFiber G g₁ x × surfaceHolonomyFiber G g₂ (x⁻¹ * z) :=
  let step1 :
      surfaceHolonomyFiber G (g₁ + g₂) z ≃
        {q : (Fin g₁ → G × G) × (Fin g₂ → G × G) //
          surfaceHolonomy g₁ q.1 * surfaceHolonomy g₂ q.2 = z} :=
    { toFun := fun p ↦
        let q := (Fin.appendEquiv g₁ g₂).symm p.val
        ⟨q, by
          have hq : Fin.append q.1 q.2 = p.val := (Fin.appendEquiv g₁ g₂).apply_symm_apply p.val
          rw [← surfaceHolonomy_append, hq]
          exact p.property⟩
      invFun := fun q ↦
        ⟨Fin.append q.val.1 q.val.2, by
          rw [mem_surfaceHolonomyFiber, surfaceHolonomy_append, q.property]⟩
      left_inv := fun p ↦ Subtype.ext ((Fin.appendEquiv g₁ g₂).apply_symm_apply p.val)
      right_inv := fun q ↦ Subtype.ext ((Fin.appendEquiv g₁ g₂).symm_apply_apply q.val) }
  let step2 :
      {q : (Fin g₁ → G × G) × (Fin g₂ → G × G) //
          surfaceHolonomy g₁ q.1 * surfaceHolonomy g₂ q.2 = z} ≃
        Σ x : G, surfaceHolonomyFiber G g₁ x × surfaceHolonomyFiber G g₂ (x⁻¹ * z) :=
    { toFun := fun q ↦ ⟨surfaceHolonomy g₁ q.val.1, ⟨q.val.1, rfl⟩, ⟨q.val.2,
      eq_inv_mul_of_mul_eq q.property⟩⟩
      invFun := fun s ↦ ⟨(s.2.1.val, s.2.2.val), by rw [s.2.1.property, s.2.2.property,
        mul_inv_cancel_left]⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨_, ⟨_, rfl⟩, ⟨_, _⟩⟩
        rfl }
  step1.trans step2

/-- Group-convolution sewing law for Dijkgraaf--Witten holonomy counts across a connected sum of
surfaces: $N_{G, g_1 + g_2}(z) = \sum_{x \in G} N_{G,g_1}(x) \, N_{G,g_2}(x^{-1} z)$. -/
theorem holonomyCount_add (g₁ g₂ : ℕ) (z : G) :
    holonomyCount G (g₁ + g₂) z =
      ∑ x : G, holonomyCount G g₁ x * holonomyCount G g₂ (x⁻¹ * z) := by
  classical
  rw [holonomyCount_def, Nat.card_congr (surfaceHolonomyFiberAddEquiv g₁ g₂ z),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    holonomyCount_def, holonomyCount_def]

/-- Closed-surface connected-sum sewing formula
$Z^{\mathrm{DW}}_G(g_1 + g_2) = \sum_{x \in G} N_{G,g_1}(x) \, N_{G,g_2}(x^{-1})$. -/
theorem dijkgraafWittenCount_add (g₁ g₂ : ℕ) :
    dijkgraafWittenCount G (g₁ + g₂) =
      ∑ x : G, holonomyCount G g₁ x * holonomyCount G g₂ x⁻¹ := by
  simpa only [dijkgraafWittenCount_def, mul_one] using holonomyCount_add g₁ g₂ (1 : G)

/-- In genus `0`, the holonomy count over `1` equals `1`. -/
@[simp, grind =]
theorem holonomyCount_zero_one : holonomyCount G 0 1 = 1 := by
  rw [holonomyCount_def]
  have huniq : Unique (surfaceHolonomyFiber G 0 1) :=
    { default := ⟨Fin.elim0, rfl⟩
      uniq := fun p ↦ Subtype.ext (Subsingleton.elim p.val Fin.elim0) }
  exact Nat.card_unique

/-- In genus $0$, the Dijkgraaf--Witten holonomy count over any non-identity element $z \neq 1$
vanishes. -/
theorem holonomyCount_zero_of_ne_one {z : G} (hz : z ≠ 1) : holonomyCount G 0 z = 0 := by
  rw [holonomyCount_def]
  have hempty : IsEmpty (surfaceHolonomyFiber G 0 z) :=
    ⟨fun ⟨p, hp⟩ ↦ hz (hp.symm.trans (surfaceHolonomy_zero p))⟩
  exact Nat.card_of_isEmpty

/-- In genus `0` (the `2`-sphere), the unnormalized Dijkgraaf--Witten count equals `1`. -/
@[simp, grind =]
theorem dijkgraafWittenCount_zero : dijkgraafWittenCount G 0 = 1 := by
  rw [dijkgraafWittenCount_def, holonomyCount_zero_one]

/-- In genus $1$ (the closed $2$-torus), `dijkgraafWittenCount G 1` equals the cardinality of the
set of commuting pairs $\{(a, b) \in G \times G \mid a b = b a\}$. -/
theorem dijkgraafWittenCount_one :
    dijkgraafWittenCount G 1 = Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} := by
  rw [dijkgraafWittenCount_def, holonomyCount_def]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val 0, _root_.commutatorElement_eq_one_iff_mul_comm.mp
        ((surfaceHolonomy_one p.val).symm.trans p.property)⟩
      invFun := fun q ↦ ⟨fun _ ↦ q.val, by
        rw [mem_surfaceHolonomyFiber, surfaceHolonomy_one]
        exact _root_.commutatorElement_eq_one_iff_mul_comm.mpr q.property⟩
      left_inv := fun p ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }

/-- Summing the genus-$g$ Dijkgraaf--Witten holonomy counts over all $z \in G$ recovers the total
configuration space cardinality $\lvert G \rvert^{2g}$. -/
theorem sum_holonomyCount (g : ℕ) :
    ∑ z : G, holonomyCount G g z = (Fintype.card G) ^ (2 * g) := by
  classical
  have hsum :
      ∑ z : G, holonomyCount G g z =
        Fintype.card (Σ z : G, {p : Fin g → G × G // surfaceHolonomy g p = z}) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [holonomyCount_def, surfaceHolonomyFiber_def, Set.coe_ofPred, Nat.card_eq_fintype_card]
  rw [hsum, Fintype.card_congr (Equiv.sigmaFiberEquiv (surfaceHolonomy g)), Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]

end FiniteGroupCounts

section AbelianAndWitnesses

/-- For any commutative group $G$, the surface commutator holonomy $H_{G,g}(p)$ is identically $1$
for every genus $g \in \mathbb{N}$ and tuple $p \in (G \times G)^g$. -/
@[simp]
theorem surfaceHolonomy_of_commGroup {G : Type*} [CommGroup G] (g : ℕ) (p : Fin g → G × G) :
    surfaceHolonomy g p = 1 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [surfaceHolonomy_succ, ih, mul_one, commutatorElement_def, mul_assoc (p 0).1 (p 0).2,
      mul_comm (p 0).2 (p 0).1⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]

section FiniteCommGroup

variable {G : Type*} [CommGroup G] [Fintype G]

/-- For a finite commutative group $G$, the identity holonomy fiber contains all $\lvert G
\rvert^{2g}$ configurations. -/
theorem holonomyCount_one_of_commGroup (g : ℕ) :
    holonomyCount G g 1 = (Fintype.card G) ^ (2 * g) := by
  rw [holonomyCount_def]
  have hequiv : surfaceHolonomyFiber G g 1 ≃ (Fin g → G × G) :=
    Equiv.subtypeUnivEquiv fun p ↦ surfaceHolonomy_of_commGroup g p
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, ← sq, ← pow_mul]

/-- For a finite commutative group $G$, every non-identity holonomy count $N_{G,g}(z)$ ($z \neq 1$)
vanishes. -/
theorem holonomyCount_of_commGroup_of_ne_one (g : ℕ) {z : G} (hz : z ≠ 1) :
    holonomyCount G g z = 0 := by
  rw [holonomyCount_def]
  have hempty : IsEmpty (surfaceHolonomyFiber G g z) :=
    ⟨fun ⟨p, hp⟩ ↦ hz (hp.symm.trans (surfaceHolonomy_of_commGroup g p))⟩
  exact Nat.card_of_isEmpty

/-- Closed-form closed-surface Dijkgraaf--Witten partition count
$Z^{\mathrm{DW}}_G(g) = \lvert G \rvert^{2g}$ for any finite commutative group $G$. -/
theorem dijkgraafWittenCount_of_commGroup (g : ℕ) :
    dijkgraafWittenCount G g = (Fintype.card G) ^ (2 * g) := by
  rw [dijkgraafWittenCount_def, holonomyCount_one_of_commGroup]

end FiniteCommGroup

/-- For the cyclic group $C_2$ (`Multiplicative (ZMod 2)`), the genus-$g$ closed Dijkgraaf--Witten
partition count equals $4^g$. -/
theorem dijkgraafWittenCount_zmodTwo (g : ℕ) :
    dijkgraafWittenCount (Multiplicative (ZMod 2)) g = 4 ^ g := by
  rw [dijkgraafWittenCount_of_commGroup, Fintype.card_multiplicative, ZMod.card, pow_mul]
  norm_num

/-- Non-abelian separation witness: on the symmetric group $S_3$ (`Equiv.Perm (Fin 3)`), there
exists a genus-$1$ configuration with nontrivial commutator holonomy. -/
theorem exists_surfaceHolonomy_perm_finThree_ne_one :
    ∃ p : Fin 1 → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), surfaceHolonomy 1 p ≠ 1 := by
  refine ⟨fun _ ↦ (Equiv.swap 0 1, Equiv.swap 1 2), ?_⟩
  rw [surfaceHolonomy_one]
  decide

/-- Exact non-abelian genus-$1$ evaluation on $S_3$: the torus representation count
`dijkgraafWittenCount (Equiv.Perm (Fin 3)) 1` equals $18$ ($= 3 \cdot 6$, the product of the number
of conjugacy classes and group order). -/
theorem dijkgraafWittenCount_perm_finThree_one :
    dijkgraafWittenCount (Equiv.Perm (Fin 3)) 1 = 18 := by
  rw [dijkgraafWittenCount_one, Nat.card_eq_fintype_card]
  decide

/-- On the non-abelian group $S_3$, the genus-$1$ Dijkgraaf--Witten count is strictly smaller than
the abelian upper bound $\lvert S_3 \rvert^2 = 36$. -/
theorem dijkgraafWittenCount_perm_finThree_one_lt :
    dijkgraafWittenCount (Equiv.Perm (Fin 3)) 1 < (Fintype.card (Equiv.Perm (Fin 3))) ^ 2 := by
  rw [dijkgraafWittenCount_perm_finThree_one]
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [hcard]
  norm_num

end AbelianAndWitnesses

end PaperLib.Group
