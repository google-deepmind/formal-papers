module

public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.FieldTheory.Galois.HopfGalois.GreitherPareigis
public import Mathlib.LinearAlgebra.Complex.Module

import PaperLib.Algebra.Bialgebra.Subbialgebra.Basic
import PaperLib.Algebra.Bialgebra.Subbialgebra.Hopf
import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Greither–Pareigis Skew Left Braces and Hopf Subalgebra–Left Ideal Correspondence

This module establishes the order-isomorphism bridges connecting Hopf subalgebras, invariant
subgroups of Greither–Pareigis subgroups, and left ideals of associated skew left braces over
finite Galois field extensions:

1. **Hopf subalgebras of group Hopf algebras**
   (`PaperLib.MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup`):
   for any field $K$ and group $\Gamma$, the poset of Hopf $K$-subalgebras of `MonoidAlgebra K Γ`
   is order-isomorphic to `Subgroup Γ` via $A \mapsto \{g \in \Gamma \mid [g] \in A\}$ and
   $H \mapsto K[H]$.
2. **Greither–Pareigis skew left braces** (`PaperLib.HopfAlgebra.GreitherPareigisSkewBrace`): given
   a group $G$ and a Greither–Pareigis subgroup $N \le \mathrm{Perm}(G)$, transport along the sharp
   transitivity bijection $\nu \mapsto \nu^{-1}(1_G)$ equips $G$ with a canonical skew left brace
   structure whose additive group is isomorphic to $N$, whose circle group is $G$, and whose
   $\lambda$-action is `PaperLib.Equiv.Perm.mulLeftConjAut N`, giving an order isomorphism between
   its left ideals and `mulLeftConjAut N`-invariant subgroups of $N$ and identifying triviality with
   $N = N_{\mathrm{right}}(G)$ and $a \cdot b = b + a$ with $N = N_{\mathrm{left}}(G)$.
3. **Galois-descent bridge for field Hopf–Galois structures**: for any field Hopf–Galois structure
   $H$ on a finite Galois extension $L/K$, base change to $L \otimes_K H \cong L[N_H]$ and Galois
   descent yield order isomorphisms from Hopf $K$-subalgebras of $H$ to Galois-invariant subgroups
   of $N_H$ and to left ideals of `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace Gal(L/K) N_H`,
   identifying minimal Hopf–Galois structures with left-simple skew left braces, classical
   structures with triviality, canonical non-classical structures with $a \cdot b = b + a$, and
   establishing minimality in prime degree together with the `ℂ/ℝ` example.

## Main definitions

- `PaperLib.MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup`: order isomorphism between Hopf
  $K$-subalgebras of `MonoidAlgebra K Γ` and `Subgroup Γ`.
- `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace`,
  `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace.toMulGroupMulEquiv`,
  `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace.toAddGroupMulEquiv`,
  `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace.leftIdealOrderIsoInvariantSubgroup`.
- `PaperLib.HopfAlgebra.hopfSubalgebraOrderIsoInvariantSubgroup`,
  `PaperLib.HopfAlgebra.hopfSubalgebraOrderIsoLeftIdeal`.

## Main results

- `PaperLib.MonoidAlgebra.mem_hopfSubalgebraOrderIsoSubgroup`,
  `PaperLib.MonoidAlgebra.mem_hopfSubalgebraOrderIsoSubgroup_symm`.
- `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace.toAddGroupMulEquiv_lambdaFun`,
  `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace.isTrivial_iff_eq_rightRegularSubgroup`,
  `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace.mul_eq_add_rev_iff_eq_leftRegularSubgroup`.
- In `PaperLib.HopfAlgebra`:
  `isMinimalFieldHopfGalois_iff_leftSimple`,
  `isClassicalFieldHopfGalois_iff_isTrivial_greitherPareigisSkewBrace`,
  `isCanonicalNonclassicalFieldHopfGalois_iff_mul_eq_add_rev_greitherPareigisSkewBrace`,
  `isMinimalFieldHopfGalois_classicalHopfAlgebra_of_prime_finrank`,
  `isMinimalFieldHopfGalois_classicalHopfAlgebra_real_complex`.

## References

- S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993. doi:10.1090/cbms/082
- L. N. Childs, *Taming Wild Extensions: Hopf Algebras and Local Galois Module Theory*,
  Mathematical Surveys and Monographs 80, AMS, 2000. doi:10.1090/surv/080
- L. Guarnieri and L. Vendramin, *Skew braces and the Yang–Baxter equation*, Math. Comp. 86
  (2017), 2519–2534. doi:10.1090/mcom/3161
- L. N. Childs, *Skew braces and the Galois correspondence for Hopf Galois structures*,
  J. Algebra 511 (2018), 270–291. doi:10.1016/j.jalgebra.2018.06.023
- A. Smoktunowicz and L. Vendramin, *On skew braces* (with an appendix by N. Byott and
  L. Vendramin), J. Comb. Algebra 2 (2018), 47–86. doi:10.4171/jca/2-1-3
- A. Koch and P. J. Truman, *Opposite skew left braces and applications*, J. Algebra 546 (2020),
  218–235. doi:10.1016/j.jalgebra.2019.10.033
- L. N. Childs, C. Greither, K. Keating, A. Koch, T. Kohl, P. J. Truman, and R. G. Underwood,
  *Hopf Algebras and Galois Module Theory*, Mathematical Surveys and Monographs 260, AMS, 2021.
  doi:10.1090/surv/260
- L. Stefanello and S. Trappeniers, *On the connection between Hopf–Galois structures and skew
  braces*, Bull. Lond. Math. Soc. 55 (2023), 1726–1748. doi:10.1112/blms.12815
* Marco Damele, *Classification of finite left-simple skew braces*, arXiv:2609.35542 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped Coalgebra TensorProduct

namespace PaperLib

/-! ### 1. Hopf Subalgebras of Group Hopf Algebras -/

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section GroupHopfSubalgebras

variable (K Γ : Type*) [Field K] [Group Γ]

private noncomputable def evalDual (g : Γ) : Module.Dual K (MonoidAlgebra K Γ) :=
  (FunLike.evalLinearMap K (Γ →₀ K) g).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

omit [Group Γ] in
private theorem evalDual_single_self (g : Γ) (c : K) :
    evalDual K Γ g (single g c) = c := by
  change (coeffLinearEquiv K (single g c)) g = c
  rw [coeffLinearEquiv_apply, coeff_single, Finsupp.single_eq_same]

omit [Group Γ] in
private theorem evalDual_single_ne {g h : Γ} (hhg : h ≠ g) (c : K) :
    evalDual K Γ g (single h c) = 0 := by
  change (coeffLinearEquiv K (single h c)) g = 0
  rw [coeffLinearEquiv_apply, coeff_single, Finsupp.single_eq_of_ne (Ne.symm hhg)]

private theorem comul_single_eq (g : Γ) (c : K) :
    Coalgebra.comul (R := K) (single g c) = single g c ⊗ₜ[K] single g (1 : K) := by
  have hgl : Coalgebra.comul (R := K) (single g (1 : K)) =
      single g (1 : K) ⊗ₜ[K] single g (1 : K) :=
    (isGroupLikeElem_single_one (R := K) (A := K) g).comul_eq_tmul_self
  have hsc : single g c = c • single g (1 : K) := by rw [smul_single', mul_one]
  rw [hsc, map_smul, hgl, TensorProduct.smul_tmul', ← hsc]

private theorem tensorComponent_evalDual_comul (g : Γ) (x : MonoidAlgebra K Γ) :
    LinearMap.tensorComponent (evalDual K Γ g) (Coalgebra.comul (R := K) x) =
      single g (x.coeff g) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv, coeff_add, add_apply, single_add]
  | single h c =>
    rw [comul_single_eq, LinearMap.tensorComponent_tmul]
    by_cases hhg : h = g
    · subst hhg; rw [evalDual_single_self K Γ, one_smul, coeff_single, Finsupp.single_eq_same]
    · rw [evalDual_single_ne K Γ hhg, zero_smul, coeff_single,
        Finsupp.single_eq_of_ne (Ne.symm hhg), single_zero]

private theorem mem_hopfSubalgebra_iff_forall_support {A : Subalgebra K (MonoidAlgebra K Γ)}
    (hA : A.IsHopfSubalgebra) (x : MonoidAlgebra K Γ) :
    x ∈ A ↔ ∀ g ∈ x.coeff.support, single g (1 : K) ∈ A := by
  classical
  constructor
  · intro hx g hg
    have hcomp : single g (x.coeff g) ∈ Subalgebra.toSubmodule A := by
      rw [← tensorComponent_evalDual_comul]
      exact ((Submodule.mem_range_mapIncl_iff_forall_dual
        A.toSubmodule A.toSubmodule _).mp (hA.comul_mem hx)).1 (evalDual K Γ g)
    have hne : x.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
    have hsm : (x.coeff g)⁻¹ • single g (x.coeff g) ∈ A := A.smul_mem hcomp (x.coeff g)⁻¹
    rwa [smul_single', inv_mul_cancel₀ hne] at hsm
  · intro hsupp
    have hx : x = ∑ g ∈ x.coeff.support, x.coeff g • single g (1 : K) := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_single', mul_one]
    rw [hx]
    exact A.sum_mem fun g hg ↦ A.smul_mem (hsupp g hg) (x.coeff g)

private def subgroupOfHopfSubalgebra
    (A : {A : Subalgebra K (MonoidAlgebra K Γ) // A.IsHopfSubalgebra}) : Subgroup Γ where
  carrier := {g : Γ | single g (1 : K) ∈ A.val}
  one_mem' := by change single (1 : Γ) (1 : K) ∈ A.val; rw [← one_def]; exact A.val.one_mem
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change single (g₁ * g₂) (1 : K) ∈ A.val
    rw [← mul_one (1 : K), ← single_mul_single]
    exact A.val.mul_mem hg₁ hg₂
  inv_mem' {g} hg := by
    change single g⁻¹ (1 : K) ∈ A.val
    have hinv : single g⁻¹ (1 : K) = HopfAlgebra.antipode K (single g (1 : K)) := by
      rw [antipode_single, HopfAlgebra.antipode_one]
    rw [hinv]
    exact A.property.antipode_mem hg

private noncomputable def hopfSubalgebraOfSubgroup (H : Subgroup Γ) :
    {A : Subalgebra K (MonoidAlgebra K Γ) // A.IsHopfSubalgebra} :=
  ⟨(mapDomainBialgHom K H.subtype).rangeBialg.toSubalgebra,
    (TauCeti.Subbialgebra.isHopfSubbialgebra_iff_isHopfSubalgebra _).mp
      (mapDomainBialgHom K H.subtype).isHopfSubbialgebra_rangeBialg⟩

private theorem mem_hopfSubalgebraOfSubgroup_iff (H : Subgroup Γ) (x : MonoidAlgebra K Γ) :
    x ∈ (hopfSubalgebraOfSubgroup K Γ H).val ↔ ∀ g ∈ x.coeff.support, g ∈ H := by
  classical
  change x ∈ (mapDomainBialgHom K H.subtype).rangeBialg ↔ _
  rw [BialgHom.mem_rangeBialg]
  constructor
  · rintro ⟨y, rfl⟩ g hg
    have hy : y = ∑ u ∈ y.coeff.support, single u (y.coeff u) :=
      (MonoidAlgebra.sum_coeff_single y).symm
    have hmap : mapDomainBialgHom K H.subtype y =
        ∑ u ∈ y.coeff.support, single (u : Γ) (y.coeff u) := by
      conv_lhs => rw [hy, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact mapDomainBialgHom_single H.subtype u (y.coeff u)
    by_contra hgH
    have hzero : (mapDomainBialgHom K H.subtype y).coeff g = 0 := by
      rw [hmap, coeff_sum, sum_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [coeff_single]
      exact Finsupp.single_eq_of_ne (fun hu ↦ hgH (hu ▸ u.property))
    exact Finsupp.mem_support_iff.mp hg hzero
  · intro hsupp
    refine ⟨∑ g ∈ x.coeff.support,
        if hg : g ∈ H then single (⟨g, hg⟩ : H) (x.coeff g) else 0, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single x]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    split_ifs with hmem
    · rw [mapDomainBialgHom_single]; rfl
    · exact absurd (hsupp g hg) hmem

/-- For any field $K$ and group $\Gamma$, the poset of Hopf $K$-subalgebras of `MonoidAlgebra K Γ`
is canonically order-isomorphic to `Subgroup Γ`. -/
noncomputable def hopfSubalgebraOrderIsoSubgroup :
    {A : Subalgebra K (MonoidAlgebra K Γ) // A.IsHopfSubalgebra} ≃o Subgroup Γ where
  toFun := subgroupOfHopfSubalgebra K Γ
  invFun := hopfSubalgebraOfSubgroup K Γ
  left_inv A := Subtype.ext <| Subalgebra.ext fun x ↦ by
    rw [mem_hopfSubalgebraOfSubgroup_iff, mem_hopfSubalgebra_iff_forall_support K Γ A.property]
    rfl
  right_inv H := Subgroup.ext fun g ↦ by
    change single g (1 : K) ∈ (hopfSubalgebraOfSubgroup K Γ H).val ↔ g ∈ H
    rw [mem_hopfSubalgebraOfSubgroup_iff]
    constructor
    · intro hg
      have hsupp : g ∈ (single g (1 : K)).coeff.support := by
        rw [coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_same]
        exact one_ne_zero
      exact hg g hsupp
    · intro hg h hh
      rw [coeff_single] at hh
      have hmem := Finsupp.mem_support_iff.mp hh
      have heq : g = h := by
        by_contra hne
        exact hmem (Finsupp.single_eq_of_ne (Ne.symm hne))
      exact heq ▸ hg
  map_rel_iff' {A₁ A₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h g hg ↦ h hg⟩
    rw [mem_hopfSubalgebra_iff_forall_support K Γ A₂.property]
    intro g hg
    exact h ((mem_hopfSubalgebra_iff_forall_support K Γ A₁.property x).mp hx g hg)

variable {K Γ}

/-- Membership characterization for `PaperLib.MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup`. -/
@[simp, grind =]
theorem mem_hopfSubalgebraOrderIsoSubgroup
    (A : {A : Subalgebra K (MonoidAlgebra K Γ) // A.IsHopfSubalgebra}) (g : Γ) :
    g ∈ hopfSubalgebraOrderIsoSubgroup K Γ A ↔ single g (1 : K) ∈ A.val :=
  Iff.rfl

/-- Membership characterization for
`(PaperLib.MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup K Γ).symm`. -/
theorem mem_hopfSubalgebraOrderIsoSubgroup_symm (H : Subgroup Γ) (x : MonoidAlgebra K Γ) :
    x ∈ ((hopfSubalgebraOrderIsoSubgroup K Γ).symm H).val ↔ ∀ g ∈ x.coeff.support, g ∈ H :=
  mem_hopfSubalgebraOfSubgroup_iff K Γ H x

end GroupHopfSubalgebras

end MonoidAlgebra

/-! ### 2. Greither–Pareigis Skew Left Braces and Left Ideals -/

namespace HopfAlgebra

section GreitherPareigisSkewBraceSection

/-- Type wrapper equipping a group $G$ with the **Greither–Pareigis skew left brace** structure
induced by a Greither–Pareigis subgroup $N \le \mathrm{Perm}(G)$: the additive operation transports
group multiplication in $N$ along $\nu \mapsto \nu^{-1}(1_G)$, while the circle multiplication is
that of $G$. -/
structure GreitherPareigisSkewBrace (G : Type*) [Group G] (N : Subgroup (Equiv.Perm G))
    [Equiv.Perm.IsGreitherPareigisSubgroup N] where
  /-- Wrap an element of $G$ into `GreitherPareigisSkewBrace G N`. -/
  ofG ::
  /-- Extract the underlying element of $G$. -/
  toG : G

namespace GreitherPareigisSkewBrace

section Operations

variable {G : Type*} [Group G] {N : Subgroup (Equiv.Perm G)}
  [Equiv.Perm.IsGreitherPareigisSubgroup N]

/-- Extensionality for `GreitherPareigisSkewBrace G N`. -/
@[ext]
theorem ext {x y : GreitherPareigisSkewBrace G N} (h : x.toG = y.toG) : x = y := by
  cases x; cases y; cases h; rfl

@[simp]
theorem toG_ofG (g : G) : (ofG (N := N) g).toG = g := rfl

@[simp, grind =]
theorem ofG_toG (x : GreitherPareigisSkewBrace G N) : ofG x.toG = x := rfl

variable (G N) in
/-- Underlying bijection between `GreitherPareigisSkewBrace G N` and $G$. -/
@[expose]
def equiv : GreitherPareigisSkewBrace G N ≃ G :=
  ⟨toG, ofG, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equiv_apply (x : GreitherPareigisSkewBrace G N) : equiv G N x = x.toG := rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G N).symm g = ofG g := rfl

/-- Canonical bijection between `GreitherPareigisSkewBrace G N` and the regular subgroup $N$,
sending $x$ to the unique $\nu \in N$ satisfying $\nu(x.\mathrm{toG}) = 1_G$ (equivalently
$\nu^{-1}(1_G) = x.\mathrm{toG}$). -/
@[expose]
noncomputable def toNEquiv : GreitherPareigisSkewBrace G N ≃ N where
  toFun x := Classical.choose
    (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) x.toG (1 : G))
  invFun ν := ofG (ν.val.symm 1)
  left_inv x := by
    apply ext
    have h := (Classical.choose_spec
      (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) x.toG (1 : G))).1
    exact (Equiv.symm_apply_eq _).mpr h.symm
  right_inv ν := by
    have huniq := (Classical.choose_spec
      (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) (ν.val.symm 1) (1 : G))).2
    exact (huniq ν (Equiv.apply_symm_apply ν.val 1)).symm

@[simp, grind =]
theorem toNEquiv_apply_toG (x : GreitherPareigisSkewBrace G N) :
    (toNEquiv x).val x.toG = 1 :=
  (Classical.choose_spec
    (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) x.toG (1 : G))).1

@[simp, grind =]
theorem toNEquiv_symm_toG (ν : N) : (toNEquiv.symm ν).toG = ν.val.symm 1 := rfl

theorem toNEquiv_eq_iff (x : GreitherPareigisSkewBrace G N) (ν : N) :
    toNEquiv x = ν ↔ ν.val x.toG = 1 :=
  ⟨fun h ↦ h ▸ toNEquiv_apply_toG x, fun h ↦ by
    have huniq := (Classical.choose_spec
      (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) x.toG (1 : G))).2
    exact (huniq ν h).symm⟩

/-- Additive group structure on `GreitherPareigisSkewBrace G N` transported from the group operation
on $N$ along `toNEquiv`. -/
@[instance_reducible]
noncomputable instance instAddGroup : AddGroup (GreitherPareigisSkewBrace G N) where
  zero := toNEquiv.symm 1
  add x y := toNEquiv.symm (toNEquiv x * toNEquiv y)
  neg x := toNEquiv.symm (toNEquiv x)⁻¹
  sub x y := toNEquiv.symm (toNEquiv x * (toNEquiv y)⁻¹)
  nsmul n x := toNEquiv.symm (toNEquiv x ^ n)
  zsmul n x := toNEquiv.symm (toNEquiv x ^ n)
  add_assoc x y z := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm
        (toNEquiv (toNEquiv.symm (toNEquiv x * toNEquiv y)) * toNEquiv z)) =
      toNEquiv (toNEquiv.symm
        (toNEquiv x * toNEquiv (toNEquiv.symm (toNEquiv y * toNEquiv z))))
    simp only [Equiv.apply_symm_apply, mul_assoc]
  zero_add x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv (toNEquiv.symm 1) * toNEquiv x)) = toNEquiv x
    simp only [Equiv.apply_symm_apply, one_mul]
  add_zero x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x * toNEquiv (toNEquiv.symm 1))) = toNEquiv x
    simp only [Equiv.apply_symm_apply, mul_one]
  neg_add_cancel x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv (toNEquiv.symm (toNEquiv x)⁻¹) * toNEquiv x)) =
      toNEquiv (toNEquiv.symm 1)
    simp only [Equiv.apply_symm_apply, inv_mul_cancel]
  sub_eq_add_neg x y := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x * (toNEquiv y)⁻¹)) =
      toNEquiv (toNEquiv.symm (toNEquiv x * toNEquiv (toNEquiv.symm (toNEquiv y)⁻¹)))
    simp only [Equiv.apply_symm_apply]
  nsmul_zero x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x ^ (0 : ℕ))) = toNEquiv (toNEquiv.symm 1)
    simp only [Equiv.apply_symm_apply, pow_zero]
  nsmul_succ n x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x ^ (n + 1))) =
      toNEquiv (toNEquiv.symm (toNEquiv (toNEquiv.symm (toNEquiv x ^ n)) * toNEquiv x))
    simp only [Equiv.apply_symm_apply, pow_succ]
  zsmul_zero' x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x ^ (0 : ℤ))) = toNEquiv (toNEquiv.symm 1)
    simp only [Equiv.apply_symm_apply, zpow_zero]
  zsmul_succ' n x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x ^ ((n.succ : ℕ) : ℤ))) =
      toNEquiv (toNEquiv.symm (toNEquiv (toNEquiv.symm (toNEquiv x ^ (n : ℤ))) * toNEquiv x))
    simp only [Equiv.apply_symm_apply, zpow_natCast, pow_succ]
  zsmul_neg' n x := by
    apply toNEquiv.injective
    change toNEquiv (toNEquiv.symm (toNEquiv x ^ Int.negSucc n)) =
      toNEquiv (toNEquiv.symm (toNEquiv (toNEquiv.symm (toNEquiv x ^ ((n.succ : ℕ) : ℤ))))⁻¹)
    simp only [Equiv.apply_symm_apply, zpow_natCast, zpow_negSucc]

/-- Multiplicative (circle) group structure on `GreitherPareigisSkewBrace G N` transported from
multiplication in $G$. -/
@[instance_reducible]
instance instGroup : Group (GreitherPareigisSkewBrace G N) where
  one := ofG 1
  mul x y := ofG (x.toG * y.toG)
  inv x := ofG x.toG⁻¹
  div x y := ofG (x.toG * y.toG⁻¹)
  mul_assoc x y z := ext (mul_assoc x.toG y.toG z.toG)
  one_mul x := ext (one_mul x.toG)
  mul_one x := ext (mul_one x.toG)
  inv_mul_cancel x := ext (inv_mul_cancel x.toG)
  div_eq_mul_inv _ _ := rfl

@[simp, grind =] theorem toG_one : (1 : GreitherPareigisSkewBrace G N).toG = 1 := rfl

@[simp, grind =] theorem toG_mul (x y : GreitherPareigisSkewBrace G N) :
    (x * y).toG = x.toG * y.toG := rfl

@[simp, grind =] theorem toG_inv (x : GreitherPareigisSkewBrace G N) : x⁻¹.toG = x.toG⁻¹ := rfl

@[simp, grind =] theorem toG_div (x y : GreitherPareigisSkewBrace G N) :
    (x / y).toG = x.toG * y.toG⁻¹ := rfl

@[simp, grind =] theorem toNEquiv_zero : toNEquiv (0 : GreitherPareigisSkewBrace G N) = 1 :=
  toNEquiv.apply_symm_apply 1

@[simp, grind =] theorem toNEquiv_add (x y : GreitherPareigisSkewBrace G N) :
    toNEquiv (x + y) = toNEquiv x * toNEquiv y := toNEquiv.apply_symm_apply _

@[simp, grind =] theorem toNEquiv_neg (x : GreitherPareigisSkewBrace G N) :
    toNEquiv (-x) = (toNEquiv x)⁻¹ := toNEquiv.apply_symm_apply _

@[simp, grind =] theorem toNEquiv_sub (x y : GreitherPareigisSkewBrace G N) :
    toNEquiv (x - y) = toNEquiv x * (toNEquiv y)⁻¹ := toNEquiv.apply_symm_apply _

private theorem toNEquiv_mul (x y : GreitherPareigisSkewBrace G N) :
    toNEquiv (x * y) = toNEquiv x * Equiv.Perm.mulLeftConjAut N x.toG (toNEquiv y) := by
  rw [toNEquiv_eq_iff, Subgroup.coe_mul, Equiv.Perm.coe_mulLeftConjAut_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, toG_mul]
  have h1 : (Equiv.mulLeft x.toG)⁻¹ (x.toG * y.toG) = y.toG := by
    rw [Equiv.inv_mulLeft]; exact inv_mul_cancel_left x.toG y.toG
  rw [h1, toNEquiv_apply_toG]
  change (toNEquiv x).val (x.toG * 1) = 1
  rw [mul_one, toNEquiv_apply_toG]

/-- Skew left brace instance on `GreitherPareigisSkewBrace G N` for every Greither–Pareigis subgroup
$N \le \mathrm{Perm}(G)$. -/
noncomputable instance instSkewLeftBrace : SkewLeftBrace (GreitherPareigisSkewBrace G N) where
  mul_add a b c := by
    apply toNEquiv.injective
    simp only [toNEquiv_mul, toNEquiv_add, toNEquiv_sub, map_mul]
    group

/-- `Nontrivial` instance on `GreitherPareigisSkewBrace G N`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (GreitherPareigisSkewBrace G N) :=
  (equiv G N).symm.injective.nontrivial

/-- `Fintype` instance on `GreitherPareigisSkewBrace G N`. -/
instance instFintype [Fintype G] : Fintype (GreitherPareigisSkewBrace G N) :=
  Fintype.ofEquiv G (equiv G N).symm

/-- `Finite` instance on `GreitherPareigisSkewBrace G N`. -/
instance instFinite [Finite G] : Finite (GreitherPareigisSkewBrace G N) :=
  Finite.of_equiv G (equiv G N).symm

variable (G N) in
/-- Canonical group isomorphism identifying the circle group `(GreitherPareigisSkewBrace G N, *)`
with $G$. -/
@[expose]
def toMulGroupMulEquiv : GreitherPareigisSkewBrace G N ≃* G where
  toEquiv := equiv G N
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toMulGroupMulEquiv_apply (x : GreitherPareigisSkewBrace G N) :
    toMulGroupMulEquiv G N x = x.toG := rfl

@[simp, grind =]
theorem toMulGroupMulEquiv_symm_apply (g : G) :
    (toMulGroupMulEquiv G N).symm g = ofG g := rfl

variable (G N) in
/-- Canonical group isomorphism identifying the additive group
`Multiplicative (GreitherPareigisSkewBrace G N)` with $N$. -/
@[expose]
noncomputable def toAddGroupMulEquiv :
    Multiplicative (GreitherPareigisSkewBrace G N) ≃* N where
  toFun x := toNEquiv x.toAdd
  invFun ν := Multiplicative.ofAdd (toNEquiv.symm ν)
  left_inv x := by simp
  right_inv ν := by simp
  map_mul' x y := by simp

@[simp, grind =]
theorem toAddGroupMulEquiv_apply (x : Multiplicative (GreitherPareigisSkewBrace G N)) :
    toAddGroupMulEquiv G N x = toNEquiv x.toAdd := rfl

@[simp, grind =]
theorem toAddGroupMulEquiv_symm_apply (ν : N) :
    (toAddGroupMulEquiv G N).symm ν = Multiplicative.ofAdd (toNEquiv.symm ν) := rfl

/-- The brace $\lambda$-action $\lambda_a(x)$ corresponds under `toAddGroupMulEquiv` to left
conjugation `PaperLib.Equiv.Perm.mulLeftConjAut N a.toG`. -/
@[grind =]
theorem toAddGroupMulEquiv_lambdaFun (a x : GreitherPareigisSkewBrace G N) :
    toAddGroupMulEquiv G N (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) =
      Equiv.Perm.mulLeftConjAut N a.toG (toAddGroupMulEquiv G N (Multiplicative.ofAdd x)) := by
  simp [SkewLeftBrace.lambdaFun_apply, toNEquiv_mul]

/-- `GreitherPareigisSkewBrace G N` is a trivial skew brace if and only if
$N = N_{\mathrm{right}}(G)$. -/
theorem isTrivial_iff_eq_rightRegularSubgroup :
    SkewLeftBrace.IsTrivial (GreitherPareigisSkewBrace G N) ↔
      N = Equiv.Perm.rightRegularSubgroup G := by
  rw [SkewLeftBrace.isTrivial_iff_lambda_eq_one]
  constructor
  · intro hlam
    symm
    refine Equiv.Perm.IsGreitherPareigisSubgroup.eq_of_le fun π hπ ↦ ?_
    have hconj : ∀ (τ : G) (ν : N), Equiv.Perm.mulLeftConjAut N τ ν = ν := fun τ ν ↦ by
      let a : GreitherPareigisSkewBrace G N := ofG τ
      have hlam_a := congrArg (fun φ : Multiplicative (AddAut _) ↦ φ.toAdd (toNEquiv.symm ν))
        (hlam a)
      have h1 : SkewLeftBrace.lambdaFun a (toNEquiv.symm ν) = toNEquiv.symm ν := by
        simpa [SkewLeftBrace.lambda_apply] using hlam_a
      have h2 := congrArg (fun z ↦ toAddGroupMulEquiv G N (Multiplicative.ofAdd z)) h1
      rw [toAddGroupMulEquiv_lambdaFun] at h2
      simpa using h2
    obtain ⟨ν, hν1, -⟩ :=
      Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) (1 : G) (π 1)
    rcases hπ with ⟨γ, rfl⟩
    have hpi_eq : (ν : Equiv.Perm G) = Equiv.Perm.rightRegularHom G γ := Equiv.ext fun σ ↦ by
      have hσ := congrArg (fun μ : N ↦ μ.val σ) (hconj σ ν)
      simp only [Equiv.Perm.coe_mulLeftConjAut_apply, Equiv.Perm.mul_apply,
        Equiv.inv_mulLeft, Equiv.coe_mulLeft, inv_mul_cancel] at hσ
      have h1 : (ν : Equiv.Perm G) 1 = Equiv.Perm.rightRegularHom G γ 1 := hν1
      rw [Equiv.Perm.rightRegularHom_apply, one_mul] at h1
      rw [Equiv.Perm.rightRegularHom_apply, ← h1, ← hσ]
    exact hpi_eq ▸ ν.property
  · rintro rfl a
    apply Multiplicative.toAdd.injective
    refine AddEquiv.ext fun x ↦ ?_
    apply toNEquiv.injective
    have hcom : Equiv.Perm.mulLeftConjAut (Equiv.Perm.rightRegularSubgroup G) a.toG
        (toNEquiv x) = toNEquiv x := by
      rcases (toNEquiv x).property with ⟨γ, hγ⟩
      apply Subtype.ext
      rw [Equiv.Perm.coe_mulLeftConjAut_apply, ← hγ]
      ext σ
      simp [Equiv.Perm.rightRegularHom_apply, mul_assoc]
    have h1 := toAddGroupMulEquiv_lambdaFun a x
    change toNEquiv (SkewLeftBrace.lambdaFun a x) =
      Equiv.Perm.mulLeftConjAut (Equiv.Perm.rightRegularSubgroup G) a.toG (toNEquiv x) at h1
    rw [hcom] at h1
    simpa [SkewLeftBrace.lambda_apply] using h1

/-- `GreitherPareigisSkewBrace G N` satisfies $a \cdot b = b + a$ for all $a, b$ if and only if
$N = N_{\mathrm{left}}(G)$. -/
theorem mul_eq_add_rev_iff_eq_leftRegularSubgroup :
    (∀ a b : GreitherPareigisSkewBrace G N, a * b = b + a) ↔
      N = Equiv.Perm.leftRegularSubgroup G := by
  constructor
  · intro hrev
    symm
    refine Equiv.Perm.IsGreitherPareigisSubgroup.eq_of_le fun π hπ ↦ ?_
    have hrev_inv : ∀ (μ : N) (g : G), μ.val⁻¹ g = μ.val⁻¹ 1 * g := fun μ g ↦ by
      let x : GreitherPareigisSkewBrace G N := toNEquiv.symm μ
      let b : GreitherPareigisSkewBrace G N := ofG g
      have hxb := congrArg toG (hrev x b)
      have hx1 : x.toG = μ.val⁻¹ 1 := toNEquiv_symm_toG μ
      have hbx : (b + x).toG = μ.val⁻¹ g := by
        have hb1 : (toNEquiv b).val⁻¹ 1 = g :=
          (Equiv.symm_apply_eq _).mpr (toNEquiv_apply_toG b).symm
        change (toNEquiv.symm (toNEquiv b * toNEquiv (toNEquiv.symm μ))).toG = μ.val⁻¹ g
        rw [toNEquiv.apply_symm_apply, toNEquiv_symm_toG]
        have hcoe : ((toNEquiv b * μ : N) : Equiv.Perm G)⁻¹ = μ.val⁻¹ * (toNEquiv b).val⁻¹ := by
          change ((toNEquiv b).val * μ.val)⁻¹ = _
          rw [mul_inv_rev]
        change (toNEquiv b * μ : N).val⁻¹ 1 = μ.val⁻¹ g
        rw [hcoe, Equiv.Perm.mul_apply, hb1]
      rw [toG_mul, hx1, hbx] at hxb
      exact hxb.symm
    have hrev_formula : ∀ (μ : N) (c : G), μ.val c = μ.val 1 * c := fun μ c ↦ by
      have h1 := hrev_inv μ (μ.val c)
      change μ.val.symm (μ.val c) = _ at h1
      rw [Equiv.symm_apply_apply] at h1
      have h2 : μ.val 1 = (μ.val⁻¹ 1)⁻¹ := by
        have h1' := hrev_inv μ (μ.val 1)
        change μ.val.symm (μ.val 1) = _ at h1'
        rw [Equiv.symm_apply_apply] at h1'
        exact eq_inv_of_mul_eq_one_right h1'.symm
      rw [h2]
      exact eq_inv_mul_iff_mul_eq.mpr h1.symm
    obtain ⟨ν, hν1, -⟩ :=
      Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) (1 : G) (π 1)
    rcases hπ with ⟨γ, rfl⟩
    have hpi_eq : (ν : Equiv.Perm G) = Equiv.Perm.leftRegularHom G γ := Equiv.ext fun c ↦ by
      have h1 : (ν : Equiv.Perm G) 1 = Equiv.Perm.leftRegularHom G γ 1 := hν1
      rw [Equiv.Perm.leftRegularHom_apply, mul_one] at h1
      rw [hrev_formula ν c, h1, Equiv.Perm.leftRegularHom_apply]
    exact hpi_eq ▸ ν.property
  · rintro rfl a b
    apply toNEquiv.injective
    rw [toNEquiv_add]
    have hl : ∀ z : GreitherPareigisSkewBrace G (Equiv.Perm.leftRegularSubgroup G),
        (toNEquiv z).val = Equiv.Perm.leftRegularHom G z.toG⁻¹ := fun z ↦ by
      rcases (toNEquiv z).property with ⟨τ, hτ⟩
      have h1 : (toNEquiv z).val z.toG = 1 := toNEquiv_apply_toG z
      rw [← hτ, Equiv.Perm.leftRegularHom_apply] at h1
      rw [← hτ, eq_inv_of_mul_eq_one_left h1]
    apply Subtype.ext
    change (toNEquiv (a * b)).val = (toNEquiv b).val * (toNEquiv a).val
    rw [hl (a * b), hl b, hl a, ← map_mul, toG_mul, mul_inv_rev]

/-- Order isomorphism between left ideals of `PaperLib.HopfAlgebra.GreitherPareigisSkewBrace G N`
and `PaperLib.Equiv.Perm.mulLeftConjAut N`-invariant subgroups of $N$. -/
noncomputable def leftIdealOrderIsoInvariantSubgroup :
    {I : SkewLeftBrace.Subbrace (GreitherPareigisSkewBrace G N) // I.IsLeftIdeal} ≃o
      {M : Subgroup N // ∀ (τ : G) (ν : N), ν ∈ M → Equiv.Perm.mulLeftConjAut N τ ν ∈ M} where
  toFun I :=
    ⟨I.val.toAddSubgroup.toSubgroup.map (toAddGroupMulEquiv G N).toMonoidHom, fun τ ν hν ↦ by
      rcases Subgroup.mem_map.mp hν with ⟨x, hx, rfl⟩
      refine Subgroup.mem_map.mpr
        ⟨Multiplicative.ofAdd (SkewLeftBrace.lambdaFun (ofG τ) x.toAdd),
          I.property (ofG τ) x.toAdd hx, ?_⟩
      change toAddGroupMulEquiv G N (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun (ofG τ) x.toAdd))
        = Equiv.Perm.mulLeftConjAut N τ (toAddGroupMulEquiv G N x)
      rw [toAddGroupMulEquiv_lambdaFun]; rfl⟩
  invFun M :=
    ⟨SkewLeftBrace.Subbrace.ofLambdaInvariant
        (AddSubgroup.toSubgroup.symm (M.val.comap (toAddGroupMulEquiv G N).toMonoidHom))
        fun a x hx ↦ by
          change toAddGroupMulEquiv G N (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) ∈ M.val
          rw [toAddGroupMulEquiv_lambdaFun]
          exact M.property a.toG _ hx,
      SkewLeftBrace.Subbrace.isLeftIdeal_ofLambdaInvariant _ _⟩
  left_inv I := Subtype.ext <| SkewLeftBrace.Subbrace.ext fun x ↦ by
    change (toAddGroupMulEquiv G N (Multiplicative.ofAdd x)) ∈
        I.val.toAddSubgroup.toSubgroup.map (toAddGroupMulEquiv G N).toMonoidHom ↔ x ∈ I.val
    rw [Subgroup.mem_map]
    exact ⟨by
      rintro ⟨y, hy, hyx⟩
      have hy_eq : y = Multiplicative.ofAdd x := (toAddGroupMulEquiv G N).injective hyx
      rw [hy_eq] at hy
      exact hy,
      fun hx ↦ ⟨Multiplicative.ofAdd x, hx, rfl⟩⟩
  right_inv M := Subtype.ext <| Subgroup.ext fun ν ↦ by
    change ν ∈ (AddSubgroup.toSubgroup (AddSubgroup.toSubgroup.symm
        (M.val.comap (toAddGroupMulEquiv G N).toMonoidHom))).map
        (toAddGroupMulEquiv G N).toMonoidHom ↔ ν ∈ M.val
    rw [AddSubgroup.toSubgroup.apply_symm_apply, Subgroup.mem_map]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
      fun hν ↦ ⟨(toAddGroupMulEquiv G N).symm ν, by simpa using hν, by simp⟩⟩
  map_rel_iff' {I₁ I₂} := by
    change I₁.val.toAddSubgroup.toSubgroup.map (toAddGroupMulEquiv G N).toMonoidHom ≤
        I₂.val.toAddSubgroup.toSubgroup.map (toAddGroupMulEquiv G N).toMonoidHom ↔ I₁.val ≤ I₂.val
    refine ⟨fun h x hx ↦ ?_, fun h _ hx_map ↦ by
      rcases Subgroup.mem_map.mp hx_map with ⟨x, hx, rfl⟩
      exact Subgroup.mem_map.mpr ⟨x, h hx, rfl⟩⟩
    rcases Subgroup.mem_map.mp (h ⟨Multiplicative.ofAdd x, hx, rfl⟩) with ⟨y, hy, hyx⟩
    have hy_eq : y = Multiplicative.ofAdd x := (toAddGroupMulEquiv G N).injective hyx
    rw [hy_eq] at hy
    exact hy

end Operations

end GreitherPareigisSkewBrace

end GreitherPareigisSkewBraceSection

/-! ### 3. Galois-Descent Hopf Subalgebra–Left Ideal Bridge -/

section GaloisDescentBridge

section BaseChangeHelpers

variable (K L H : Type*) [Field K] [Field L] [Algebra K L] [Ring H] [HopfAlgebra K H]

private noncomputable def baseChangeHopfSubalgebra
    (A : {A : Subalgebra K H // A.IsHopfSubalgebra}) :
    {W : Subalgebra L (L ⊗[K] H) // W.IsHopfSubalgebra} :=
  let _ : HopfAlgebra K A.val := A.property.hopfAlgebra
  let f : L ⊗[K] A.val →ₐc[L] L ⊗[K] H :=
    Bialgebra.TensorProduct.map (BialgHom.id L L) A.property.valBialgHom
  ⟨f.rangeBialg.toSubalgebra,
    (TauCeti.Subbialgebra.isHopfSubbialgebra_iff_isHopfSubalgebra f.rangeBialg).mp
      f.isHopfSubbialgebra_rangeBialg⟩

private theorem baseChangeHopfSubalgebra_toSubmodule
    (A : {A : Subalgebra K H // A.IsHopfSubalgebra}) :
    (baseChangeHopfSubalgebra K L H A).val.toSubmodule = A.val.toSubmodule.baseChange L := by
  let _ : HopfAlgebra K A.val := A.property.hopfAlgebra
  let f : L ⊗[K] A.val →ₐc[L] L ⊗[K] H :=
    Bialgebra.TensorProduct.map (BialgHom.id L L) A.property.valBialgHom
  have hlin : f.toLinearMap = A.val.toSubmodule.subtype.baseChange L := by
    refine LinearMap.restrictScalars_injective K ?_
    refine TensorProduct.ext' fun c a ↦ ?_
    change f (c ⊗ₜ[K] a) = (A.val.toSubmodule.subtype.baseChange L) (c ⊗ₜ[K] a)
    rw [Bialgebra.TensorProduct.map_tmul, LinearMap.baseChange_tmul]
    rfl
  change Subalgebra.toSubmodule f.rangeBialg.toSubalgebra = _
  rw [BialgHom.toSubalgebra_rangeBialg]
  change LinearMap.range f.toLinearMap = _
  rw [hlin, LinearMap.range_baseChange, Submodule.range_subtype]

private theorem baseChangeHopfSubalgebra_galois_stable
    (A : {A : Subalgebra K H // A.IsHopfSubalgebra}) (τ : L ≃ₐ[K] L) {z : L ⊗[K] H}
    (hz : z ∈ (baseChangeHopfSubalgebra K L H A).val) :
    TensorProduct.map τ.toLinearMap LinearMap.id z ∈ (baseChangeHopfSubalgebra K L H A).val := by
  change z ∈ (baseChangeHopfSubalgebra K L H A).val.toSubmodule at hz
  change TensorProduct.map τ.toLinearMap LinearMap.id z ∈
    (baseChangeHopfSubalgebra K L H A).val.toSubmodule
  rw [baseChangeHopfSubalgebra_toSubmodule] at hz ⊢
  simpa only [Submodule.map_id] using
    A.val.toSubmodule.map_mem_baseChange τ.toLinearMap LinearMap.id hz

private theorem tensorComponent_baseChangeDual (f : Module.Dual K H) (x : H) :
    LinearMap.tensorComponent (f.baseChange L)
        (Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[K] x)) =
      (1 : L) ⊗ₜ[K] LinearMap.tensorComponent f (Coalgebra.comul (R := K) x) := by
  have h1 : ∀ (t : H ⊗[K] H),
      LinearMap.tensorComponent (f.baseChange L)
          (TensorProduct.AlgebraTensorModule.distribBaseChange K L H H (1 ⊗ₜ[K] t)) =
        (1 : L) ⊗ₜ[K] LinearMap.tensorComponent f t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        LinearMap.tensorComponent_tmul, Module.Dual.baseChange_apply_tmul,
        TensorProduct.smul_tmul', smul_assoc, one_smul, TensorProduct.smul_tmul,
        LinearMap.tensorComponent_tmul]
    | add t₁ t₂ ht₁ ht₂ => simp only [TensorProduct.tmul_add, map_add, ht₁, ht₂]
  rw [TauCeti.Coalgebra.baseChange_comul_tmul, h1]

private theorem tensorComponent_comm_baseChangeDual (g : Module.Dual K H) (x : H) :
    LinearMap.tensorComponent (g.baseChange L)
        (TensorProduct.comm L (L ⊗[K] H) (L ⊗[K] H)
          (Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[K] x))) =
      (1 : L) ⊗ₜ[K] LinearMap.tensorComponent g (TensorProduct.comm K H H
        (Coalgebra.comul (R := K) x)) := by
  have h1 : ∀ (t : H ⊗[K] H),
      LinearMap.tensorComponent (g.baseChange L)
          (TensorProduct.comm L (L ⊗[K] H) (L ⊗[K] H)
            (TensorProduct.AlgebraTensorModule.distribBaseChange K L H H (1 ⊗ₜ[K] t))) =
        (1 : L) ⊗ₜ[K] LinearMap.tensorComponent g (TensorProduct.comm K H H t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.comm_tmul, LinearMap.tensorComponent_tmul,
        Module.Dual.baseChange_apply_tmul, TensorProduct.smul_tmul', smul_assoc, one_smul,
        TensorProduct.smul_tmul, TensorProduct.comm_tmul, LinearMap.tensorComponent_tmul]
    | add t₁ t₂ ht₁ ht₂ => simp only [TensorProduct.tmul_add, map_add, ht₁, ht₂]
  rw [TauCeti.Coalgebra.baseChange_comul_tmul, h1]

private def descendHopfSubalgebra (W : {W : Subalgebra L (L ⊗[K] H) // W.IsHopfSubalgebra}) :
    {A : Subalgebra K H // A.IsHopfSubalgebra} :=
  let incl : H →ₐ[K] L ⊗[K] H := Algebra.TensorProduct.includeRight
  let A : Subalgebra K H := (W.val.restrictScalars K).comap incl
  ⟨A, {
    comul_mem := fun {x} hx ↦ by
      have hxW : (1 : L) ⊗ₜ[K] x ∈ W.val := by
        simpa [A, incl] using hx
      have hcom := (Submodule.mem_range_mapIncl_iff_forall_dual
        W.val.toSubmodule W.val.toSubmodule _).mp (W.property.comul_mem hxW)
      refine (Submodule.mem_range_mapIncl_iff_forall_dual
        A.toSubmodule A.toSubmodule _).mpr ⟨fun f ↦ ?_, fun g ↦ ?_⟩
      · have hmem := hcom.1 (f.baseChange L)
        rw [tensorComponent_baseChangeDual] at hmem
        exact hmem
      · have hmem := hcom.2 (g.baseChange L)
        rw [tensorComponent_comm_baseChangeDual] at hmem
        exact hmem
    antipode_mem := fun {x} hx ↦ by
      have hxW : (1 : L) ⊗ₜ[K] x ∈ W.val := by
        simpa [A, incl] using hx
      have hant := W.property.antipode_mem hxW
      rw [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
      change (1 : L) ⊗ₜ[K] HopfAlgebra.antipode K x ∈ W.val
      have heq : HopfAlgebra.antipode L ((1 : L) ⊗ₜ[K] x) =
          (1 : L) ⊗ₜ[K] HopfAlgebra.antipode K x := by
        rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
          HopfAlgebra.antipode_one]
      exact heq ▸ hant }⟩

private lemma descendHopfSubalgebra_toSubmodule
    (W : {W : Subalgebra L (L ⊗[K] H) // W.IsHopfSubalgebra}) :
    (descendHopfSubalgebra K L H W).val.toSubmodule =
      (W.val.toSubmodule.restrictScalars K).comap (TensorProduct.mk K L H 1) :=
  Submodule.ext fun _ ↦ Iff.rfl

private lemma descendHopfSubalgebra_mono
    {W₁ W₂ : {W : Subalgebra L (L ⊗[K] H) // W.IsHopfSubalgebra}} (h : W₁ ≤ W₂) :
    descendHopfSubalgebra K L H W₁ ≤ descendHopfSubalgebra K L H W₂ :=
  fun _ hx ↦ h hx

end BaseChangeHelpers

section GaloisDescentHelpers

variable (K L H : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [Ring H] [HopfAlgebra K H]

private lemma descendHopfSubalgebra_baseChangeHopfSubalgebra
    (A : {A : Subalgebra K H // A.IsHopfSubalgebra}) :
    descendHopfSubalgebra K L H (baseChangeHopfSubalgebra K L H A) = A := by
  let A' := descendHopfSubalgebra K L H (baseChangeHopfSubalgebra K L H A)
  let W := (baseChangeHopfSubalgebra K L H A).val.toSubmodule
  have huniq := (Submodule.existsUnique_baseChange_eq_iff_forall_map_mem W).mpr
    fun τ _ hz ↦ baseChangeHopfSubalgebra_galois_stable K L H A τ hz
  have hA' : A'.val.toSubmodule.baseChange L = W := by
    rw [descendHopfSubalgebra_toSubmodule]
    exact Submodule.baseChange_comap_eq_of_forall_map_mem W fun τ _ hz ↦
      baseChangeHopfSubalgebra_galois_stable K L H A τ hz
  have hA : A.val.toSubmodule.baseChange L = W :=
    (baseChangeHopfSubalgebra_toSubmodule K L H A).symm
  exact Subtype.ext <| Subalgebra.ext fun x ↦
    SetLike.ext_iff.mp (huniq.unique hA' hA) x

end GaloisDescentHelpers

section BridgeCore

variable (K L H : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L] [Bialgebra.LeftModuleAlgebra K H L]
  [IsFieldHopfGalois K L H]

private theorem baseChangeGreitherPareigisBialgEquiv_map_smul (τ : L ≃ₐ[K] L) (z : L ⊗[K] H) :
    baseChangeGreitherPareigisBialgEquiv K L H (TensorProduct.map τ.toLinearMap LinearMap.id z) =
      greitherPareigisGroupAlgAction K L (greitherPareigisSubgroup K L H) τ
        (baseChangeGreitherPareigisBialgEquiv K L H z) := by
  have hz_span : z ∈ Submodule.span L
      (Set.range (GroupLike.val (R := L) (A := L ⊗[K] H))) := by
    rw [span_groupLike_baseChange_eq_top K L H]; exact Submodule.mem_top
  induction hz_span using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨g, rfl⟩
    have hsm : TensorProduct.map τ.toLinearMap LinearMap.id g.val = (τ • g).val := by
      rw [TauCeti.ScalarAut.val_smul, TauCeti.ScalarAut.smul_def]; rfl
    rw [hsm, baseChangeGreitherPareigisBialgEquiv_groupLike,
      baseChangeGreitherPareigisBialgEquiv_groupLike,
      groupLikeMulEquivGreitherPareigisSubgroup_smul, greitherPareigisGroupAlgAction_single,
      map_one]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx =>
    have hsm : ∀ y : L ⊗[K] H, TensorProduct.map τ.toLinearMap LinearMap.id (c • y) =
        τ c • TensorProduct.map τ.toLinearMap LinearMap.id y := fun y ↦ by
      induction y using TensorProduct.inductionOn with
      | tmul d h => simp [TensorProduct.smul_tmul', smul_eq_mul]
      | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    rw [hsm x, map_smul, hx, map_smul, greitherPareigisGroupAlgAction_smul]

/-- Galois-descent order isomorphism between Hopf $K$-subalgebras of a field Hopf–Galois structure
$H$ on $L/K$ and Galois-conjugation-invariant subgroups of
`PaperLib.HopfAlgebra.greitherPareigisSubgroup K L H`. -/
noncomputable def hopfSubalgebraOrderIsoInvariantSubgroup :
    {A : Subalgebra K H // A.IsHopfSubalgebra} ≃o
      {M : Subgroup (greitherPareigisSubgroup K L H) //
        ∀ (τ : L ≃ₐ[K] L) (ν : greitherPareigisSubgroup K L H),
          ν ∈ M → Equiv.Perm.mulLeftConjAut (greitherPareigisSubgroup K L H) τ ν ∈ M} := by
  let N := greitherPareigisSubgroup K L H
  let e := baseChangeGreitherPareigisBialgEquiv K L H
  let invSub := {M : Subgroup N // ∀ (τ : L ≃ₐ[K] L) (ν : N),
    ν ∈ M → Equiv.Perm.mulLeftConjAut N τ ν ∈ M}
  let toFun : {A : Subalgebra K H // A.IsHopfSubalgebra} → invSub := fun A ↦
    let V := BialgEquiv.hopfSubalgebraOrderIso e (baseChangeHopfSubalgebra K L H A)
    let M := MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N V
    ⟨M, fun τ ν hν ↦ by
      rw [MonoidAlgebra.mem_hopfSubalgebraOrderIsoSubgroup] at hν ⊢
      change MonoidAlgebra.single ν (1 : L) ∈
          (baseChangeHopfSubalgebra K L H A).val.map e.toAlgEquiv.toAlgHom at hν
      rcases hν with ⟨z, hz, hze⟩
      have hact : e (TensorProduct.map τ.toLinearMap LinearMap.id z) =
          MonoidAlgebra.single (Equiv.Perm.mulLeftConjAut N τ ν) (1 : L) := by
        have hze' : e z = MonoidAlgebra.single ν (1 : L) := hze
        rw [baseChangeGreitherPareigisBialgEquiv_map_smul, hze',
          greitherPareigisGroupAlgAction_single, map_one]
      exact ⟨TensorProduct.map τ.toLinearMap LinearMap.id z,
        baseChangeHopfSubalgebra_galois_stable K L H A τ hz, hact⟩⟩
  let invFun : invSub → {A : Subalgebra K H // A.IsHopfSubalgebra} := fun M ↦
    let V := (MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N).symm M.val
    descendHopfSubalgebra K L H ((BialgEquiv.hopfSubalgebraOrderIso e).symm V)
  have hV_stable : ∀ (M : invSub) (τ : L ≃ₐ[K] L) (z : L ⊗[K] H),
      z ∈ ((BialgEquiv.hopfSubalgebraOrderIso e).symm
        ((MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N).symm M.val)).val →
      TensorProduct.map τ.toLinearMap LinearMap.id z ∈
        ((BialgEquiv.hopfSubalgebraOrderIso e).symm
          ((MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N).symm M.val)).val := by
    intro M τ z hz
    rcases hz with ⟨w, hw, rfl⟩
    change w ∈ ((MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N).symm M.val).val at hw
    rw [MonoidAlgebra.mem_hopfSubalgebraOrderIsoSubgroup_symm] at hw
    have heq : TensorProduct.map τ.toLinearMap LinearMap.id (e.symm.toAlgEquiv w) =
        e.symm.toAlgEquiv (greitherPareigisGroupAlgAction K L N τ w) := by
      apply e.injective
      change baseChangeGreitherPareigisBialgEquiv K L H
          (TensorProduct.map τ.toLinearMap LinearMap.id (e.symm w)) =
        e (e.symm (greitherPareigisGroupAlgAction K L N τ w))
      rw [baseChangeGreitherPareigisBialgEquiv_map_smul, BialgEquiv.apply_symm_apply,
        BialgEquiv.apply_symm_apply]
    refine ⟨greitherPareigisGroupAlgAction K L N τ w, ?_, heq.symm⟩
    have hw_eq : w = ∑ μ ∈ w.coeff.support, MonoidAlgebra.single μ (w.coeff μ) :=
      (MonoidAlgebra.sum_coeff_single w).symm
    rw [hw_eq, map_sum]
    refine Subalgebra.sum_mem _ fun μ hμ ↦ ?_
    rw [greitherPareigisGroupAlgAction_single]
    change MonoidAlgebra.single (Equiv.Perm.mulLeftConjAut N τ μ) (τ (w.coeff μ)) ∈
      ((MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N).symm M.val).val
    rw [MonoidAlgebra.mem_hopfSubalgebraOrderIsoSubgroup_symm]
    intro g hg
    rw [MonoidAlgebra.coeff_single] at hg
    have hg_eq : g = Equiv.Perm.mulLeftConjAut N τ μ := by
      have hmem := Finsupp.mem_support_iff.mp hg
      by_contra hne
      exact hmem (Finsupp.single_eq_of_ne hne)
    exact hg_eq ▸ M.property τ μ (hw μ hμ)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun A ↦ by
        dsimp only [toFun, invFun]
        rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
        exact descendHopfSubalgebra_baseChangeHopfSubalgebra K L H A
      right_inv := fun M ↦ by
        dsimp only [toFun, invFun]
        let V := (MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N).symm M.val
        let W := (BialgEquiv.hopfSubalgebraOrderIso e).symm V
        let A := descendHopfSubalgebra K L H W
        have hW : baseChangeHopfSubalgebra K L H A = W := by
          apply Subtype.ext
          apply Subalgebra.ext
          intro z
          change z ∈ (baseChangeHopfSubalgebra K L H A).val.toSubmodule ↔ z ∈ W.val.toSubmodule
          rw [baseChangeHopfSubalgebra_toSubmodule, descendHopfSubalgebra_toSubmodule]
          rw [Submodule.baseChange_comap_eq_of_forall_map_mem W.val.toSubmodule (hV_stable M)]
        apply Subtype.ext
        change MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N
            (BialgEquiv.hopfSubalgebraOrderIso e (baseChangeHopfSubalgebra K L H A)) = M.val
        rw [hW, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      map_rel_iff' := fun {A₁ A₂} ↦ by
        dsimp only [toFun]
        change (MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N)
            (BialgEquiv.hopfSubalgebraOrderIso e (baseChangeHopfSubalgebra K L H A₁)) ≤
          (MonoidAlgebra.hopfSubalgebraOrderIsoSubgroup L N)
            (BialgEquiv.hopfSubalgebraOrderIso e (baseChangeHopfSubalgebra K L H A₂)) ↔ A₁ ≤ A₂
        rw [OrderIso.le_iff_le, OrderIso.le_iff_le]
        constructor
        · intro h
          have hd := descendHopfSubalgebra_mono K L H h
          rwa [descendHopfSubalgebra_baseChangeHopfSubalgebra,
            descendHopfSubalgebra_baseChangeHopfSubalgebra] at hd
        · intro h z hz
          change z ∈ (baseChangeHopfSubalgebra K L H A₁).val.toSubmodule at hz
          change z ∈ (baseChangeHopfSubalgebra K L H A₂).val.toSubmodule
          rw [baseChangeHopfSubalgebra_toSubmodule] at hz ⊢
          exact Submodule.baseChange_mono L h hz }

/-- Galois-descent order isomorphism between Hopf $K$-subalgebras of a field Hopf–Galois structure
$H$ on $L/K$ and left ideals of
`PaperLib.HopfAlgebra.GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)`. -/
noncomputable def hopfSubalgebraOrderIsoLeftIdeal :
    {A : Subalgebra K H // A.IsHopfSubalgebra} ≃o
      {I : SkewLeftBrace.Subbrace
        (GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)) //
        I.IsLeftIdeal} :=
  (hopfSubalgebraOrderIsoInvariantSubgroup K L H).trans
    (GreitherPareigisSkewBrace.leftIdealOrderIsoInvariantSubgroup
      (G := L ≃ₐ[K] L) (N := greitherPareigisSubgroup K L H)).symm

/-- A field Hopf–Galois structure $H$ on a finite Galois extension $L/K$ is minimal if and only if
the associated skew left brace
`PaperLib.HopfAlgebra.GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)` is
nontrivial and has no nontrivial proper left ideals. -/
theorem isMinimalFieldHopfGalois_iff_leftSimple :
    IsMinimalFieldHopfGalois K L H ↔
      Nontrivial (GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)) ∧
        ∀ I : SkewLeftBrace.Subbrace
            (GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)),
          I.IsLeftIdeal → I = ⊥ ∨ I = ⊤ := by
  let B := GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)
  have hfin_dim : Module.finrank K H = Nat.card B := by
    rw [IsFieldHopfGalois.finrank_eq K L H, ← IsGalois.card_aut_eq_finrank K L,
      Nat.card_congr (GreitherPareigisSkewBrace.equiv (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H))]
  have hnt_iff : Module.finrank K H ≠ 1 ↔ Nontrivial B := by
    rw [hfin_dim]
    constructor
    · intro hne
      have hpos : 0 < Nat.card B := Nat.card_pos
      exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
    · intro _
      have hgt : 1 < Nat.card B := Finite.one_lt_card
      omega
  have hbot_ideal : (⊥ : SkewLeftBrace.Subbrace B).IsLeftIdeal := fun a x hx ↦ by
    rw [SkewLeftBrace.Subbrace.mem_bot] at hx ⊢
    rw [hx, SkewLeftBrace.lambdaFun_zero_right]
  have htop_ideal : (⊤ : SkewLeftBrace.Subbrace B).IsLeftIdeal := fun _ _ _ ↦ trivial
  let e := hopfSubalgebraOrderIsoLeftIdeal K L H
  have hA_bot_iff : ∀ A : {A : Subalgebra K H // A.IsHopfSubalgebra},
      A.val = ⊥ ↔ ∀ C : {C : Subalgebra K H // C.IsHopfSubalgebra}, A ≤ C := fun A ↦
    ⟨fun h C _ hx ↦ by
        rw [h] at hx
        obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
        exact C.val.algebraMap_mem c,
      fun h ↦ le_antisymm (h ⟨⊥, Subalgebra.isHopfSubalgebra_bot⟩) bot_le⟩
  have hI_bot_iff : ∀ I : {I : SkewLeftBrace.Subbrace B // I.IsLeftIdeal},
      I.val = ⊥ ↔ ∀ J : {J : SkewLeftBrace.Subbrace B // J.IsLeftIdeal}, I ≤ J := fun I ↦
    ⟨fun h J ↦ show I.val ≤ J.val from h ▸ bot_le,
      fun h ↦ le_antisymm (h ⟨⊥, hbot_ideal⟩) bot_le⟩
  have hA_top_iff : ∀ A : {A : Subalgebra K H // A.IsHopfSubalgebra},
      A.val = ⊤ ↔ ∀ C : {C : Subalgebra K H // C.IsHopfSubalgebra}, C ≤ A := fun A ↦
    ⟨fun h C ↦ show C.val ≤ A.val from h ▸ le_top,
      fun h ↦ le_antisymm le_top (h ⟨⊤, Subalgebra.isHopfSubalgebra_top⟩)⟩
  have hI_top_iff : ∀ I : {I : SkewLeftBrace.Subbrace B // I.IsLeftIdeal},
      I.val = ⊤ ↔ ∀ J : {J : SkewLeftBrace.Subbrace B // J.IsLeftIdeal}, J ≤ I := fun I ↦
    ⟨fun h J ↦ show J.val ≤ I.val from h ▸ le_top,
      fun h ↦ le_antisymm le_top (h ⟨⊤, htop_ideal⟩)⟩
  rw [isMinimalFieldHopfGalois_iff, hnt_iff]
  refine ⟨fun ⟨_, hnt, hmin⟩ ↦ ⟨hnt, fun I hI ↦ ?_⟩,
    fun ⟨hnt, hmin⟩ ↦ ⟨inferInstance, hnt, fun A hA ↦ ?_⟩⟩
  · let A := e.symm ⟨I, hI⟩
    rcases hmin A.val A.property with hbot | htop
    · left
      rw [hI_bot_iff ⟨I, hI⟩]
      intro J
      exact e.symm.le_iff_le.mp ((hA_bot_iff A).mp hbot (e.symm J))
    · right
      rw [hI_top_iff ⟨I, hI⟩]
      intro J
      exact e.symm.le_iff_le.mp ((hA_top_iff A).mp htop (e.symm J))
  · let I := e ⟨A, hA⟩
    rcases hmin I.val I.property with hbot | htop
    · left
      rw [hA_bot_iff ⟨A, hA⟩]
      intro C
      exact e.le_iff_le.mp ((hI_bot_iff I).mp hbot (e C))
    · right
      rw [hA_top_iff ⟨A, hA⟩]
      intro C
      exact e.le_iff_le.mp ((hI_top_iff I).mp htop (e C))

/-- A field Hopf–Galois structure $H$ on a finite Galois extension $L/K$ is classical if and only if
its associated Greither–Pareigis skew left brace is trivial. -/
theorem isClassicalFieldHopfGalois_iff_isTrivial_greitherPareigisSkewBrace :
    IsClassicalFieldHopfGalois K L H ↔
      SkewLeftBrace.IsTrivial
        (GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H)) := by
  rw [isClassicalFieldHopfGalois_iff_greitherPareigisSubgroup,
    GreitherPareigisSkewBrace.isTrivial_iff_eq_rightRegularSubgroup]

/-- A field Hopf–Galois structure $H$ on a finite Galois extension $L/K$ is canonical
non-classical if and only if its associated Greither–Pareigis skew left brace satisfies
$a \cdot b = b + a$ for all elements $a, b$. -/
theorem isCanonicalNonclassicalFieldHopfGalois_iff_mul_eq_add_rev_greitherPareigisSkewBrace :
    IsCanonicalNonclassicalFieldHopfGalois K L H ↔
      ∀ a b : GreitherPareigisSkewBrace (L ≃ₐ[K] L) (greitherPareigisSubgroup K L H),
        a * b = b + a := by
  rw [isCanonicalNonclassicalFieldHopfGalois_iff_greitherPareigisSubgroup,
    GreitherPareigisSkewBrace.mul_eq_add_rev_iff_eq_leftRegularSubgroup]

end BridgeCore

section PrimeDegreeAndComplexWitness

/-- For any finite Galois extension $L/K$ of prime degree $[L : K] = p$, the classical Hopf–Galois
structure `PaperLib.HopfAlgebra.ClassicalHopfAlgebra K L` is minimal. -/
theorem isMinimalFieldHopfGalois_classicalHopfAlgebra_of_prime_finrank (K L : Type*)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hp : (Module.finrank K L).Prime) :
    IsMinimalFieldHopfGalois K L (ClassicalHopfAlgebra K L) := by
  rw [isMinimalFieldHopfGalois_iff_leftSimple]
  let B := GreitherPareigisSkewBrace (L ≃ₐ[K] L)
    (greitherPareigisSubgroup K L (ClassicalHopfAlgebra K L))
  have hcard : Nat.card B = Module.finrank K L := by
    rw [Nat.card_congr (GreitherPareigisSkewBrace.equiv (L ≃ₐ[K] L)
      (greitherPareigisSubgroup K L (ClassicalHopfAlgebra K L))), IsGalois.card_aut_eq_finrank]
  have hpB : Fact (Nat.card B).Prime := ⟨hcard ▸ hp⟩
  refine ⟨Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt), fun I _ ↦ ?_⟩
  rcases I.toSubgroup.eq_bot_or_eq_top_of_prime_card with hbot | htop
  · left
    exact SkewLeftBrace.Subbrace.toSubgroup_injective
      (hbot.trans SkewLeftBrace.Subbrace.toSubgroup_bot.symm)
  · right
    exact SkewLeftBrace.Subbrace.toSubgroup_injective
      (htop.trans SkewLeftBrace.Subbrace.toSubgroup_top.symm)

/-- Concrete characteristic-zero witness: the classical Hopf–Galois structure on `ℂ / ℝ` is
minimal. -/
theorem isMinimalFieldHopfGalois_classicalHopfAlgebra_real_complex :
    IsMinimalFieldHopfGalois ℝ ℂ (ClassicalHopfAlgebra ℝ ℂ) := by
  have h := IsRealClosed.finrank_and_card_algEquiv_complex
  have : IsGalois ℝ ℂ := h.2.2.1
  exact isMinimalFieldHopfGalois_classicalHopfAlgebra_of_prime_finrank ℝ ℂ
    (h.1 ▸ Nat.prime_two)

end PrimeDegreeAndComplexWitness

end GaloisDescentBridge

end HopfAlgebra

end PaperLib
