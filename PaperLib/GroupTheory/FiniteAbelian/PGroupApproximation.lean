module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.ChevalleyWarning
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Finite Approximation for Elementary Abelian $p$-Groups and Coordinate-Vanishing Criteria

This module constructs uniform coordinate-finite-approximation subgroups in finite powers
$\mathrm{Fin}\,t \to A$ of finite elementary abelian $p$-groups (in both additive and multiplicative
form, and in `Module (ZMod p) A` form), together with join-top, lattice-complement, and
coordinate-kernel union criteria over Mathlib's `Subgroup.pi` / `AddSubgroup.pi`:

1. **Lattice-complement and coordinate-kernel criteria**:
   `Subgroup.mul_eq_univ_of_sup_eq_top`, `Subgroup.isCompl_iff_unique_mul`, and
   `Subgroup.subset_iUnion_ker_evalMonoidHom_iff` (with `@[to_additive]` counterparts) characterize
   join-top, lattice complements, and vanishing in at least one coordinate.
2. **Additive finite-approximation theorem** (`AddCommGroup.exists_addSubgroup_approximation_pGroup`
   and `AddCommGroup.exists_addSubgroup_approximation_pGroup_of_module`): for any prime $p$, finite
   elementary abelian $p$-group $A$ of $\mathbb{F}_p$-dimension $d$, and $k \in \mathbb{N}$,
   taking $r = \max(1, k)$, $m = \max(k, d r) + 1$, and $X$ the set of leading-one normalized
   vectors in $\mathbb{F}_p^m$ (so $t = |X| \ge m > k$), the $A$-linear span
   $R \le (\mathrm{Fin}\,t \to A)$ of evaluations of degree-$r$ homogeneous polynomials on $X$ is
   diagonally $\mathrm{End}(A)$-invariant, satisfies $\forall f \in R,\, \exists j,\, f(j) = 0$
   (by Chevalley–Warning on $d$ forms of degree $\le r$ in $m > d r$ variables), and for every
   $J \subseteq \mathrm{Fin}\,t$ with $|J| \le k$ admits an enlarged subset $J' \supseteq J$ with
   $R \oplus \mathrm{AddSubgroup.pi}\,(J')\,(\lambda \_ \mapsto \bot) = A^t$ and an explicit
   $\mathbb{Z}$-matrix retraction
   $\pi : A^t \to \mathrm{AddSubgroup.pi}\,(J')\,(\lambda \_ \mapsto \bot)$
   with $\ker(\pi) = R$.
3. **Multiplicative transport and evaluation formulas**:
   `CommGroup.exists_subgroup_approximation_pGroup` transports the additive theorem along
   `Additive`/`Multiplicative`, and `CommGroup.exists_subgroup_approximation_pGroup_apply_eval`
   computes $\pi(f)_j = \prod_i f_i^{n_{i j}}$ and the diagonal evaluation
   $\pi(\mathrm{const}\,c) = \prod_{j \notin J'} \mathrm{mulSingle}\,j\,(c^{\sum_i n_{i j}})$.
4. **Nontrivial witnesses**: `AddCommGroup.exists_addSubgroup_approximation_zmod_two_prod` and
   `CommGroup.exists_subgroup_approximation_multiplicative_zmod_two_prod` instantiate the theorems
   on the rank-$2$ elementary abelian $2$-group
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- **Lattice and coordinate-kernel criteria**: `Subgroup.mul_eq_univ_of_sup_eq_top`,
  `AddSubgroup.add_eq_univ_of_sup_eq_top`, `Subgroup.isCompl_iff_unique_mul`,
  `AddSubgroup.isCompl_iff_unique_add`, `Subgroup.subset_iUnion_ker_evalMonoidHom_iff`,
  `AddSubgroup.subset_iUnion_ker_evalAddMonoidHom_iff`.
- **Main approximation theorems**:
  `AddCommGroup.exists_addSubgroup_approximation_pGroup`,
  `AddCommGroup.exists_addSubgroup_approximation_pGroup_of_module`,
  `CommGroup.exists_subgroup_approximation_pGroup`,
  `CommGroup.exists_subgroup_approximation_pGroup_apply_eval`,
  `AddCommGroup.exists_addSubgroup_approximation_pGroup_apply_eval`.
- **Nontrivial witnesses**:
  `AddCommGroup.exists_addSubgroup_approximation_zmod_two_prod`,
  `CommGroup.exists_subgroup_approximation_multiplicative_zmod_two_prod`.

## References

* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Lattice-complement and coordinate-kernel criteria -/

namespace Subgroup

/-- Two subgroups `R` and `K` of a commutative group `C` generate `⊤` iff every `x : C` is a
product `r * y` with `r ∈ R` and `y ∈ K`. -/
@[to_additive /-- Two additive subgroups `R` and `K` of an additive commutative group `A` generate
`⊤` iff every `x : A` is a sum `r + y` with `r ∈ R` and `y ∈ K`. -/]
theorem mul_eq_univ_of_sup_eq_top {C : Type*} [CommGroup C] (R K : Subgroup C) :
    R ⊔ K = ⊤ ↔ ∀ x : C, ∃ r ∈ R, ∃ y ∈ K, r * y = x := by
  simp only [eq_top_iff', mem_sup]

/-- Two subgroups `R` and `K` of a commutative group `C` are lattice complements (`IsCompl R K`)
if and only if every `x : C` admits a unique factorization `x = r * y` with `r ∈ R` and `y ∈ K`. -/
@[to_additive /-- Two additive subgroups `R` and `K` of an additive commutative group `A` are
lattice complements (`IsCompl R K`) if and only if every `x : A` admits a unique decomposition
`x = r + y` with `r ∈ R` and `y ∈ K`. -/]
theorem isCompl_iff_unique_mul {C : Type*} [CommGroup C] (R K : Subgroup C) :
    IsCompl R K ↔ ∀ x : C, ∃! p : R × K, (p.1 : C) * p.2 = x := by
  rw [isCompl_iff, codisjoint_iff, mul_eq_univ_of_sup_eq_top]
  constructor
  · rintro ⟨hdisj, hsup⟩ x
    obtain ⟨r, hr, y, hy, hxy⟩ := hsup x
    refine ⟨(⟨r, hr⟩, ⟨y, hy⟩), hxy, fun ⟨⟨r', hr'⟩, ⟨y', hy'⟩⟩ hxy' ↦ ?_⟩
    exact mul_injective_of_disjoint hdisj (hxy'.trans hxy.symm)
  · intro huniq
    refine ⟨disjoint_def.mpr fun {x} hxR hxK ↦ ?_, fun x ↦ ?_⟩
    · have h1 := (huniq x).unique (y₁ := (⟨x, hxR⟩, ⟨1, K.one_mem⟩))
        (y₂ := (⟨1, R.one_mem⟩, ⟨x, hxK⟩)) (mul_one x) (one_mul x)
      exact congrArg (fun p : R × K ↦ (p.1 : C)) h1
    · obtain ⟨⟨⟨r, hr⟩, ⟨y, hy⟩⟩, hxy, _⟩ := huniq x
      exact ⟨r, hr, y, hy, hxy⟩

/-- Containment of a subgroup `R ≤ (ι → C)` in the union of the coordinate evaluation kernels equals
the property that every element of `R` vanishes (is `1`) in at least one coordinate. -/
@[to_additive /-- Containment of an additive subgroup `R ≤ (ι → A)` in the union of the
coordinate evaluation kernels equals the property that every element of `R` vanishes in at least
one coordinate. -/]
theorem subset_iUnion_ker_evalMonoidHom_iff {ι C : Type*} [Group C] (R : Subgroup (ι → C)) :
    (R : Set (ι → C)) ⊆ ⋃ j : ι, ((Pi.evalMonoidHom (fun _ : ι ↦ C) j).ker : Set (ι → C)) ↔
      ∀ r ∈ R, ∃ j : ι, r j = 1 := by
  simp only [Set.subset_def, SetLike.mem_coe, Set.mem_iUnion, MonoidHom.mem_ker,
    Pi.evalMonoidHom_apply]

end Subgroup

/-! ### 2. Normalized projective vectors and homogeneous polynomial separation -/

section PolynomialSeparation

private abbrev NormVec (m p : ℕ) : Type :=
  { v : Fin m → ZMod p // ∃ i : Fin m, (∀ j : Fin m, j < i → v j = 0) ∧ v i = 1 }

private lemma normVec_ne_zero {m p : ℕ} [Fact p.Prime] (x : NormVec m p) : x.val ≠ 0 := by
  obtain ⟨i, _, hi⟩ := x.property
  intro h
  have h1 : (1 : ZMod p) = 0 := by
    rw [← hi, h]
    rfl
  exact one_ne_zero h1

private lemma normVec_eq_of_smul {m p : ℕ} [Fact p.Prime] {x y : NormVec m p} {c : ZMod p}
    (h : c • x.val = y.val) : x = y := by
  obtain ⟨ix, hix_lt, hix_eq⟩ := x.property
  obtain ⟨iy, hiy_lt, hiy_eq⟩ := y.property
  rcases lt_trichotomy ix iy with hlt | heq | hgt
  · have hc0 : c = 0 := by
      have hcoord := congrFun h ix
      simp only [Pi.smul_apply, smul_eq_mul, hix_eq, mul_one, hiy_lt ix hlt] at hcoord
      exact hcoord
    have hy0 : y.val = 0 := by
      rw [← h, hc0, zero_smul]
    exact absurd hy0 (normVec_ne_zero y)
  · subst heq
    have hc1 : c = 1 := by
      have hcoord := congrFun h ix
      simp only [Pi.smul_apply, smul_eq_mul, hix_eq, hiy_eq, mul_one] at hcoord
      exact hcoord
    exact Subtype.ext (by simpa [hc1] using h)
  · have h01 : (0 : ZMod p) = 1 := by
      have hcoord := congrFun h iy
      simp only [Pi.smul_apply, smul_eq_mul, hix_lt iy hgt, mul_zero, hiy_eq] at hcoord
      exact hcoord
    exact absurd h01 zero_ne_one

private def stdNormVec {m p : ℕ} (i : Fin m) : NormVec m p :=
  ⟨Pi.single i (1 : ZMod p), i, fun _j hj ↦ Pi.single_eq_of_ne (ne_of_lt hj) _,
    Pi.single_eq_same i _⟩

private lemma stdNormVec_injective {m p : ℕ} [Fact p.Prime] :
    Function.Injective (stdNormVec (m := m) (p := p)) := by
  intro i j hij
  by_contra hne
  have hcoord := congrArg (fun x : NormVec m p ↦ x.val i) hij
  simp [stdNormVec, hne] at hcoord

private lemma exists_normVec_of_ne_zero {m p : ℕ} [Fact p.Prime] {v : Fin m → ZMod p}
    (hv : v ≠ 0) : ∃ (c : ZMod p) (x : NormVec m p), c ≠ 0 ∧ x.val = c • v := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let s := Finset.univ.filter fun i : Fin m ↦ v i ≠ 0
  let i₀ : Fin m := s.min' hne
  have hi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hne)).2
  refine ⟨(v i₀)⁻¹, ⟨(v i₀)⁻¹ • v, i₀, fun j hj ↦ ?_, ?_⟩, inv_ne_zero hi₀, rfl⟩
  · have hj_not : j ∉ s := fun hjs ↦ not_le_of_gt hj (s.min'_le j hjs)
    have hvj : v j = 0 := by
      by_contra hvn
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvn⟩)
    simp [hvj]
  · simp [inv_mul_cancel₀ hi₀]

private noncomputable def evalHomogeneousSubmodule (m p r : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin m) (ZMod p) r →ₗ[ZMod p] (NormVec m p → ZMod p) where
  toFun P x := MvPolynomial.eval x.val (P : MvPolynomial (Fin m) (ZMod p))
  map_add' P Q := funext fun x ↦ by simp
  map_smul' c P := funext fun x ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, SetLike.val_smul, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]

private lemma exists_homogeneous_delta {m p r : ℕ} [Fact p.Prime]
    (J : Finset (NormVec m p)) (hJ : J.card ≤ r) {x₀ : NormVec m p} (hx₀ : x₀ ∈ J) :
    ∃ P : MvPolynomial (Fin m) (ZMod p),
      P.IsHomogeneous r ∧ MvPolynomial.eval x₀.val P = 1 ∧
        ∀ y ∈ J, y ≠ x₀ → MvPolynomial.eval y.val P = 0 := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := x₀.property
  have hL : ∀ y : NormVec m p, ∃ L : MvPolynomial (Fin m) (ZMod p),
      L.IsHomogeneous 1 ∧
        (y ≠ x₀ → MvPolynomial.eval y.val L = 0 ∧ MvPolynomial.eval x₀.val L ≠ 0) := by
    intro y
    by_cases hy : y = x₀
    · exact ⟨MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ i₀, fun hne ↦ absurd hy hne⟩
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp (normVec_ne_zero y)
      have hne_smul : x₀.val ≠ (x₀.val a * (y.val a)⁻¹) • y.val := fun hsmul ↦
        hy (normVec_eq_of_smul hsmul.symm)
      obtain ⟨b, hb⟩ := Function.ne_iff.mp hne_smul
      refine ⟨MvPolynomial.C (y.val a) * MvPolynomial.X b -
          MvPolynomial.C (y.val b) * MvPolynomial.X a,
        (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _),
        fun _ ↦ ⟨?_, ?_⟩⟩
      · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
      · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        intro hzero
        apply hb
        have heq : y.val a * x₀.val b = y.val b * x₀.val a := sub_eq_zero.mp hzero
        calc
          x₀.val b = (y.val a)⁻¹ * (y.val a * x₀.val b) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          _ = (y.val a)⁻¹ * (y.val b * x₀.val a) := by rw [heq]
          _ = ((x₀.val a * (y.val a)⁻¹) • y.val) b := by simp [smul_eq_mul]; ring
  choose L hL_hom hL_eval using hL
  let e : ℕ := r - (J.erase x₀).card
  have herase_lt : (J.erase x₀).card < J.card := Finset.card_erase_lt_of_mem hx₀
  have hdeg : (J.erase x₀).card + e = r := by omega
  let Q : MvPolynomial (Fin m) (ZMod p) :=
    (∏ y ∈ J.erase x₀, L y) * (MvPolynomial.X i₀) ^ e
  have hQ_hom : Q.IsHomogeneous r := by
    have hprod : (∏ y ∈ J.erase x₀, L y).IsHomogeneous (∑ _y ∈ J.erase x₀, 1) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun y _ ↦ hL_hom y
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hprod
    rw [← hdeg]
    exact hprod.mul (MvPolynomial.isHomogeneous_X_pow i₀ e)
  have hQ_x₀ : MvPolynomial.eval x₀.val Q ≠ 0 := by
    simp only [Q, map_mul, map_prod, map_pow, MvPolynomial.eval_X]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun y hy ↦ ?_) (pow_ne_zero e (by simp [hi₀]))
    exact (hL_eval y (Finset.ne_of_mem_erase hy)).2
  have hQ_other : ∀ y ∈ J, y ≠ x₀ → MvPolynomial.eval y.val Q = 0 := by
    intro y hy hne
    have hy_erase : y ∈ J.erase x₀ := Finset.mem_erase.mpr ⟨hne, hy⟩
    simp only [Q, map_mul, map_prod]
    rw [Finset.prod_eq_zero hy_erase (hL_eval y hne).1, zero_mul]
  refine ⟨MvPolynomial.C (MvPolynomial.eval x₀.val Q)⁻¹ * Q, hQ_hom.C_mul _, ?_, fun y hy hne ↦ ?_⟩
  · simp [inv_mul_cancel₀ hQ_x₀]
  · simp [hQ_other y hy hne]

private lemma evalSubmodule_sup_coordSubmodule_eq_top {m p r : ℕ} [Fact p.Prime]
    (J : Finset (NormVec m p)) (hJ : J.card ≤ r) :
    LinearMap.range (evalHomogeneousSubmodule m p r) ⊔
        AddSubgroup.toZModSubmodule p
          (AddSubgroup.pi (J : Set (NormVec m p)) fun _ ↦ ⊥) =
      ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hdelta : ∀ x₀ ∈ J, ∃ u : NormVec m p → ZMod p,
      u ∈ LinearMap.range (evalHomogeneousSubmodule m p r) ∧
        u x₀ = 1 ∧ ∀ y ∈ J, y ≠ x₀ → u y = 0 := by
    intro x₀ hx₀
    obtain ⟨P, hP_hom, hP_x₀, hP_other⟩ := exists_homogeneous_delta J hJ hx₀
    refine ⟨evalHomogeneousSubmodule m p r ⟨P, hP_hom⟩, ⟨⟨P, hP_hom⟩, rfl⟩, hP_x₀, hP_other⟩
  choose δ hδ_mem hδ_self hδ_other using hdelta
  let u : NormVec m p → ZMod p := ∑ x₀ ∈ J.attach, f x₀.val • δ x₀.val x₀.property
  have hu_mem : u ∈ LinearMap.range (evalHomogeneousSubmodule m p r) :=
    Submodule.sum_mem _ fun x₀ _ ↦ Submodule.smul_mem _ _ (hδ_mem x₀.val x₀.property)
  let v : NormVec m p → ZMod p := f - u
  have hv_mem : v ∈ AddSubgroup.toZModSubmodule p
      (AddSubgroup.pi (J : Set (NormVec m p)) fun _ ↦ ⊥) := by
    rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_pi]
    intro y hyJ
    have huy : u y = f y := by
      simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨y, hyJ⟩]
      · simp [hδ_self y hyJ]
      · intro z _ hzy
        have hzy' : y ≠ z.val := fun heq ↦ hzy (Subtype.ext heq.symm)
        simp [hδ_other z.val z.property y hyJ hzy']
      · intro hnot
        exact absurd (Finset.mem_attach J ⟨y, hyJ⟩) hnot
    simp [v, huy]
  rw [show f = u + v by simp [v]]
  exact Submodule.add_mem_sup hu_mem hv_mem

private lemma exists_isCompl_coordSubmodule_of_sup_eq_top {X : Type*} [Finite X]
    {p : ℕ} [Fact p.Prime] (U : Submodule (ZMod p) (X → ZMod p)) (J : Finset X)
    (hsup : U ⊔ AddSubgroup.toZModSubmodule p (AddSubgroup.pi (J : Set X) fun _ ↦ ⊥) = ⊤) :
    ∃ J' : Finset X, J ⊆ J' ∧
      IsCompl U (AddSubgroup.toZModSubmodule p (AddSubgroup.pi (J' : Set X) fun _ ↦ ⊥)) := by
  classical
  let instFinX : Fintype X := Fintype.ofFinite X
  let coordSub : Set X → Submodule (ZMod p) (X → ZMod p) :=
    fun S ↦ AddSubgroup.toZModSubmodule p (AddSubgroup.pi Sᶜ fun _ ↦ ⊥)
  let F : Finset (Finset X) :=
    Finset.univ.filter fun I ↦ (I : Set X) ⊆ (J : Set X)ᶜ ∧ U ⊔ coordSub (I : Set X) = ⊤
  have hJc_mem : Jᶜ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.coe_compl]
    · simpa [coordSub, Finset.coe_compl] using hsup
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image F Finset.card ⟨Jᶜ, hJc_mem⟩
  obtain ⟨hI_sub, hI_sup⟩ := (Finset.mem_filter.mp hI_mem).2
  have hdisj : U ⊓ coordSub (I : Set X) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f ⟨hfU, hfI⟩
    dsimp only [coordSub] at hfI
    rw [SetLike.mem_coe, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_pi] at hfI
    by_contra hf0
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf0
    have hx₀_I : x₀ ∈ I := by
      by_contra hx₀_not
      exact hx₀ (hfI x₀ hx₀_not)
    let I' : Finset X := I.erase x₀
    have hI'_sub : (I' : Set X) ⊆ (J : Set X)ᶜ :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset x₀ I)) hI_sub
    have hI'_sup : U ⊔ coordSub (I' : Set X) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hg_sup : g ∈ U ⊔ coordSub (I : Set X) := by
        rw [hI_sup]
        trivial
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hg_sup
      let c : ZMod p := v x₀ * (f x₀)⁻¹
      have hu' : u + c • f ∈ U := U.add_mem hu (U.smul_mem c hfU)
      have hv' : v - c • f ∈ coordSub (I' : Set X) := by
        dsimp only [coordSub] at hv ⊢
        rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_pi]
        intro y hy
        have hy' : y ∉ I' := by simpa using hy
        by_cases hyx₀ : y = x₀
        · subst hyx₀
          simp [c, mul_assoc, inv_mul_cancel₀ hx₀]
        · have hyI : y ∉ I := fun hyI ↦ hy' (Finset.mem_erase.mpr ⟨hyx₀, hyI⟩)
          rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_pi] at hv
          simp [AddSubgroup.mem_bot.mp (hv y hyI), AddSubgroup.mem_bot.mp (hfI y hyI)]
      rw [show u + v = (u + c • f) + (v - c • f) by abel]
      exact Submodule.add_mem_sup hu' hv'
    have hI'_mem : I' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'_sub, hI'_sup⟩
    have hle := hI_min I' hI'_mem
    have hlt : I'.card < I.card := Finset.card_erase_lt_of_mem hx₀_I
    omega
  refine ⟨Iᶜ, fun x hxJ ↦ Finset.mem_compl.mpr fun hxI ↦ ?_, ?_⟩
  · exact (Set.mem_compl_iff _ _).mp (hI_sub hxI) hxJ
  · have hcompl_eq : ((Iᶜ : Finset X) : Set X) = (I : Set X)ᶜ := Finset.coe_compl I
    change IsCompl U
      (AddSubgroup.toZModSubmodule p (AddSubgroup.pi ((Iᶜ : Finset X) : Set X) fun _ ↦ ⊥))
    rw [hcompl_eq]
    exact ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hI_sup⟩

end PolynomialSeparation

/-! ### 3. Lifting to elementary abelian $p$-groups -/

section LiftingToGroup

private lemma zmod_val_zsmul_eq_smul {p : ℕ} [NeZero p] {A : Type*} [AddCommGroup A]
    [Module (ZMod p) A] (c : ZMod p) (a : A) : (c.val : ℤ) • a = c • a := by
  have h1 : (c.val : ℤ) • a = c.val • a := natCast_zsmul a c.val
  have h2 : c.val • a = ((c.val : ℕ) : ZMod p) • a := (Nat.cast_smul_eq_nsmul (ZMod p) c.val a).symm
  rw [h1, h2, ZMod.natCast_zmod_val]

private def liftSubmodule {X A : Type*} {p : ℕ} [AddCommGroup A] [Module (ZMod p) A]
    (U : Submodule (ZMod p) (X → ZMod p)) : Submodule (ZMod p) (X → A) :=
  Submodule.span (ZMod p) { f : X → A | ∃ u ∈ U, ∃ a : A, f = fun x ↦ u x • a }

private lemma liftSubmodule_end_invariant {X A : Type*} {p : ℕ} [AddCommGroup A]
    [Module (ZMod p) A] (U : Submodule (ZMod p) (X → ZMod p))
    (φ : AddMonoid.End A) {r : X → A} (hr : r ∈ liftSubmodule U) :
    (fun x ↦ φ (r x)) ∈ liftSubmodule U := by
  induction hr using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨u, hu, a, rfl⟩
    refine Submodule.subset_span ⟨u, hu, φ a, funext fun x ↦ ?_⟩
    exact ZMod.map_smul (M := A) (M₁ := A) φ (u x) a
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (liftSubmodule U).zero_mem
  | add f g _ _ ihf ihg =>
    simp only [Pi.add_apply, map_add]
    exact (liftSubmodule U).add_mem ihf ihg
  | smul c f _ ihf =>
    simp only [Pi.smul_apply, ZMod.map_smul (M := A) (M₁ := A)]
    exact (liftSubmodule U).smul_mem c ihf

private lemma mem_liftSubmodule_iff_basis {X A : Type*} {p d : ℕ} [AddCommGroup A]
    [Module (ZMod p) A] (U : Submodule (ZMod p) (X → ZMod p))
    (b : Module.Basis (Fin d) (ZMod p) A) (r : X → A) :
    r ∈ liftSubmodule U ↔ ∀ i : Fin d, (fun x ↦ b.equivFun (r x) i) ∈ U := by
  constructor
  · intro hr i
    induction hr using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨u, hu, a, rfl⟩
      have hfun : (fun x ↦ b.equivFun (u x • a) i) = b.equivFun a i • u := by
        ext x
        simp [map_smul, smul_eq_mul, mul_comm]
      rw [hfun]
      exact U.smul_mem (b.equivFun a i) hu
    | zero =>
      simp only [Pi.zero_apply, map_zero]
      exact U.zero_mem
    | add f g _ _ ihf ihg =>
      simp only [Pi.add_apply, map_add]
      exact U.add_mem ihf ihg
    | smul c f _ ihf =>
      simp only [Pi.smul_apply, map_smul, smul_eq_mul]
      exact U.smul_mem c ihf
  · intro hr
    have hsum : r = ∑ i : Fin d, (fun x ↦ b.equivFun (r x) i • b i) := by
      ext x
      simp [Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨_, hr i, b i, rfl⟩

private lemma exists_zero_coord_of_mem_liftSubmodule {m p r d : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (hm : d * r < m) {A : Type*} [AddCommGroup A] [Module (ZMod p) A]
    (b : Module.Basis (Fin d) (ZMod p) A) {f : NormVec m p → A}
    (hf : f ∈ liftSubmodule (LinearMap.range (evalHomogeneousSubmodule m p r))) :
    ∃ x : NormVec m p, f x = 0 := by
  have hmem := (mem_liftSubmodule_iff_basis _ b f).mp hf
  choose Q hQ using fun i : Fin d ↦ hmem i
  let F : Fin d → MvPolynomial (Fin m) (ZMod p) := fun i ↦ (Q i).val
  have hF_hom : ∀ i : Fin d, (F i).IsHomogeneous r := fun i ↦ (Q i).property
  have hF_eval : ∀ (i : Fin d) (x : NormVec m p),
      MvPolynomial.eval x.val (F i) = b.equivFun (f x) i := fun i x ↦ congrFun (hQ i) x
  have hdeg_lt : (∑ i : Fin d, (F i).totalDegree) < Fintype.card (Fin m) := by
    calc (∑ i : Fin d, (F i).totalDegree)
        ≤ ∑ _i : Fin d, r := Finset.sum_le_sum fun i _ ↦ (hF_hom i).totalDegree_le
      _ = d * r := by simp
      _ < Fintype.card (Fin m) := by simpa using hm
  have hdvd :
      p ∣ Fintype.card { v : Fin m → ZMod p // ∀ i : Fin d, MvPolynomial.eval v (F i) = 0 } := by
    convert _root_.char_dvd_card_solutions_of_fintype_sum_lt p hdeg_lt
  have hzero_sol : ∀ i : Fin d, MvPolynomial.eval (0 : Fin m → ZMod p) (F i) = 0 := fun i ↦ by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (hF_hom i).coeff_eq_zero (by simpa using (Nat.ne_of_gt hr).symm)
  have hcard_pos :
      0 < Fintype.card { v : Fin m → ZMod p // ∀ i : Fin d, MvPolynomial.eval v (F i) = 0 } :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hzero_sol⟩⟩
  have hcard_ge :
      2 ≤ Fintype.card { v : Fin m → ZMod p // ∀ i : Fin d, MvPolynomial.eval v (F i) = 0 } :=
    Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_of_dvd hcard_pos hdvd)
  have hnt : Nontrivial { v : Fin m → ZMod p // ∀ i : Fin d, MvPolynomial.eval v (F i) = 0 } :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨v, hv_sol⟩, hv_ne⟩ := exists_ne (⟨0, hzero_sol⟩ :
    { v : Fin m → ZMod p // ∀ i : Fin d, MvPolynomial.eval v (F i) = 0 })
  have hv_ne0 : v ≠ 0 := fun hv0 ↦ hv_ne (Subtype.ext hv0)
  obtain ⟨c, x, _, hcx⟩ := exists_normVec_of_ne_zero hv_ne0
  refine ⟨x, b.equivFun.injective ?_⟩
  ext i
  rw [← hF_eval i x, hcx, (hF_hom i).eval_smul, hv_sol i, mul_zero, map_zero, Pi.zero_apply]

private lemma exists_proj_of_isCompl_coordSubmodule {X A : Type*} [Finite X] [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [AddCommGroup A] [Module (ZMod p) A]
    (U : Submodule (ZMod p) (X → ZMod p)) (J' : Finset X)
    (hCompl : IsCompl U
      (AddSubgroup.toZModSubmodule p (AddSubgroup.pi (J' : Set X) fun _ ↦ ⊥))) :
    IsCompl (liftSubmodule U (A := A)).toAddSubgroup
      (AddSubgroup.pi (J' : Set X) fun _ ↦ ⊥) ∧
      ∃ (π : (X → A) →+ AddSubgroup.pi (J' : Set X) (fun _ ↦ (⊥ : AddSubgroup A)))
        (n : X → X → ℤ),
        π.ker = (liftSubmodule U (A := A)).toAddSubgroup ∧
        (∀ y : AddSubgroup.pi (J' : Set X) (fun _ ↦ (⊥ : AddSubgroup A)), π y = y) ∧
        ∀ (i : X) (a : A) (j : X),
          (π (Pi.single i a) : X → A) j = if j ∈ J' then 0 else n i j • a := by
  let instFinX : Fintype X := Fintype.ofFinite X
  let coordSub : Submodule (ZMod p) (X → ZMod p) :=
    AddSubgroup.toZModSubmodule p (AddSubgroup.pi (J' : Set X) fun _ ↦ ⊥)
  let proj : (X → ZMod p) →ₗ[ZMod p] (X → ZMod p) := coordSub.projection U hCompl.symm
  have hproj_mem : ∀ w : X → ZMod p, proj w ∈ coordSub :=
    fun w ↦ Submodule.projection_apply_mem hCompl.symm w
  have hproj_self : ∀ {w : X → ZMod p}, w ∈ coordSub → proj w = w :=
    fun hw ↦ Submodule.projection_apply_of_mem_left hCompl.symm hw
  have hproj_ker : ∀ w : X → ZMod p, proj w = 0 ↔ w ∈ U :=
    fun w ↦ Submodule.projection_apply_eq_zero_iff hCompl.symm
  have hproj_sub_mem : ∀ w : X → ZMod p, proj w - w ∈ U := fun w ↦ by
    rw [← hproj_ker, map_sub, hproj_self (hproj_mem w), sub_self]
  let n : X → X → ℤ := fun i j ↦ ((proj (Pi.single i (1 : ZMod p)) j).val : ℤ)
  let π : (X → A) →+ AddSubgroup.pi (J' : Set X) (fun _ ↦ (⊥ : AddSubgroup A)) :=
    { toFun := fun f ↦
        ⟨fun j ↦ if j ∈ J' then 0 else ∑ i : X, n i j • f i, fun j hj ↦ by
          dsimp only
          split_ifs with hj'
          · exact AddSubgroup.zero_mem _
          · exact absurd (Finset.mem_coe.mp hj) hj'⟩
      map_zero' := by
        apply Subtype.ext
        ext j
        change (if j ∈ J' then 0 else ∑ i : X, n i j • (0 : X → A) i) = 0
        simp
      map_add' := fun f g ↦ by
        apply Subtype.ext
        ext j
        change (if j ∈ J' then 0 else ∑ i : X, n i j • (f + g) i) =
          (if j ∈ J' then 0 else ∑ i : X, n i j • f i) +
            (if j ∈ J' then 0 else ∑ i : X, n i j • g i)
        split_ifs with hj
        · simp
        · simp [Finset.sum_add_distrib] }
  have hπ_single_eq : ∀ (i : X) (a : A) (j : X),
      (π (Pi.single i a) : X → A) j = proj (Pi.single i (1 : ZMod p)) j • a := by
    intro i a j
    by_cases hj : j ∈ J'
    · have h0 : proj (Pi.single i (1 : ZMod p)) j = 0 := by
        have hp := hproj_mem (Pi.single i (1 : ZMod p))
        rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_pi] at hp
        exact hp j hj
      simp [π, hj, h0]
    · have hsum : (∑ x : X, n x j • Pi.single i a x) = n i j • a := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi
          simp [Pi.single_eq_of_ne hxi]
        · intro hnot
          exact absurd (Finset.mem_univ i) hnot
      simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, ↓reduceIte, hsum]
      exact zmod_val_zsmul_eq_smul (proj (Pi.single i (1 : ZMod p)) j) a
  have hπ_single_sub : ∀ (i : X) (a : A),
      (π (Pi.single i a) : X → A) - Pi.single i a ∈ liftSubmodule U := by
    intro i a
    have heq : (π (Pi.single i a) : X → A) - Pi.single i a =
        fun j ↦ (proj (Pi.single i (1 : ZMod p)) - Pi.single (M := fun _ ↦ ZMod p) i 1) j • a := by
      ext j
      simp only [Pi.sub_apply, hπ_single_eq i a j, sub_smul]
      by_cases hij : j = i
      · subst hij
        simp
      · simp [Pi.single_eq_of_ne hij]
    rw [heq]
    exact Submodule.subset_span ⟨_, hproj_sub_mem _, a, rfl⟩
  have hπ_sub : ∀ f : X → A, (π f : X → A) - f ∈ liftSubmodule U := by
    intro f
    have hf_sum : f = ∑ i : X, Pi.single i (f i) := by
      ext j
      simp [Finset.sum_apply]
    have hdiff : (π f : X → A) - f =
        ∑ i : X, ((π (Pi.single i (f i)) : X → A) - Pi.single i (f i)) := by
      conv_lhs => rw [hf_sum, map_sum]
      simp [Finset.sum_sub_distrib]
    rw [hdiff]
    exact Submodule.sum_mem _ fun i _ ↦ hπ_single_sub i (f i)
  have hR_le_ker : (liftSubmodule U (A := A)).toAddSubgroup ≤ π.ker := by
    intro r hr
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    ext j
    simp only [AddSubgroup.coe_zero, Pi.zero_apply]
    by_cases hj : j ∈ J'
    · simp [π, hj]
    · simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, ↓reduceIte]
      change (∑ i : X, n i j • r i) = 0
      induction hr using Submodule.span_induction with
      | mem f hf =>
        rcases hf with ⟨u, hu, a, rfl⟩
        have h1 : ∀ i : X, n i j • (u i • a) = (u i * proj (Pi.single i (1 : ZMod p)) j) • a := by
          intro i
          rw [zmod_val_zsmul_eq_smul, smul_smul, mul_comm]
        simp_rw [h1, ← Finset.sum_smul]
        have hu_exp : u = ∑ i : X, u i • Pi.single (M := fun _ ↦ ZMod p) i 1 := by
          ext k
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            simp [Pi.single_eq_of_ne hik.symm]
          · intro hnot
            exact absurd (Finset.mem_univ k) hnot
        have hproj_u : proj u j = ∑ i : X, u i * proj (Pi.single i (1 : ZMod p)) j := by
          conv_lhs => rw [hu_exp, map_sum]
          simp [Finset.sum_apply, map_smul, smul_eq_mul]
        rw [← hproj_u, (hproj_ker u).mpr hu, Pi.zero_apply, zero_smul]
      | zero =>
        simp
      | add f g _ _ ihf ihg =>
        simp only [Pi.add_apply, zsmul_add, Finset.sum_add_distrib, ihf, ihg, add_zero]
      | smul c f _ ihf =>
        have hcf : (∑ i : X, n i j • (c • f) i) = c • ∑ i : X, n i j • f i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.smul_apply, zmod_val_zsmul_eq_smul, zmod_val_zsmul_eq_smul, smul_comm]
        rw [hcf, ihf, smul_zero]
  have hker : π.ker = (liftSubmodule U (A := A)).toAddSubgroup := by
    refine le_antisymm ?_ hR_le_ker
    intro f hf
    rw [AddMonoidHom.mem_ker] at hf
    have h0 : (π f : X → A) = 0 := congrArg Subtype.val hf
    have hneg : -f ∈ liftSubmodule U := by
      simpa [h0] using hπ_sub f
    simpa using (liftSubmodule U (A := A)).neg_mem hneg
  have hπ_id : ∀ y : AddSubgroup.pi (J' : Set X) (fun _ ↦ (⊥ : AddSubgroup A)), π y = y := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    change (π (y : X → A) : X → A) = y
    have hy_sum : y = ∑ i ∈ J'ᶜ, Pi.single i (y i) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ J'
      · have hyj : y j = 0 := (AddSubgroup.mem_pi _).mp hy j hj
        rw [hyj]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have hij : i ≠ j := fun heq ↦ (Finset.mem_compl.mp hi) (heq ▸ hj)
        simp [Pi.single_eq_of_ne hij.symm]
      · have hj_compl : j ∈ J'ᶜ := Finset.mem_compl.mpr hj
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij.symm]
        · intro hnot
          exact absurd hj_compl hnot
    conv_lhs => rw [hy_sum, map_sum]
    have hterm : ∀ i ∈ J'ᶜ, (π (Pi.single i (y i)) : X → A) = Pi.single i (y i) := by
      intro i hi
      have hi_mem : Pi.single i (1 : ZMod p) ∈ coordSub := by
        rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.single_mem_pi]
        intro hiJ
        exact absurd hiJ (Finset.mem_compl.mp hi)
      ext j
      rw [hπ_single_eq i (y i) j, hproj_self hi_mem]
      by_cases hij : j = i
      · subst hij
        simp
      · simp [Pi.single_eq_of_ne hij]
    calc (↑(∑ x ∈ J'ᶜ, π (Pi.single x (y x))) : X → A)
        = ∑ x ∈ J'ᶜ, (π (Pi.single x (y x)) : X → A) :=
          map_sum (AddSubgroup.pi (J' : Set X) (fun _ ↦ (⊥ : AddSubgroup A))).subtype _ _
      _ = ∑ x ∈ J'ᶜ, Pi.single x (y x) := Finset.sum_congr rfl hterm
      _ = y := hy_sum.symm
  have hCompl_A : IsCompl (liftSubmodule U (A := A)).toAddSubgroup
      (AddSubgroup.pi (J' : Set X) fun _ ↦ ⊥) := by
    refine ⟨AddSubgroup.disjoint_def.mpr fun {r} hrR hrK ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun f _ ↦ ?_)⟩
    · have h0 : π r = 0 := AddMonoidHom.mem_ker.mp (hker ▸ hrR)
      have hid := hπ_id ⟨r, hrK⟩
      change π r = ⟨r, hrK⟩ at hid
      rw [h0] at hid
      exact congrArg Subtype.val hid.symm
    · have hf1 : f - (π f : X → A) ∈ (liftSubmodule U (A := A)).toAddSubgroup := by
        simpa using (liftSubmodule U (A := A)).neg_mem (hπ_sub f)
      have hf2 : (π f : X → A) ∈ AddSubgroup.pi (J' : Set X) (fun _ ↦ (⊥ : AddSubgroup A)) :=
        (π f).property
      rw [show f = (f - (π f : X → A)) + (π f : X → A) by abel]
      exact AddSubgroup.add_mem_sup hf1 hf2
  refine ⟨hCompl_A, π, n, hker, hπ_id, fun i a j ↦ ?_⟩
  by_cases hj : j ∈ J'
  · have h0 : (π (Pi.single i a) : X → A) j = 0 :=
      (AddSubgroup.mem_pi _).mp (π (Pi.single i a)).property j hj
    simp [hj, h0]
  · have hsum : (∑ i_1 : X, n i_1 j • Pi.single i a i_1) = n i j • a := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [Pi.single_eq_of_ne hxi]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    simp [π, hj, hsum]

end LiftingToGroup

/-! ### 4. Main finite-approximation theorems (additive, module, and multiplicative) -/

namespace AddCommGroup

/-- **Finite-approximation subgroup theorem for elementary abelian $p$-groups (additive form)**:
for every prime $p$, every finite additive abelian group $A$ annihilated by $p$, and every
$k \in \mathbb{N}$, there exist $t \ge k$ and a subgroup $R \le (\mathrm{Fin}\,t \to A)$ that is
diagonally $\mathrm{End}(A)$-invariant, whose elements each vanish in at least one coordinate, and
which complements enlarged coordinate-kernel subgroups over every $J$ of size $\le k$ via an
explicit $\mathbb{Z}$-matrix retraction $\pi$. -/
theorem exists_addSubgroup_approximation_pGroup {p : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (hp : Nat.Prime p) (hA : ∀ a : A, p • a = 0) (k : ℕ) :
    ∃ (t : ℕ), k ≤ t ∧ ∃ (R : AddSubgroup (Fin t → A)),
      (∀ (φ : AddMonoid.End A) {r : Fin t → A}, r ∈ R → (fun i ↦ φ (r i)) ∈ R) ∧
      (∀ r ∈ R, ∃ j : Fin t, r j = 0) ∧
      (∀ J : Finset (Fin t), J.card ≤ k →
        R ⊔ AddSubgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ ∧
        ∃ J' : Finset (Fin t), J ⊆ J' ∧
          IsCompl R (AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥)) ∧
          ∃ (π : (Fin t → A) →+ AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup A)))
            (n : Fin t → Fin t → ℤ),
            π.ker = R ∧
            (∀ y : AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup A)), π y = y) ∧
            (∀ (i : Fin t) (a : A) (j : Fin t),
              (π (Pi.single i a) : Fin t → A) j = if j ∈ J' then 0 else n i j • a)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) A := AddCommGroup.zmodModule hA
  let b₀ := Module.Basis.ofVectorSpace (ZMod p) A
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) A) := Subtype.finite
  let instFinIdx : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) A) :=
    Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex (ZMod p) A)
  let d : ℕ := @Fintype.card _ instFinIdx
  let b : Module.Basis (Fin d) (ZMod p) A :=
    b₀.reindex (@Fintype.equivFin _ instFinIdx)
  let r : ℕ := max 1 k
  have hr_pos : 1 ≤ r := le_max_left 1 k
  have hkr : k ≤ r := le_max_right 1 k
  let m : ℕ := max k (d * r) + 1
  have hkm : k ≤ m := (le_max_left k (d * r)).trans (Nat.le_succ _)
  have hdm : d * r < m := Nat.lt_succ_of_le (le_max_right k (d * r))
  let X := NormVec m p
  let t : ℕ := Fintype.card X
  have hmt : m ≤ t := by
    simpa [t] using Fintype.card_le_of_injective (stdNormVec (m := m) (p := p))
      stdNormVec_injective
  have hkt : k ≤ t := hkm.trans hmt
  let eX : Fin t ≃ X := (Fintype.equivFin X).symm
  let U : Submodule (ZMod p) (X → ZMod p) := LinearMap.range (evalHomogeneousSubmodule m p r)
  let R_X : Submodule (ZMod p) (X → A) := liftSubmodule U
  let ePi : (X → A) ≃+ (Fin t → A) :=
    { toFun := fun f i ↦ f (eX i)
      invFun := fun g x ↦ g (eX.symm x)
      left_inv := fun f ↦ funext fun x ↦ by simp
      right_inv := fun g ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  let eSub : AddSubgroup (X → A) ≃o AddSubgroup (Fin t → A) :=
    { toFun := fun S ↦ S.map ePi.toAddMonoidHom
      invFun := fun T ↦ T.comap ePi.toAddMonoidHom
      left_inv := fun S ↦ AddSubgroup.comap_map_eq_self_of_injective ePi.injective S
      right_inv := fun T ↦ AddSubgroup.map_comap_eq_self_of_surjective ePi.surjective T
      map_rel_iff' := fun {S₁ S₂} ↦
        ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := h (AddSubgroup.mem_map_of_mem ePi.toAddMonoidHom hx)
          exact (ePi.injective hyx) ▸ hy,
        fun h ↦ AddSubgroup.map_mono h⟩ }
  have heSub_mem (S : AddSubgroup (X → A)) (g : Fin t → A) :
      g ∈ eSub S ↔ (fun x ↦ g (eX.symm x)) ∈ S := by
    constructor
    · rintro ⟨f, hf, rfl⟩
      simpa [ePi] using hf
    · intro hg
      exact ⟨fun x ↦ g (eX.symm x), hg, funext fun i ↦ by simp [ePi]⟩
  have heSub_coord (J : Finset (Fin t)) :
      eSub (AddSubgroup.pi ((J.map eX.toEmbedding : Finset X) : Set X) fun _ ↦ ⊥) =
        AddSubgroup.pi (J : Set (Fin t)) fun _ ↦ ⊥ := by
    ext g
    rw [heSub_mem, AddSubgroup.mem_pi, AddSubgroup.mem_pi]
    constructor
    · intro h i hiJ
      simpa using h (eX i) (by simp [hiJ])
    · intro h x hx
      have hxJ : eX.symm x ∈ J := by simpa using hx
      exact h (eX.symm x) hxJ
  let R : AddSubgroup (Fin t → A) := eSub R_X.toAddSubgroup
  refine ⟨t, hkt, R, ?_, ?_, ?_⟩
  · intro φ f hf
    rw [heSub_mem] at hf ⊢
    exact liftSubmodule_end_invariant U φ hf
  · intro f hf
    rw [heSub_mem] at hf
    obtain ⟨x, hx⟩ := exists_zero_coord_of_mem_liftSubmodule hr_pos hdm b hf
    exact ⟨eX.symm x, hx⟩
  · intro J hJ
    let J_X : Finset X := J.map eX.toEmbedding
    have hJ_X : J_X.card ≤ r := by
      simpa [J_X] using hJ.trans hkr
    have hU_sup : U ⊔ AddSubgroup.toZModSubmodule p
        (AddSubgroup.pi (J_X : Set X) fun _ ↦ ⊥) = ⊤ :=
      evalSubmodule_sup_coordSubmodule_eq_top J_X hJ_X
    obtain ⟨J'_X, hJJ'_X, hComplU⟩ := exists_isCompl_coordSubmodule_of_sup_eq_top U J_X hU_sup
    obtain ⟨hCompl_X, π_X, n_X, hker_X, hπ_id_X, hπ_single_X⟩ :=
      exists_proj_of_isCompl_coordSubmodule (A := A) U J'_X hComplU
    let J' : Finset (Fin t) := J'_X.map eX.symm.toEmbedding
    have hJ'_eq : J'_X = J'.map eX.toEmbedding := by
      ext x
      simp [J']
    have hJJ' : J ⊆ J' := by
      intro i hi
      have hmem : eX i ∈ J'_X := hJJ'_X (by simp [J_X, hi])
      simpa [J'] using hmem
    have hCompl : IsCompl R (AddSubgroup.pi (J' : Set (Fin t)) fun _ ↦ ⊥) := by
      have hcoord_eq : eSub (AddSubgroup.pi (J'_X : Set X) fun _ ↦ ⊥) =
          AddSubgroup.pi (J' : Set (Fin t)) fun _ ↦ ⊥ := by
        rw [hJ'_eq]
        exact heSub_coord J'
      rw [← hcoord_eq]
      exact eSub.isCompl_iff.mp hCompl_X
    have hR_sup : R ⊔ AddSubgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ := by
      rw [eq_top_iff, ← hCompl.codisjoint.eq_top]
      exact sup_le_sup_left (fun f hf i hi ↦ hf i (hJJ' hi)) R
    let π : (Fin t → A) →+ AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup A)) :=
      { toFun := fun f ↦
          ⟨fun j ↦ (π_X (fun x ↦ f (eX.symm x)) : X → A) (eX j), fun j hjJ' ↦ by
            have heXj : eX j ∈ J'_X := by simpa [J'] using hjJ'
            exact (AddSubgroup.mem_pi _).mp (π_X _).property (eX j) heXj⟩
        map_zero' := by
          apply Subtype.ext
          ext j
          change (π_X 0 : X → A) (eX j) = 0
          simp
        map_add' := fun f g ↦ by
          apply Subtype.ext
          ext j
          change (π_X ((fun x ↦ f (eX.symm x)) + (fun x ↦ g (eX.symm x))) : X → A) (eX j) =
            (π_X (fun x ↦ f (eX.symm x)) : X → A) (eX j) +
              (π_X (fun x ↦ g (eX.symm x)) : X → A) (eX j)
          rw [map_add]
          rfl }
    let n : Fin t → Fin t → ℤ := fun i j ↦ n_X (eX i) (eX j)
    refine ⟨hR_sup, J', hJJ', hCompl, π, n, ?_, ?_, ?_⟩
    · ext f
      rw [AddMonoidHom.mem_ker, heSub_mem]
      constructor
      · intro hf
        have hf' : π_X (fun x ↦ f (eX.symm x)) = 0 := by
          apply Subtype.ext
          ext x
          have h0 := congrArg (fun z : AddSubgroup.pi (J' : Set (Fin t))
            (fun _ ↦ (⊥ : AddSubgroup A)) ↦ (z : Fin t → A) (eX.symm x)) hf
          simpa [π] using h0
        rw [← hker_X, AddMonoidHom.mem_ker]
        exact hf'
      · intro hf
        rw [← hker_X, AddMonoidHom.mem_ker] at hf
        apply Subtype.ext
        ext j
        simp [π, hf]
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      ext j
      have hy_X : (fun x ↦ y (eX.symm x)) ∈ AddSubgroup.pi (J'_X : Set X) fun _ ↦ ⊥ := by
        rw [AddSubgroup.mem_pi]
        intro x hxJ'_X
        have hxJ' : eX.symm x ∈ J' := by simpa [J'] using hxJ'_X
        exact (AddSubgroup.mem_pi _).mp hy (eX.symm x) hxJ'
      have h_id := congrArg (fun z : AddSubgroup.pi (J'_X : Set X) (fun _ ↦ (⊥ : AddSubgroup A)) ↦
        (z : X → A) (eX j)) (hπ_id_X ⟨fun x ↦ y (eX.symm x), hy_X⟩)
      simpa [π] using h_id
    · intro i a j
      have hsingle : (fun x ↦ (Pi.single i a : Fin t → A) (eX.symm x)) =
          Pi.single (M := fun _ ↦ A) (eX i) a := by
        ext x
        by_cases hxi : x = eX i
        · subst hxi
          simp
        · have hne : eX.symm x ≠ i := fun heq ↦ hxi (by simpa using congrArg eX heq)
          simp [Pi.single_eq_of_ne hxi, Pi.single_eq_of_ne hne]
      simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsingle, hπ_single_X]
      have hiff : eX j ∈ J'_X ↔ j ∈ J' := by simp [J']
      simp [hiff, n]

/-- **Finite-approximation subgroup theorem (`Module (ZMod p) A` form)**: convenience variant
taking `[Module (ZMod p) A]` instead of an explicit `p`-annihilation proof. -/
theorem exists_addSubgroup_approximation_pGroup_of_module {p : ℕ} {A : Type*} [AddCommGroup A]
    [Finite A] (hp : Nat.Prime p) [Module (ZMod p) A] (k : ℕ) :
    ∃ (t : ℕ), k ≤ t ∧ ∃ (R : AddSubgroup (Fin t → A)),
      (∀ (φ : AddMonoid.End A) {r : Fin t → A}, r ∈ R → (fun i ↦ φ (r i)) ∈ R) ∧
      (∀ r ∈ R, ∃ j : Fin t, r j = 0) ∧
      (∀ J : Finset (Fin t), J.card ≤ k →
        R ⊔ AddSubgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ ∧
        ∃ J' : Finset (Fin t), J ⊆ J' ∧
          IsCompl R (AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥)) ∧
          ∃ (π : (Fin t → A) →+ AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup A)))
            (n : Fin t → Fin t → ℤ),
            π.ker = R ∧
            (∀ y : AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup A)), π y = y) ∧
            (∀ (i : Fin t) (a : A) (j : Fin t),
              (π (Pi.single i a) : Fin t → A) j = if j ∈ J' then 0 else n i j • a)) :=
  exists_addSubgroup_approximation_pGroup hp (fun a ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p) p a, ZMod.natCast_self, zero_smul]) k

end AddCommGroup

namespace CommGroup

/-- **Finite-approximation subgroup theorem for elementary abelian $p$-groups (multiplicative
form)**: transported from `AddCommGroup.exists_addSubgroup_approximation_pGroup` via
`Additive C`. -/
theorem exists_subgroup_approximation_pGroup {p : ℕ} {C : Type*} [CommGroup C] [Finite C]
    (hp : Nat.Prime p) (hC : ∀ c : C, c ^ p = 1) (k : ℕ) :
    ∃ (t : ℕ), k ≤ t ∧ ∃ (R : Subgroup (Fin t → C)),
      (∀ (φ : Monoid.End C) {r : Fin t → C}, r ∈ R → (fun i ↦ φ (r i)) ∈ R) ∧
      (∀ r ∈ R, ∃ j : Fin t, r j = 1) ∧
      (∀ J : Finset (Fin t), J.card ≤ k →
        R ⊔ Subgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ ∧
        ∃ J' : Finset (Fin t), J ⊆ J' ∧
          IsCompl R (Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥)) ∧
          ∃ (π : (Fin t → C) →* Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)))
            (n : Fin t → Fin t → ℤ),
            π.ker = R ∧
            (∀ y : Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)), π y = y) ∧
            (∀ (i : Fin t) (c : C) (j : Fin t),
              (π (Pi.mulSingle i c) : Fin t → C) j = if j ∈ J' then 1 else c ^ n i j)) := by
  have hA : ∀ a : Additive C, p • a = 0 := fun a ↦ by
    rw [← ofMul_toMul a, ← ofMul_pow, hC a.toMul, ofMul_one]
  obtain ⟨t, ht, R₀, hEnd₀, hzero₀, happrox₀⟩ :=
    AddCommGroup.exists_addSubgroup_approximation_pGroup hp hA k
  let eFun : (Fin t → Additive C) ≃+ Additive (Fin t → C) :=
    { toFun := fun f ↦ Additive.ofMul fun i ↦ (f i).toMul
      invFun := fun g i ↦ Additive.ofMul (g.toMul i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eSub : AddSubgroup (Fin t → Additive C) ≃o Subgroup (Fin t → C) :=
    { toFun := fun S ↦ (S.map eFun.toAddMonoidHom).toSubgroup'
      invFun := fun T ↦ (AddSubgroup.toSubgroup'.symm T).comap eFun.toAddMonoidHom
      left_inv := fun S ↦ by
        simp only [OrderIso.symm_apply_apply]
        exact AddSubgroup.comap_map_eq_self_of_injective eFun.injective S
      right_inv := fun T ↦ by
        apply AddSubgroup.toSubgroup'.symm.injective
        simp only [OrderIso.symm_apply_apply]
        exact AddSubgroup.map_comap_eq_self_of_surjective eFun.surjective _
      map_rel_iff' := fun {S₁ S₂} ↦ by
        simp only [AddSubgroup.toSubgroup']
        change (S₁.map eFun.toAddMonoidHom) ≤ (S₂.map eFun.toAddMonoidHom) ↔ S₁ ≤ S₂
        exact AddSubgroup.map_le_map_iff_of_injective eFun.injective }
  have heSub_mem (S : AddSubgroup (Fin t → Additive C)) (f : Fin t → C) :
      f ∈ eSub S ↔ (fun i ↦ Additive.ofMul (f i)) ∈ S := by
    change Additive.ofMul f ∈ S.map eFun.toAddMonoidHom ↔ _
    constructor
    · rintro ⟨g, hg, hgf⟩
      have hgf' : g = fun i ↦ Additive.ofMul (f i) := eFun.injective hgf
      exact hgf' ▸ hg
    · intro hf
      exact ⟨fun i ↦ Additive.ofMul (f i), hf, rfl⟩
  have heSub_coord (S : Set (Fin t)) :
      eSub (AddSubgroup.pi S fun _ ↦ ⊥) = Subgroup.pi S fun _ ↦ ⊥ := by
    ext f
    rw [heSub_mem, AddSubgroup.mem_pi, Subgroup.mem_pi]
    simp [ofMul_eq_zero]
  let R : Subgroup (Fin t → C) := eSub R₀
  refine ⟨t, ht, R, ?_, ?_, ?_⟩
  · intro φ r hr
    rw [heSub_mem] at hr ⊢
    exact hEnd₀ φ.toAdditive hr
  · intro r hr
    rw [heSub_mem] at hr
    obtain ⟨j, hj⟩ := hzero₀ _ hr
    exact ⟨j, by simpa using hj⟩
  · intro J hJ
    obtain ⟨hsup₀, J', hJJ', hCompl₀, π₀, n, hker₀, hπ_id₀, hπ_single₀⟩ := happrox₀ J hJ
    have hsup : R ⊔ Subgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ := by
      rw [← heSub_coord, ← eSub.map_sup, hsup₀, map_top]
    have hCompl : IsCompl R (Subgroup.pi (J' : Set (Fin t)) fun _ ↦ ⊥) := by
      rw [← heSub_coord]
      exact eSub.isCompl_iff.mp hCompl₀
    let π : (Fin t → C) →* Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)) :=
      { toFun := fun f ↦
          ⟨fun j ↦ ((π₀ (fun i ↦ Additive.ofMul (f i)) : Fin t → Additive C) j).toMul,
            fun j hj ↦ by
              have h0 := (AddSubgroup.mem_pi _).mp
                (π₀ (fun i ↦ Additive.ofMul (f i))).property j hj
              dsimp only
              rw [AddSubgroup.mem_bot.mp h0, toMul_zero]
              exact Subgroup.one_mem _⟩
        map_one' := by
          apply Subtype.ext
          ext j
          change ((π₀ 0 : Fin t → Additive C) j).toMul = 1
          simp
        map_mul' := fun f g ↦ by
          apply Subtype.ext
          ext j
          change ((π₀ ((fun i ↦ Additive.ofMul (f i)) + (fun i ↦ Additive.ofMul (g i))) :
              Fin t → Additive C) j).toMul =
            ((π₀ (fun i ↦ Additive.ofMul (f i)) : Fin t → Additive C) j).toMul *
              ((π₀ (fun i ↦ Additive.ofMul (g i)) : Fin t → Additive C) j).toMul
          rw [map_add]
          rfl }
    refine ⟨hsup, J', hJJ', hCompl, π, n, ?_, ?_, ?_⟩
    · ext f
      rw [MonoidHom.mem_ker, heSub_mem]
      constructor
      · intro hf
        have hf₀ : π₀ (fun i ↦ Additive.ofMul (f i)) = 0 := by
          apply Subtype.ext
          ext j
          have h0 := congrArg (fun z : Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)) ↦
            (z : Fin t → C) j) hf
          simpa [π] using h0
        rw [← hker₀, AddMonoidHom.mem_ker]
        exact hf₀
      · intro hf
        rw [← hker₀, AddMonoidHom.mem_ker] at hf
        apply Subtype.ext
        ext j
        simp [π, hf]
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      ext j
      have hy₀ : (fun i ↦ Additive.ofMul (y i)) ∈
          AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup (Additive C))) := by
        rw [AddSubgroup.mem_pi]
        intro i hi
        rw [Subgroup.mem_bot.mp ((Subgroup.mem_pi _).mp hy i hi), ofMul_one]
        exact AddSubgroup.zero_mem _
      have hid := congrArg (fun z : AddSubgroup.pi (J' : Set (Fin t))
          (fun _ ↦ (⊥ : AddSubgroup (Additive C))) ↦
        (z : Fin t → Additive C) j) (hπ_id₀ ⟨fun i ↦ Additive.ofMul (y i), hy₀⟩)
      simpa [π] using congrArg Additive.toMul hid
    · intro i c j
      have hsingle : (fun k ↦ Additive.ofMul ((Pi.mulSingle i c : Fin t → C) k)) =
          Pi.single (M := fun _ ↦ Additive C) i (Additive.ofMul c) := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp
        · simp [hk]
      simp only [π, MonoidHom.coe_mk, OneHom.coe_mk, hsingle, hπ_single₀]
      split_ifs with hj
      · simp
      · simp

/-- Explicit coordinatewise evaluation formulas for the retraction `π` from
`CommGroup.exists_subgroup_approximation_pGroup` on general tuples `f : Fin t → C` and constant
diagonal tuples `fun _ ↦ c`. -/
@[to_additive exists_addSubgroup_approximation_pGroup_apply_eval
/-- Explicit coordinatewise evaluation formulas for the retraction `π` from
`AddCommGroup.exists_addSubgroup_approximation_pGroup` on general tuples `f : Fin t → A` and
constant diagonal tuples `fun _ ↦ a`. -/]
theorem exists_subgroup_approximation_pGroup_apply_eval {t : ℕ} {C : Type*} [CommGroup C]
    {J' : Finset (Fin t)}
    (π : (Fin t → C) →* Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)))
    (n : Fin t → Fin t → ℤ)
    (hπ : ∀ (i : Fin t) (c : C) (j : Fin t),
      (π (Pi.mulSingle i c) : Fin t → C) j = if j ∈ J' then 1 else c ^ n i j) :
    (∀ (f : Fin t → C) (j : Fin t),
      (π f : Fin t → C) j = if j ∈ J' then 1 else ∏ i : Fin t, f i ^ n i j) ∧
    (∀ (c : C) (j : Fin t),
      (π (fun _ ↦ c) : Fin t → C) j = if j ∈ J' then 1 else c ^ (∑ i : Fin t, n i j)) ∧
    (∀ c : C,
      (π (fun _ ↦ c) : Fin t → C) =
        ∏ j ∈ J'ᶜ, Pi.mulSingle j (c ^ (∑ i : Fin t, n i j))) := by
  have hprod_single : ∀ f : Fin t → C, f = ∏ i : Fin t, Pi.mulSingle i (f i) := fun f ↦ by
    ext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.mulSingle_eq_of_ne hij.symm]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have heval : ∀ (f : Fin t → C) (j : Fin t),
      (π f : Fin t → C) j = if j ∈ J' then 1 else ∏ i : Fin t, f i ^ n i j := by
    intro f j
    conv_lhs => rw [hprod_single f, map_prod]
    have hcoe : (↑(∏ i : Fin t, π (Pi.mulSingle i (f i))) : Fin t → C) =
        ∏ i : Fin t, (π (Pi.mulSingle i (f i)) : Fin t → C) :=
      map_prod (Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C))).subtype _ _
    rw [hcoe, Finset.prod_apply]
    simp_rw [hπ]
    split_ifs with hj
    · simp
    · rfl
  have hprod_zpow : ∀ (s : Finset (Fin t)) (g : Fin t → ℤ) (c : C),
      ∏ i ∈ s, c ^ g i = c ^ (∑ i ∈ s, g i) := fun s g c ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
  have hconst : ∀ (c : C) (j : Fin t),
      (π (fun _ ↦ c) : Fin t → C) j = if j ∈ J' then 1 else c ^ (∑ i : Fin t, n i j) := by
    intro c j
    rw [heval (fun _ ↦ c) j, hprod_zpow]
  refine ⟨heval, hconst, fun c ↦ ?_⟩
  ext j
  rw [hconst c j, Finset.prod_apply]
  by_cases hj : j ∈ J'
  · simp only [hj, ↓reduceIte]
    refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
    have hij : j ≠ i := fun heq ↦ (Finset.mem_compl.mp hi) (heq ▸ hj)
    simp [Pi.mulSingle_eq_of_ne hij]
  · have hj_compl : j ∈ J'ᶜ := Finset.mem_compl.mpr hj
    simp only [hj, ↓reduceIte]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.mulSingle_eq_of_ne hij.symm]
    · intro hnot
      exact absurd hj_compl hnot

end CommGroup

/-! ### 5. Concrete `[Nontrivial]` non-vacuity witnesses on `ZMod 2 × ZMod 2` -/

namespace AddCommGroup

/-- **Concrete nontrivial additive witness**: on the rank-$2$ elementary abelian $2$-group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, `Nontrivial` holds and
`AddCommGroup.exists_addSubgroup_approximation_pGroup` produces a coordinate-approximation subgroup
for $p = 2$ and $k = 1$. -/
theorem exists_addSubgroup_approximation_zmod_two_prod :
    Nontrivial (ZMod 2 × ZMod 2) ∧
      ∃ (t : ℕ), 1 ≤ t ∧ ∃ (R : AddSubgroup (Fin t → ZMod 2 × ZMod 2)),
        (∀ (φ : AddMonoid.End (ZMod 2 × ZMod 2)) {r : Fin t → ZMod 2 × ZMod 2},
          r ∈ R → (fun i ↦ φ (r i)) ∈ R) ∧
        (∀ r ∈ R, ∃ j : Fin t, r j = 0) ∧
        (∀ J : Finset (Fin t), J.card ≤ 1 →
          R ⊔ AddSubgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ ∧
          ∃ J' : Finset (Fin t), J ⊆ J' ∧
            IsCompl R (AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥)) ∧
            ∃ (π : (Fin t → ZMod 2 × ZMod 2) →+
                AddSubgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : AddSubgroup (ZMod 2 × ZMod 2))))
              (n : Fin t → Fin t → ℤ),
              π.ker = R ∧
              (∀ y : AddSubgroup.pi (J' : Set (Fin t))
                (fun _ ↦ (⊥ : AddSubgroup (ZMod 2 × ZMod 2))), π y = y) ∧
              (∀ (i : Fin t) (a : ZMod 2 × ZMod 2) (j : Fin t),
                (π (Pi.single i a) : Fin t → ZMod 2 × ZMod 2) j =
                  if j ∈ J' then 0 else n i j • a)) := by
  refine ⟨inferInstance, exists_addSubgroup_approximation_pGroup Nat.prime_two (fun a ↦ ?_) 1⟩
  ext
  · change (2 : ℕ) • a.1 = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change (2 : ℕ) • a.2 = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end AddCommGroup

namespace CommGroup

/-- **Concrete nontrivial multiplicative witness**: on `Multiplicative (ZMod 2 × ZMod 2)`,
`Nontrivial` holds and `CommGroup.exists_subgroup_approximation_pGroup` (together with
`CommGroup.exists_subgroup_approximation_pGroup_apply_eval`) applies at $p = 2$ and $k = 1$. -/
theorem exists_subgroup_approximation_multiplicative_zmod_two_prod :
    Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ∃ (t : ℕ), 1 ≤ t ∧ ∃ (R : Subgroup (Fin t → Multiplicative (ZMod 2 × ZMod 2))),
        (∀ (φ : Monoid.End (Multiplicative (ZMod 2 × ZMod 2)))
            {r : Fin t → Multiplicative (ZMod 2 × ZMod 2)},
          r ∈ R → (fun i ↦ φ (r i)) ∈ R) ∧
        (∀ r ∈ R, ∃ j : Fin t, r j = 1) ∧
        (∀ J : Finset (Fin t), J.card ≤ 1 →
          R ⊔ Subgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ ∧
          ∃ J' : Finset (Fin t), J ⊆ J' ∧
            IsCompl R (Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥)) ∧
            ∃ (π : (Fin t → Multiplicative (ZMod 2 × ZMod 2)) →*
                Subgroup.pi (J' : Set (Fin t))
                  (fun _ ↦ (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))))
              (n : Fin t → Fin t → ℤ),
              π.ker = R ∧
              (∀ y : Subgroup.pi (J' : Set (Fin t))
                (fun _ ↦ (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))), π y = y) ∧
              (∀ (i : Fin t) (c : Multiplicative (ZMod 2 × ZMod 2)) (j : Fin t),
                (π (Pi.mulSingle i c) : Fin t → Multiplicative (ZMod 2 × ZMod 2)) j =
                  if j ∈ J' then 1 else c ^ n i j) ∧
              (∀ c : Multiplicative (ZMod 2 × ZMod 2),
                (π (fun _ ↦ c) : Fin t → Multiplicative (ZMod 2 × ZMod 2)) =
                  ∏ j ∈ J'ᶜ, Pi.mulSingle j (c ^ (∑ i : Fin t, n i j)))) := by
  have hC : ∀ c : Multiplicative (ZMod 2 × ZMod 2), c ^ 2 = 1 := fun c ↦ by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one]
    ext
    · change (2 : ℕ) • c.toAdd.1 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change (2 : ℕ) • c.toAdd.2 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨t, ht, R, hEnd, hzero, happrox⟩ :=
    exists_subgroup_approximation_pGroup Nat.prime_two hC 1
  refine ⟨inferInstance, t, ht, R, hEnd, hzero, fun J hJ ↦ ?_⟩
  obtain ⟨hsup, J', hJJ', hCompl, π, n, hker, hπ_id, hπ_single⟩ := happrox J hJ
  obtain ⟨_, _, hconst⟩ := exists_subgroup_approximation_pGroup_apply_eval π n hπ_single
  exact ⟨hsup, J', hJJ', hCompl, π, n, hker, hπ_id, hπ_single, hconst⟩

end CommGroup

end
