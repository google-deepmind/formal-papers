module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Quasirandom Groups

This module defines Gowers' notion of a $d$-quasirandom group: a group `G` in which every
non-trivial finite-dimensional complex representation has dimension at least `d`.

We develop the basic API for `Group.IsQuasirandom` together with the canonical $\ell^2(G)$
zero-sum subspace and convolution mixing infrastructure:
* universe-polymorphic dimension bounds `Group.IsQuasirandom.le_finrank` and characterization
  `Group.isQuasirandom_iff_forall_finrank` over arbitrary finite-dimensional complex vector spaces;
* monotonicity in `d`, universal $0$- and $1$-quasirandomness, trivial-group quasirandomness,
  and invariance under group isomorphisms (`MulEquiv.isQuasirandom_iff`);
* for finite groups, equivalence with lower bounds on all non-trivial irreducible representations
  (`Group.isQuasirandom_iff_forall_isIrreducible`) and on all non-trivial unitary irreducible
  models (`Group.isQuasirandom_iff_forall_irrepModel`), proved via orthogonal irreducible
  decomposition;
* positive and negative criteria for $2$-quasirandomness: every non-abelian simple group is
  $2$-quasirandom (`Group.isQuasirandom_two_of_isSimpleGroup`), whereas any group admitting a
  non-trivial multiplicative homomorphism to `ℂˣ` (such as `Equiv.Perm (Fin 3)` via `sign`) is not
  $2$-quasirandom;
* the zero-sum hyperplane `PaperLib.Group.zeroSumSubspace` and left-convolution operator
  `PaperLib.Group.leftConv` on `EuclideanSpace ℂ G`, Gowers's spectral convolution estimate
  `PaperLib.Group.mul_norm_leftConv_sq_le`, and the Babai–Nikolov–Pyber bipartite mixing inequality
  `PaperLib.Group.sq_card_mul_mem_sub_le` under standard Lean axioms.

## Main declarations

* `Group.IsQuasirandom`: $d$-quasirandomness predicate on a group `G`.
* `Group.isQuasirandom_def`: definitional equivalence.
* `Group.IsQuasirandom.le_finrank`, `Group.isQuasirandom_iff_forall_finrank`: universe-polymorphic
  dimension lower bounds.
* `Group.isQuasirandom_iff_forall_isIrreducible`, `Group.isQuasirandom_iff_forall_irrepModel`,
  `Group.IsQuasirandom.le_dim_irrepModel`: irreducible and unitary-model characterizations for
  finite groups.
* `Group.isQuasirandom_two_of_isSimpleGroup`, `Group.not_isQuasirandom_two_perm_fin_three`:
  non-abelian simple groups are $2$-quasirandom while `Equiv.Perm (Fin 3)` is not.
* `PaperLib.Group.zeroSumSubspace`, `PaperLib.Group.leftConv`: the zero-sum hyperplane in
  `EuclideanSpace ℂ G` and left-convolution operator `(T_X f) g = ∑ x ∈ X, f (x⁻¹ * g)`.
* `PaperLib.Group.mul_norm_leftConv_sq_le`: Gowers's spectral convolution bound on the zero-sum
  subspace.
* `PaperLib.Group.sq_card_mul_mem_sub_le`: the Babai–Nikolov–Pyber bipartite mixing inequality.

## References

* W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17 (2008), 363–387,
  doi:10.1017/S0963548307008826.
* L. Babai, N. Nikolov, and L. Pyber, *Product growth and mixing in finite groups*,
  Proc. 19th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA, 2008), 248–257.
* T. Tao, *Expansion in Finite Simple Groups of Lie Type*, Graduate Studies in Mathematics 164,
  AMS, 2015, doi:10.1090/gsm/164.
* Harm Derksen, Emanuele Viola, *Quasirandom groups enjoy interleaved mixing*, arXiv:2206.10603
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace Group

/-- A group `G` is **`d`-quasirandom** (Gowers, 2008) if every non-trivial finite-dimensional
complex representation of `G` has dimension at least `d`. -/
def IsQuasirandom (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ¬ ρ.IsTrivial → d ≤ n

section Basic

variable {G : Type*} [Group G]

/-- Definitional unfolding of `Group.IsQuasirandom`. -/
lemma isQuasirandom_def {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ¬ ρ.IsTrivial → d ≤ n :=
  Iff.rfl

private def conjRep {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    Representation ℂ G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by
    ext w
    simp
  map_mul' g h := by
    ext w
    simp

private lemma conjRep_isTrivial_iff {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    (conjRep e ρ).IsTrivial ↔ ρ.IsTrivial := by
  constructor <;> intro h
  · refine ⟨fun g ↦ ?_⟩
    ext v
    have hv := LinearMap.congr_fun (h.out g) (e v)
    simp only [conjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap,
      Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.id_coe, id_eq] at hv
    exact e.injective hv
  · refine ⟨fun g ↦ ?_⟩
    ext w
    simp [conjRep, h.out g]

private lemma conjRep_isIrreducible_iff {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    (conjRep e ρ).IsIrreducible ↔ ρ.IsIrreducible := by
  constructor <;> intro h
  · exact Representation.isIrreducible_of_linearEquiv e.symm
      (fun g w ↦ by simp [conjRep]) h
  · exact Representation.isIrreducible_of_linearEquiv e
      (fun g v ↦ by simp [conjRep]) h

/-- If `G` is `d`-quasirandom, then every non-trivial finite-dimensional complex representation
of `G` in any universe has dimension at least `d`. -/
theorem IsQuasirandom.le_finrank {d : ℕ} (h : IsQuasirandom G d)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (hρ : ¬ ρ.IsTrivial) :
    d ≤ Module.finrank ℂ V := by
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun
  have htriv : ¬ (conjRep e ρ).IsTrivial := by
    rwa [conjRep_isTrivial_iff]
  exact h (Module.finrank ℂ V) (conjRep e ρ) htriv

/-- `Group.IsQuasirandom G d` is equivalent to every non-trivial finite-dimensional complex
representation on a space in any fixed universe `v` having dimension at least `d`. -/
theorem isQuasirandom_iff_forall_finrank {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ¬ ρ.IsTrivial → d ≤ Module.finrank ℂ V := by
  constructor
  · intro h V _ _ _ ρ hρ
    exact h.le_finrank hρ
  · intro h n ρ hρ
    let e : (Fin n → ℂ) ≃ₗ[ℂ] ULift.{_, 0} (Fin n → ℂ) :=
      { toFun := ULift.up
        invFun := ULift.down
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have htriv : ¬ (conjRep e ρ).IsTrivial := by
      rwa [conjRep_isTrivial_iff]
    have hle := h (ULift (Fin n → ℂ)) (conjRep e ρ) htriv
    simpa [e.symm.finrank_eq] using hle

/-- Every group is `0`-quasirandom. -/
theorem isQuasirandom_zero : IsQuasirandom G 0 :=
  fun _ _ _ ↦ Nat.zero_le _

/-- Every group is `1`-quasirandom, since a non-trivial representation has a nonzero carrier. -/
theorem isQuasirandom_one : IsQuasirandom G 1 := by
  intro n ρ hρ
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  apply hρ
  exact ⟨fun g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩

/-- Monotonicity of quasirandomness in the dimension parameter `d`. -/
theorem IsQuasirandom.mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : IsQuasirandom G d₂) :
    IsQuasirandom G d₁ :=
  fun n ρ hρ ↦ hle.trans (h n ρ hρ)

/-- Every subsingleton (trivial) group is `d`-quasirandom for all `d`. -/
theorem isQuasirandom_of_subsingleton [Subsingleton G] (d : ℕ) : IsQuasirandom G d := by
  intro n ρ hρ
  exfalso
  apply hρ
  refine ⟨fun g ↦ ?_⟩
  rw [Subsingleton.elim g 1, map_one]
  rfl

end Basic

end Group

namespace MulEquiv

/-- Quasirandomness is invariant under group isomorphism. -/
theorem isQuasirandom_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {d : ℕ} :
    Group.IsQuasirandom G d ↔ Group.IsQuasirandom H d := by
  constructor
  · intro hG n ρ hρ
    refine hG n (ρ.comp e.toMonoidHom) fun htriv ↦ hρ ⟨fun h ↦ ?_⟩
    have := htriv.out (e.symm h)
    simpa using this
  · intro hH n ρ hρ
    refine hH n (ρ.comp e.symm.toMonoidHom) fun htriv ↦ hρ ⟨fun g ↦ ?_⟩
    have := htriv.out (e g)
    simpa using this

end MulEquiv

namespace Group

section Finite

variable {G : Type*} [Group G] [Finite G]

private noncomputable def toContRepEuclidean {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) :
    ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n)) :=
  let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearEquiv
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (conjRep e ρ g).toContinuousLinearMap
      map_one' := by
        ext x i
        simp
      map_mul' := fun g h ↦ by
        ext x i
        simp }

omit [Finite G] in
private lemma toContRepEuclidean_not_isTrivial {n : ℕ} {ρ : Representation ℂ G (Fin n → ℂ)}
    (hρ : ¬ ρ.IsTrivial) : ¬ (toContRepEuclidean ρ).toRepresentation.IsTrivial := by
  let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearEquiv
  intro htriv
  apply hρ
  refine ⟨fun g ↦ LinearMap.ext fun x ↦ ?_⟩
  have hg := LinearMap.congr_fun (htriv.out g) (e x)
  have h1 : (toContRepEuclidean ρ) g (e x) = e (ρ g x) := by
    change e (ρ g (e.symm (e x))) = e (ρ g x)
    rw [e.symm_apply_apply]
  change (toContRepEuclidean ρ) g (e x) = e x at hg
  rw [h1] at hg
  exact e.injective hg

omit [Finite G] in
private lemma exists_nontrivial_subrep_of_isInternal
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ¬ ρ.IsTrivial) {m : ℕ} {U : Fin m → Subrepresentation ρ}
    (hint : DirectSum.IsInternal (fun i ↦ (U i).toSubmodule)) :
    ∃ i : Fin m, ¬ (U i).toRepresentation.IsTrivial := by
  by_contra hall
  push Not at hall
  apply hρ
  refine ⟨fun g ↦ ?_⟩
  ext v
  have hmem : v ∈ ⨆ i, (U i).toSubmodule := by
    rw [hint.submodule_iSup_eq_top]
    trivial
  induction hmem using Submodule.iSup_induction' with
  | mem i x hx =>
    have htriv := (hall i).out g
    exact Subrepresentation.toRepresentation_apply_coe.mp (LinearMap.congr_fun htriv ⟨x, hx⟩)
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]

/-- A finite group `G` is `d`-quasirandom if and only if every non-trivial irreducible
finite-dimensional complex representation of `G` has dimension at least `d`. -/
theorem isQuasirandom_iff_forall_isIrreducible {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
        ρ.IsIrreducible → ¬ ρ.IsTrivial → d ≤ n := by
  classical
  constructor
  · intro h n ρ _ hρ
    exact h n ρ hρ
  · intro hirr n ρ hρ
    let π := toContRepEuclidean ρ
    obtain ⟨e, m, U, _, hUirr, -, hint, -⟩ :=
      _root_.ContRepresentation.exists_orthogonal_irreducible_decomposition_of_finite π
    obtain ⟨i, hi⟩ := exists_nontrivial_subrep_of_isInternal
      (toContRepEuclidean_not_isTrivial hρ) hint
    set k := Module.finrank ℂ (U i).toSubmodule
    let b := Module.finBasis ℂ (U i).toSubmodule
    let σ : Representation ℂ G (Fin k → ℂ) := conjRep b.equivFun (U i).toRepresentation
    have hσ_irr : σ.IsIrreducible :=
      (conjRep_isIrreducible_iff b.equivFun (U i).toRepresentation).mpr (hUirr i)
    have hσ_triv : ¬ σ.IsTrivial := by
      rwa [conjRep_isTrivial_iff]
    have hdk : d ≤ k := hirr k σ hσ_irr hσ_triv
    have hkn : k ≤ n := by
      simpa [k] using Submodule.finrank_le (U i).toSubmodule
    exact hdk.trans hkn

private noncomputable def modelOfUnitSubrep [TopologicalSpace G] [DiscreteTopology G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hunit : ContRepresentation.IsUnitary π)
    (W : Subrepresentation π.toRepresentation) (hWirr : W.toRepresentation.IsIrreducible) :
    TauCeti.IrrepModel ℂ G := by
  let _ : CompleteSpace W.toSubmodule := FiniteDimensional.completeSpace ℂ W.toSubmodule
  let b := stdOrthonormalBasis ℂ W.toSubmodule
  let e : W.toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W.toSubmodule)) :=
    b.equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℂ W.toSubmodule)) ℂ) (Equiv.refl _)
  let hW : ∀ g, ∀ v ∈ W.toSubmodule, π g v ∈ W.toSubmodule :=
    fun g _ hv ↦ W.apply_mem_toSubmodule g hv
  let πW := ContRepresentation.subrepresentation π W.toSubmodule hW
  let π' := ContinuousLinearEquiv.congr e.toContinuousLinearEquiv πW
  refine
    { dim := Module.finrank ℂ W.toSubmodule
      rep := π'
      continuous_rep := continuous_of_discreteTopology
      isUnitary := (hunit.subrepresentation hW).congr e
      isIrreducible := ?_ }
  refine ContinuousLinearEquiv.isIrreducible_congr e.toContinuousLinearEquiv ?_
  rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
  exact hWirr

/-- A finite group `G` (equipped with the discrete topology) is `d`-quasirandom if and only if
every non-trivial unitary irreducible model `m : TauCeti.IrrepModel ℂ G` has `d ≤ m.dim`. -/
theorem isQuasirandom_iff_forall_irrepModel [TopologicalSpace G] [DiscreteTopology G] {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ m : TauCeti.IrrepModel ℂ G, ¬ m.rep.toRepresentation.IsTrivial → d ≤ m.dim := by
  classical
  constructor
  · intro h m hm
    have hle := h.le_finrank hm
    simpa [finrank_euclideanSpace_fin] using hle
  · intro hmod n ρ hρ
    let π := toContRepEuclidean ρ
    obtain ⟨e, m, U, he_unit, hUirr, -, hint, -⟩ :=
      _root_.ContRepresentation.exists_orthogonal_irreducible_decomposition_of_finite π
    obtain ⟨i, hi⟩ := exists_nontrivial_subrep_of_isInternal
      (toContRepEuclidean_not_isTrivial hρ) hint
    let π₁ := ContinuousLinearEquiv.congr e π
    let W₁ : Subrepresentation π₁.toRepresentation :=
      { toSubmodule := (U i).toSubmodule.map e.toLinearMap
        apply_mem_toSubmodule := by
          rintro g _ ⟨v, hv, rfl⟩
          refine ⟨π g v, (U i).apply_mem_toSubmodule g hv, ?_⟩
          change e (π g v) = π₁ g (e v)
          simp [π₁] }
    let eW : (U i).toSubmodule ≃ₗ[ℂ] W₁.toSubmodule :=
      e.toLinearEquiv.submoduleMap (U i).toSubmodule
    have hW₁_irr : W₁.toRepresentation.IsIrreducible := by
      refine Representation.isIrreducible_of_linearEquiv eW
        (fun g ⟨v, hv⟩ ↦ Subtype.ext ?_) (hUirr i)
      change e (π g v) = (π₁ g) (e v)
      simp [π₁]
    have hW₁_triv : ¬ W₁.toRepresentation.IsTrivial := by
      intro htriv
      apply hi
      refine ⟨fun g ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
      have hgv := Subtype.ext_iff.mp (LinearMap.congr_fun (htriv.out g) ⟨e v, ⟨v, hv, rfl⟩⟩)
      change (π₁ g) (e v) = e v at hgv
      rw [ContinuousLinearEquiv.congr_apply, e.symm_apply_apply] at hgv
      exact e.injective hgv
    let M := modelOfUnitSubrep he_unit W₁ hW₁_irr
    have hM_triv : ¬ M.rep.toRepresentation.IsTrivial := by
      intro htriv
      apply hW₁_triv
      refine ⟨fun g ↦ LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
      let b := stdOrthonormalBasis ℂ W₁.toSubmodule
      let eiso :=
        b.equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℂ W₁.toSubmodule)) ℂ) (Equiv.refl _)
      have hgm := LinearMap.congr_fun (htriv.out g) (eiso ⟨w, hw⟩)
      have hact : M.rep g (eiso ⟨w, hw⟩) = eiso ((W₁.toRepresentation g) ⟨w, hw⟩) := by
        change ContinuousLinearEquiv.congr eiso.toContinuousLinearEquiv
          (ContRepresentation.subrepresentation π₁ W₁.toSubmodule _) g
          (eiso.toContinuousLinearEquiv ⟨w, hw⟩) = _
        rw [ContinuousLinearEquiv.congr_apply, ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg eiso (Subtype.ext (ContRepresentation.coe_subrepresentation_apply g ⟨w, hw⟩))
      change M.rep g (eiso ⟨w, hw⟩) = eiso ⟨w, hw⟩ at hgm
      rw [hact] at hgm
      exact Subtype.ext_iff.mp (eiso.injective hgm)
    have hdM : d ≤ M.dim := hmod M hM_triv
    have hdim : M.dim ≤ n := by
      change Module.finrank ℂ W₁.toSubmodule ≤ n
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le W₁.toSubmodule
    exact hdM.trans hdim

/-- On a `d`-quasirandom finite discrete group, every non-trivial `IrrepModel ℂ G` has
dimension at least `d`. -/
theorem IsQuasirandom.le_dim_irrepModel [TopologicalSpace G] [DiscreteTopology G] {d : ℕ}
    (h : IsQuasirandom G d) {m : TauCeti.IrrepModel ℂ G}
    (hm : ¬ m.rep.toRepresentation.IsTrivial) : d ≤ m.dim :=
  isQuasirandom_iff_forall_irrepModel.mp h m hm

end Finite

section TwoQuasirandom

/-- Every non-abelian simple group is `2`-quasirandom: any `1`-dimensional representation has
commutative image, hence is either trivial or faithful (making the group abelian). -/
theorem isQuasirandom_two_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G]
    (hnc : ∃ x y : G, x * y ≠ y * x) : IsQuasirandom G 2 := by
  intro n ρ hρ
  by_contra hn
  have hnle : n ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnle with rfl | rfl
  · exact hρ ⟨fun g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
  · let χ : G →* ℂˣ :=
      { toFun := fun g ↦
          { val := ρ g (fun _ ↦ 1) 0
            inv := ρ g⁻¹ (fun _ ↦ 1) 0
            val_inv := by
              have h1 : ρ g (ρ g⁻¹ (fun _ ↦ 1)) = fun _ ↦ 1 := by simp
              have h2 : ρ g⁻¹ (fun _ ↦ 1) = (ρ g⁻¹ (fun _ ↦ 1) 0) • (fun _ ↦ 1) := by
                ext i; fin_cases i; simp
              have h3 := congrFun h1 0
              rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at h3
              exact h3
            inv_val := by
              have h1 : ρ g⁻¹ (ρ g (fun _ ↦ 1)) = fun _ ↦ 1 := by simp
              have h2 : ρ g (fun _ ↦ 1) = (ρ g (fun _ ↦ 1) 0) • (fun _ ↦ 1) := by
                ext i; fin_cases i; simp
              have h3 := congrFun h1 0
              rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at h3
              exact h3 }
        map_one' := Units.ext (by simp)
        map_mul' := fun g h ↦ Units.ext (by
          have hh : ρ h (fun _ ↦ 1) = (ρ h (fun _ ↦ 1) 0) • (fun _ ↦ 1) := by
            ext i; fin_cases i; simp
          change ρ (g * h) (fun _ ↦ 1) 0 = ρ g (fun _ ↦ 1) 0 * ρ h (fun _ ↦ 1) 0
          rw [map_mul, mul_apply_eq_comp, hh, map_smul]
          simp [Pi.smul_apply, smul_eq_mul, mul_comm]) }
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker with hbot | htop
    · obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      apply χ.ker_eq_bot_iff.mp hbot
      rw [map_mul, map_mul, mul_comm]
    · apply hρ
      refine ⟨fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
      fin_cases i
      have hx : x = (x 0) • (fun _ : Fin 1 ↦ (1 : ℂ)) := by
        ext j; fin_cases j; simp
      have hg : g ∈ χ.ker := htop ▸ Subgroup.mem_top g
      have hχg : (χ g : ℂ) = 1 := congrArg Units.val (χ.mem_ker.mp hg)
      conv_lhs => rw [hx, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul, LinearMap.id_coe, id_eq]
      change x 0 * (χ g : ℂ) = x 0
      rw [hχg, mul_one]

/-- Any group admitting a non-trivial multiplicative homomorphism to `ℂˣ` has a non-trivial
`1`-dimensional representation, hence is not `2`-quasirandom. -/
theorem not_isQuasirandom_two_of_exists_mulHom_units {G : Type*} [Group G]
    (h : ∃ φ : G →* ℂˣ, φ ≠ 1) : ¬ IsQuasirandom G 2 := by
  obtain ⟨φ, hφ⟩ := h
  intro hq
  let ρ : Representation ℂ G (Fin 1 → ℂ) :=
    { toFun := fun g ↦ (φ g : ℂ) • LinearMap.id
      map_one' := LinearMap.ext fun x ↦ by simp
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ by
        rw [mul_apply_eq_comp]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_mul, Units.val_mul, smul_smul] }
  have htriv : ¬ ρ.IsTrivial := by
    intro ht
    apply hφ
    ext g
    have hg := congrFun (LinearMap.congr_fun (ht.out g) (fun _ ↦ 1)) 0
    simpa [ρ] using hg
  have h2 := hq 1 ρ htriv
  omega

/-- The symmetric group `Equiv.Perm (Fin 3)` is not `2`-quasirandom, witnessed by its sign
character. -/
theorem not_isQuasirandom_two_perm_fin_three : ¬ IsQuasirandom (Equiv.Perm (Fin 3)) 2 := by
  apply not_isQuasirandom_two_of_exists_mulHom_units
  refine ⟨{ toFun := fun σ ↦ Units.mk0 ((Equiv.Perm.sign σ : ℤ) : ℂ) (by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
            map_one' := Units.ext (by simp)
            map_mul' := fun σ τ ↦ Units.ext (by simp) }, ?_⟩
  intro h1
  have hswap := congrArg Units.val (DFunLike.congr_fun h1 (Equiv.swap (0 : Fin 3) 1))
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hswap
  norm_num at hswap

end TwoQuasirandom

end Group

namespace PaperLib.Group

section ConvolutionMixing

open scoped ComplexConjugate

/-- The zero-sum `ℂ`-subspace `{f : EuclideanSpace ℂ G | ∑ g : G, f g = 0}` inside
`EuclideanSpace ℂ G`. -/
noncomputable def zeroSumSubspace (G : Type*) [Fintype G] :
    Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f : EuclideanSpace ℂ G | ∑ g : G, f g = 0}
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    simp [Finset.sum_add_distrib, hu, hv]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    simp [← Finset.mul_sum, hu]

/-- Definitional unfolding of `PaperLib.Group.zeroSumSubspace`. -/
theorem zeroSumSubspace_def (G : Type*) [Fintype G] :
    (zeroSumSubspace G : Set (EuclideanSpace ℂ G)) =
      {f : EuclideanSpace ℂ G | ∑ g : G, f g = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroSumSubspace_iff {G : Type*} [Fintype G] {f : EuclideanSpace ℂ G} :
    f ∈ zeroSumSubspace G ↔ ∑ g : G, f g = 0 := by
  rfl

/-- The left-convolution linear operator `T_X : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G`
associated to a finite subset `X : Finset G`, given by `(leftConv X f) g = ∑ x ∈ X, f (x⁻¹ * g)`. -/
noncomputable def leftConv {G : Type*} [Group G] (X : Finset G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun g ↦ ∑ x ∈ X, f (x⁻¹ * g)
  map_add' u v := by ext g; simp [Finset.sum_add_distrib]
  map_smul' c u := by ext g; simp [Finset.mul_sum]

/-- Definitional unfolding of `PaperLib.Group.leftConv`. -/
theorem leftConv_def {G : Type*} [Group G] (X : Finset G)
    (f : EuclideanSpace ℂ G) :
    leftConv X f = WithLp.toLp 2 fun g ↦ ∑ x ∈ X, f (x⁻¹ * g) := by
  rfl

@[simp, grind =]
theorem leftConv_apply {G : Type*} [Group G] (X : Finset G)
    (f : EuclideanSpace ℂ G) (g : G) :
    leftConv X f g = ∑ x ∈ X, f (x⁻¹ * g) := by
  rfl

/-- Left convolution `PaperLib.Group.leftConv X` preserves `PaperLib.Group.zeroSumSubspace G`. -/
theorem leftConv_mem_zeroSumSubspace {G : Type*} [Group G] [Fintype G]
    (X : Finset G) {f : EuclideanSpace ℂ G} (hf : f ∈ zeroSumSubspace G) :
    leftConv X f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace_iff] at hf ⊢
  calc ∑ g : G, leftConv X f g
      = ∑ x ∈ X, ∑ g : G, f (x⁻¹ * g) := Finset.sum_comm
    _ = ∑ x ∈ X, ∑ g : G, f g :=
        Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ ↦ rfl
    _ = 0 := by simp [hf]

private noncomputable def rightRegFull {G : Type*} [Group G] (h : G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun g ↦ f (g * h)
  map_add' u v := by ext g; simp
  map_smul' c u := by ext g; simp

private lemma rightRegFull_mem_zeroSumSubspace {G : Type*} [Group G] [Fintype G]
    (h : G) {f : EuclideanSpace ℂ G} (hf : f ∈ zeroSumSubspace G) :
    rightRegFull h f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace_iff] at hf ⊢
  exact (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl).trans hf

private noncomputable def rightRegZeroSum (G : Type*) [Group G] [Fintype G] :
    Representation ℂ G (zeroSumSubspace G) where
  toFun h := (rightRegFull h).restrict fun _ hf ↦ rightRegFull_mem_zeroSumSubspace h hf
  map_one' := by ext ⟨f, hf⟩ g; simp [rightRegFull]
  map_mul' h₁ h₂ := by ext ⟨f, hf⟩ g; simp [rightRegFull, mul_assoc]

private lemma inner_rightRegZeroSum_eq {G : Type*} [Group G] [Fintype G]
    (h : G) (u v : zeroSumSubspace G) :
    inner ℂ (rightRegZeroSum G h u) (rightRegZeroSum G h v) = inner ℂ u v :=
  Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl

private lemma rightRegZeroSum_fixed_eq_zero {G : Type*} [Group G] [Fintype G]
    {u : zeroSumSubspace G} (hfix : ∀ h : G, rightRegZeroSum G h u = u) :
    u = 0 := by
  have hconst : ∀ h : G, u.val h = u.val 1 := fun h ↦ by
    have h1 := congrArg (fun w : zeroSumSubspace G ↦ w.val 1) (hfix h)
    change u.val (1 * h) = u.val 1 at h1
    rwa [one_mul] at h1
  have hu0 : (Fintype.card G : ℂ) * u.val 1 = 0 := by
    calc (Fintype.card G : ℂ) * u.val 1
        = ∑ _g : G, u.val 1 := by simp
      _ = ∑ g : G, u.val g := Finset.sum_congr rfl fun g _ ↦ (hconst g).symm
      _ = 0 := u.property
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h1_zero : u.val 1 = 0 := (mul_eq_zero.mp hu0).resolve_left hcard_ne
  ext g
  exact (hconst g).trans h1_zero

private lemma sum_norm_sq_leftConv_orthonormal_le {G : Type*} [Group G] [Fintype G]
    {n : ℕ} {v : Fin n → EuclideanSpace ℂ G} (hv : Orthonormal ℂ v) (X : Finset G) :
    ∑ i : Fin n, ‖leftConv X (v i)‖ ^ 2 ≤ (Fintype.card G : ℝ) * X.card := by
  classical
  have hbessel_at : ∀ g : G, ∑ i : Fin n, ‖leftConv X (v i) g‖ ^ 2 ≤ (X.card : ℝ) := by
    intro g
    let e_g : G ≃ G :=
      { toFun := fun x ↦ x⁻¹ * g
        invFun := fun y ↦ g * y⁻¹
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp }
    let w_g : EuclideanSpace ℂ G :=
      WithLp.toLp 2 fun y : G ↦ if g * y⁻¹ ∈ X then (1 : ℂ) else 0
    have hinner_eq : ∀ i : Fin n, ‖leftConv X (v i) g‖ = ‖inner ℂ (v i) w_g‖ := by
      intro i
      have hval : inner ℂ (v i) w_g = conj (leftConv X (v i) g) := by
        rw [PiLp.inner_apply]
        calc ∑ y : G, inner ℂ (v i y) (w_g y)
            = ∑ x : G, inner ℂ (v i (e_g x)) (w_g (e_g x)) :=
                (Fintype.sum_equiv e_g _ _ fun _ ↦ rfl).symm
          _ = ∑ x : G, conj (v i (x⁻¹ * g)) * (if x ∈ X then (1 : ℂ) else 0) :=
                Finset.sum_congr rfl fun x _ ↦ by simp [w_g, e_g, mul_comm]
          _ = ∑ x ∈ X, conj (v i (x⁻¹ * g)) := by simp
          _ = conj (leftConv X (v i) g) := by simp [leftConv_apply, map_sum]
      rw [hval, RCLike.norm_conj]
    have hwg_norm : ‖w_g‖ ^ 2 = (X.card : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ y : G, ‖w_g y‖ ^ 2
          = ∑ x : G, ‖w_g (e_g x)‖ ^ 2 := (Fintype.sum_equiv e_g _ _ fun _ ↦ rfl).symm
        _ = ∑ x : G, (if x ∈ X then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ X <;> simp [w_g, e_g, hx]
        _ = (X.card : ℝ) := by simp
    calc ∑ i : Fin n, ‖leftConv X (v i) g‖ ^ 2
        = ∑ i : Fin n, ‖inner ℂ (v i) w_g‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hinner_eq i]
      _ ≤ ‖w_g‖ ^ 2 := hv.sum_inner_products_le w_g
      _ = (X.card : ℝ) := hwg_norm
  calc ∑ i : Fin n, ‖leftConv X (v i)‖ ^ 2
      = ∑ i : Fin n, ∑ g : G, ‖leftConv X (v i) g‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
    _ = ∑ g : G, ∑ i : Fin n, ‖leftConv X (v i) g‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _g : G, (X.card : ℝ) := Finset.sum_le_sum fun g _ ↦ hbessel_at g
    _ = (Fintype.card G : ℝ) * X.card := by simp

/-- **Gowers's spectral convolution bound on the zero-sum subspace.** If a finite group `G`
satisfies `Group.IsQuasirandom G d`, then for any subset `X : Finset G` and any zero-sum vector
`u ∈ PaperLib.Group.zeroSumSubspace G`,
`(d : ℝ) * ‖leftConv X u‖ ^ 2 ≤ Fintype.card G * X.card * ‖u‖ ^ 2`. -/
theorem mul_norm_leftConv_sq_le {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : _root_.Group.IsQuasirandom G d) (X : Finset G) {u : EuclideanSpace ℂ G}
    (hu : u ∈ zeroSumSubspace G) :
    (d : ℝ) * ‖leftConv X u‖ ^ 2 ≤ (Fintype.card G : ℝ) * X.card * ‖u‖ ^ 2 := by
  classical
  let V₀ := zeroSumSubspace G
  let u₀ : V₀ := ⟨u, hu⟩
  by_cases hsub : Subsingleton V₀
  · have hu_eq : u = 0 := congrArg Subtype.val (Subsingleton.elim u₀ 0)
    simp [hu_eq]
  · have : Nontrivial V₀ := not_subsingleton_iff_nontrivial.mp hsub
    let T_X : V₀ →ₗ[ℂ] V₀ := (leftConv X).restrict fun _ hf ↦ leftConv_mem_zeroSumSubspace X hf
    let M : V₀ →ₗ[ℂ] V₀ := LinearMap.adjoint T_X ∘ₗ T_X
    have hM_symm : M.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T_X
    have hM_inner : ∀ w : V₀, inner ℂ w (M w) = ((‖T_X w‖ : ℂ) ^ 2) := fun w ↦
      (LinearMap.adjoint_inner_right T_X w (T_X w)).trans (inner_self_eq_norm_sq_to_K (T_X w))
    have hM_nonneg : ∀ w : V₀, 0 ≤ RCLike.re (inner ℂ w (M w)) := fun w ↦ by
      rw [hM_inner w]; norm_cast; exact sq_nonneg _
    let R := rightRegZeroSum G
    have hTR_comm : ∀ (h : G) (w : V₀), T_X (R h w) = R h (T_X w) := fun h w ↦ by
      ext g
      change ∑ x ∈ X, w.val ((x⁻¹ * g) * h) = ∑ x ∈ X, w.val (x⁻¹ * (g * h))
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc]
    have hR_inv_apply : ∀ (k : G) (y : V₀), R k⁻¹ (R k y) = y := fun k y ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hR_apply_inv : ∀ (k : G) (y : V₀), R k (R k⁻¹ y) = y := fun k y ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have hAdjR_comm : ∀ (h : G) (w : V₀),
        LinearMap.adjoint T_X (R h w) = R h (LinearMap.adjoint T_X w) := by
      intro h w
      refine ext_inner_left ℂ fun z ↦ ?_
      have hunit1 : inner ℂ (T_X z) (R h w) = inner ℂ (R h⁻¹ (T_X z)) w := by
        rw [← inner_rightRegZeroSum_eq h⁻¹ (T_X z) (R h w), hR_inv_apply]
      have hunit2 : inner ℂ (R h⁻¹ z) (LinearMap.adjoint T_X w) =
          inner ℂ z (R h (LinearMap.adjoint T_X w)) := by
        rw [← inner_rightRegZeroSum_eq h (R h⁻¹ z) (LinearMap.adjoint T_X w), hR_apply_inv]
      rw [LinearMap.adjoint_inner_right, hunit1, ← hTR_comm h⁻¹ z,
        ← LinearMap.adjoint_inner_right, hunit2]
    have hMR_comm : ∀ (h : G) (w : V₀), M (R h w) = R h (M w) := fun h w ↦ by
      change LinearMap.adjoint T_X (T_X (R h w)) = R h (LinearMap.adjoint T_X (T_X w))
      rw [hTR_comm, hAdjR_comm]
    let n : ℕ := Module.finrank ℂ V₀
    have hn_pos : 0 < n := Module.finrank_pos
    have hn : Module.finrank ℂ V₀ = n := rfl
    let i₀ : Fin n := ⟨0, hn_pos⟩
    let μ : Fin n → ℝ := hM_symm.eigenvalues hn
    let μ_max : ℝ := μ i₀
    let E_max : Submodule ℂ V₀ := Module.End.eigenspace M (μ_max : ℂ)
    have hE_inv : ∀ (h : G), ∀ w ∈ E_max, R h w ∈ E_max := fun h w hw ↦ by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      rw [hMR_comm, hw, map_smul]
    let R_max : Representation ℂ G E_max :=
      { toFun := fun h ↦ (R h).restrict (hE_inv h)
        map_one' := by ext w; simp
        map_mul' := fun h₁ h₂ ↦ by ext w; simp }
    have hE_ne_bot : E_max ≠ ⊥ :=
      Module.End.hasEigenvalue_iff.mp (hM_symm.hasEigenvalue_eigenvalues hn i₀)
    obtain ⟨w₀, hw₀E, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_ne_bot
    have hR_max_nt : ¬ R_max.IsTrivial := by
      intro htriv
      exact hw₀_ne (rightRegZeroSum_fixed_eq_zero fun h ↦
        congrArg Subtype.val (LinearMap.congr_fun (htriv.out h) ⟨w₀, hw₀E⟩))
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (μ i : ℂ) = (μ_max : ℂ)
    have hd_le_S : d ≤ S.card :=
      (hM_symm.card_filter_eigenvalues_eq hn (μ_max : ℂ)).symm ▸ hd.le_finrank hR_max_nt
    have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i ↦
      eigenvalue_nonneg_of_nonneg (hM_symm.hasEigenvalue_eigenvalues hn i) hM_nonneg
    have hμ_max_nonneg : 0 ≤ μ_max := hμ_nonneg i₀
    let b : OrthonormalBasis (Fin n) ℂ V₀ := hM_symm.eigenvectorBasis hn
    have hμ_eq_norm_sq : ∀ i : Fin n, μ i = ‖leftConv X (b i).val‖ ^ 2 := by
      intro i
      have h1 : inner ℂ (b i) (M (b i)) = (μ i : ℂ) := by
        rw [hM_symm.apply_eigenvectorBasis hn i, inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.1 i]
        norm_num
        rfl
      have h2 : inner ℂ (b i) (M (b i)) = ((‖leftConv X (b i).val‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm_coe : ‖T_X (b i)‖ = ‖leftConv X (b i).val‖ := Submodule.norm_coe (T_X (b i))
        rw [hM_inner (b i), hnorm_coe]
        norm_cast
      exact Complex.ofReal_injective (h1.symm.trans h2)
    have hd_μ_max_le : (d : ℝ) * μ_max ≤ (Fintype.card G : ℝ) * X.card := by
      calc (d : ℝ) * μ_max
          ≤ (S.card : ℝ) * μ_max := by gcongr
        _ = ∑ _i ∈ S, μ_max := by simp
        _ = ∑ i ∈ S, μ i := Finset.sum_congr rfl fun i hi ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Complex.ofReal_injective hi.symm
        _ ≤ ∑ i : Fin n, μ i := Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
        _ = ∑ i : Fin n, ‖leftConv X (b i).val‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ hμ_eq_norm_sq i
        _ ≤ (Fintype.card G : ℝ) * X.card :=
            sum_norm_sq_leftConv_orthonormal_le (b.orthonormal.comp_linearIsometry V₀.subtypeₗᵢ) X
    let c : EuclideanSpace ℂ (Fin n) := b.repr u₀
    have hTu_norm_sq : ‖T_X u₀‖ ^ 2 ≤ μ_max * ‖u₀‖ ^ 2 := by
      have hre : ‖T_X u₀‖ ^ 2 = RCLike.re (inner ℂ u₀ (M u₀)) := by rw [hM_inner u₀]; norm_cast
      have hrepr : inner ℂ u₀ (M u₀) = inner ℂ (b.repr u₀) (b.repr (M u₀)) :=
        (b.repr.inner_map_map u₀ (M u₀)).symm
      have hexpand : RCLike.re (inner ℂ (b.repr u₀) (b.repr (M u₀))) =
          ∑ i : Fin n, μ i * ‖c i‖ ^ 2 := by
        rw [PiLp.inner_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM_symm.eigenvectorBasis_apply_self_apply hn u₀ i]
        have hstep : RCLike.re (inner ℂ (c.ofLp i) ((μ i : ℂ) • c.ofLp i)) =
            μ i * ‖c.ofLp i‖ ^ 2 := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
            RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]; rfl
        exact hstep
      have hu_norm_sq : ‖u₀‖ ^ 2 = ∑ i : Fin n, ‖c i‖ ^ 2 := by
        rw [← b.repr.norm_map u₀, PiLp.norm_sq_eq_of_L2]
      rw [hre, hrepr, hexpand, hu_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_max : μ i ≤ μ_max := hM_symm.eigenvalues_antitone hn (Fin.le_def.mpr (Nat.zero_le _))
      gcongr
    have hnorm_Tu : ‖leftConv X u‖ = ‖T_X u₀‖ := Submodule.norm_coe (T_X u₀)
    calc (d : ℝ) * ‖leftConv X u‖ ^ 2
        = (d : ℝ) * ‖T_X u₀‖ ^ 2 := by rw [hnorm_Tu]
      _ ≤ (d : ℝ) * (μ_max * ‖u₀‖ ^ 2) := by gcongr
      _ = ((d : ℝ) * μ_max) * ‖u‖ ^ 2 := by rw [Submodule.norm_coe u₀]; ring
      _ ≤ ((Fintype.card G : ℝ) * X.card) * ‖u‖ ^ 2 := by gcongr

/-- **Babai–Nikolov–Pyber mixing inequality.** If a finite group `G` satisfies
`Group.IsQuasirandom G d`, then for any subsets `X Y Z : Finset G`, the deviation of the number of
pairs `(x, y) ∈ X ×ˢ Y` with `x * y ∈ Z` from `(X.card * Y.card * Z.card) / Fintype.card G`
satisfies
`((card {(x, y) ∈ X ×ˢ Y | x * y ∈ Z} - X.card * Y.card * Z.card / |G|) ^ 2) * d ≤
  |G| * X.card * Y.card * Z.card`. -/
theorem sq_card_mul_mem_sub_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : _root_.Group.IsQuasirandom G d) (X Y Z : Finset G) :
    ((((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card : ℝ) -
      (X.card * Y.card * Z.card : ℝ) / Fintype.card G) ^ 2 * d ≤
      (Fintype.card G : ℝ) * X.card * Y.card * Z.card := by
  let ind : Finset G → EuclideanSpace ℂ G :=
    fun S ↦ WithLp.toLp 2 fun g ↦ if g ∈ S then (1 : ℂ) else 0
  let oneG : EuclideanSpace ℂ G := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hcardG_ne_C : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let bal : Finset G → EuclideanSpace ℂ G :=
    fun S ↦ ind S - ((S.card : ℂ) / Fintype.card G) • oneG
  have hinner_oneG : ∀ w : EuclideanSpace ℂ G,
      w ∈ zeroSumSubspace G → inner ℂ w oneG = 0 := by
    intro w hw
    rw [mem_zeroSumSubspace_iff] at hw
    rw [PiLp.inner_apply]
    have hsum : (∑ g : G, inner ℂ (w g) (oneG g)) = conj (∑ g : G, w g) := by
      simp [oneG, map_sum]
    rw [hsum, hw, map_zero]
  have hbal_mem : ∀ S : Finset G, bal S ∈ zeroSumSubspace G := by
    intro S
    rw [mem_zeroSumSubspace_iff]
    change ∑ g : G, (ind S g - ((S.card : ℂ) / Fintype.card G) * oneG g) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ g : G, ind S g = (S.card : ℂ) := by simp [ind]
    have hs2 : ∑ g : G, oneG g = (Fintype.card G : ℂ) := by simp [oneG]
    rw [hs1, hs2, div_mul_cancel₀ _ hcardG_ne_C, sub_self]
  have hbal_norm_le : ∀ S : Finset G, ‖bal S‖ ^ 2 ≤ (S.card : ℝ) := by
    intro S
    let cS : ℂ := (S.card : ℂ) / Fintype.card G
    have hdecomp : ind S = bal S + cS • oneG := (sub_add_cancel _ _).symm
    have horth : inner ℂ (bal S) (cS • oneG) = 0 := by
      rw [inner_smul_right, hinner_oneG (bal S) (hbal_mem S), mul_zero]
    have hpyth : ‖ind S‖ ^ 2 = ‖bal S‖ ^ 2 + ‖cS • oneG‖ ^ 2 := by
      rw [hdecomp, @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    have hind_sq : ‖ind S‖ ^ 2 = (S.card : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ g : G, ‖ind S g‖ ^ 2 = if g ∈ S then (1 : ℝ) else 0 := fun g ↦ by
        by_cases hg : g ∈ S <;> simp [ind, hg]
      simp [hterm]
    linarith [sq_nonneg ‖cS • oneG‖]
  let u := bal Y
  let v := bal Z
  have hu_mem : u ∈ zeroSumSubspace G := hbal_mem Y
  have hu_norm_le : ‖u‖ ^ 2 ≤ (Y.card : ℝ) := hbal_norm_le Y
  have hv_norm_le : ‖v‖ ^ 2 ≤ (Z.card : ℝ) := hbal_norm_le Z
  have hTu_mem : leftConv X u ∈ zeroSumSubspace G := leftConv_mem_zeroSumSubspace X hu_mem
  have hinner_one_Z : inner ℂ (leftConv X oneG) (ind Z) = (X.card : ℂ) * Z.card := by
    have hconv_one : leftConv X oneG = (X.card : ℂ) • oneG := by ext g; simp [leftConv_apply, oneG]
    rw [hconv_one, inner_smul_left, PiLp.inner_apply]
    simp [oneG, ind]
  have hcard_bij : ((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card =
      ((X ×ˢ Z).filter (fun p ↦ p.1⁻¹ * p.2 ∈ Y)).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.1 * p.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1, hp.2⟩, by simp [hp.1.2]⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, hm⟩
      exact Prod.ext rfl (mul_left_cancel hm)
    · rintro ⟨x, g⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(x, x⁻¹ * g), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.1, hp.2⟩, by simpa using hp.1.2⟩
  have hinner_Y_Z : inner ℂ (leftConv X (ind Y)) (ind Z) =
      (((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card : ℂ) := by
    rw [PiLp.inner_apply, hcard_bij]
    have h1 : (∑ g : G, inner ℂ (leftConv X (ind Y) g) (ind Z g)) =
        ∑ g ∈ Z, ∑ x ∈ X, (if x⁻¹ * g ∈ Y then (1 : ℂ) else 0) := by
      calc ∑ g : G, inner ℂ (leftConv X (ind Y) g) (ind Z g)
          = ∑ g : G, conj (leftConv X (ind Y) g) * (if g ∈ Z then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun g _ ↦ by simp [ind, mul_comm]
        _ = ∑ g ∈ Z, conj (leftConv X (ind Y) g) := by simp
        _ = ∑ g ∈ Z, ∑ x ∈ X, (if x⁻¹ * g ∈ Y then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun g _ ↦ by
                rw [leftConv_apply, map_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                by_cases hxy : x⁻¹ * g ∈ Y <;> simp [ind, hxy]
    rw [h1, Finset.sum_comm, Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> rfl
  let Δ : ℝ := (((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card : ℝ) -
    (X.card * Y.card * Z.card : ℝ) / Fintype.card G
  have hinner_uv : inner ℂ (leftConv X u) v = (Δ : ℂ) := by
    have h1 : inner ℂ (leftConv X u) v = inner ℂ (leftConv X u) (ind Z) := by
      simp only [v, bal, inner_sub_right, inner_smul_right, hinner_oneG _ hTu_mem, mul_zero,
        sub_zero]
    rw [h1]
    simp only [u, bal, map_sub, map_smul, inner_sub_left, inner_smul_left, hinner_Y_Z,
      hinner_one_Z]
    dsimp [Δ]
    push_cast
    rw [map_div₀, Complex.conj_natCast, Complex.conj_natCast]
    ring
  have hcs_sq : Δ ^ 2 ≤ ‖leftConv X u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hcs : |Δ| ≤ ‖leftConv X u‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real Δ, ← hinner_uv]
      exact norm_inner_le_norm (leftConv X u) v
    rw [← sq_abs Δ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg Δ) hcs 2
  have hspec := mul_norm_leftConv_sq_le hd X hu_mem
  calc Δ ^ 2 * (d : ℝ)
      ≤ (‖leftConv X u‖ ^ 2 * ‖v‖ ^ 2) * (d : ℝ) := by gcongr
    _ = ((d : ℝ) * ‖leftConv X u‖ ^ 2) * ‖v‖ ^ 2 := by ring
    _ ≤ ((Fintype.card G : ℝ) * X.card * ‖u‖ ^ 2) * ‖v‖ ^ 2 := by gcongr
    _ ≤ ((Fintype.card G : ℝ) * X.card * Y.card) * Z.card := by gcongr
    _ = (Fintype.card G : ℝ) * X.card * Y.card * Z.card := by ring

end ConvolutionMixing

end PaperLib.Group

