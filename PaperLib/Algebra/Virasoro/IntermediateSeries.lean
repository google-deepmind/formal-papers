module

public import PaperLib.Algebra.Virasoro.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Intermediate Series Modules of the Virasoro Lie Algebra

Weight-space splitting lemma for invariant subspaces over any field, intermediate series modules
`V_{α, β}` over `LieAlgebra.Virasoro K`, Kac--Raina classification over a characteristic-zero
field `K`, and canonical irreducible subquotients `V'_{α, β}` with shift and duality isomorphisms.

## Main declarations

* `Submodule.mem_of_sum_mem_eigenspace_of_invariant`, `Submodule.inf_iSup_eigenspace`,
  `Submodule.mem_of_finsupp_sum_mem_eigenspace_of_invariant`,
  `Submodule.eq_iSup_inf_eigenspace_of_iSup_eigenspace_eq_top`: weight-space splitting.
* `LieAlgebra.Virasoro.IntermediateSeries`, `IntermediateSeries.ofFinsupp`, `IntermediateSeries.v`,
  `IntermediateSeries.basis`, `IntermediateSeries.instLieRingModule`,
  `IntermediateSeries.instLieModule`, `IntermediateSeries.lie_d_v`, `IntermediateSeries.lie_c`,
  `IntermediateSeries.lie_d_zero_v`, `IntermediateSeries.eigenspace_d_zero`,
  `IntermediateSeries.eigenspace_d_zero_of_notMem`,
  `IntermediateSeries.iSup_eigenspace_d_zero_eq_top`, `IntermediateSeries.v_mem_of_mem_support`,
  `IntermediateSeries.mem_iff_support_subset`, `IntermediateSeries.toSubmodule_eq_span_v`,
  `IntermediateSeries.submoduleOfSupport`: `V_{α, β}`, weights, and support characterization.
* `IntermediateSeries.shiftEquiv`, `IntermediateSeries.isIrreducible_iff`,
  `IntermediateSeries.zeroLine`, `IntermediateSeries.eq_zeroLine_of_ne_bot_of_ne_top`,
  `IntermediateSeries.isIrreducible_quotient_zeroLine`, `IntermediateSeries.codimOneSubmodule`,
  `IntermediateSeries.eq_codimOneSubmodule_of_ne_bot_of_ne_top`,
  `IntermediateSeries.isIrreducible_codimOneSubmodule`: Kac--Raina classification.
* `IntermediateSeries.topSubmodule`, `IntermediateSeries.botSubmodule`,
  `IntermediateSeries.dualityHom`, `LieAlgebra.Virasoro.IrreducibleIntermediate`,
  `IrreducibleIntermediate.v`, `IrreducibleIntermediate.basis`, `IrreducibleIntermediate.lie_c`,
  `IrreducibleIntermediate.lie_d_v`, `IrreducibleIntermediate.lie_d_v_of_ne_one`,
  `IrreducibleIntermediate.lie_d_zero_v`, `IrreducibleIntermediate.eigenspace_d_zero`,
  `IrreducibleIntermediate.isIrreducible`, `IrreducibleIntermediate.equivIntermediateSeries`,
  `IrreducibleIntermediate.equivQuotientZeroLine`, `IrreducibleIntermediate.equivCodimOneSubmodule`,
  `IrreducibleIntermediate.shiftEquiv`, `IrreducibleIntermediate.zeroEquivOne`: `V'_{α, β}`.

## References

* Priyanshu Chakraborty, Punita Batra, *A class of irreducible modules for loop-Virasoro
  algebras*, arXiv:2112.13525 (2021) (source licensed under CC0 1.0).
-/

public section

/-! ### 1. General Weight-Space Splitting Lemma -/

namespace Submodule
/-- If `N` is an `f`-invariant submodule of a `K`-vector space `M`, then whenever a finite sum of
eigenvectors of `f` with pairwise distinct eigenvalues lies in `N`, each summand lies in `N`. -/
theorem mem_of_sum_mem_eigenspace_of_invariant {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] {f : Module.End K M} {N : Submodule K M} (hN : ∀ x ∈ N, f x ∈ N)
    {s : Finset ι} {μ : ι → K} (hμ : Set.InjOn μ s) {v : ι → M}
    (hv : ∀ i ∈ s, v i ∈ f.eigenspace (μ i)) (hsum : ∑ i ∈ s, v i ∈ N) : ∀ i ∈ s, v i ∈ N := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => intro i hi; simp at hi
  | @insert a s has ih =>
    have hdiff : ∑ i ∈ s, (μ i - μ a) • v i ∈ N := by
      have heq : f (∑ i ∈ insert a s, v i) - μ a • ∑ i ∈ insert a s, v i =
          ∑ i ∈ s, (μ i - μ a) • v i := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert has,
          Module.End.mem_eigenspace_iff.mp (hv a (Finset.mem_insert_self a s)), sub_self, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Module.End.mem_eigenspace_iff.mp (hv i (Finset.mem_insert_of_mem hi)), sub_smul]
      exact heq ▸ N.sub_mem (hN _ hsum) (N.smul_mem (μ a) hsum)
    have hs_mem : ∀ i ∈ s, v i ∈ N := fun i hi ↦ by
      have ihs := ih (hμ.mono (Finset.subset_insert a s))
        (fun j hj ↦ (f.eigenspace (μ j)).smul_mem _ (hv j (Finset.mem_insert_of_mem hj))) hdiff i hi
      have hne : μ i - μ a ≠ 0 := sub_ne_zero.mpr fun heq ↦ has <| by
        rw [← hμ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq]; exact hi
      simpa [smul_smul, inv_mul_cancel₀ hne] using N.smul_mem (μ i - μ a)⁻¹ ihs
    intro i hi; rcases Finset.mem_insert.mp hi with rfl | his
    · exact (show v i = (∑ j ∈ insert i s, v j) - ∑ j ∈ s, v j by
        rw [Finset.sum_insert has, add_sub_cancel_right]) ▸ N.sub_mem hsum (N.sum_mem hs_mem)
    · exact hs_mem i his

/-- `Finsupp` version of `Submodule.mem_of_sum_mem_eigenspace_of_invariant`. -/
theorem mem_of_finsupp_sum_mem_eigenspace_of_invariant {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] {f : Module.End K M} {N : Submodule K M} (hN : ∀ x ∈ N, f x ∈ N)
    {g : ι →₀ M} {μ : ι → K} (hμ : Set.InjOn μ g.support)
    (hg : ∀ i ∈ g.support, g i ∈ f.eigenspace (μ i)) (hsum : g.sum (fun _ x ↦ x) ∈ N) :
    ∀ i, g i ∈ N := fun i ↦ by
  by_cases hi : i ∈ g.support; · exact mem_of_sum_mem_eigenspace_of_invariant hN hμ hg hsum i hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact N.zero_mem

/-- Intersecting an `f`-invariant submodule with the span of eigenspaces distributes across the
supremum of the eigenspaces without finite-dimensionality hypotheses. -/
theorem inf_iSup_eigenspace {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {f : Module.End K M} {N : Submodule K M} (hN : ∀ x ∈ N, f x ∈ N) :
    N ⊓ ⨆ μ : K, f.eigenspace μ = ⨆ μ : K, N ⊓ f.eigenspace μ := by
  refine le_antisymm ?_
    (le_inf_iff.mpr ⟨iSup_le fun _ ↦ inf_le_left, iSup_mono fun _ ↦ inf_le_right⟩)
  intro x ⟨hxN, hxE⟩; obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hxE
  have hgN := mem_of_finsupp_sum_mem_eigenspace_of_invariant hN
    Function.injective_id.injOn (fun μ _ ↦ hg μ) hxN
  exact (Submodule.mem_iSup_iff_exists_finsupp _ _).mpr ⟨g, fun μ ↦ ⟨hgN μ, hg μ⟩, rfl⟩

/-- If `f : Module.End K M` has eigenspaces spanning `M`, then every `f`-invariant submodule is
the supremum of its intersections with the eigenspaces of `f`. -/
theorem eq_iSup_inf_eigenspace_of_iSup_eigenspace_eq_top {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {f : Module.End K M} {N : Submodule K M} (hN : ∀ x ∈ N, f x ∈ N)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) : N = ⨆ μ : K, N ⊓ f.eigenspace μ := by
  rw [← inf_iSup_eigenspace hN, hf, inf_top_eq]
end Submodule

/-! ### 2. Intermediate Series Modules `V_{α, β}` -/

namespace LieAlgebra

namespace Virasoro

section Helpers
private noncomputable def lieQuotKerEquivRange {R L M N : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] (f : M →ₗ⁅R,L⁆ N) :
    (M ⧸ f.ker) ≃ₗ⁅R,L⁆ f.range where
  __ := (f : M →ₗ[R] N).quotKerEquivRange
  map_lie' {x q} := by
    induction q using Submodule.Quotient.induction_on with | H m =>
    refine Subtype.ext ?_
    change ((f : M →ₗ[R] N).quotKerEquivRange (Submodule.Quotient.mk ⁅x, m⁆) : N) =
      ⁅x, ((f : M →ₗ[R] N).quotKerEquivRange (Submodule.Quotient.mk m) : N)⁆
    simp only [LinearMap.quotKerEquivRange_apply_mk, LieModuleHom.coe_toLinearMap,
      LieModuleHom.map_lie]

private def lieQuotientEquiv {R L M₁ M₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    (e : M₁ ≃ₗ⁅R,L⁆ M₂) (N₁ : LieSubmodule R L M₁) (N₂ : LieSubmodule R L M₂)
    (h : N₁.map (e : M₁ →ₗ⁅R,L⁆ M₂) = N₂) : (M₁ ⧸ N₁) ≃ₗ⁅R,L⁆ (M₂ ⧸ N₂) where
  __ := Submodule.Quotient.equiv N₁.toSubmodule N₂.toSubmodule e.toLinearEquiv (by
    ext m; change (∃ y ∈ N₁, e y = m) ↔ m ∈ N₂; rw [← h, LieSubmodule.mem_map]; rfl)
  map_lie' {x q} := by
    induction q using Submodule.Quotient.induction_on with | H m =>
    have hl : e ⁅x, m⁆ = ⁅x, e m⁆ := e.toLieModuleHom.map_lie x m
    change LieSubmodule.Quotient.mk (e ⁅x, m⁆) = ⁅x, LieSubmodule.Quotient.mk (e m)⁆; rw [hl]; rfl

private def lieQuotEquivOfEqBot {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (N : LieSubmodule R L M) (h : N = ⊥) : (M ⧸ N) ≃ₗ⁅R,L⁆ M where
  __ := N.toSubmodule.quotEquivOfEqBot (by simp [h])
  map_lie' {x q} := by induction q using Submodule.Quotient.induction_on with | H m => rfl

private def lieSubmoduleEquivOfEq {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    (N₁ N₂ : LieSubmodule R L M) (h : N₁ = N₂) : N₁ ≃ₗ⁅R,L⁆ N₂ where
  __ := LinearEquiv.ofEq N₁.toSubmodule N₂.toSubmodule (congrArg LieSubmodule.toSubmodule h)
  map_lie' {x m} := by subst h; rfl

private lemma isIrreducible_of_equiv {R L M N : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [AddCommGroup N] [Module R N]
    [LieRingModule L N] (e : M ≃ₗ⁅R,L⁆ N) (h : LieModule.IsIrreducible R L N) :
    LieModule.IsIrreducible R L M := (LieSubmodule.orderIsoMapComap e).isSimpleOrder
end Helpers

/-- The intermediate series module `V_{α, β}` over `LieAlgebra.Virasoro K`, realized as
`ℤ →₀ K` with standard basis `{v_k | k ∈ ℤ}` and action `d_n · v_k = (α + k + n * β) v_{k+n}`. -/
@[ext] structure IntermediateSeries (K : Type*) [CommRing K] (α β : K) where
  /-- Underlying finitely supported `ℤ`-indexed coordinate function. -/
  toFinsupp : ℤ →₀ K

namespace IntermediateSeries

section LinearStructure
variable {K : Type*} [CommRing K] {α β : K}
/-- Componentwise additive commutative group structure on `IntermediateSeries K α β`. -/
noncomputable instance instAddCommGroup : AddCommGroup (IntermediateSeries K α β) where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩; add_assoc _ _ _ := IntermediateSeries.ext (add_assoc _ _ _)
  zero_add _ := IntermediateSeries.ext (zero_add _)
  add_zero _ := IntermediateSeries.ext (add_zero _)
  nsmul_zero _ := IntermediateSeries.ext (zero_nsmul _)
  nsmul_succ _ _ := IntermediateSeries.ext (succ_nsmul _ _)
  zsmul_zero' _ := IntermediateSeries.ext (zero_zsmul _)
  zsmul_succ' _ _ := IntermediateSeries.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := IntermediateSeries.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := IntermediateSeries.ext (neg_add_cancel _)
  add_comm _ _ := IntermediateSeries.ext (add_comm _ _)
  sub_eq_add_neg _ _ := IntermediateSeries.ext (sub_eq_add_neg _ _)

/-- Inhabited instance on `IntermediateSeries K α β`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (IntermediateSeries K α β) := ⟨0⟩

/-- Componentwise `K`-module structure on `IntermediateSeries K α β`. -/
noncomputable instance instModule : Module K (IntermediateSeries K α β) where
  smul r x := ⟨r • x.toFinsupp⟩; one_smul _ := IntermediateSeries.ext (one_smul _ _)
  mul_smul _ _ _ := IntermediateSeries.ext (mul_smul _ _ _)
  smul_zero _ := IntermediateSeries.ext (smul_zero _)
  smul_add _ _ _ := IntermediateSeries.ext (smul_add _ _ _)
  add_smul _ _ _ := IntermediateSeries.ext (add_smul _ _ _)
  zero_smul x := IntermediateSeries.ext (zero_smul K x.toFinsupp)

@[simp, grind =] theorem zero_toFinsupp : (0 : IntermediateSeries K α β).toFinsupp = 0 := by rfl

@[simp, grind =] theorem add_toFinsupp (x y : IntermediateSeries K α β) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl

@[simp, grind =] theorem neg_toFinsupp (x : IntermediateSeries K α β) :
    (-x).toFinsupp = -x.toFinsupp := by rfl

@[simp, grind =] theorem sub_toFinsupp (x y : IntermediateSeries K α β) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl

@[simp, grind =] theorem smul_toFinsupp (r : K) (x : IntermediateSeries K α β) :
    (r • x).toFinsupp = r • x.toFinsupp := by rfl

@[simp, grind =] theorem nsmul_toFinsupp (n : ℕ) (x : IntermediateSeries K α β) :
    (n • x).toFinsupp = n • x.toFinsupp := by rfl

@[simp, grind =] theorem zsmul_toFinsupp (z : ℤ) (x : IntermediateSeries K α β) :
    (z • x).toFinsupp = z • x.toFinsupp := by rfl
variable (K α β)
/-- Canonical `K`-linear equivalence `(ℤ →₀ K) ≃ₗ[K] IntermediateSeries K α β`. -/
def ofFinsupp : (ℤ →₀ K) ≃ₗ[K] IntermediateSeries K α β where
  toFun f := ⟨f⟩; invFun x := x.toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional formula for `IntermediateSeries.ofFinsupp`. -/
theorem ofFinsupp_def (f : ℤ →₀ K) : ofFinsupp K α β f = ⟨f⟩ := by rfl

@[simp, grind =] theorem toFinsupp_ofFinsupp (f : ℤ →₀ K) :
    (ofFinsupp K α β f).toFinsupp = f := by rfl

@[simp, grind =] theorem ofFinsupp_symm_apply (x : IntermediateSeries K α β) :
    (ofFinsupp K α β).symm x = x.toFinsupp := by rfl

/-- The `k`-th standard basis vector `v_k` (`k ∈ ℤ`) of `IntermediateSeries K α β`. -/
noncomputable def v (k : ℤ) : IntermediateSeries K α β := ofFinsupp K α β (Finsupp.single k 1)

/-- Definitional formula for `IntermediateSeries.v`. -/
theorem v_def (k : ℤ) : v K α β k = ofFinsupp K α β (Finsupp.single k 1) := by rfl

@[simp, grind =] theorem v_toFinsupp (k : ℤ) : (v K α β k).toFinsupp = Finsupp.single k 1 := by rfl

/-- Canonical `ℤ`-indexed `K`-basis of `IntermediateSeries K α β`, sending `k ↦ v_k`. -/
noncomputable def basis : Module.Basis ℤ K (IntermediateSeries K α β) :=
  (Finsupp.basisSingleOne).map (ofFinsupp K α β)

@[simp, grind =] theorem basis_apply (k : ℤ) : basis K α β k = v K α β k := by simp [basis, v_def]

@[simp, grind =] theorem basis_repr_apply (x : IntermediateSeries K α β) (k : ℤ) :
    (basis K α β).repr x k = x.toFinsupp k := by simp [basis]

/-- `IntermediateSeries K α β` is a free `K`-module. -/
instance instModuleFree : Module.Free K (IntermediateSeries K α β) :=
  Module.Free.of_basis (basis K α β)

/-- Over a nontrivial commutative ring, every basis vector `v_k` is nonzero. -/
theorem v_ne_zero [Nontrivial K] (k : ℤ) : v K α β k ≠ 0 := fun h ↦ (one_ne_zero : (1 : K) ≠ 0)
  (by simpa using congrArg (fun y : IntermediateSeries K α β ↦ y.toFinsupp k) h)

/-- Over a nontrivial commutative ring, `IntermediateSeries K α β` is nontrivial. -/
theorem nontrivial [Nontrivial K] : Nontrivial (IntermediateSeries K α β) :=
  ⟨⟨v K α β 0, 0, v_ne_zero K α β 0⟩⟩

instance instNontrivial [Nontrivial K] : Nontrivial (IntermediateSeries K α β) := nontrivial K α β
variable {K α β}
private lemma toFinsupp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → IntermediateSeries K α β) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum ((ofFinsupp K α β).symm.toAddMonoidHom) f s

/-- Every element `x : IntermediateSeries K α β` expands uniquely as a finite sum of `v K α β k`. -/
theorem eq_sum_v (x : IntermediateSeries K α β) : x = x.toFinsupp.sum fun k r ↦ r • v K α β k := by
  refine IntermediateSeries.ext ?_; rw [Finsupp.sum, toFinsupp_finset_sum]
  conv_lhs => rw [← Finsupp.sum_single x.toFinsupp, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [smul_toFinsupp, v_toFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Two `K`-linear maps out of `IntermediateSeries K α β` are equal if they agree on all `v_k`. -/
theorem linearMap_ext_v {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : IntermediateSeries K α β →ₗ[K] M} (h : ∀ k : ℤ, f (v K α β k) = g (v K α β k)) :
    f = g := by apply (basis K α β).ext; intro k; simpa using h k
end LinearStructure

section LieAction
variable {K : Type*} [CommRing K] {α β : K}
/-- The Lie bracket action of `LieAlgebra.Virasoro K` on `IntermediateSeries K α β`. -/
noncomputable instance instBracket : Bracket (Virasoro K) (IntermediateSeries K α β) where
  bracket x m := ⟨x.mode.sum fun n a ↦
    m.toFinsupp.sum fun k b ↦ Finsupp.single (k + n) (a * b * (α + k + n * β))⟩

/-- Coordinate formula for the Virasoro action on `IntermediateSeries K α β`. -/
theorem lie_toFinsupp (x : Virasoro K) (m : IntermediateSeries K α β) :
    (⁅x, m⁆).toFinsupp = x.mode.sum fun n a ↦
      m.toFinsupp.sum fun k b ↦ Finsupp.single (k + n) (a * b * (α + k + n * β)) := by rfl

private lemma bracket_add_left (x y : Virasoro K) (m : IntermediateSeries K α β) :
    ⁅x + y, m⁆ = ⁅x, m⁆ + ⁅y, m⁆ := IntermediateSeries.ext <| by
  rw [lie_toFinsupp, add_mode, add_toFinsupp, lie_toFinsupp, lie_toFinsupp]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_; rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [← Finsupp.single_add]; congr 1; ring

private lemma bracket_add_right (x : Virasoro K) (m₁ m₂ : IntermediateSeries K α β) :
    ⁅x, m₁ + m₂⁆ = ⁅x, m₁⁆ + ⁅x, m₂⁆ := IntermediateSeries.ext <| by
  rw [lie_toFinsupp, add_toFinsupp, add_toFinsupp, lie_toFinsupp, lie_toFinsupp, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [← Finsupp.single_add]; congr 1; ring

private lemma bracket_smul_left (r : K) (x : Virasoro K) (m : IntermediateSeries K α β) :
    ⁅r • x, m⁆ = r • ⁅x, m⁆ := IntermediateSeries.ext <| by
  rw [lie_toFinsupp, smul_mode, smul_toFinsupp, lie_toFinsupp, Finsupp.smul_sum,
    Finsupp.sum_smul_index' (g := x.mode) (fun _ ↦ by simp)]
  refine Finsupp.sum_congr fun _ _ ↦ ?_; rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma bracket_smul_right (r : K) (x : Virasoro K) (m : IntermediateSeries K α β) :
    ⁅x, r • m⁆ = r • ⁅x, m⁆ := IntermediateSeries.ext <| by
  rw [lie_toFinsupp, smul_toFinsupp, smul_toFinsupp, lie_toFinsupp, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := m.toFinsupp) (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun _ _ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

@[simp, grind =] theorem lie_d_v (n k : ℤ) :
    ⁅d K n, v K α β k⁆ = (α + k + n * β) • v K α β (k + n) := IntermediateSeries.ext <| by
  rw [lie_toFinsupp, d_mode, v_toFinsupp, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), smul_toFinsupp, v_toFinsupp, Finsupp.smul_single,
    smul_eq_mul, one_mul, one_mul, mul_one]

@[simp, grind =] theorem lie_c (x : IntermediateSeries K α β) : ⁅c K, x⁆ = 0 :=
  IntermediateSeries.ext (by rw [lie_toFinsupp, c_mode, Finsupp.sum_zero_index, zero_toFinsupp])

/-- Action of `d_0` on the standard basis vector `v_k` of `IntermediateSeries K α β`. -/
theorem lie_d_zero_v (k : ℤ) : ⁅d K 0, v K α β k⁆ = (α + k) • v K α β k := by rw [lie_d_v]; simp

/-- Transition formula `d_{j - k} · v_k = (α + (1 - β) * k + β * j) • v_j`. -/
theorem lie_d_sub_v (k j : ℤ) :
    ⁅d K (j - k), v K α β k⁆ = (α + (1 - β) * k + β * j) • v K α β j := by
  rw [lie_d_v, show k + (j - k) = j by omega]; congr 1; push_cast; ring

/-- Coordinate formula for the `d_0`-action on `IntermediateSeries K α β`. -/
theorem lie_d_zero_toFinsupp (x : IntermediateSeries K α β) (k : ℤ) :
    (⁅d K 0, x⁆).toFinsupp k = (α + k) * x.toFinsupp k := by
  rw [lie_toFinsupp, d_mode, Finsupp.sum_single_index (by simp), Finsupp.sum_apply,
    Finsupp.sum_eq_single k]; · simp [mul_comm]
  · intro j _ hjk; rw [Finsupp.single_eq_of_ne (by omega)]
  · intro _; simp

private lemma lie_toFinsupp_eq_zero_of {y : Virasoro K} {x : IntermediateSeries K α β} {j : ℤ}
    (h : ∀ n : ℤ, ∀ k ∈ x.toFinsupp.support, k + n = j → α + k + n * β = 0) :
    (⁅y, x⁆).toFinsupp j = 0 := by
  rw [lie_toFinsupp, Finsupp.sum_apply, Finsupp.sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [Finsupp.sum_apply, Finsupp.sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  by_cases hkn : k + n = j; · rw [h n k hk hkn, mul_zero, Finsupp.single_zero, zero_apply]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hkn)]

private noncomputable def actLeft (x : Virasoro K) :
    IntermediateSeries K α β →ₗ[K] IntermediateSeries K α β where
  toFun m := ⁅x, m⁆; map_add' := bracket_add_right x; map_smul' r m := bracket_smul_right r x m

private noncomputable def actRight (m : IntermediateSeries K α β) :
    Virasoro K →ₗ[K] IntermediateSeries K α β where
  toFun x := ⁅x, m⁆; map_add' x₁ x₂ := bracket_add_left x₁ x₂ m
  map_smul' r x := bracket_smul_left r x m
variable [Algebra ℚ K]
private lemma bracket_d_d_v (a b k : ℤ) :
    ⁅d K a, ⁅d K b, v K α β k⁆⁆ =
      ⁅⁅d K a, d K b⁆, v K α β k⁆ + ⁅d K b, ⁅d K a, v K α β k⁆⁆ := by
  have hzL : ∀ (z : ℤ) (u : Virasoro K) (m : IntermediateSeries K α β), ⁅z • u, m⁆ = z • ⁅u, m⁆ :=
    fun z u m ↦ by rw [← Int.cast_smul_eq_zsmul K, bracket_smul_left, Int.cast_smul_eq_zsmul]
  have h0L : ∀ m : IntermediateSeries K α β, ⁅(0 : Virasoro K), m⁆ = 0 := fun m ↦
    IntermediateSeries.ext
      (by rw [lie_toFinsupp, zero_mode, Finsupp.sum_zero_index, zero_toFinsupp])
  have hcL : ∀ (p : Prop) [Decidable p] (q : ℚ) (m : IntermediateSeries K α β),
      ⁅if p then algebraMap ℚ K q • c K else 0, m⁆ = 0 := fun _ _ _ _ ↦ by
    split_ifs <;> simp [bracket_smul_left, lie_c, h0L]
  rw [lie_d_v b k, bracket_smul_right, lie_d_v a (k + b), lie_d K a b, bracket_add_left,
    hcL, add_zero, hzL, lie_d_v (a + b) k, lie_d_v a k, bracket_smul_right, lie_d_v b (k + a),
    smul_smul, smul_smul, ← Int.cast_smul_eq_zsmul K, smul_smul,
    show k + b + a = k + a + b by omega, show k + (a + b) = k + a + b by omega, ← add_smul]
  congr 1; push_cast; ring

private lemma bracket_leibniz (x y : Virasoro K) (m : IntermediateSeries K α β) :
    ⁅x, ⁅y, m⁆⁆ = ⁅⁅x, y⁆, m⁆ + ⁅y, ⁅x, m⁆⁆ := by
  have h0L : ∀ u : IntermediateSeries K α β, ⁅(0 : Virasoro K), u⁆ = 0 := fun u ↦
    IntermediateSeries.ext
      (by rw [lie_toFinsupp, zero_mode, Finsupp.sum_zero_index, zero_toFinsupp])
  have h0R : ∀ z : Virasoro K, ⁅z, (0 : IntermediateSeries K α β)⁆ = 0 := fun z ↦
    IntermediateSeries.ext (by
      rw [lie_toFinsupp, zero_toFinsupp, Finsupp.sum]
      exact Finset.sum_eq_zero fun _ _ ↦ Finsupp.sum_zero_index)
  let adR : Virasoro K →ₗ[K] Virasoro K :=
    { toFun := fun u ↦ ⁅u, y⁆, map_add' := fun _ _ ↦ add_lie _ _ _,
      map_smul' := fun r u ↦ by rw [← lie_skew, LieAlgebra.lie_smul, ← smul_neg, lie_skew]; rfl }
  suffices actRight ⁅y, m⁆ = (actRight m).comp adR + (actLeft y).comp (actRight m) from
    LinearMap.congr_fun this x
  refine linearMap_ext_d_c (fun a ↦ ?_) (by
    change ⁅c K, ⁅y, m⁆⁆ = ⁅⁅c K, y⁆, m⁆ + ⁅y, ⁅c K, m⁆⁆
    rw [lie_c, lie_c_left, h0L, lie_c, h0R, add_zero])
  let adLa : Virasoro K →ₗ[K] Virasoro K :=
    { toFun := fun v ↦ ⁅d K a, v⁆, map_add' := fun _ _ ↦ lie_add _ _ _,
      map_smul' := fun r v ↦ LieAlgebra.lie_smul r (d K a) v }
  suffices (actLeft (d K a)).comp (actRight m) =
      (actRight m).comp adLa + actRight ⁅d K a, m⁆ from LinearMap.congr_fun this y
  refine linearMap_ext_d_c (fun b ↦ ?_) (by
    change ⁅d K a, ⁅c K, m⁆⁆ = ⁅⁅d K a, c K⁆, m⁆ + ⁅c K, ⁅d K a, m⁆⁆
    rw [lie_c, h0R, lie_c_right, h0L, lie_c, add_zero])
  suffices (actLeft (d K a)).comp (actLeft (d K b)) =
      actLeft ⁅d K a, d K b⁆ + (actLeft (d K b)).comp (actLeft (d K a)) from
    LinearMap.congr_fun this m
  exact linearMap_ext_v fun k ↦ bracket_d_d_v a b k

/-- `LieRingModule` structure for `LieAlgebra.Virasoro K` acting on `IntermediateSeries K α β`. -/
noncomputable instance instLieRingModule :
    LieRingModule (Virasoro K) (IntermediateSeries K α β) where
  add_lie x y m := by exact bracket_add_left x y m
  lie_add x m₁ m₂ := by exact bracket_add_right x m₁ m₂
  leibniz_lie x y m := by exact bracket_leibniz x y m

/-- `LieModule K` structure for `LieAlgebra.Virasoro K` acting on `IntermediateSeries K α β`. -/
noncomputable instance instLieModule : LieModule K (Virasoro K) (IntermediateSeries K α β) where
  smul_lie r x m := by exact bracket_smul_left r x m
  lie_smul r x m := by exact bracket_smul_right r x m

private lemma lie_comp_linearMap_eq {α₁ β₁ α₂ β₂ : K}
    (f : IntermediateSeries K α₁ β₁ →ₗ[K] IntermediateSeries K α₂ β₂)
    (hd : ∀ n k : ℤ, f ⁅d K n, v K α₁ β₁ k⁆ = ⁅d K n, f (v K α₁ β₁ k)⁆)
    (z : Virasoro K) (x : IntermediateSeries K α₁ β₁) : f ⁅z, x⁆ = ⁅z, f x⁆ := by
  rw [eq_sum_d_add_smul_c z]
  simp only [add_lie, smul_lie, map_smul, lie_c, smul_zero, add_zero, Finsupp.sum, sum_lie, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg (z.mode n • ·) ?_
  exact LinearMap.congr_fun (linearMap_ext_v (f := f.comp (actLeft (d K n)))
    (g := (actLeft (d K n)).comp f) (hd n)) x
end LieAction

/-! ### 3. Weight-Space Decomposition and Submodule Support Characterization -/

section WeightSpaces
variable {K : Type*} [Field K] [CharZero K] {α β : K}
/-- Over a characteristic-zero field, the `(α + k)`-eigenspace of `d_0` on
`IntermediateSeries K α β` is the one-dimensional line spanned by `v_k`. -/
theorem eigenspace_d_zero (k : ℤ) :
    (LieModule.toEnd K (Virasoro K) (IntermediateSeries K α β) (d K 0)).eigenspace (α + k) =
      Submodule.span K {v K α β k} := by
  ext x; rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
  rw [Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x.toFinsupp k, IntermediateSeries.ext (Finsupp.ext fun j ↦ ?_)⟩,
    fun ⟨r, hr⟩ ↦ by rw [← hr, lie_smul, lie_d_zero_v, smul_comm]⟩
  rw [smul_toFinsupp, v_toFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hjk : j = k; · subst hjk; simp
  · rw [Finsupp.single_eq_of_ne hjk]
    have hc := congrArg (fun y : IntermediateSeries K α β ↦ y.toFinsupp j) hx
    rw [lie_d_zero_toFinsupp, smul_toFinsupp, smul_apply, smul_eq_mul] at hc
    have hdiff : ((j - k : ℤ) : K) * x.toFinsupp j = 0 := by
      rw [← sub_eq_zero.mpr hc, Int.cast_sub]; ring
    exact ((mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hjk))).symm

/-- Any scalar outside `α + ℤ` has trivial `d_0`-eigenspace on `IntermediateSeries K α β`. -/
theorem eigenspace_d_zero_of_notMem {μ : K} (hμ : ∀ k : ℤ, μ ≠ α + k) :
    (LieModule.toEnd K (Virasoro K) (IntermediateSeries K α β) (d K 0)).eigenspace μ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply] at hx
  refine IntermediateSeries.ext (Finsupp.ext fun j ↦ ?_)
  have hc := congrArg (fun y : IntermediateSeries K α β ↦ y.toFinsupp j) hx
  rw [lie_d_zero_toFinsupp, smul_toFinsupp, smul_apply, smul_eq_mul] at hc
  have hdiff : (α + j - μ) * x.toFinsupp j = 0 := by rw [sub_mul, hc, sub_self]
  simpa using (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hμ j).symm)

/-- The `d_0`-eigenspaces span `IntermediateSeries K α β`. -/
theorem iSup_eigenspace_d_zero_eq_top :
    ⨆ μ : K,
      (LieModule.toEnd K (Virasoro K) (IntermediateSeries K α β) (d K 0)).eigenspace μ = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [eq_sum_v x, Finsupp.sum]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem (α + k) ?_
  rw [eigenspace_d_zero]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- If `x` lies in a Virasoro submodule `N ≤ IntermediateSeries K α β`, then every basis vector
`v_k` in the support of `x` lies in `N`. -/
theorem v_mem_of_mem_support {N : LieSubmodule K (Virasoro K) (IntermediateSeries K α β)}
    {x : IntermediateSeries K α β} (hx : x ∈ N) {k : ℤ} (hk : k ∈ x.toFinsupp.support) :
    v K α β k ∈ N := by
  set T := LieModule.toEnd K (Virasoro K) (IntermediateSeries K α β) (d K 0)
  have hmem := Submodule.mem_of_sum_mem_eigenspace_of_invariant
    (f := T) (N := (N : Submodule K (IntermediateSeries K α β))) (fun _ hy ↦ N.lie_mem hy)
    (fun _ _ _ _ heq ↦ Int.cast_injective (add_left_cancel heq))
    (fun j _ ↦ by rw [eigenspace_d_zero]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (v := fun j ↦ x.toFinsupp j • v K α β j)
    (by change (x.toFinsupp.sum fun j r ↦ r • v K α β j) ∈ N; rw [← eq_sum_v x]; exact hx) k hk
  simpa [smul_smul, inv_mul_cancel₀ (Finsupp.mem_support_iff.mp hk)] using
    N.smul_mem (x.toFinsupp k)⁻¹ hmem

private lemma exists_v_mem_of_ne_bot {N : LieSubmodule K (Virasoro K) (IntermediateSeries K α β)}
    (hN : N ≠ ⊥) : ∃ k : ℤ, v K α β k ∈ N := by
  have hne : ∃ x ∈ N, x ≠ 0 := by_contra fun h ↦ hN <| (LieSubmodule.eq_bot_iff N).mpr fun x hx ↦
    by_contra fun hx0 ↦ h ⟨x, hx, hx0⟩
  obtain ⟨x, hxN, hx0⟩ := hne
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr fun h ↦ hx0 (IntermediateSeries.ext h)
  exact ⟨k, v_mem_of_mem_support hxN hk⟩

/-- An element of `IntermediateSeries K α β` lies in a Lie submodule `N` if and only if every
basis vector in its support lies in `N`. -/
theorem mem_iff_support_subset {N : LieSubmodule K (Virasoro K) (IntermediateSeries K α β)}
    {x : IntermediateSeries K α β} : x ∈ N ↔ ∀ k ∈ x.toFinsupp.support, v K α β k ∈ N :=
  ⟨fun hx k hk ↦ v_mem_of_mem_support hx hk, fun h ↦ by
    rw [eq_sum_v x, Finsupp.sum]; exact sum_mem fun k hk ↦ N.smul_mem _ (h k hk)⟩

/-- Every Lie submodule `N` of `IntermediateSeries K α β` is spanned over `K` by the basis
vectors `v_k` that it contains. -/
theorem toSubmodule_eq_span_v (N : LieSubmodule K (Virasoro K) (IntermediateSeries K α β)) :
    (N : Submodule K (IntermediateSeries K α β)) =
      Submodule.span K (v K α β '' {k : ℤ | v K α β k ∈ N}) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨k, hk, rfl⟩; exact hk))
  intro x hx; rw [eq_sum_v x, Finsupp.sum]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, v_mem_of_mem_support hx hk, rfl⟩)

/-- Support transition inside a Lie submodule: if `v_k ∈ N` and `α + (1 - β) * k + β * j ≠ 0`,
then `v_j ∈ N`. -/
theorem v_mem_of_v_mem_of_transition_ne_zero
    {N : LieSubmodule K (Virasoro K) (IntermediateSeries K α β)} {k j : ℤ}
    (hk : v K α β k ∈ N) (hc : α + (1 - β) * k + β * j ≠ 0) : v K α β j ∈ N := by
  have hmem : (α + (1 - β) * k + β * j) • v K α β j ∈ N := by
    rw [← lie_d_sub_v k j]; exact N.lie_mem hk
  simpa [smul_smul, inv_mul_cancel₀ hc] using N.smul_mem (α + (1 - β) * k + β * j)⁻¹ hmem
variable (K α β)
/-- Constructs the Lie submodule of `IntermediateSeries K α β` supported on a transition-closed
subset `I ⊆ ℤ`. -/
noncomputable def submoduleOfSupport (I : Set ℤ)
    (hI : ∀ k ∈ I, ∀ j : ℤ, α + (1 - β) * k + β * j ≠ 0 → j ∈ I) :
    LieSubmodule K (Virasoro K) (IntermediateSeries K α β) where
  carrier := {x | ∀ k ∈ x.toFinsupp.support, k ∈ I}; zero_mem' k hk := by simp at hk
  add_mem' hx hy k hk := (Finset.mem_union.mp (Finsupp.support_add hk)).elim (hx k) (hy k)
  smul_mem' _ _ hx k hk := hx k (Finsupp.support_smul hk)
  lie_mem {_ _} hx j hj := by_contra fun hjI ↦ (Finsupp.mem_support_iff.mp hj) <|
    lie_toFinsupp_eq_zero_of fun n k hk hkn ↦ by_contra fun hc ↦ hjI <| by
      refine hI k (hx k hk) j ?_; have hj_eq : j = k + n := hkn.symm; subst hj_eq
      rw [show α + (1 - β) * k + β * (k + n : ℤ) = α + k + n * β by push_cast; ring]; exact hc
variable {K α β}
@[simp, grind =] theorem v_mem_submoduleOfSupport_iff {I : Set ℤ}
    {hI : ∀ k ∈ I, ∀ j : ℤ, α + (1 - β) * k + β * j ≠ 0 → j ∈ I} (k : ℤ) :
    v K α β k ∈ submoduleOfSupport K α β I hI ↔ k ∈ I :=
  ⟨fun hk ↦ hk k (by simp), fun hk j hj ↦ by
    have hjk : j = k := by simpa using Finsupp.support_single_subset hj
    exact hjk ▸ hk⟩
end WeightSpaces

/-! ### 4. Kac--Raina Classification -/

section Classification
variable {K : Type*} [Field K] [CharZero K]
private def shiftIntEquiv (m : ℤ) : ℤ ≃ ℤ :=
  ⟨fun k ↦ k - m, fun k ↦ k + m, fun k ↦ sub_add_cancel k m, fun k ↦ add_sub_cancel_right k m⟩

private noncomputable def shiftLinearEquiv (m : ℤ) : (ℤ →₀ K) ≃ₗ[K] (ℤ →₀ K) :=
  Finsupp.mapDomain.linearEquiv K K (shiftIntEquiv m)

/-- Shift isomorphism `V_{α, β} ≃ V_{α + m, β}` sending `v_k ↦ v_{k - m}` for `m ∈ ℤ`. -/
noncomputable def shiftEquiv (α β : K) (m : ℤ) :
    IntermediateSeries K α β ≃ₗ⁅K,Virasoro K⁆ IntermediateSeries K (α + m) β where
  toFun x := ⟨shiftLinearEquiv m x.toFinsupp⟩; invFun y := ⟨(shiftLinearEquiv m).symm y.toFinsupp⟩
  left_inv x := IntermediateSeries.ext ((shiftLinearEquiv m).symm_apply_apply x.toFinsupp)
  right_inv y := IntermediateSeries.ext ((shiftLinearEquiv m).apply_symm_apply y.toFinsupp)
  map_add' x y := IntermediateSeries.ext ((shiftLinearEquiv m).map_add x.toFinsupp y.toFinsupp)
  map_smul' r x := IntermediateSeries.ext ((shiftLinearEquiv m).map_smul r x.toFinsupp)
  map_lie' {z x} := by
    let f : IntermediateSeries K α β →ₗ[K] IntermediateSeries K (α + m) β :=
      (ofFinsupp K (α + m) β).toLinearMap.comp
        ((shiftLinearEquiv m).toLinearMap.comp (ofFinsupp K α β).symm.toLinearMap)
    refine lie_comp_linearMap_eq f (fun n k ↦ IntermediateSeries.ext ?_) z x
    have hv : ∀ j, f (v K α β j) = v K (α + m) β (j - m) := fun j ↦ IntermediateSeries.ext <| by
      change (shiftLinearEquiv m) (Finsupp.single j 1) = Finsupp.single (j - m) 1
      exact Finsupp.mapDomain_single
    change (f ⁅d K n, v K α β k⁆).toFinsupp = (⁅d K n, f (v K α β k)⁆).toFinsupp
    rw [lie_d_v, map_smul, hv (k + n), hv k, lie_d_v, smul_toFinsupp, smul_toFinsupp, v_toFinsupp,
      v_toFinsupp, show k + n - m = (k - m) + n by omega]; congr 2; push_cast; ring

@[simp, grind =] theorem shiftEquiv_v (α β : K) (m k : ℤ) :
    shiftEquiv α β m (v K α β k) = v K (α + m) β (k - m) := IntermediateSeries.ext <| by
  change (shiftLinearEquiv m) (Finsupp.single k 1) = Finsupp.single (k - m) 1
  exact Finsupp.mapDomain_single

@[simp, grind =] theorem shiftEquiv_symm_v (α β : K) (m k : ℤ) :
    (shiftEquiv α β m).symm (v K (α + m) β k) = v K α β (k + m) :=
  (shiftEquiv α β m).symm_apply_eq.mpr (by rw [shiftEquiv_v, add_sub_cancel_right])

theorem shiftEquiv_toFinsupp (α β : K) (m : ℤ) (x : IntermediateSeries K α β) (j : ℤ) :
    (shiftEquiv α β m x).toFinsupp j = x.toFinsupp (j + m) := by
  change (Finsupp.mapDomain (shiftIntEquiv m) x.toFinsupp) j = x.toFinsupp (j + m)
  conv_lhs => rw [show j = shiftIntEquiv m (j + m) from (add_sub_cancel_right j m).symm,
    Finsupp.mapDomain_apply_of_injective (shiftIntEquiv m).injective]

theorem shiftEquiv_symm_toFinsupp (α β : K) (m : ℤ) (y : IntermediateSeries K (α + m) β)
    (k : ℤ) : ((shiftEquiv α β m).symm y).toFinsupp k = y.toFinsupp (k - m) := by
  change (Finsupp.mapDomain (shiftIntEquiv m).symm y.toFinsupp) k = y.toFinsupp (k - m)
  conv_lhs => rw [show k = (shiftIntEquiv m).symm (k - m) from (sub_add_cancel k m).symm,
    Finsupp.mapDomain_apply_of_injective (shiftIntEquiv m).symm.injective]
variable (K)
/-- The unique proper nonzero Virasoro submodule `K v_0` of `IntermediateSeries K 0 0`. -/
noncomputable def zeroLine : LieSubmodule K (Virasoro K) (IntermediateSeries K 0 0) where
  __ := Submodule.span K {v K 0 0 0}
  lie_mem {x m} hm := by
    rcases Submodule.mem_span_singleton.mp hm with ⟨r, rfl⟩
    have hv0 : ⁅x, v K 0 0 0⁆ = 0 := by
      rw [eq_sum_d_add_smul_c x, add_lie, Finsupp.sum, sum_lie, smul_lie, lie_c, smul_zero,
        add_zero]
      exact Finset.sum_eq_zero fun n _ ↦ by rw [smul_lie, lie_d_v]; simp
    rw [lie_smul, hv0, smul_zero]; exact Submodule.zero_mem _

/-- `Submodule` coercion of `zeroLine K`. -/
theorem zeroLine_toSubmodule :
    (zeroLine K : Submodule K (IntermediateSeries K 0 0)) = Submodule.span K {v K 0 0 0} := by rfl
variable {K}
@[simp, grind =] theorem mem_zeroLine_iff {x : IntermediateSeries K 0 0} :
    x ∈ zeroLine K ↔ ∀ k : ℤ, k ≠ 0 → x.toFinsupp k = 0 := by
  change x ∈ Submodule.span K {v K 0 0 0} ↔ _; rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ k hk ↦ by rw [← hr, smul_toFinsupp, v_toFinsupp, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hk],
    fun hx ↦ ⟨x.toFinsupp 0, IntermediateSeries.ext (Finsupp.ext fun k ↦ ?_)⟩⟩
  rw [smul_toFinsupp, v_toFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hk0 : k = 0; · subst hk0; simp
  · rw [Finsupp.single_eq_of_ne hk0, hx k hk0]

theorem v_zero_mem_zeroLine : v K 0 0 0 ∈ zeroLine K :=
  mem_zeroLine_iff.mpr fun k hk ↦ by rw [v_toFinsupp, Finsupp.single_eq_of_ne hk]
variable (K)
theorem zeroLine_ne_bot : zeroLine K ≠ ⊥ := fun h ↦
  v_ne_zero K 0 0 0 ((LieSubmodule.mem_bot _).mp (h ▸ v_zero_mem_zeroLine))

theorem zeroLine_ne_top : zeroLine K ≠ ⊤ := fun h ↦ by
  have h1 : (v K 0 0 1).toFinsupp 1 = 0 :=
    mem_zeroLine_iff.mp (h ▸ LieSubmodule.mem_top _) 1 one_ne_zero
  simp at h1
variable {K}
/-- `zeroLine K` is the unique proper nonzero Virasoro submodule of `IntermediateSeries K 0 0`. -/
theorem eq_zeroLine_of_ne_bot_of_ne_top {N : LieSubmodule K (Virasoro K) (IntermediateSeries K 0 0)}
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) : N = zeroLine K := by
  have h0 : ∀ k : ℤ, v K 0 0 k ∈ N → k = 0 := fun k hk ↦ by_contra fun hk0 ↦ htop
    (eq_top_iff.mpr fun _ _ ↦ mem_iff_support_subset.mpr fun _ _ ↦
      v_mem_of_v_mem_of_transition_ne_zero hk (by simp [hk0]))
  obtain ⟨k₀, hk₀⟩ := exists_v_mem_of_ne_bot hbot
  have hv0 : v K 0 0 0 ∈ N := h0 k₀ hk₀ ▸ hk₀
  refine le_antisymm (fun y hy ↦ mem_zeroLine_iff.mpr fun k hk ↦ by_contra fun hyk ↦ hk
    (h0 k (v_mem_of_mem_support hy (Finsupp.mem_support_iff.mpr hyk)))) fun y hy ↦ ?_
  rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩; exact N.smul_mem r hv0

/-- The quotient `IntermediateSeries K 0 0 ⧸ zeroLine K` is an irreducible Virasoro module. -/
theorem isIrreducible_quotient_zeroLine :
    LieModule.IsIrreducible K (Virasoro K) (IntermediateSeries K 0 0 ⧸ zeroLine K) := by
  have hne : LieSubmodule.Quotient.mk' (zeroLine K) (v K 0 0 1) ≠ 0 := by
    rw [ne_eq, LieSubmodule.Quotient.mk_eq_zero, mem_zeroLine_iff]
    push Not; exact ⟨1, one_ne_zero, by simp⟩
  have : Nontrivial (IntermediateSeries K 0 0 ⧸ zeroLine K) := ⟨⟨_, 0, hne⟩⟩
  refine LieModule.IsIrreducible.mk fun Q hQ ↦ ?_
  set N := Q.comap (LieSubmodule.Quotient.mk' (zeroLine K))
  have hle : zeroLine K ≤ N := fun x hx ↦ by
    change LieSubmodule.Quotient.mk' (zeroLine K) x ∈ Q
    rw [(LieSubmodule.Quotient.mk_eq_zero (N := zeroLine K)).mpr hx]; exact Q.zero_mem
  have htop : N = ⊤ := by_contra fun hnt ↦ hQ <| (LieSubmodule.eq_bot_iff Q).mpr fun q hq ↦ by
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (zeroLine K) q
    rw [LieSubmodule.Quotient.mk_eq_zero]
    rwa [← eq_zeroLine_of_ne_bot_of_ne_top
      (fun h ↦ zeroLine_ne_bot K (le_bot_iff.mp (h ▸ hle))) hnt]
  rw [eq_top_iff]; intro q _; obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (zeroLine K) q
  change x ∈ N; rw [htop]; exact LieSubmodule.mem_top x
variable (K)
/-- The unique proper nonzero Virasoro submodule `⨁_{k ≠ 0} K v_k` of `IntermediateSeries K 0 1`. -/
noncomputable def codimOneSubmodule :
    LieSubmodule K (Virasoro K) (IntermediateSeries K 0 1) where
  carrier := {x | x.toFinsupp 0 = 0}; zero_mem' := rfl
  add_mem' {a b} hx hy := by
    change a.toFinsupp 0 + b.toFinsupp 0 = 0
    rw [show a.toFinsupp 0 = 0 from hx, show b.toFinsupp 0 = 0 from hy, add_zero]
  smul_mem' r _ hx := by change r * _ = 0; rw [show _ = (0 : K) from hx, mul_zero]
  lie_mem {_ _} _ := lie_toFinsupp_eq_zero_of fun n k _ hkn ↦ by
    rw [zero_add, mul_one, ← Int.cast_add, hkn, Int.cast_zero]
variable {K}
@[grind =] theorem mem_codimOneSubmodule_iff {x : IntermediateSeries K 0 1} :
    x ∈ codimOneSubmodule K ↔ x.toFinsupp 0 = 0 := by rfl

@[simp, grind =] theorem v_mem_codimOneSubmodule_iff (k : ℤ) :
    v K 0 1 k ∈ codimOneSubmodule K ↔ k ≠ 0 := by
  rw [mem_codimOneSubmodule_iff, v_toFinsupp]
  exact ⟨fun hk hk0 ↦ by subst hk0; simp at hk, fun hk ↦ Finsupp.single_eq_of_ne hk.symm⟩
variable (K)
theorem codimOneSubmodule_ne_bot : codimOneSubmodule K ≠ ⊥ := fun h ↦ v_ne_zero K 0 1 1
  ((LieSubmodule.mem_bot _).mp (h ▸ (v_mem_codimOneSubmodule_iff 1).mpr one_ne_zero))

theorem codimOneSubmodule_ne_top : codimOneSubmodule K ≠ ⊤ := fun h ↦
  (v_mem_codimOneSubmodule_iff 0).mp (h ▸ LieSubmodule.mem_top _) rfl
variable {K}
/-- `codimOneSubmodule K` is the unique proper nonzero submodule of `IntermediateSeries K 0 1`. -/
theorem eq_codimOneSubmodule_of_ne_bot_of_ne_top
    {N : LieSubmodule K (Virasoro K) (IntermediateSeries K 0 1)}
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) : N = codimOneSubmodule K := by
  obtain ⟨k₀, hk₀⟩ := exists_v_mem_of_ne_bot hbot
  have hnz : ∀ j : ℤ, j ≠ 0 → v K 0 1 j ∈ N := fun j hj ↦
    v_mem_of_v_mem_of_transition_ne_zero hk₀ (by simp [hj])
  have hv0 : v K 0 1 0 ∉ N := fun h0 ↦ htop <| eq_top_iff.mpr fun _ _ ↦
    mem_iff_support_subset.mpr fun j _ ↦ if hj : j = 0 then hj ▸ h0 else hnz j hj
  refine le_antisymm (fun _ hy ↦ by_contra fun hy0 ↦ hv0
    (v_mem_of_mem_support hy (Finsupp.mem_support_iff.mpr hy0)))
    fun _ hy ↦ mem_iff_support_subset.mpr fun j hj ↦ hnz j fun hj0 ↦
      (Finsupp.mem_support_iff.mp hj) (hj0 ▸ mem_codimOneSubmodule_iff.mp hy)

/-- `codimOneSubmodule K` is an irreducible Virasoro module. -/
theorem isIrreducible_codimOneSubmodule :
    LieModule.IsIrreducible K (Virasoro K) (codimOneSubmodule K) := by
  have : Nontrivial (codimOneSubmodule K) :=
    (LieSubmodule.nontrivial_iff_ne_bot K (Virasoro K) (IntermediateSeries K 0 1)).mpr
      (codimOneSubmodule_ne_bot K)
  refine LieModule.IsIrreducible.mk fun Q hQ ↦ ?_
  set N := Q.map (codimOneSubmodule K).incl
  have hne_top : N ≠ ⊤ := fun h ↦
    codimOneSubmodule_ne_top K (top_unique (h ▸ LieSubmodule.map_incl_le))
  have hne_bot : N ≠ ⊥ := fun h ↦ hQ <|
    (LieSubmodule.map_injective_of_injective (LieSubmodule.injective_incl _)) (by simp [N, h])
  have h_eq := eq_codimOneSubmodule_of_ne_bot_of_ne_top hne_bot hne_top
  rw [← (codimOneSubmodule K).map_incl_top] at h_eq
  exact LieSubmodule.map_injective_of_injective (LieSubmodule.injective_incl _) h_eq

/-- Kac--Raina irreducibility criterion: `IntermediateSeries K α β` is irreducible as a
`LieAlgebra.Virasoro K`-module if and only if `α ∉ ℤ` or `β ∉ {0, 1}`. -/
theorem isIrreducible_iff (α β : K) :
    LieModule.IsIrreducible K (Virasoro K) (IntermediateSeries K α β) ↔
      (∀ m : ℤ, α ≠ (m : K)) ∨ (β ≠ 0 ∧ β ≠ 1) := by
  constructor
  · intro hirr; by_contra h; push Not at h; rcases h with ⟨⟨m, rfl⟩, hβ⟩
    have hirr0 := isIrreducible_of_equiv ((zero_add (m : K)) ▸ shiftEquiv 0 β m) hirr
    by_cases hβ0 : β = 0
    · subst hβ0; rcases @IsSimpleOrder.eq_bot_or_eq_top _ _ _ hirr0 (zeroLine K) with hb | ht
      · exact zeroLine_ne_bot K hb
      · exact zeroLine_ne_top K ht
    · have hβ1 : β = 1 := hβ hβ0; subst hβ1
      rcases @IsSimpleOrder.eq_bot_or_eq_top _ _ _ hirr0 (codimOneSubmodule K) with hb | ht
      · exact codimOneSubmodule_ne_bot K hb
      · exact codimOneSubmodule_ne_top K ht
  · intro h; refine LieModule.IsIrreducible.mk fun N hN ↦ eq_top_iff.mpr fun y _ ↦
      mem_iff_support_subset.mpr fun j _ ↦ ?_
    obtain ⟨k₀, hk₀⟩ := exists_v_mem_of_ne_bot hN
    have hgen : β ≠ 0 → β ≠ 1 → v K α β j ∈ N := fun h0 h1 ↦ by
      by_cases hc : α + (1 - β) * k₀ + β * j = 0
      · set k₁ : ℤ := max k₀ j + 1
        have hc1 : α + (1 - β) * k₀ + β * k₁ ≠ 0 := by
          rw [show α + (1 - β) * k₀ + β * k₁ = (α + (1 - β) * k₀ + β * j) +
            ((k₁ - j : ℤ) : K) * β by push_cast; ring, hc, zero_add]
          exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) h0
        have hc2 : α + (1 - β) * k₁ + β * j ≠ 0 := by
          rw [show α + (1 - β) * k₁ + β * j = (α + (1 - β) * k₀ + β * j) +
            ((k₁ - k₀ : ℤ) : K) * (1 - β) by push_cast; ring, hc, zero_add]
          exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr h1.symm)
        exact v_mem_of_v_mem_of_transition_ne_zero
          (v_mem_of_v_mem_of_transition_ne_zero hk₀ hc1) hc2
      · exact v_mem_of_v_mem_of_transition_ne_zero hk₀ hc
    rcases h with hα | ⟨h0, h1⟩
    · by_cases h0 : β = 0
      · subst h0; exact v_mem_of_v_mem_of_transition_ne_zero hk₀ fun heq ↦
          hα (-k₀) (by rw [Int.cast_neg, ← add_eq_zero_iff_eq_neg]; simpa using heq)
      · by_cases h1 : β = 1
        · subst h1; exact v_mem_of_v_mem_of_transition_ne_zero hk₀ fun heq ↦
            hα (-j) (by rw [Int.cast_neg, ← add_eq_zero_iff_eq_neg]; simpa using heq)
        · exact hgen h0 h1
    · exact hgen h0 h1
end Classification

/-! ### 5. Canonical Irreducible Subquotient `V'_{α, β}` and Duality -/

section SubquotientDefs
variable (K : Type*) [Field K] [CharZero K] (α β : K)
/-- Upper submodule `T_{α, β} ≤ IntermediateSeries K α β`: equals `⊕_{k ≠ -m} K v_k` when
`β = 1` and `α = m ∈ ℤ`, and `⊤` otherwise. -/
noncomputable def topSubmodule : LieSubmodule K (Virasoro K) (IntermediateSeries K α β) where
  carrier := {x | β = 1 → ∀ k : ℤ, α + k = 0 → x.toFinsupp k = 0}
  zero_mem' _ _ _ := rfl; add_mem' hx hy hβ k hk := by simp [hx hβ k hk, hy hβ k hk]
  smul_mem' _ _ hx hβ k hk := by simp [hx hβ k hk]
  lie_mem {_ _} _ hβ k hk := lie_toFinsupp_eq_zero_of fun n j _ hjn ↦ by
    rw [hβ, mul_one, add_assoc, ← Int.cast_add, hjn, hk]

/-- Lower submodule `B_{α, β} ≤ topSubmodule K α β`: equals `K v_{-m}` when `β = 0` and
`α = m ∈ ℤ`, and `⊥` otherwise. -/
noncomputable def botSubmodule : LieSubmodule K (Virasoro K) (topSubmodule K α β) where
  carrier := {x | ∀ k : ℤ, (β = 0 ∧ α + k = 0) ∨ x.val.toFinsupp k = 0}
  zero_mem' _ := Or.inr rfl
  add_mem' hx hy k := (hx k).elim Or.inl fun hx0 ↦
    (hy k).elim Or.inl fun hy0 ↦ Or.inr (by simp [hx0, hy0])
  smul_mem' _ _ hx k := (hx k).elim Or.inl fun hx0 ↦ Or.inr (by simp [hx0])
  lie_mem {y x} hx := by
    have hz : ⁅y, x.val⁆ = 0 := IntermediateSeries.ext <| Finsupp.ext fun j ↦
      lie_toFinsupp_eq_zero_of fun n k hk _ ↦ (hx k).elim
        (fun ⟨hβ, hk0⟩ ↦ by rw [hβ, mul_zero, add_zero, hk0])
        (fun hxk0 ↦ absurd hxk0 (Finsupp.mem_support_iff.mp hk))
    rw [show ⁅y, x⁆ = 0 from Subtype.ext hz]; intro _; exact Or.inr rfl
variable {K α β}
@[grind =] theorem mem_topSubmodule_iff {x : IntermediateSeries K α β} :
    x ∈ topSubmodule K α β ↔ (β = 1 → ∀ k : ℤ, α + k = 0 → x.toFinsupp k = 0) := by rfl

@[simp, grind =] theorem v_mem_topSubmodule_iff (k : ℤ) :
    v K α β k ∈ topSubmodule K α β ↔ ¬(β = 1 ∧ α + k = 0) := by
  rw [mem_topSubmodule_iff, v_toFinsupp]
  refine ⟨fun h ⟨hβ, hk⟩ ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using h hβ k hk),
    fun h hβ j hj ↦ ?_⟩
  by_cases hjk : j = k; · subst hjk; exact absurd ⟨hβ, hj⟩ h
  · exact Finsupp.single_eq_of_ne hjk

@[grind =] theorem mem_botSubmodule_iff {x : topSubmodule K α β} :
    x ∈ botSubmodule K α β ↔ ∀ k : ℤ, (β = 0 ∧ α + k = 0) ∨ x.val.toFinsupp k = 0 := by rfl

theorem topSubmodule_eq_top (h : (∀ m : ℤ, α ≠ (m : K)) ∨ β ≠ 1) : topSubmodule K α β = ⊤ := by
  rw [eq_top_iff]; intro x _ hβ k hk
  exact h.elim (fun hα ↦ absurd (by rw [Int.cast_neg, ← add_eq_zero_iff_eq_neg]; exact hk)
    (hα (-k))) (fun hβ1 ↦ absurd hβ hβ1)

theorem botSubmodule_eq_bot (h : (∀ m : ℤ, α ≠ (m : K)) ∨ β ≠ 0) : botSubmodule K α β = ⊥ := by
  rw [eq_bot_iff]; intro x hx; refine Subtype.ext (IntermediateSeries.ext (Finsupp.ext fun k ↦ ?_))
  exact (hx k).elim (fun ⟨hβ, hk⟩ ↦ h.elim (fun hα ↦
    absurd (by rw [Int.cast_neg, ← add_eq_zero_iff_eq_neg]; exact hk) (hα (-k)))
    (fun hβ0 ↦ absurd hβ hβ0)) id

private noncomputable def dualityLinear (α : K) :
    IntermediateSeries K α 0 →ₗ[K] IntermediateSeries K α 1 where
  toFun x := ⟨Finsupp.onFinset x.toFinsupp.support (fun k ↦ (α + k) * x.toFinsupp k)
    fun _ hk ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)⟩
  map_add' _ _ := IntermediateSeries.ext <| Finsupp.ext fun _ ↦ by
    simp [Finsupp.onFinset_apply, mul_add]
  map_smul' _ _ := IntermediateSeries.ext <| Finsupp.ext fun _ ↦ by
    simp [Finsupp.onFinset_apply]; ring

/-- The canonical Virasoro-module homomorphism `Φ_α : V_{α, 0} → V_{α, 1}` sending
`v_k ↦ (α + k) • v_k`. -/
noncomputable def dualityHom (α : K) :
    IntermediateSeries K α 0 →ₗ⁅K,Virasoro K⁆ IntermediateSeries K α 1 where
  __ := dualityLinear α
  map_lie' {z x} := by
    have hv : ∀ m : ℤ, dualityLinear α (v K α 0 m) = (α + m) • v K α 1 m := fun m ↦
      IntermediateSeries.ext <| Finsupp.ext fun i ↦ by
        simp [dualityLinear, Finsupp.onFinset_apply, Finsupp.single_apply]
        split_ifs with h <;> simp [h]
    refine lie_comp_linearMap_eq (dualityLinear α) (fun n k ↦ ?_) z x
    rw [lie_d_v, map_smul, hv (k + n), hv k, _root_.lie_smul (R := K), lie_d_v, mul_zero,
      add_zero, mul_one, smul_smul, smul_smul]; congr 1; push_cast; ring

theorem dualityHom_toFinsupp (α : K) (x : IntermediateSeries K α 0) (k : ℤ) :
    (dualityHom α x).toFinsupp k = (α + k) * x.toFinsupp k := by rfl

@[simp, grind =] theorem dualityHom_v (α : K) (k : ℤ) :
    dualityHom α (v K α 0 k) = (α + k) • v K α 1 k :=
  IntermediateSeries.ext <| Finsupp.ext fun j ↦ by
    rw [dualityHom_toFinsupp, v_toFinsupp, smul_toFinsupp, v_toFinsupp, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

theorem ker_dualityHom (α : K) :
    (dualityHom α).ker.comap (topSubmodule K α 0).incl = botSubmodule K α 0 := by
  ext ⟨x, hx⟩
  simp only [LieSubmodule.mem_comap, LieSubmodule.incl_apply, LieModuleHom.mem_ker,
    mem_botSubmodule_iff]
  refine ⟨fun h0 k ↦ ?_, fun hx' ↦ IntermediateSeries.ext <| Finsupp.ext fun k ↦ ?_⟩
  · have hk := congrArg (fun z : IntermediateSeries K α 1 ↦ z.toFinsupp k) h0
    rw [dualityHom_toFinsupp, zero_toFinsupp, zero_apply, mul_eq_zero] at hk
    exact hk.elim (fun h ↦ Or.inl ⟨trivial, h⟩) Or.inr
  · rw [dualityHom_toFinsupp, zero_toFinsupp, zero_apply, mul_eq_zero]
    exact (hx' k).elim (fun ⟨_, h⟩ ↦ Or.inl h) Or.inr

theorem range_dualityHom (α : K) : (dualityHom α).range = topSubmodule K α 1 := by
  ext y; rw [LieModuleHom.mem_range, mem_topSubmodule_iff]
  refine ⟨by rintro ⟨x, rfl⟩ _ k hk; rw [dualityHom_toFinsupp, hk, zero_mul], fun hy ↦ ?_⟩
  refine ⟨⟨Finsupp.onFinset y.toFinsupp.support (fun k ↦ (α + k)⁻¹ * y.toFinsupp k) fun _ hk ↦
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)⟩,
    IntermediateSeries.ext (Finsupp.ext fun k ↦ ?_)⟩
  change (α + k) * ((α + k)⁻¹ * y.toFinsupp k) = y.toFinsupp k
  by_cases hk : α + k = 0; · rw [hk, zero_mul, hy rfl k hk]
  · rw [mul_inv_cancel_left₀ hk]
end SubquotientDefs

end IntermediateSeries

/-- The canonical irreducible subquotient `V'_{α, β} = T_{α, β} / B_{α, β}` of
`IntermediateSeries K α β`. -/
abbrev IrreducibleIntermediate (K : Type*) [Field K] [CharZero K] (α β : K) :=
  IntermediateSeries.topSubmodule K α β ⧸ IntermediateSeries.botSubmodule K α β

namespace IrreducibleIntermediate
variable (K : Type*) [Field K] [CharZero K]
/-- The canonical basis / zero-normalized generator `v_k` (`k ∈ ℤ`) of
`IrreducibleIntermediate K α β` (zero when `α + k = 0` and `β ∈ {0, 1}`). -/
noncomputable def v (α β : K) (k : ℤ) : IrreducibleIntermediate K α β :=
  @dite _ (¬(β = 1 ∧ α + k = 0)) (Classical.propDecidable _)
    (fun h ↦ LieSubmodule.Quotient.mk' (IntermediateSeries.botSubmodule K α β)
      ⟨IntermediateSeries.v K α β k, (IntermediateSeries.v_mem_topSubmodule_iff k).mpr h⟩)
    fun _ ↦ 0
variable {K}
theorem v_eq_mk {α β : K} {k : ℤ} (hk : ¬(β = 1 ∧ α + k = 0)) :
    v K α β k = LieSubmodule.Quotient.mk' (IntermediateSeries.botSubmodule K α β)
      ⟨IntermediateSeries.v K α β k, (IntermediateSeries.v_mem_topSubmodule_iff k).mpr hk⟩ := by
  rw [v]; split_ifs; rfl

theorem v_eq_zero_of {α β : K} {k : ℤ} (h : β = 1 ∧ α + k = 0) : v K α β k = 0 := by
  by_cases hc : ¬(β = 1 ∧ α + k = 0); · exact absurd h hc
  · rw [v]; split_ifs; rfl

theorem v_ne_zero_iff (α β : K) (k : ℤ) : v K α β k ≠ 0 ↔ ¬(α + k = 0 ∧ (β = 0 ∨ β = 1)) := by
  by_cases h1 : β = 1 ∧ α + k = 0; · rw [v_eq_zero_of h1]; simp [h1.1, h1.2]
  · rw [v_eq_mk h1, ne_eq, LieSubmodule.Quotient.mk_eq_zero]
    rw [IntermediateSeries.mem_botSubmodule_iff]
    refine ⟨fun h ⟨hk, h01⟩ ↦ h01.elim (fun hβ0 ↦ h fun j ↦ ?_) (fun hβ1 ↦ h1 ⟨hβ1, hk⟩),
      fun h hbot ↦ (hbot k).elim (fun ⟨hβ0, hk⟩ ↦ h ⟨hk, Or.inl hβ0⟩) (fun hv0 ↦ by simp at hv0)⟩
    subst hβ0; by_cases hjk : j = k; · subst hjk; exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr (by rw [IntermediateSeries.v_toFinsupp, Finsupp.single_eq_of_ne hjk])

@[simp, grind =] theorem v_eq_zero_of_zero_zero : v K 0 0 0 = 0 := by
  by_contra h; exact (v_ne_zero_iff (K := K) 0 0 0).mp h ⟨by simp, Or.inl rfl⟩

@[simp, grind =] theorem v_eq_zero_of_zero_one : v K 0 1 0 = 0 := v_eq_zero_of ⟨rfl, by simp⟩

theorem v_ne_zero_of_ne_one {α β : K} {k : ℤ} (hβ : β ≠ 1) (h : α + k ≠ 0 ∨ β ≠ 0) :
    v K α β k ≠ 0 :=
  (v_ne_zero_iff α β k).mpr fun ⟨hk, hβ01⟩ ↦ hβ01.elim (fun hβ0 ↦ h.elim (· hk) (· hβ0)) hβ

private abbrev S (α β : K) := {k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))}

private noncomputable def reprFun (α β : K) :
    IrreducibleIntermediate K α β →ₗ[K] (S (K := K) α β →₀ K) :=
  (IntermediateSeries.botSubmodule K α β).toSubmodule.liftQ
    ((Finsupp.lcomapDomain (Subtype.val : S (K := K) α β → ℤ) Subtype.val_injective).comp
      ({ toFun := fun x ↦ x.val.toFinsupp, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun r x ↦ by
           change (r • x.val).toFinsupp = r • x.val.toFinsupp; simp } :
        IntermediateSeries.topSubmodule K α β →ₗ[K] (ℤ →₀ K)))
    fun x hx ↦ by
      rw [LinearMap.mem_ker]; ext ⟨k, hk⟩; change x.val.toFinsupp k = 0
      exact (hx k).elim (fun ⟨hβ, hα⟩ ↦ absurd ⟨hα, Or.inl hβ⟩ hk) id

private lemma reprFun_mk (α β : K)
    (x : IntermediateSeries.topSubmodule K α β) (i : S (K := K) α β) :
    reprFun α β (LieSubmodule.Quotient.mk x) i = x.val.toFinsupp i.val := by
  change (Finsupp.lcomapDomain (R := K) Subtype.val Subtype.val_injective x.val.toFinsupp) i = _
  rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

private noncomputable def reprEquiv (α β : K) :
    IrreducibleIntermediate K α β ≃ₗ[K] (S (K := K) α β →₀ K) :=
  LinearEquiv.ofLinearMap (reprFun α β)
    ((IntermediateSeries.botSubmodule K α β).toSubmodule.mkQ.comp <| LinearMap.codRestrict
      (IntermediateSeries.topSubmodule K α β).toSubmodule
      ((IntermediateSeries.ofFinsupp K α β).toLinearMap.comp
        (Finsupp.lmapDomain (M := K) (R := K) (Subtype.val : S (K := K) α β → ℤ)))
      fun f ↦ (IntermediateSeries.mem_topSubmodule_iff).mpr fun hβ k hk ↦ by
        refine Finsupp.mapDomain_of_notMem_range f k ?_
        rintro ⟨⟨_, hm⟩, heq⟩; dsimp at heq; exact hm ⟨heq ▸ hk, Or.inr hβ⟩)
    (LinearMap.ext fun f ↦ Finsupp.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change reprFun α β (LieSubmodule.Quotient.mk _) i = f i; rw [reprFun_mk]
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective f i)
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H x =>
      change LieSubmodule.Quotient.mk _ = LieSubmodule.Quotient.mk x
      rw [Submodule.Quotient.eq, LieSubmodule.mem_toSubmodule,
        IntermediateSeries.mem_botSubmodule_iff]
      intro k; by_cases hk : ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))
      · right; change (Finsupp.mapDomain Subtype.val (reprFun α β (LieSubmodule.Quotient.mk x)))
          (Subtype.val (⟨k, hk⟩ : S (K := K) α β)) - x.val.toFinsupp k = 0
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, reprFun_mk, sub_self]
      · push Not at hk; rcases hk.2 with rfl | rfl; · exact Or.inl ⟨rfl, hk.1⟩
        · right; have hmem : k ∉ Set.range (Subtype.val : S (K := K) α 1 → ℤ) := by
            rintro ⟨⟨_, hm⟩, heq⟩; dsimp at heq; exact hm ⟨heq ▸ hk.1, Or.inr rfl⟩
          change (Finsupp.mapDomain Subtype.val (reprFun α _ (LieSubmodule.Quotient.mk x))) k -
            x.val.toFinsupp k = 0
          rw [Finsupp.mapDomain_of_notMem_range (reprFun α _ (LieSubmodule.Quotient.mk x)) k hmem,
            (IntermediateSeries.mem_topSubmodule_iff.mp x.property) rfl k hk.1, sub_self])
variable (K)
/-- Canonical `K`-basis of `IrreducibleIntermediate K α β` indexed by
`{k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))}`, sending `k ↦ v K α β k`. -/
noncomputable def basis (α β : K) :
    Module.Basis {k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))} K (IrreducibleIntermediate K α β) :=
  Module.Basis.ofRepr (reprEquiv α β)
variable {K}
@[simp, grind =] theorem basis_apply (α β : K)
    (i : {k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))}) : basis K α β i = v K α β i.val := by
  rw [v_eq_mk (fun ⟨h1, h0⟩ ↦ i.property ⟨h0, Or.inr h1⟩), basis]
  change (reprEquiv α β).symm (Finsupp.single i 1) = _
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _; congr 1; apply Subtype.ext
  apply IntermediateSeries.ext; exact Finsupp.mapDomain_single

theorem basis_repr_mk (α β : K) (x : IntermediateSeries.topSubmodule K α β)
    (i : {k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))}) :
    (basis K α β).repr (LieSubmodule.Quotient.mk x) i = x.val.toFinsupp i.val := reprFun_mk α β x i

instance instModuleFree (α β : K) : Module.Free K (IrreducibleIntermediate K α β) :=
  Module.Free.of_basis (basis K α β)

/-- `IrreducibleIntermediate K α β` is nontrivial for all `α, β : K`. -/
theorem nontrivial (α β : K) : Nontrivial (IrreducibleIntermediate K α β) := by
  by_cases h0 : α + (0 : ℤ) = 0
  · refine ⟨⟨v K α β 1, 0, (v_ne_zero_iff α β 1).mpr fun ⟨h1, _⟩ ↦ (one_ne_zero : (1 : K) ≠ 0) ?_⟩⟩
    rw [Int.cast_zero, add_zero] at h0; rw [Int.cast_one, h0, zero_add] at h1; exact h1
  · exact ⟨⟨v K α β 0, 0, (v_ne_zero_iff α β 0).mpr fun ⟨h, _⟩ ↦ h0 h⟩⟩

instance instNontrivial (α β : K) : Nontrivial (IrreducibleIntermediate K α β) := nontrivial α β

section ActionAndWeights
variable {α β : K}
@[simp, grind =] theorem lie_c (x : IrreducibleIntermediate K α β) : ⁅c K, x⁆ = 0 := by
  induction x using Submodule.Quotient.induction_on with | H y =>
  change LieSubmodule.Quotient.mk' (IntermediateSeries.botSubmodule K α β) ⁅c K, y⁆ = 0
  rw [show ⁅c K, y⁆ = 0 from Subtype.ext (IntermediateSeries.lie_c y.val), map_zero]

/-- Action of `d_n` on `IrreducibleIntermediate.v K α β k` when `¬(β = 1 ∧ α + k = 0)`. -/
theorem lie_d_v {n k : ℤ} (hk : ¬(β = 1 ∧ α + k = 0)) :
    ⁅d K n, v K α β k⁆ = (α + k + n * β) • v K α β (k + n) := by
  rw [v_eq_mk hk]
  change LieSubmodule.Quotient.mk' (IntermediateSeries.botSubmodule K α β)
    ⁅d K n, ⟨IntermediateSeries.v K α β k, _⟩⁆ = _
  by_cases hkn : ¬(β = 1 ∧ α + (k + n : ℤ) = 0)
  · rw [v_eq_mk hkn, ← map_smul]; congr 1; exact Subtype.ext (by simp [IntermediateSeries.lie_d_v])
  · push Not at hkn
    have hcoeff : α + k + n * β = 0 := by
      rw [hkn.1, mul_one, add_assoc, ← Int.cast_add]; exact hkn.2
    have hzero : (⁅d K n, (⟨IntermediateSeries.v K α β k,
        (IntermediateSeries.v_mem_topSubmodule_iff k).mpr hk⟩ :
        IntermediateSeries.topSubmodule K α β)⁆) = 0 := Subtype.ext <| by
      change ⁅d K n, IntermediateSeries.v K α β k⁆ = 0
      rw [IntermediateSeries.lie_d_v, hcoeff, zero_smul]
    rw [hzero, map_zero, hcoeff, zero_smul]

/-- Action of `d_n` on `IrreducibleIntermediate.v K α β k` when `β ≠ 1`. -/
theorem lie_d_v_of_ne_one (hβ : β ≠ 1) (n k : ℤ) :
    ⁅d K n, v K α β k⁆ = (α + k + n * β) • v K α β (k + n) := lie_d_v fun h ↦ hβ h.1

/-- Unconditional action of `d_0` on `IrreducibleIntermediate.v K α β k`. -/
theorem lie_d_zero_v (k : ℤ) : ⁅d K 0, v K α β k⁆ = (α + k) • v K α β k := by
  by_cases hk : ¬(β = 1 ∧ α + k = 0); · simpa using lie_d_v (n := 0) (k := k) hk
  · push Not at hk; rw [v_eq_zero_of hk, _root_.lie_zero, hk.2, zero_smul]

private lemma basis_repr_lie_d_zero (x : IrreducibleIntermediate K α β) (i : S (K := K) α β) :
    (basis K α β).repr ⁅d K 0, x⁆ i = (α + i.val) * (basis K α β).repr x i := by
  induction x using Submodule.Quotient.induction_on with | H y =>
  change (basis K α β).repr (LieSubmodule.Quotient.mk ⁅d K 0, y⁆) i =
    (α + i.val) * (basis K α β).repr (LieSubmodule.Quotient.mk y) i
  rw [basis_repr_mk, basis_repr_mk, LieSubmodule.coe_bracket]
  exact IntermediateSeries.lie_d_zero_toFinsupp _ _

/-- The `(α + k)`-eigenspace of `d_0` on `IrreducibleIntermediate K α β` equals the span of
`IrreducibleIntermediate.v K α β k` (which is `⊥` when `α + k = 0` and `β ∈ {0, 1}`). -/
theorem eigenspace_d_zero (k : ℤ) :
    (LieModule.toEnd K (Virasoro K) (IrreducibleIntermediate K α β) (d K 0)).eigenspace (α + k) =
      Submodule.span K {v K α β k} := by
  ext x; rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
  rw [Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ by rw [← hr, lie_smul, lie_d_zero_v, smul_comm]⟩
  have hcoeff : ∀ i : S (K := K) α β, i.val ≠ k → (basis K α β).repr x i = 0 := fun i hik ↦ by
    have hi := congrArg (fun z ↦ (basis K α β).repr z i) hx
    rw [basis_repr_lie_d_zero, map_smul, smul_apply, smul_eq_mul] at hi
    have hdiff : ((i.val - k : ℤ) : K) * (basis K α β).repr x i = 0 := by
      calc ((i.val - k : ℤ) : K) * (basis K α β).repr x i
          = (α + i.val) * (basis K α β).repr x i - (α + k) * (basis K α β).repr x i := by
            rw [Int.cast_sub]; ring
        _ = 0 := sub_eq_zero.mpr hi
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hik))
  by_cases hk : ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))
  · refine ⟨(basis K α β).repr x ⟨k, hk⟩, (basis K α β).repr.injective ?_⟩
    ext i; rw [map_smul, ← basis_apply α β ⟨k, hk⟩, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hik : i = ⟨k, hk⟩; · subst hik; simp
    · rw [Finsupp.single_eq_of_ne hik]; exact (hcoeff i (fun h ↦ hik (Subtype.ext h))).symm
  · refine ⟨0, ?_⟩; rw [zero_smul]; apply (basis K α β).repr.injective; ext i
    rw [map_zero, zero_apply]; exact (hcoeff i (fun h ↦ hk (h ▸ i.property))).symm
end ActionAndWeights

section IsomorphismsAndIrreducibility
private noncomputable def shiftTopEquiv (α β : K) (m : ℤ) :
    IntermediateSeries.topSubmodule K α β ≃ₗ⁅K,Virasoro K⁆
      IntermediateSeries.topSubmodule K (α + m) β :=
  let ψ := IntermediateSeries.shiftEquiv α β m
  have hmem : ∀ x, x ∈ IntermediateSeries.topSubmodule K α β ↔
      ψ x ∈ IntermediateSeries.topSubmodule K (α + m) β := fun x ↦ by
    simp only [IntermediateSeries.mem_topSubmodule_iff]
    refine ⟨fun hx hβ j hj ↦ ?_, fun hx hβ k hk ↦ ?_⟩
    · rw [IntermediateSeries.shiftEquiv_toFinsupp]
      exact hx hβ (j + m) (by rw [← hj, Int.cast_add]; ring)
    · have h := hx hβ (k - m) (by rw [← hk, Int.cast_sub]; ring)
      rwa [IntermediateSeries.shiftEquiv_toFinsupp, sub_add_cancel] at h
  { toFun := fun x ↦ ⟨ψ x.val, (hmem x.val).mp x.property⟩
    invFun := fun y ↦ ⟨ψ.symm y.val, (hmem (ψ.symm y.val)).mpr (by simp)⟩
    left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.val)
    map_add' := fun x₁ x₂ ↦ Subtype.ext (ψ.map_add x₁.val x₂.val)
    map_smul' := fun r x ↦ Subtype.ext (ψ.map_smul r x.val)
    map_lie' := fun {z x} ↦ Subtype.ext (ψ.toLieModuleHom.map_lie z x.val) }

/-- Shift isomorphism `V'_{α, β} ≃ V'_{α + m, β}` induced by `IntermediateSeries.shiftEquiv`. -/
noncomputable def shiftEquiv (α β : K) (m : ℤ) :
    IrreducibleIntermediate K α β ≃ₗ⁅K,Virasoro K⁆ IrreducibleIntermediate K (α + m) β :=
  lieQuotientEquiv (shiftTopEquiv α β m) _ _ <| by
    ext ⟨y, hy⟩; simp only [LieSubmodule.mem_map, LieModuleEquiv.coe_coe]
    rw [IntermediateSeries.mem_botSubmodule_iff]
    refine ⟨?_, fun hybot ↦ ⟨(shiftTopEquiv α β m).symm ⟨y, hy⟩, fun k ↦ ?_,
      (shiftTopEquiv α β m).apply_symm_apply ⟨y, hy⟩⟩⟩
    · rintro ⟨⟨x, _⟩, hxbot, heq⟩ j
      have hxy : y = IntermediateSeries.shiftEquiv α β m x := (congrArg Subtype.val heq).symm
      change β = 0 ∧ α + m + j = 0 ∨ y.toFinsupp j = 0
      rw [hxy, IntermediateSeries.shiftEquiv_toFinsupp]
      exact (hxbot (j + m)).elim
        (fun ⟨hβ, hk⟩ ↦ Or.inl ⟨hβ, by rw [← hk, Int.cast_add]; ring⟩) Or.inr
    · have hval : ((shiftTopEquiv α β m).symm ⟨y, hy⟩).val =
          (IntermediateSeries.shiftEquiv α β m).symm y := rfl
      rw [hval, IntermediateSeries.shiftEquiv_symm_toFinsupp]
      exact (hybot (k - m)).elim
        (fun ⟨hβ, hk⟩ ↦ Or.inl ⟨hβ, by rw [← hk, Int.cast_sub]; ring⟩) Or.inr

@[simp, grind =] theorem shiftEquiv_v (α β : K) (m k : ℤ) :
    shiftEquiv α β m (v K α β k) = v K (α + m) β (k - m) := by
  by_cases hk : ¬(β = 1 ∧ α + k = 0)
  · have hk' : ¬(β = 1 ∧ (α + m) + (k - m : ℤ) = 0) := fun ⟨hβ, h0⟩ ↦
      hk ⟨hβ, by rw [← h0, Int.cast_sub]; ring⟩
    rw [v_eq_mk hk, v_eq_mk hk']
    change LieSubmodule.Quotient.mk (shiftTopEquiv α β m ⟨IntermediateSeries.v K α β k, _⟩) =
      LieSubmodule.Quotient.mk ⟨IntermediateSeries.v K (α + m) β (k - m), _⟩
    congr 1; exact Subtype.ext (IntermediateSeries.shiftEquiv_v α β m k)
  · push Not at hk
    have hk' : β = 1 ∧ (α + m) + (k - m : ℤ) = 0 := ⟨hk.1, by rw [← hk.2, Int.cast_sub]; ring⟩
    rw [v_eq_zero_of hk, v_eq_zero_of hk', map_zero]

@[simp, grind =] theorem shiftEquiv_symm_v (α β : K) (m k : ℤ) :
    (shiftEquiv α β m).symm (v K (α + m) β k) = v K α β (k + m) :=
  (shiftEquiv α β m).symm_apply_eq.mpr (by rw [shiftEquiv_v, add_sub_cancel_right])

/-- When `IntermediateSeries K α β` is already irreducible (`α ∉ ℤ` or `β ∉ {0, 1}`),
`IrreducibleIntermediate K α β` is canonically isomorphic to `IntermediateSeries K α β`. -/
noncomputable def equivIntermediateSeries {α β : K}
    (h : (∀ m : ℤ, α ≠ (m : K)) ∨ (β ≠ 0 ∧ β ≠ 1)) :
    IrreducibleIntermediate K α β ≃ₗ⁅K,Virasoro K⁆ IntermediateSeries K α β :=
  have ht := IntermediateSeries.topSubmodule_eq_top (h.elim Or.inl fun ⟨_, h1⟩ ↦ Or.inr h1)
  have hb := IntermediateSeries.botSubmodule_eq_bot (h.elim Or.inl fun ⟨h0, _⟩ ↦ Or.inr h0)
  (lieQuotEquivOfEqBot _ hb).trans
    ((lieSubmoduleEquivOfEq _ ⊤ ht).trans (LieModuleEquiv.ofTop K (Virasoro K) _))

@[simp, grind =] theorem equivIntermediateSeries_v {α β : K}
    (h : (∀ m : ℤ, α ≠ (m : K)) ∨ (β ≠ 0 ∧ β ≠ 1)) (k : ℤ) :
    equivIntermediateSeries h (v K α β k) = IntermediateSeries.v K α β k := by
  have hk : ¬(β = 1 ∧ α + k = 0) := fun ⟨h1, h0⟩ ↦
    h.elim (fun hα ↦ hα (-k) (by rw [Int.cast_neg, ← add_eq_zero_iff_eq_neg]; exact h0))
      (fun ⟨_, hβ1⟩ ↦ hβ1 h1)
  rw [v_eq_mk hk]; rfl

@[simp, grind =] theorem equivIntermediateSeries_symm_v {α β : K}
    (h : (∀ m : ℤ, α ≠ (m : K)) ∨ (β ≠ 0 ∧ β ≠ 1)) (k : ℤ) :
    (equivIntermediateSeries h).symm (IntermediateSeries.v K α β k) = v K α β k :=
  (equivIntermediateSeries h).symm_apply_eq.mpr (equivIntermediateSeries_v h k).symm
variable (K)
/-- Canonical isomorphism
`IrreducibleIntermediate K 0 0 ≃ IntermediateSeries K 0 0 ⧸ zeroLine K`. -/
noncomputable def equivQuotientZeroLine :
    IrreducibleIntermediate K 0 0 ≃ₗ⁅K,Virasoro K⁆
      (IntermediateSeries K 0 0 ⧸ IntermediateSeries.zeroLine K) :=
  let ht := IntermediateSeries.topSubmodule_eq_top (K := K) (α := 0) (β := 0) (Or.inr zero_ne_one)
  let eTop := (lieSubmoduleEquivOfEq _ ⊤ ht).trans
    (LieModuleEquiv.ofTop K (Virasoro K) (IntermediateSeries K 0 0))
  lieQuotientEquiv eTop (IntermediateSeries.botSubmodule K 0 0)
      (IntermediateSeries.zeroLine K) <| by
    ext x; simp only [LieSubmodule.mem_map, LieModuleEquiv.coe_coe,
      IntermediateSeries.mem_botSubmodule_iff, IntermediateSeries.mem_zeroLine_iff]
    refine ⟨by rintro ⟨y, hy, rfl⟩ k hk; exact (hy k).elim (fun ⟨_, h0⟩ ↦
      absurd (by simpa using h0 : (k : K) = 0) (Int.cast_ne_zero.mpr hk)) id,
      fun hx ↦ ⟨eTop.symm x, fun k ↦ ?_, eTop.apply_symm_apply x⟩⟩
    by_cases hk0 : k = 0; · left; subst hk0; exact ⟨trivial, by simp⟩
    · right; exact hx k hk0
variable {K}
@[simp, grind =] theorem equivQuotientZeroLine_v (k : ℤ) :
    equivQuotientZeroLine K (v K 0 0 k) =
      LieSubmodule.Quotient.mk (IntermediateSeries.v K 0 0 k) := by rw [v_eq_mk (by simp)]; rfl

theorem equivQuotientZeroLine_symm_mk_v (k : ℤ) :
    (equivQuotientZeroLine K).symm (LieSubmodule.Quotient.mk (IntermediateSeries.v K 0 0 k)) =
      v K 0 0 k := (equivQuotientZeroLine K).symm_apply_eq.mpr (equivQuotientZeroLine_v k).symm
variable (K)
/-- Canonical isomorphism `IrreducibleIntermediate K 0 1 ≃ codimOneSubmodule K`. -/
noncomputable def equivCodimOneSubmodule :
    IrreducibleIntermediate K 0 1 ≃ₗ⁅K,Virasoro K⁆ IntermediateSeries.codimOneSubmodule K :=
  let hb := IntermediateSeries.botSubmodule_eq_bot (K := K) (α := 0) (β := 1) (Or.inr one_ne_zero)
  (lieQuotEquivOfEqBot _ hb).trans (lieSubmoduleEquivOfEq _ _
    (by ext x; simp [IntermediateSeries.mem_topSubmodule_iff,
      IntermediateSeries.mem_codimOneSubmodule_iff]))
variable {K}
theorem equivCodimOneSubmodule_v {k : ℤ} (hk : k ≠ 0) :
    (equivCodimOneSubmodule K (v K 0 1 k) : IntermediateSeries K 0 1) =
      IntermediateSeries.v K 0 1 k := by
  rw [v_eq_mk (fun ⟨_, h0⟩ ↦ hk (by simpa using h0))]; rfl

theorem equivCodimOneSubmodule_symm_v {k : ℤ} (hk : k ≠ 0) :
    (equivCodimOneSubmodule K).symm
      ⟨IntermediateSeries.v K 0 1 k, (IntermediateSeries.v_mem_codimOneSubmodule_iff k).mpr hk⟩ =
      v K 0 1 k :=
  (equivCodimOneSubmodule K).symm_apply_eq.mpr (Subtype.ext (equivCodimOneSubmodule_v hk).symm)

/-- For every `α, β : K` over a characteristic-zero field `K`, `IrreducibleIntermediate K α β`
is an irreducible `LieAlgebra.Virasoro K`-module. -/
theorem isIrreducible (α β : K) :
    LieModule.IsIrreducible K (Virasoro K) (IrreducibleIntermediate K α β) := by
  by_cases h : (∀ m : ℤ, α ≠ (m : K)) ∨ (β ≠ 0 ∧ β ≠ 1)
  · exact isIrreducible_of_equiv (equivIntermediateSeries h)
      ((IntermediateSeries.isIrreducible_iff α β).mpr h)
  · push Not at h; rcases h with ⟨⟨m, rfl⟩, hβ⟩
    refine isIrreducible_of_equiv ((zero_add (m : K)) ▸ shiftEquiv 0 β m).symm ?_
    by_cases hβ0 : β = 0
    · subst hβ0; exact isIrreducible_of_equiv (equivQuotientZeroLine K)
        IntermediateSeries.isIrreducible_quotient_zeroLine
    · have hβ1 : β = 1 := hβ hβ0; subst hβ1
      exact isIrreducible_of_equiv (equivCodimOneSubmodule K)
        IntermediateSeries.isIrreducible_codimOneSubmodule

instance instIsIrreducible (α β : K) :
    LieModule.IsIrreducible K (Virasoro K) (IrreducibleIntermediate K α β) := isIrreducible α β

/-- Duality isomorphism `IrreducibleIntermediate K α 0 ≃ IrreducibleIntermediate K α 1` induced
by `IntermediateSeries.dualityHom α`, sending `v_k ↦ (α + k) • v_k`. -/
noncomputable def zeroEquivOne (α : K) :
    IrreducibleIntermediate K α 0 ≃ₗ⁅K,Virasoro K⁆ IrreducibleIntermediate K α 1 :=
  let ht0 := IntermediateSeries.topSubmodule_eq_top (K := K) (α := α) (β := 0) (Or.inr zero_ne_one)
  let hb1 := IntermediateSeries.botSubmodule_eq_bot (K := K) (α := α) (β := 1) (Or.inr one_ne_zero)
  let eTop := (lieSubmoduleEquivOfEq _ ⊤ ht0).trans
    (LieModuleEquiv.ofTop K (Virasoro K) (IntermediateSeries K α 0))
  let f : IntermediateSeries.topSubmodule K α 0 →ₗ⁅K,Virasoro K⁆ IntermediateSeries K α 1 :=
    (IntermediateSeries.dualityHom α).comp (eTop : _ →ₗ⁅K,Virasoro K⁆ _)
  have hker : f.ker = IntermediateSeries.botSubmodule K α 0 := by
    rw [← IntermediateSeries.ker_dualityHom α]; rfl
  have hrange : f.range = IntermediateSeries.topSubmodule K α 1 := by
    ext y; rw [← IntermediateSeries.range_dualityHom α, LieModuleHom.mem_range,
      LieModuleHom.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨eTop x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨eTop.symm x, by simpa [f] using hx⟩⟩
  (lieQuotientEquiv LieModuleEquiv.refl _ f.ker
    (by change LieSubmodule.map LieModuleHom.id _ = _; rw [LieSubmodule.map_id, hker])).trans
    ((lieQuotKerEquivRange f).trans
      ((lieSubmoduleEquivOfEq f.range (IntermediateSeries.topSubmodule K α 1) hrange).trans
        (lieQuotEquivOfEqBot (IntermediateSeries.botSubmodule K α 1) hb1).symm))

@[simp, grind =] theorem zeroEquivOne_v (α : K) (k : ℤ) :
    zeroEquivOne α (v K α 0 k) = (α + k) • v K α 1 k := by
  rw [v_eq_mk (fun ⟨h, _⟩ ↦ zero_ne_one h)]
  by_cases h1 : ¬((1 : K) = 1 ∧ α + k = 0)
  · rw [v_eq_mk h1]
    have hmem : IntermediateSeries.dualityHom α (IntermediateSeries.v K α 0 k) ∈
        IntermediateSeries.topSubmodule K α 1 := by
      rw [← IntermediateSeries.range_dualityHom]; exact ⟨_, rfl⟩
    change LieSubmodule.Quotient.mk' (IntermediateSeries.botSubmodule K α 1)
      (⟨IntermediateSeries.dualityHom α (IntermediateSeries.v K α 0 k), hmem⟩ :
        IntermediateSeries.topSubmodule K α 1) =
      (α + k) • LieSubmodule.Quotient.mk' (IntermediateSeries.botSubmodule K α 1) _
    rw [← map_smul]; congr 1; exact Subtype.ext (IntermediateSeries.dualityHom_v α k)
  · push Not at h1; rw [v_eq_zero_of h1, smul_zero]
    have h0 : IntermediateSeries.dualityHom α (IntermediateSeries.v K α 0 k) = 0 := by
      rw [IntermediateSeries.dualityHom_v, h1.2, zero_smul]
    have hmem : IntermediateSeries.dualityHom α (IntermediateSeries.v K α 0 k) ∈
        IntermediateSeries.topSubmodule K α 1 := by
      rw [h0]; exact (IntermediateSeries.topSubmodule K α 1).zero_mem
    change LieSubmodule.Quotient.mk (⟨IntermediateSeries.dualityHom α
      (IntermediateSeries.v K α 0 k), hmem⟩ : IntermediateSeries.topSubmodule K α 1) = 0
    rw [show (⟨IntermediateSeries.dualityHom α (IntermediateSeries.v K α 0 k), hmem⟩ :
      IntermediateSeries.topSubmodule K α 1) = 0 from Subtype.ext h0]; rfl

theorem zeroEquivOne_symm_v (α : K) {k : ℤ} (hk : α + k ≠ 0) :
    (zeroEquivOne α).symm (v K α 1 k) = (α + k)⁻¹ • v K α 0 k :=
  (zeroEquivOne α).symm_apply_eq.mpr <| by
    rw [map_smul, zeroEquivOne_v, smul_smul, inv_mul_cancel₀ hk, one_smul]
end IsomorphismsAndIrreducibility
end IrreducibleIntermediate
end Virasoro
end LieAlgebra
