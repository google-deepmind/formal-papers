module

public import PaperLib.Analysis.CStarAlgebra.MaximalTensor.Basic

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean

/-!
# Infinite Maximal $C^*$-Tensor Powers, Symmetric States, and Stone–Weierstrass Density
This module develops the countably infinite Guichardet–Takesaki maximal $C^*$-tensor power
$D^{\otimes_{\max} \infty} = D^{\otimes_{\max} \mathbb{N}}$ (`CStarAlgebra.MaxTensorInf D`) of a
unital complex $C^*$-algebra $D$ as the $C^*$-inductive limit of its finite maximal tensor powers
$D^{\otimes_{\max} n}$ (`CStarAlgebra.MaxTensorPow D n`), proves Hahn–Banach state extension along
canonical prefix embeddings, characterizes permutation-invariant states on
$D^{\otimes_{\max} \infty}$ via the finite symmetric groups $S_n$, and establishes norm density of
symmetric product-state evaluations in $C(K(D), \mathbb{C})$.

## Main declarations
* `CStarAlgebra.MaxTensorInf`, `CStarAlgebra.includeFinitePow`,
  `CStarAlgebra.includeFinitePow_comp_castLeHom`, `CStarAlgebra.norm_includeFinitePow`,
  `CStarAlgebra.isometry_includeFinitePow`, `CStarAlgebra.includeFinitePow_injective`,
  `CStarAlgebra.maxTensorPowZeroEquiv`,
  `CStarAlgebra.not_injective_includeFinitePow_zero_of_subsingleton`: infinite maximal $C^*$-tensor
  power, prefix embeddings, isometricity under `1 ≤ n ∨ Nontrivial D`, and sharpness at `n = 0`.
* `CStarAlgebra.range_includeFinitePow_mono`, `CStarAlgebra.dense_iUnion_range_includeFinitePow`,
  `CStarAlgebra.maxTensorInf_hom_ext`, `CStarAlgebra.liftFinitePowCone`,
  `CStarAlgebra.liftFinitePowConeEquiv`: inductive-limit density and universal cone property.
* `CStarAlgebra.productState_includeFinitePow`,
  `CStarAlgebra.exists_stateSpace_extension_includeFinitePow`,
  `CStarAlgebra.stateSpace_maxTensorInf_eq_empty_of_subsingleton`: product-state compatibility and
  Hahn–Banach state extension from $K(D^{\otimes_{\max} n})$ to $K(D^{\otimes_{\max} \infty})$.
* `CStarAlgebra.IsSymmetricState`, `CStarAlgebra.finPermExtend`,
  `CStarAlgebra.reindexEquiv_finPermExtend_includeFinitePow`,
  `CStarAlgebra.isSymmetricState_iff_forall_permAut`, `CStarAlgebra.isSymmetricState_productState`,
  `CStarAlgebra.isClosed_setOf_isSymmetricState`,
  `CStarAlgebra.isCompact_stateSpace_inter_isSymmetricState`,
  `CStarAlgebra.convex_stateSpace_inter_isSymmetricState`: permutation-invariant states, finite
  $S_n$ characterization, and weak-$*$ compactness and convexity of the symmetric state space.
* `CStarAlgebra.productState_star`, `CStarAlgebra.productState_reindexHom_mul_of_disjoint`,
  `CStarAlgebra.denseRange_productStateEvalContinuousMap_nat`: $*$-preservation, disjoint-support
  multiplicativity, and Stone–Weierstrass density in $C(K(D), \mathbb{C})$.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section
open Set Filter WeakDual TopologicalSpace
open scoped ComplexOrder CStarAlgebra Topology

universe u v w

namespace CStarAlgebra

/-! ### 1. Infinite Maximal Tensor Power and $C^*$-Inductive-Limit Structure -/

/-- The countably infinite maximal $C^*$-tensor power $D^{\otimes_{\max} \infty} \coloneqq
D^{\otimes_{\max} \mathbb{N}}$ of a unital complex $C^*$-algebra `D`, residing in `Type u`. -/
abbrev MaxTensorInf (D : Type u) [CStarAlgebra D] : Type u := MaxTensor ℕ D

section PrefixEmbeddings
variable {D : Type u} [CStarAlgebra D]
/-- Canonical prefix unital $*$-homomorphism $D^{\otimes_{\max} n} \to D^{\otimes_{\max} \infty}$
embedding the first `n` tensor factors into sites `{0, …, n - 1} ⊆ ℕ`. -/
def includeFinitePow (n : ℕ) : MaxTensorPow D n →⋆ₐ[ℂ] MaxTensorInf D :=
  reindexHom Fin.valEmbedding

/-- Definitional formula for `includeFinitePow`. -/
theorem includeFinitePow_def (n : ℕ) :
    includeFinitePow (D := D) n = reindexHom Fin.valEmbedding := by rfl

@[simp, grind =] theorem includeFinitePow_includeCopy (n : ℕ) (i : Fin n) (a : D) :
    includeFinitePow n (includeCopy i a) = includeCopy (i : ℕ) a :=
  reindexHom_includeCopy Fin.valEmbedding i a

@[simp] theorem includeFinitePow_comp_includeCopy (n : ℕ) (i : Fin n) :
    (includeFinitePow (D := D) n).comp (includeCopy i) = includeCopy (i : ℕ) :=
  StarAlgHom.ext (includeFinitePow_includeCopy n i)

/-- Prefix embeddings commute with finite transition homomorphisms `castLeHom`. -/
@[simp] theorem includeFinitePow_comp_castLeHom {m n : ℕ} (h : m ≤ n) :
    (includeFinitePow (D := D) n).comp (castLeHom h) = includeFinitePow m :=
  maxTensor_hom_ext fun i a ↦ by simp

@[simp, grind =] theorem includeFinitePow_castLeHom {m n : ℕ} (h : m ≤ n)
    (x : MaxTensorPow D m) : includeFinitePow n (castLeHom h x) = includeFinitePow m x :=
  DFunLike.congr_fun (includeFinitePow_comp_castLeHom h) x

/-- Action of `includeFinitePow n` on elementary finite-support products. -/
theorem includeFinitePow_prodIncludeCopy (n : ℕ) (s : Finset (Fin n)) (a : ℕ → D) :
    includeFinitePow n (prodIncludeCopy s (a ∘ Fin.valEmbedding)) =
      prodIncludeCopy (s.map Fin.valEmbedding) a :=
  reindexHom_prodIncludeCopy Fin.valEmbedding s a

/-- **Isometricity of `includeFinitePow`**: whenever `1 ≤ n ∨ Nontrivial D`, `includeFinitePow n`
preserves norms. -/
theorem norm_includeFinitePow {n : ℕ} (h : 1 ≤ n ∨ Nontrivial D) (x : MaxTensorPow D n) :
    ‖includeFinitePow n x‖ = ‖x‖ := by
  rw [includeFinitePow_def]
  exact norm_reindexHom Fin.valEmbedding (h.imp (fun hn ↦ ⟨⟨0, hn⟩⟩) id) x

/-- Whenever `1 ≤ n ∨ Nontrivial D`, `includeFinitePow n` is an isometry. -/
theorem isometry_includeFinitePow {n : ℕ} (h : 1 ≤ n ∨ Nontrivial D) :
    Isometry (includeFinitePow (D := D) n) :=
  AddMonoidHomClass.isometry_of_norm (includeFinitePow n) (norm_includeFinitePow h)

/-- Whenever `1 ≤ n ∨ Nontrivial D`, `includeFinitePow n` is injective. -/
theorem includeFinitePow_injective {n : ℕ} (h : 1 ≤ n ∨ Nontrivial D) :
    Function.Injective (includeFinitePow (D := D) n) := (isometry_includeFinitePow h).injective
end PrefixEmbeddings

section ZeroSharpness
/-- Canonical unital $*$-isomorphism $D^{\otimes_{\max} 0} \simeq_* \mathbb{C}$ for any unital
complex $C^*$-algebra `D` (including subsingleton `D`). -/
def maxTensorPowZeroEquiv (D : Type u) [CStarAlgebra D] : MaxTensorPow D 0 ≃⋆ₐ[ℂ] ℂ :=
  let fwd : MaxTensorPow D 0 →⋆ₐ[ℂ] ℂ := liftMaxTensor Fin.elim0 fun i ↦ Fin.elim0 i
  let bwd : ℂ →⋆ₐ[ℂ] MaxTensorPow D 0 :=
    { Algebra.ofId ℂ (MaxTensorPow D 0) with
      map_star' := fun c ↦ by
        change algebraMap ℂ (MaxTensorPow D 0) (star c) =
          star (algebraMap ℂ (MaxTensorPow D 0) c)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one] }
  StarAlgEquiv.ofStarAlgHom fwd bwd (maxTensor_hom_ext fun i ↦ Fin.elim0 i)
    (StarAlgHom.ext fun c ↦ by
      change fwd (algebraMap ℂ (MaxTensorPow D 0) c) = c; rw [AlgHomClass.commutes]; rfl)

@[simp, grind =] theorem maxTensorPowZeroEquiv_symm_apply {D : Type u} [CStarAlgebra D] (c : ℂ) :
    (maxTensorPowZeroEquiv D).symm c = algebraMap ℂ (MaxTensorPow D 0) c := by rfl

/-- `MaxTensorPow D 0` is always nontrivial (`1 ≠ 0`), even when `D` is subsingleton. -/
theorem nontrivial_maxTensorPow_zero (D : Type u) [CStarAlgebra D] :
    Nontrivial (MaxTensorPow D 0) := (maxTensorPowZeroEquiv D).symm.injective.nontrivial

/-- When `D` is subsingleton, `MaxTensorInf D` is subsingleton because site `0` embeds `D`
unitally. -/
theorem subsingleton_maxTensorInf_of_subsingleton (D : Type u) [CStarAlgebra D] [Subsingleton D] :
    Subsingleton (MaxTensorInf D) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (includeCopy (D := D) (0 : ℕ)), ← map_one (includeCopy (D := D) (0 : ℕ)),
    Subsingleton.elim (0 : D) 1]

/-- **Sharpness of `1 ≤ n ∨ Nontrivial D` (injectivity)**: when `D` is subsingleton,
`includeFinitePow 0` maps `MaxTensorPow D 0 ≃ ℂ` into subsingleton `MaxTensorInf D`. -/
theorem not_injective_includeFinitePow_zero_of_subsingleton (D : Type u) [CStarAlgebra D]
    [Subsingleton D] : ¬ Function.Injective (includeFinitePow (D := D) 0) := by
  have _ : Subsingleton (MaxTensorInf D) := subsingleton_maxTensorInf_of_subsingleton D
  have _ : Nontrivial (MaxTensorPow D 0) := nontrivial_maxTensorPow_zero D
  intro hinj; obtain ⟨x, y, hxy⟩ := exists_pair_ne (MaxTensorPow D 0)
  exact hxy (hinj (Subsingleton.elim _ _))

/-- **Sharpness of `1 ≤ n ∨ Nontrivial D` (isometricity)**: when `D` is subsingleton,
`includeFinitePow 0` is not an isometry. -/
theorem not_isometry_includeFinitePow_zero_of_subsingleton (D : Type u) [CStarAlgebra D]
    [Subsingleton D] : ¬ Isometry (includeFinitePow (D := D) 0) := fun hiso ↦
  not_injective_includeFinitePow_zero_of_subsingleton D hiso.injective

/-- Concrete zero-algebra witness `Fin 0 → ℂ` showing `includeFinitePow 0` is neither injective nor
isometric when both `1 ≤ n` and `Nontrivial D` are omitted. -/
theorem not_injective_includeFinitePow_zero_finZeroPi :
    ¬ Function.Injective (includeFinitePow (D := Fin 0 → ℂ) 0) ∧
      ¬ Isometry (includeFinitePow (D := Fin 0 → ℂ) 0) :=
  ⟨not_injective_includeFinitePow_zero_of_subsingleton (Fin 0 → ℂ),
    not_isometry_includeFinitePow_zero_of_subsingleton (Fin 0 → ℂ)⟩
end ZeroSharpness

section InductiveCone
variable {D : Type u} [CStarAlgebra D]
/-- Monotonicity of the ranges of `includeFinitePow` in `MaxTensorInf D`. -/
theorem range_includeFinitePow_mono {m n : ℕ} (h : m ≤ n) :
    Set.range (includeFinitePow (D := D) m) ⊆ Set.range (includeFinitePow (D := D) n) := by
  rintro _ ⟨x, rfl⟩; exact ⟨castLeHom h x, includeFinitePow_castLeHom h x⟩

private def iUnionRangeIncludeFinitePowStarSubalgebra : StarSubalgebra ℂ (MaxTensorInf D) where
  carrier := ⋃ n : ℕ, Set.range (includeFinitePow (D := D) n)
  mul_mem' := by
    rintro _ _ h₁ h₂
    rcases Set.mem_iUnion.mp h₁ with ⟨m, u, rfl⟩; rcases Set.mem_iUnion.mp h₂ with ⟨n, v, rfl⟩
    refine Set.mem_iUnion.mpr ⟨max m n,
      castLeHom (le_max_left m n) u * castLeHom (le_max_right m n) v, ?_⟩
    rw [map_mul, includeFinitePow_castLeHom, includeFinitePow_castLeHom]
  one_mem' := Set.mem_iUnion.mpr ⟨0, 1, map_one (includeFinitePow 0)⟩
  add_mem' := by
    rintro _ _ h₁ h₂
    rcases Set.mem_iUnion.mp h₁ with ⟨m, u, rfl⟩; rcases Set.mem_iUnion.mp h₂ with ⟨n, v, rfl⟩
    refine Set.mem_iUnion.mpr ⟨max m n,
      castLeHom (le_max_left m n) u + castLeHom (le_max_right m n) v, ?_⟩
    rw [map_add, includeFinitePow_castLeHom, includeFinitePow_castLeHom]
  zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, map_zero (includeFinitePow 0)⟩
  algebraMap_mem' c := Set.mem_iUnion.mpr ⟨0, algebraMap ℂ _ c,
    AlgHomClass.commutes (includeFinitePow 0) c⟩
  star_mem' := by
    rintro _ h₁; rcases Set.mem_iUnion.mp h₁ with ⟨m, u, rfl⟩
    exact Set.mem_iUnion.mpr ⟨m, star u, map_star (includeFinitePow m) u⟩

/-- **Inductive-limit norm density**: the ascending union of the images of all finite tensor powers
`MaxTensorPow D n` under `includeFinitePow n` is norm-dense in `MaxTensorInf D`. -/
theorem dense_iUnion_range_includeFinitePow :
    Dense (⋃ n : ℕ, Set.range (includeFinitePow (D := D) n)) := by
  refine dense_adjoin_includeCopy.mono ?_
  change (StarAlgebra.adjoin ℂ (⋃ k : ℕ, Set.range (includeCopy (D := D) k)) :
      Set (MaxTensorInf D)) ⊆ (iUnionRangeIncludeFinitePowStarSubalgebra (D := D) :
        Set (MaxTensorInf D))
  refine StarAlgebra.adjoin_le fun x hx ↦ ?_
  rcases Set.mem_iUnion.mp hx with ⟨k, d, rfl⟩
  exact Set.mem_iUnion.mpr ⟨k + 1, includeCopy (Fin.last k) d,
    includeFinitePow_includeCopy (k + 1) (Fin.last k) d⟩

/-- Unital $*$-homomorphisms out of `MaxTensorInf D` are uniquely determined by their compositions
with `includeFinitePow n` for `1 ≤ n`. -/
theorem maxTensorInf_hom_ext_of_one_le {E : Type w} [CStarAlgebra E]
    {φ ψ : MaxTensorInf D →⋆ₐ[ℂ] E}
    (h : ∀ n : ℕ, 1 ≤ n → φ.comp (includeFinitePow n) = ψ.comp (includeFinitePow n)) : φ = ψ :=
  maxTensor_hom_ext fun k a ↦ by
    have hk : includeCopy (D := D) k a = includeFinitePow (k + 1) (includeCopy (Fin.last k) a) :=
      (includeFinitePow_includeCopy (k + 1) (Fin.last k) a).symm
    rw [hk]; exact DFunLike.congr_fun (h (k + 1) (Nat.le_add_left 1 k)) (includeCopy (Fin.last k) a)

/-- **Inductive-limit extensionality**: two unital $*$-homomorphisms out of `MaxTensorInf D`
agreeing on every finite tensor power `includeFinitePow n` are equal. -/
theorem maxTensorInf_hom_ext {E : Type w} [CStarAlgebra E] {φ ψ : MaxTensorInf D →⋆ₐ[ℂ] E}
    (h : ∀ n : ℕ, φ.comp (includeFinitePow n) = ψ.comp (includeFinitePow n)) : φ = ψ :=
  maxTensorInf_hom_ext_of_one_le fun n _ ↦ h n

private lemma commute_coneSiteHom {E : Type w} [CStarAlgebra E]
    (f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E)
    (hf : ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m)
    {i j : ℕ} (hij : i ≠ j) (a b : D) :
    Commute ((f (i + 1)).comp (includeCopy (Fin.last i)) a)
      ((f (j + 1)).comp (includeCopy (Fin.last j)) b) := by
  let N := max (i + 1) (j + 1)
  have hi : i + 1 ≤ N := le_max_left _ _; have hj : j + 1 ≤ N := le_max_right _ _
  rw [← hf hi, ← hf hj]; simp only [StarAlgHom.comp_apply, castLeHom_includeCopy]
  exact (commute_includeCopy (fun heq ↦ hij (by simpa using congrArg Fin.val heq)) a b).map (f N)

/-- **Inductive-limit universal property of `MaxTensorInf D`**: any `castLeHom`-compatible cone of
unital $*$-homomorphisms `f n : MaxTensorPow D n →⋆ₐ[ℂ] E` lifts to `MaxTensorInf D →⋆ₐ[ℂ] E`. -/
def liftFinitePowCone {E : Type w} [CStarAlgebra E] (f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E)
    (hf : ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m) : MaxTensorInf D →⋆ₐ[ℂ] E :=
  liftMaxTensor (fun k ↦ (f (k + 1)).comp (includeCopy (Fin.last k)))
    fun _ _ hij a b ↦ commute_coneSiteHom f hf hij a b

@[simp, grind =] theorem liftFinitePowCone_includeCopy {E : Type w} [CStarAlgebra E]
    (f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E)
    (hf : ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m) (k : ℕ) (a : D) :
    liftFinitePowCone f hf (includeCopy k a) = f (k + 1) (includeCopy (Fin.last k) a) :=
  liftMaxTensor_includeCopy _ _ k a

@[simp] theorem liftFinitePowCone_comp_includeFinitePow {E : Type w} [CStarAlgebra E]
    (f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E)
    (hf : ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m) (n : ℕ) :
    (liftFinitePowCone f hf).comp (includeFinitePow n) = f n :=
  maxTensor_hom_ext fun i a ↦ by
    have hin : (i : ℕ) + 1 ≤ n := i.isLt
    rw [StarAlgHom.comp_apply, includeFinitePow_includeCopy, liftFinitePowCone_includeCopy,
      ← hf hin, StarAlgHom.comp_apply, castLeHom_includeCopy, show Fin.castLE hin
        (Fin.last (i : ℕ)) = i from Fin.ext rfl]

@[simp, grind =] theorem liftFinitePowCone_includeFinitePow {E : Type w} [CStarAlgebra E]
    (f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E)
    (hf : ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m)
    (n : ℕ) (x : MaxTensorPow D n) : liftFinitePowCone f hf (includeFinitePow n x) = f n x :=
  DFunLike.congr_fun (liftFinitePowCone_comp_includeFinitePow f hf n) x

/-- Uniqueness of `liftFinitePowCone`: any unital $*$-homomorphism factoring every `f n` along
`includeFinitePow n` equals `liftFinitePowCone f hf`. -/
theorem eq_liftFinitePowCone_of_comp_eq {E : Type w} [CStarAlgebra E]
    {f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E}
    (hf : ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m)
    {Φ : MaxTensorInf D →⋆ₐ[ℂ] E} (hΦ : ∀ n : ℕ, Φ.comp (includeFinitePow n) = f n) :
    Φ = liftFinitePowCone f hf :=
  maxTensorInf_hom_ext fun n ↦ (hΦ n).trans (liftFinitePowCone_comp_includeFinitePow f hf n).symm

/-- Bundled universal equivalence identifying unital $*$-homomorphisms `MaxTensorInf D →⋆ₐ[ℂ] E`
with `castLeHom`-compatible cones `(f n : MaxTensorPow D n →⋆ₐ[ℂ] E)_{n : ℕ}`. -/
def liftFinitePowConeEquiv {E : Type w} [CStarAlgebra E] :
    (MaxTensorInf D →⋆ₐ[ℂ] E) ≃
      {f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E //
        ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m} where
  toFun Φ := ⟨fun n ↦ Φ.comp (includeFinitePow n), fun h ↦ by
    rw [StarAlgHom.comp_assoc, includeFinitePow_comp_castLeHom]⟩
  invFun f := liftFinitePowCone f.val f.property
  left_inv Φ := (eq_liftFinitePowCone_of_comp_eq _ fun _ ↦ rfl).symm
  right_inv f := Subtype.ext (funext (liftFinitePowCone_comp_includeFinitePow f.val f.property))

@[simp] theorem liftFinitePowConeEquiv_apply {E : Type w} [CStarAlgebra E]
    (Φ : MaxTensorInf D →⋆ₐ[ℂ] E) (n : ℕ) :
    (liftFinitePowConeEquiv Φ).val n = Φ.comp (includeFinitePow n) := by rfl

@[simp] theorem liftFinitePowConeEquiv_symm_apply {E : Type w} [CStarAlgebra E]
    (f : {f : ∀ n : ℕ, MaxTensorPow D n →⋆ₐ[ℂ] E //
      ∀ {m n : ℕ} (h : m ≤ n), (f n).comp (castLeHom h) = f m}) :
    liftFinitePowConeEquiv.symm f = liftFinitePowCone f.val f.property := by rfl
end InductiveCone

/-! ### 2. State Space Extensions and Product-State Compatibility -/

section StateExtensions
/-- Restricting the infinite symmetric product state $\Pi_\sigma^\infty$ along `includeFinitePow n`
recovers the $n$-fold product state $\Pi_\sigma^n$. -/
@[simp, grind =] theorem productState_includeFinitePow {D : Type u} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (n : ℕ) (x : MaxTensorPow D n) :
    productState ℕ σ hσ (includeFinitePow n x) = productStatePow n σ hσ x :=
  productState_reindexHom σ hσ Fin.valEmbedding x

/-- **Hahn–Banach state extension along `includeFinitePow`**: whenever `1 ≤ n ∨ Nontrivial D`,
every state on `MaxTensorPow D n` extends to a state on `MaxTensorInf D`. -/
theorem exists_stateSpace_extension_includeFinitePow_of_or {D : Type u} [CStarAlgebra D]
    {n : ℕ} (hn : 1 ≤ n ∨ Nontrivial D) {ρ : WeakDual ℂ (MaxTensorPow D n)}
    (hρ : ρ ∈ TauCeti.stateSpace (MaxTensorPow D n)) :
    ∃ ω : WeakDual ℂ (MaxTensorInf D),
      ω ∈ TauCeti.stateSpace (MaxTensorInf D) ∧
        ∀ x : MaxTensorPow D n, ω (includeFinitePow n x) = ρ x := by
  rcases TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mp hρ with ⟨hρ_norm, hρ_one⟩
  let ι : MaxTensorPow D n →ₗᵢ[ℂ] MaxTensorInf D :=
    { (includeFinitePow (D := D) n).toLinearMap with norm_map' := norm_includeFinitePow hn }
  obtain ⟨L, hL_comp, hL_norm⟩ := ι.exists_extension_norm_eq (toStrongDual ρ)
  let ω : WeakDual ℂ (MaxTensorInf D) := StrongDual.toWeakDual L
  have hω_ext (x : MaxTensorPow D n) : ω (includeFinitePow n x) = ρ x :=
    DFunLike.congr_fun hL_comp x
  refine ⟨ω, TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr
    ⟨by simpa [ω, hρ_norm] using hL_norm, ?_⟩, hω_ext⟩
  rw [← map_one (includeFinitePow (D := D) n), hω_ext 1, hρ_one]

/-- **Hahn–Banach state extension from $K(D^{\otimes_{\max} n})$ to $K(D^{\otimes_{\max} \infty})$**
for `1 ≤ n`. -/
theorem exists_stateSpace_extension_includeFinitePow {D : Type u} [CStarAlgebra D]
    {n : ℕ} (hn : 1 ≤ n) {ρ : WeakDual ℂ (MaxTensorPow D n)}
    (hρ : ρ ∈ TauCeti.stateSpace (MaxTensorPow D n)) :
    ∃ ω : WeakDual ℂ (MaxTensorInf D),
      ω ∈ TauCeti.stateSpace (MaxTensorInf D) ∧
        ∀ x : MaxTensorPow D n, ω (includeFinitePow n x) = ρ x :=
  exists_stateSpace_extension_includeFinitePow_of_or (Or.inl hn) hρ

/-- Sharpness of `1 ≤ n` in `exists_stateSpace_extension_includeFinitePow`: when `D` is
subsingleton, `TauCeti.stateSpace (MaxTensorInf D)` is empty while `MaxTensorPow D 0 ≃ ℂ` has a
state. -/
theorem stateSpace_maxTensorInf_eq_empty_of_subsingleton (D : Type u) [CStarAlgebra D]
    [Subsingleton D] : TauCeti.stateSpace (MaxTensorInf D) = ∅ := by
  have _ : Subsingleton (MaxTensorInf D) := subsingleton_maxTensorInf_of_subsingleton D
  ext ω; simp only [Set.mem_empty_iff_false, iff_false]; intro hω
  have h1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hω
  have h0 : ω 1 = 0 := by
    rw [Subsingleton.elim (1 : MaxTensorInf D) 0]; exact (toStrongDual ω).map_zero
  exact one_ne_zero (h1.symm.trans h0)
end StateExtensions

/-! ### 3. Permutation Symmetry and Stone–Weierstrass Density on `TauCeti.stateSpace D` -/

section SymmetricStates
private lemma clm_eq_of_forall_prodIncludeCopy {ι : Type*} {D : Type u} [CStarAlgebra D]
    {L₁ L₂ : MaxTensor ι D →L[ℂ] ℂ}
    (h : ∀ (s : Finset ι) (a : ι → D), L₁ (prodIncludeCopy s a) = L₂ (prodIncludeCopy s a))
    (x : MaxTensor ι D) : L₁ x = L₂ x := by
  have hclosed : IsClosed {y : MaxTensor ι D | L₁ y = L₂ y} :=
    isClosed_eq L₁.continuous L₂.continuous
  let E := LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
  have hsub : (Submodule.span ℂ
      {z : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), z = prodIncludeCopy s a} :
        Set (MaxTensor ι D)) ⊆ (E : Set (MaxTensor ι D)) :=
    Submodule.span_le (p := E).mpr fun _ ⟨s, a, hsa⟩ ↦ hsa ▸ h s a
  exact closure_minimal hsub hclosed (dense_span_prodIncludeCopy x)

/-- Canonical extension of a finite permutation `π : Equiv.Perm (Fin n)` to `Equiv.Perm ℕ` acting
as `π` on `{0, …, n - 1}` and fixing all `k ≥ n`. -/
def finPermExtend (n : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  π.extendDomain Fin.equivSubtype

/-- Definitional formula for `finPermExtend`. -/
theorem finPermExtend_def (n : ℕ) (π : Equiv.Perm (Fin n)) :
    finPermExtend n π = π.extendDomain Fin.equivSubtype := by rfl

@[simp, grind =] theorem finPermExtend_coe (n : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    finPermExtend n π (i : ℕ) = (π i : ℕ) := by
  simpa [finPermExtend_def] using π.extendDomain_apply_image Fin.equivSubtype i

/-- `finPermExtend n π` fixes every index `k ≥ n`. -/
theorem finPermExtend_of_le (n : ℕ) (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : n ≤ k) :
    finPermExtend n π k = k :=
  π.extendDomain_apply_not_subtype Fin.equivSubtype (Nat.not_lt.mpr hk)

private lemma exists_finPerm_agree_on_finset (π : Equiv.Perm ℕ) (s : Finset ℕ) :
    ∃ (M : ℕ) (A : Finset (Fin M)) (π' : Equiv.Perm (Fin M)),
      A.map Fin.valEmbedding = s ∧ ∀ i ∈ A, (π' i : ℕ) = π (i : ℕ) := by
  classical
  let M : ℕ := max (s.sup id) ((s.image π).sup id) + 1
  let A : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ (i : ℕ) ∈ s
  let B : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ (i : ℕ) ∈ s.image π
  have hsM {k : ℕ} (hk : k ∈ s) : k < M :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans (le_max_left _ _))
  have hπM {k : ℕ} (hk : k ∈ s.image π) : k < M :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans (le_max_right _ _))
  have hA_map : A.map Fin.valEmbedding = s := by
    ext k; simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, hsM hk⟩, hk, rfl⟩⟩
  let e₁ : {i : Fin M // i ∈ A} ≃ {j : Fin M // j ∈ B} :=
    { toFun := fun ⟨i, hi⟩ ↦
        have himg : π (i : ℕ) ∈ s.image π := Finset.mem_image_of_mem π (Finset.mem_filter.mp hi).2
        ⟨⟨π (i : ℕ), hπM himg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg⟩⟩
      invFun := fun ⟨j, hj⟩ ↦
        have hpre : π.symm (j : ℕ) ∈ s := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨k, hk, hkj⟩
          simpa [← hkj] using hk
        ⟨⟨π.symm (j : ℕ), hsM hpre⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre⟩⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (Fin.ext (π.symm_apply_apply (i : ℕ)))
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (Fin.ext (π.apply_symm_apply (j : ℕ))) }
  have hcard_eq : Fintype.card {i : Fin M // i ∉ A} = Fintype.card {j : Fin M // j ∉ B} := by
    have hAB := Fintype.card_congr e₁
    have h1 := Fintype.card_subtype_compl (fun i : Fin M ↦ i ∈ A)
    have h2 := Fintype.card_subtype_compl (fun j : Fin M ↦ j ∈ B); omega
  let e₂ : {i : Fin M // i ∉ A} ≃ {j : Fin M // j ∉ B} := Fintype.equivOfCardEq hcard_eq
  let π' : Equiv.Perm (Fin M) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨M, A, π', hA_map, fun i hi ↦ ?_⟩
  have hπ'i : π' i = (e₁ ⟨i, hi⟩).val := by
    change Equiv.sumCompl (· ∈ B) ((e₁.sumCongr e₂) ((Equiv.sumCompl (· ∈ A)).symm i)) = _
    rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
  rw [hπ'i]; rfl

section SymmetricPred
variable {D : Type u} [CStarAlgebra D]
/-- Predicate expressing that a continuous linear functional `ρ` on `MaxTensorInf D` is invariant
under all permutations `π : Equiv.Perm ℕ` of the tensor factors. -/
def IsSymmetricState (ρ : WeakDual ℂ (MaxTensorInf D)) : Prop :=
  ∀ (π : Equiv.Perm ℕ) (x : MaxTensorInf D), ρ (reindexEquiv π x) = ρ x

/-- Definitional formula for `IsSymmetricState`. -/
theorem isSymmetricState_def (ρ : WeakDual ℂ (MaxTensorInf D)) :
    IsSymmetricState ρ = ∀ (π : Equiv.Perm ℕ) (x : MaxTensorInf D), ρ (reindexEquiv π x) = ρ x :=
  by rfl

@[simp, grind =] theorem isSymmetricState_iff {ρ : WeakDual ℂ (MaxTensorInf D)} :
    IsSymmetricState ρ ↔ ∀ (π : Equiv.Perm ℕ) (x : MaxTensorInf D), ρ (reindexEquiv π x) = ρ x :=
  Iff.rfl

/-- `includeFinitePow n` intertwines `permAut π` on `MaxTensorPow D n` with
`reindexEquiv (finPermExtend n π)` on `MaxTensorInf D`. -/
@[simp] theorem reindexEquiv_finPermExtend_includeFinitePow (n : ℕ) (π : Equiv.Perm (Fin n))
    (x : MaxTensorPow D n) :
    reindexEquiv (finPermExtend n π) (includeFinitePow n x) = includeFinitePow n (permAut π x) :=
  DFunLike.congr_fun (maxTensor_hom_ext (φ := (reindexEquiv (finPermExtend n π)).toStarAlgHom.comp
    (includeFinitePow n)) (ψ := (includeFinitePow n).comp (permAut π).toStarAlgHom)
    fun _ _ ↦ by simp [toStarAlgHom_reindexEquiv, permAut_def]) x

/-- **Finite-permutation characterization of `IsSymmetricState`**: `ρ` on `MaxTensorInf D` is
invariant under all `π : Equiv.Perm ℕ` iff it is invariant under `permAut π` along every
`includeFinitePow n`. -/
theorem isSymmetricState_iff_forall_permAut {ρ : WeakDual ℂ (MaxTensorInf D)} :
    IsSymmetricState ρ ↔
      ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (x : MaxTensorPow D n),
        ρ (includeFinitePow n (permAut π x)) = ρ (includeFinitePow n x) := by
  refine ⟨fun h n π x ↦ ?_, fun h π x ↦ ?_⟩
  · rw [← reindexEquiv_finPermExtend_includeFinitePow]
    exact h (finPermExtend n π) (includeFinitePow n x)
  · let reCLM : MaxTensorInf D →L[ℂ] MaxTensorInf D :=
      { (reindexEquiv (D := D) π).toStarAlgHom.toLinearMap with
        cont := StarAlgebra.continuous_starHom (reindexEquiv π).toStarAlgHom }
    refine clm_eq_of_forall_prodIncludeCopy (L₁ := (toStrongDual ρ).comp reCLM)
      (L₂ := toStrongDual ρ) (fun s a ↦ ?_) x
    change ρ (reindexEquiv π (prodIncludeCopy s a)) = ρ (prodIncludeCopy s a)
    obtain ⟨M, A, π', hA_map, hπ'_agree⟩ := exists_finPerm_agree_on_finset π s
    let u : MaxTensorPow D M := prodIncludeCopy A (a ∘ Fin.valEmbedding)
    have hu : includeFinitePow M u = prodIncludeCopy s a := by
      rw [includeFinitePow_prodIncludeCopy, hA_map]
    let b : Fin M → D := (a ∘ π.symm) ∘ Fin.valEmbedding
    have hu_eq : u = prodIncludeCopy A (b ∘ π'.toEmbedding) :=
      prodIncludeCopy_congr rfl fun i hi ↦ by
        simp only [Function.comp_apply, Fin.valEmbedding_apply, Equiv.coe_toEmbedding, b]
        rw [hπ'_agree i hi, π.symm_apply_apply]
    have hperm_u : includeFinitePow M (permAut π' u) = reindexEquiv π (prodIncludeCopy s a) := by
      rw [hu_eq, permAut_def, reindexEquiv_apply, reindexHom_prodIncludeCopy,
        includeFinitePow_prodIncludeCopy]
      have ha : a = (a ∘ π.symm) ∘ π.toEmbedding := by ext k; simp
      conv_rhs => rw [ha, reindexEquiv_apply, reindexHom_prodIncludeCopy]
      refine prodIncludeCopy_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_map, Fin.valEmbedding_apply, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨(i : ℕ), hA_map ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩, (hπ'_agree i hi).symm⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp (hA_map.symm ▸ hk) with ⟨i, hi, rfl⟩
        exact ⟨π' i, ⟨i, hi, rfl⟩, hπ'_agree i hi⟩
    rw [← hperm_u, ← hu]; exact h M π' u

/-- The set of permutation-symmetric functionals on `MaxTensorInf D` is weak-$*$ closed. -/
theorem isClosed_setOf_isSymmetricState :
    IsClosed {ρ : WeakDual ℂ (MaxTensorInf D) | IsSymmetricState ρ} := by
  rw [show {ρ : WeakDual ℂ (MaxTensorInf D) | IsSymmetricState ρ} =
      ⋂ (π : Equiv.Perm ℕ) (x : MaxTensorInf D), {ρ | ρ (reindexEquiv π x) = ρ x} by
    ext; simp [IsSymmetricState]]
  exact isClosed_iInter fun π ↦ isClosed_iInter fun x ↦
    isClosed_eq (continuous_eval continuous_id (reindexEquiv π x))
      (continuous_eval continuous_id x)

/-- The symmetric state space on `MaxTensorInf D` is weak-$*$ compact. -/
theorem isCompact_stateSpace_inter_isSymmetricState :
    IsCompact (TauCeti.stateSpace (MaxTensorInf D) ∩ {ρ | IsSymmetricState ρ}) :=
  TauCeti.isCompact_stateSpace.inter_right isClosed_setOf_isSymmetricState

/-- The set of permutation-symmetric functionals on `MaxTensorInf D` is convex over `ℝ`. -/
theorem convex_setOf_isSymmetricState :
    Convex ℝ {ρ : WeakDual ℂ (MaxTensorInf D) | IsSymmetricState ρ} := by
  intro ρ₁ h₁ ρ₂ h₂ a b _ _ _ π x
  change a • ρ₁ (reindexEquiv π x) + b • ρ₂ (reindexEquiv π x) = a • ρ₁ x + b • ρ₂ x
  rw [h₁ π x, h₂ π x]

/-- The symmetric state space on `MaxTensorInf D` is convex over `ℝ`. -/
theorem convex_stateSpace_inter_isSymmetricState :
    Convex ℝ (TauCeti.stateSpace (MaxTensorInf D) ∩ {ρ | IsSymmetricState ρ}) :=
  TauCeti.convex_stateSpace.inter convex_setOf_isSymmetricState
end SymmetricPred

section StoneWeierstrass
private lemma map_star_of_mem_stateSpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  exact map_star ω a

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
/-- Every infinite symmetric product state `productState ℕ σ hσ` satisfies `IsSymmetricState`. -/
theorem isSymmetricState_productState (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) :
    IsSymmetricState (productState ℕ σ hσ) := fun π x ↦ productState_reindexEquiv σ hσ π x

/-- Symmetric product states commute with the $*$-involution:
$\Pi_\sigma^\iota(x^*) = \overline{\Pi_\sigma^\iota(x)}$. -/
@[simp] theorem productState_star {ι : Type v} (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (x : MaxTensor ι D) : productState ι σ hσ (star x) = star (productState ι σ hσ x) :=
  map_star_of_mem_stateSpace (productState_mem_stateSpace σ hσ) x

/-- **Disjoint-support factorization of `productState`**: for embeddings `e₁ : ι₁ ↪ κ` and
`e₂ : ι₂ ↪ κ` with disjoint ranges, `productState` factors across products. -/
theorem productState_reindexHom_mul_of_disjoint {ι₁ ι₂ κ : Type*} (σ : WeakDual ℂ D)
    (hσ : σ ∈ TauCeti.stateSpace D) {e₁ : ι₁ ↪ κ} {e₂ : ι₂ ↪ κ}
    (hdisj : Disjoint (Set.range e₁) (Set.range e₂)) (x : MaxTensor ι₁ D) (y : MaxTensor ι₂ D) :
    productState κ σ hσ (reindexHom e₁ x * reindexHom e₂ y) =
      productState ι₁ σ hσ x * productState ι₂ σ hσ y := by
  classical
  have helem (s : Finset ι₁) (a : ι₁ → D) (t : Finset ι₂) (b : ι₂ → D) :
      productState κ σ hσ
          (reindexHom e₁ (prodIncludeCopy s a) * reindexHom e₂ (prodIncludeCopy t b)) =
        productState ι₁ σ hσ (prodIncludeCopy s a) *
          productState ι₂ σ hσ (prodIncludeCopy t b) := by
    let c : κ → D := fun k ↦
      if hk₁ : k ∈ Set.range e₁ then a hk₁.choose
      else if hk₂ : k ∈ Set.range e₂ then b hk₂.choose else 1
    have hc₁ : c ∘ e₁ = a := by
      ext i; have hi : e₁ i ∈ Set.range e₁ := ⟨i, rfl⟩
      simp only [Function.comp_apply, c, hi, ↓reduceDIte, e₁.injective hi.choose_spec]
    have hc₂ : c ∘ e₂ = b := by
      ext j; have hj₂ : e₂ j ∈ Set.range e₂ := ⟨j, rfl⟩
      have hj₁ : e₂ j ∉ Set.range e₁ := Set.disjoint_right.mp hdisj hj₂
      simp only [Function.comp_apply, c, hj₁, hj₂, ↓reduceDIte, e₂.injective hj₂.choose_spec]
    have hdisj_st : Disjoint (s.map e₁) (t.map e₂) := by
      rw [Finset.disjoint_left]; rintro k hk₁ hk₂
      rcases Finset.mem_map.mp hk₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hk₂ with ⟨j, _, heq⟩
      exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, heq⟩
    have hx' : reindexHom e₁ (prodIncludeCopy s a) = prodIncludeCopy (s.map e₁) c := by
      conv_lhs => rw [← hc₁, reindexHom_prodIncludeCopy]
    have hy' : reindexHom e₂ (prodIncludeCopy t b) = prodIncludeCopy (t.map e₂) c := by
      conv_lhs => rw [← hc₂, reindexHom_prodIncludeCopy]
    rw [hx', hy', ← prodIncludeCopy_union hdisj_st, productState_prod_includeCopy σ hσ,
      Finset.prod_union hdisj_st, ← productState_prod_includeCopy σ hσ,
      ← productState_prod_includeCopy σ hσ, ← hx', ← hy', productState_reindexHom,
      productState_reindexHom]
  let re₁CLM : MaxTensor ι₁ D →L[ℂ] MaxTensor κ D :=
    { (reindexHom (D := D) e₁).toLinearMap with
      cont := StarAlgebra.continuous_starHom (reindexHom e₁) }
  let re₂CLM : MaxTensor ι₂ D →L[ℂ] MaxTensor κ D :=
    { (reindexHom (D := D) e₂).toLinearMap with
      cont := StarAlgebra.continuous_starHom (reindexHom e₂) }
  have hstep1 (s : Finset ι₁) (a : ι₁ → D) (y₀ : MaxTensor ι₂ D) :
      productState κ σ hσ (reindexHom e₁ (prodIncludeCopy s a) * reindexHom e₂ y₀) =
        productState ι₁ σ hσ (prodIncludeCopy s a) * productState ι₂ σ hσ y₀ :=
    clm_eq_of_forall_prodIncludeCopy
      (L₁ := (toStrongDual (productState κ σ hσ)).comp
        ((ContinuousLinearMap.mul ℂ (MaxTensor κ D) (reindexHom e₁ (prodIncludeCopy s a))).comp
          re₂CLM))
      (L₂ := productState ι₁ σ hσ (prodIncludeCopy s a) • toStrongDual (productState ι₂ σ hσ))
      (fun t b ↦ helem s a t b) y₀
  exact (clm_eq_of_forall_prodIncludeCopy
    (L₁ := (toStrongDual (productState κ σ hσ)).comp
      (((ContinuousLinearMap.mul ℂ (MaxTensor κ D)).flip (reindexHom e₂ y)).comp re₁CLM))
    (L₂ := productState ι₂ σ hσ y • toStrongDual (productState ι₁ σ hσ))
    (fun s a ↦ (hstep1 s a y).trans (mul_comm _ _)) x).trans (mul_comm _ _)

private def evenNatEmb : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k, fun _ _ h ↦ by dsimp at h; omega⟩

private def oddNatEmb : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k + 1, fun _ _ h ↦ by dsimp at h; omega⟩

private lemma disjoint_range_evenNatEmb_oddNatEmb :
    Disjoint (Set.range evenNatEmb) (Set.range oddNatEmb) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; change 2 * j + 1 = 2 * i at hj; omega

private def productStateEvalRangeStarSubalgebra : StarSubalgebra ℂ C(TauCeti.stateSpace D, ℂ) where
  carrier := Set.range (productStateEvalContinuousMap (ι := ℕ) (D := D))
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨reindexHom evenNatEmb x * reindexHom oddNatEmb y, ?_⟩; ext σ
    simpa using productState_reindexHom_mul_of_disjoint σ.val σ.property
      disjoint_range_evenNatEmb_oddNatEmb x y
  one_mem' := by
    refine ⟨1, ?_⟩; ext σ
    exact TauCeti.map_one_of_mem_stateSpace (productState_mem_stateSpace σ.val σ.property)
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by ext σ; exact (toStrongDual (productState ℕ σ.val σ.property)).map_add x y⟩
  zero_mem' := ⟨0, by ext σ; exact (toStrongDual (productState ℕ σ.val σ.property)).map_zero⟩
  algebraMap_mem' c := by
    refine ⟨algebraMap ℂ _ c, ?_⟩; ext σ
    change toStrongDual (productState ℕ σ.val σ.property) (algebraMap ℂ (MaxTensorInf D) c) = c
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      show toStrongDual (productState ℕ σ.val σ.property) 1 = 1 from
        TauCeti.map_one_of_mem_stateSpace (productState_mem_stateSpace σ.val σ.property),
      smul_eq_mul, mul_one]
  star_mem' := by
    rintro _ ⟨x, rfl⟩; exact ⟨star x, by ext σ; exact productState_star σ.val σ.property x⟩

/-- **Stone–Weierstrass density of symmetric product-state evaluations**: as `x` ranges over
`MaxTensorInf D`, the continuous functions `σ ↦ productState ℕ σ.val σ.property x` form a norm-dense
$*$-subalgebra of `C(TauCeti.stateSpace D, ℂ)`. -/
theorem denseRange_productStateEvalContinuousMap_nat :
    DenseRange (productStateEvalContinuousMap (ι := ℕ) (D := D)) := by
  have _ : CompactSpace (TauCeti.stateSpace D) :=
    isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace
  let A := productStateEvalRangeStarSubalgebra (D := D)
  have hsep : A.SeparatesPoints := by
    intro σ₁ σ₂ hne
    obtain ⟨d, hd⟩ := DFunLike.ne_iff.mp (Subtype.coe_ne_coe.mpr hne)
    refine ⟨⇑(productStateEvalContinuousMap (includeCopy (0 : ℕ) d)),
      ⟨productStateEvalContinuousMap (includeCopy (0 : ℕ) d), ⟨includeCopy (0 : ℕ) d, rfl⟩, rfl⟩,
      ?_⟩
    simpa using hd
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [DenseRange, dense_iff_closure_eq]
  exact congrArg SetLike.coe htop
end StoneWeierstrass
end SymmetricStates

end CStarAlgebra
