module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Model $\sigma$-Compact Convex Sets for the Curtis–Dobrowolski–Mogilski Theorem

This module provides the (under standard Lean axioms) absolute-retract and convex model-set
infrastructure underlying
`PaperLib.Topology.InfiniteDimensionalManifolds.CurtisDobrowolskiMogilski`:

1. **Unconditional absolute-retract property of $\ell_2$**: $\ell_2 \in \mathrm{AR}(\mathcal{M})$
   (`TopologicalSpace.isAbsoluteRetractForMetrizable_ell2Space`);
2. **Coordinate-cube and eventually-$[0, 1]$ models in $\mathbb{R}^{\mathbb{N}}$**: `unitCubeSeq`
   ($Q_{\mathbb{R}} = [0, 1]^{\mathbb{N}}$) with its canonical homeomorphism
   `unitCubeSeqHomeomorphHilbertCube` ($Q_{\mathbb{R}} \simeq_t Q$), `eventuallyUnitIntervalSeq`
   ($C_{\infty} \subseteq \mathbb{R}^{\mathbb{N}}$), convexity, compactness, $\sigma$-compactness,
   density, non-local-compactness of $\mathbb{R}^{\mathbb{N}}$, and infinite-dimensional affine
   vector span of $Q_{\mathbb{R}}$;
3. **Canonical pair-homeomorphism models**: `modelConvexSet`
   ($M = \ell_2^f \times Q_{\mathbb{R}} \subseteq \ell_2 \times \mathbb{R}^{\mathbb{N}}$) and
   `modelConvexSetProdUnitInterval`
   ($M \times [0, 1] \subseteq (\ell_2 \times \mathbb{R}^{\mathbb{N}}) \times \mathbb{R}$), both
   unconditionally verified under standard Lean axioms to satisfy all Curtis–Dobrowolski–Mogilski
   hypotheses and
   the pair-homeomorphism conclusion $(\overline{C}, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$.

## Main declarations

- `TopologicalSpace.isAbsoluteRetractForMetrizable_ell2Space`: unconditional proof of
  $\ell_2 \in \mathrm{AR}(\mathcal{M})$.
- `TopologicalSpace.unitCubeSeq`, `TopologicalSpace.unitCubeSeqHomeomorphHilbertCube`,
  `TopologicalSpace.eventuallyUnitIntervalSeq`, `TopologicalSpace.modelConvexSet`,
  `TopologicalSpace.modelConvexSetProdUnitInterval`: convex model sets in $\mathbb{R}^{\mathbb{N}}$,
  $\ell_2 \times \mathbb{R}^{\mathbb{N}}$, and $(\ell_2 \times \mathbb{R}^{\mathbb{N}}) \times
  \mathbb{R}$.
- `TopologicalSpace.isPairHomeomorphic_closure_modelConvexSet`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_closure_modelConvexSet`,
  `TopologicalSpace.isPairHomeomorphic_closure_modelConvexSetProdUnitInterval`,
  `TopologicalSpace.modelConvexSetProdUnitInterval_hypotheses`: unconditional (Lean with standard
  axioms) base-case
  verifications of $(\overline{C}, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$ and all
  hypotheses.
-/

@[expose] public section

open Set Topology

namespace TopologicalSpace

section ModelSets

/-- `TopologicalSpace.ell2Space` ($\ell_2$) is unconditionally in $\mathrm{AR}(\mathcal{M})$. -/
theorem isAbsoluteRetractForMetrizable_ell2Space : IsAbsoluteRetractForMetrizable ell2Space :=
  isAbsoluteRetractForMetrizable_of_normedSpace ell2Space

/-- Embedded unit cube $Q_{\mathbb{R}} = [0, 1]^{\mathbb{N}} \subseteq \mathbb{R}^{\mathbb{N}}$. -/
def unitCubeSeq : Set (ℕ → ℝ) := Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `TopologicalSpace.unitCubeSeq`. -/
lemma unitCubeSeq_def : unitCubeSeq = Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1 := rfl

/-- Membership in `TopologicalSpace.unitCubeSeq` holds iff every coordinate lies in $[0, 1]$. -/
@[simp, grind =]
lemma mem_unitCubeSeq_iff {x : ℕ → ℝ} : x ∈ unitCubeSeq ↔ ∀ n : ℕ, x n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fun hx n ↦ hx n (mem_univ n), fun hx n _ ↦ hx n⟩

/-- Subset $C_{\infty} \subseteq \mathbb{R}^{\mathbb{N}}$ of sequences eventually in $[0, 1]$. -/
def eventuallyUnitIntervalSeq : Set (ℕ → ℝ) :=
  {x : ℕ → ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `TopologicalSpace.eventuallyUnitIntervalSeq`. -/
lemma eventuallyUnitIntervalSeq_def :
    eventuallyUnitIntervalSeq =
      {x : ℕ → ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership in `eventuallyUnitIntervalSeq`: coordinates eventually lie in $[0, 1]$. -/
@[grind =]
lemma mem_eventuallyUnitIntervalSeq_iff {x : ℕ → ℝ} :
    x ∈ eventuallyUnitIntervalSeq ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `TopologicalSpace.unitCubeSeq` is contained in `TopologicalSpace.eventuallyUnitIntervalSeq`. -/
theorem unitCubeSeq_subset_eventuallyUnitIntervalSeq : unitCubeSeq ⊆ eventuallyUnitIntervalSeq :=
  fun _ hx ↦ mem_eventuallyUnitIntervalSeq_iff.mpr ⟨0, fun n _ ↦ mem_unitCubeSeq_iff.mp hx n⟩

/-- `TopologicalSpace.unitCubeSeq` is convex over $\mathbb{R}$ in $\mathbb{R}^{\mathbb{N}}$. -/
theorem convex_unitCubeSeq : Convex ℝ unitCubeSeq := convex_pi fun _ _ ↦ convex_Icc 0 1

/-- `TopologicalSpace.unitCubeSeq` is compact in $\mathbb{R}^{\mathbb{N}}$. -/
theorem isCompact_unitCubeSeq : IsCompact unitCubeSeq := isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The subspace `↥TopologicalSpace.unitCubeSeq` is locally compact. -/
theorem locallyCompactSpace_unitCubeSeq : LocallyCompactSpace ↥unitCubeSeq := by
  have : CompactSpace ↥unitCubeSeq := isCompact_iff_compactSpace.mp isCompact_unitCubeSeq
  exact inferInstance

/-- Canonical coordinatewise homeomorphism identifying `↥TopologicalSpace.unitCubeSeq` with
`TopologicalSpace.HilbertCube`. -/
def unitCubeSeqHomeomorphHilbertCube : ↥unitCubeSeq ≃ₜ HilbertCube where
  toFun x n := ⟨x.val n, mem_unitCubeSeq_iff.mp x.property n⟩
  invFun z := ⟨fun n ↦ (z n : ℝ), mem_unitCubeSeq_iff.mpr fun n ↦ (z n).property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  continuous_toFun := continuous_pi fun n ↦
    ((continuous_apply n).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_pi fun n ↦
    continuous_subtypeVal.comp (continuous_apply n)).subtype_mk _

/-- Coordinate evaluation of `TopologicalSpace.unitCubeSeqHomeomorphHilbertCube`. -/
@[simp, grind =]
lemma coe_unitCubeSeqHomeomorphHilbertCube_apply (x : ↥unitCubeSeq) (n : ℕ) :
    (unitCubeSeqHomeomorphHilbertCube x n : ℝ) = x.val n := rfl

/-- Coordinate evaluation of the inverse of `TopologicalSpace.unitCubeSeqHomeomorphHilbertCube`. -/
@[simp, grind =]
lemma coe_unitCubeSeqHomeomorphHilbertCube_symm_apply (z : HilbertCube) (n : ℕ) :
    (unitCubeSeqHomeomorphHilbertCube.symm z : ℕ → ℝ) n = (z n : ℝ) := rfl

/-- `vectorSpan ℝ unitCubeSeq` in $\mathbb{R}^{\mathbb{N}}$ is not finitely generated. -/
theorem not_module_finite_vectorSpan_unitCubeSeq :
    ¬ Module.Finite ℝ (vectorSpan ℝ unitCubeSeq) := by
  intro hfin
  have h0 : (0 : ℕ → ℝ) ∈ unitCubeSeq :=
    mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one
  have hsingle : ∀ n : ℕ, Pi.single n (1 : ℝ) ∈ vectorSpan ℝ unitCubeSeq := fun n ↦ by
    rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
    refine Submodule.subset_span ⟨Pi.single n (1 : ℝ), mem_unitCubeSeq_iff.mpr fun k ↦ ?_,
      sub_zero _⟩
    by_cases hkn : k = n
    · subst hkn; rw [Pi.single_eq_same]; exact right_mem_Icc.mpr zero_le_one
    · rw [Pi.single_eq_of_ne hkn]; exact left_mem_Icc.mpr zero_le_one
  have hli : LinearIndependent ℝ
      (fun n : ℕ ↦ (⟨Pi.single n (1 : ℝ), hsingle n⟩ : vectorSpan ℝ unitCubeSeq)) := by
    have hcomp : ((vectorSpan ℝ unitCubeSeq).subtype ∘
        fun n : ℕ ↦ (⟨Pi.single n (1 : ℝ), hsingle n⟩ : vectorSpan ℝ unitCubeSeq)) =
        fun n : ℕ ↦ Pi.single n (1 : ℝ) := rfl
    exact LinearIndependent.of_comp (vectorSpan ℝ unitCubeSeq).subtype
      (hcomp ▸ Pi.linearIndependent_single_one ℕ ℝ)
  exact Infinite.not_finite hli.finite

/-- `TopologicalSpace.eventuallyUnitIntervalSeq` is convex over $\mathbb{R}$. -/
theorem convex_eventuallyUnitIntervalSeq : Convex ℝ eventuallyUnitIntervalSeq := by
  intro x hx y hy a b ha hb hab
  obtain ⟨N₁, hN₁⟩ := mem_eventuallyUnitIntervalSeq_iff.mp hx
  obtain ⟨N₂, hN₂⟩ := mem_eventuallyUnitIntervalSeq_iff.mp hy
  exact mem_eventuallyUnitIntervalSeq_iff.mpr ⟨max N₁ N₂, fun n hn ↦
    convex_Icc 0 1 (hN₁ n ((le_max_left N₁ N₂).trans hn))
      (hN₂ n ((le_max_right N₁ N₂).trans hn)) ha hb hab⟩

/-- `eventuallyUnitIntervalSeq` is $\sigma$-compact in $\mathbb{R}^{\mathbb{N}}$. -/
theorem isSigmaCompact_eventuallyUnitIntervalSeq : IsSigmaCompact eventuallyUnitIntervalSeq := by
  let box : ℕ × ℕ → Set (ℕ → ℝ) := fun p ↦
    Set.pi Set.univ fun n : ℕ ↦
      if n < p.1 then Set.Icc (-(p.2 : ℝ)) (p.2 : ℝ) else Set.Icc (0 : ℝ) 1
  have hcomp : ∀ p : ℕ × ℕ, IsCompact (box p) := fun p ↦ isCompact_univ_pi fun n ↦ by
    by_cases hn : n < p.1
    · rw [ite_eq_left hn]; exact isCompact_Icc
    · rw [ite_eq_right hn]; exact isCompact_Icc
  have heq : eventuallyUnitIntervalSeq = ⋃ p : ℕ × ℕ, box p := by
    ext x; constructor
    · intro hx
      obtain ⟨N, hN⟩ := mem_eventuallyUnitIntervalSeq_iff.mp hx
      let M : ℕ := (Finset.range N).sup fun k ↦ ⌈|x k|⌉₊
      refine mem_iUnion.mpr ⟨(N, M), fun n _ ↦ ?_⟩
      by_cases hn : n < N
      · dsimp only; rw [ite_eq_left hn]
        have h1 : ⌈|x n|⌉₊ ≤ M :=
          Finset.le_sup (f := fun k ↦ ⌈|x k|⌉₊) (Finset.mem_range.mpr hn)
        exact abs_le.mp ((Nat.le_ceil |x n|).trans (Nat.cast_le.mpr h1))
      · dsimp only; rw [ite_eq_right hn]; exact hN n (not_lt.mp hn)
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      refine mem_eventuallyUnitIntervalSeq_iff.mpr ⟨p.1, fun n hn ↦ ?_⟩
      have hmem := hp n (mem_univ n)
      dsimp only [box] at hmem
      rwa [ite_eq_right (not_lt.mpr hn)] at hmem
  rw [heq]
  exact isSigmaCompact_iUnion box fun p ↦ (hcomp p).isSigmaCompact

/-- `TopologicalSpace.eventuallyUnitIntervalSeq` is dense in $\mathbb{R}^{\mathbb{N}}$. -/
theorem dense_eventuallyUnitIntervalSeq : Dense eventuallyUnitIntervalSeq := by
  classical
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hxI⟩ := hU x hxU
  let y : ℕ → ℝ := fun n ↦ if n ∈ I then x n else 0
  refine ⟨y, hxI fun n hn ↦ ?_,
    mem_eventuallyUnitIntervalSeq_iff.mpr ⟨I.sup id + 1, fun n hn ↦ ?_⟩⟩
  · have hn' : n ∈ I := Finset.mem_coe.mp hn
    dsimp only [y]; rw [ite_eq_left hn']; exact (hu n hn').2
  · have hnot : n ∉ I := fun hmem ↦ by
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    dsimp only [y]; rw [ite_eq_right hnot]; exact left_mem_Icc.mpr zero_le_one

/-- The closure of `eventuallyUnitIntervalSeq` in $\mathbb{R}^{\mathbb{N}}$ is `Set.univ`. -/
@[simp]
theorem closure_eventuallyUnitIntervalSeq : closure eventuallyUnitIntervalSeq = Set.univ :=
  dense_eventuallyUnitIntervalSeq.closure_eq

/-- The Fréchet sequence space $\mathbb{R}^{\mathbb{N}}$ is not locally compact. -/
theorem not_locallyCompactSpace_pi_nat_real : ¬ LocallyCompactSpace (ℕ → ℝ) := by
  intro hlc
  have hfin : FiniteDimensional ℝ (ℕ → ℝ) := FiniteDimensional.of_locallyCompactSpace ℝ
  exact Infinite.not_finite (Pi.linearIndependent_single_one ℕ ℝ).finite

private lemma isSigmaCompact_prod_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {t : Set Y} (hs : IsSigmaCompact s) (ht : IsCompact t) :
    IsSigmaCompact (s ×ˢ t) := by
  obtain ⟨F, hFcomp, hFeq⟩ := hs
  refine ⟨fun n ↦ F n ×ˢ t, fun n ↦ (hFcomp n).prod ht, ?_⟩
  rw [← iUnion_prod_const, hFeq]

private lemma locallyCompactSpace_of_prod_left {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] (y₀ : Y) [LocallyCompactSpace (X × Y)] :
    LocallyCompactSpace X := by
  have hclosed : IsClosed ((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) :=
    isClosed_univ.prod isClosed_singleton
  have : LocallyCompactSpace ↥((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) :=
    hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let eslice : ↥((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) ≃ₜ X :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, y₀), mem_univ x, rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.property.2.symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtypeVal
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  exact eslice.locallyCompactSpace_iff.mp inferInstance

private lemma not_module_finite_vectorSpan_of_image {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] (f : E₁ →ₗ[ℝ] E₂) {K₁ : Set E₁} {K₂ : Set E₂}
    (himg : f '' K₁ = K₂) (hinf : ¬ Module.Finite ℝ (vectorSpan ℝ K₂)) :
    ¬ Module.Finite ℝ (vectorSpan ℝ K₁) := by
  intro hfin
  have hmap : Submodule.map f (vectorSpan ℝ K₁) = vectorSpan ℝ K₂ :=
    (f.toAffineMap.map_vectorSpan (s := K₁)).trans (congrArg (vectorSpan ℝ) himg)
  have hfin₂ : Module.Finite ℝ (Submodule.map f (vectorSpan ℝ K₁)) := inferInstance
  rw [hmap] at hfin₂; exact hinf hfin₂

private lemma zero_singleton_prod_unitCubeSeq_props {M : Type*} [AddCommGroup M] [Module ℝ M]
    [TopologicalSpace M] [T2Space M] :
    Convex ℝ ({(0 : M)} ×ˢ unitCubeSeq) ∧ IsCompact ({(0 : M)} ×ˢ unitCubeSeq) ∧
      LocallyCompactSpace ↥({(0 : M)} ×ˢ unitCubeSeq) ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ ({(0 : M)} ×ˢ unitCubeSeq)) := by
  have hcomp : IsCompact ({(0 : M)} ×ˢ unitCubeSeq) :=
    isCompact_singleton.prod isCompact_unitCubeSeq
  have : CompactSpace ↥({(0 : M)} ×ˢ unitCubeSeq) := isCompact_iff_compactSpace.mp hcomp
  refine ⟨(convex_singleton 0).prod convex_unitCubeSeq, hcomp, inferInstance,
    not_module_finite_vectorSpan_of_image (LinearMap.snd ℝ M (ℕ → ℝ)) ?_
      not_module_finite_vectorSpan_unitCubeSeq⟩
  exact Set.ext fun y ↦ ⟨fun ⟨_, ⟨_, hy⟩, h⟩ ↦ h ▸ hy, fun hy ↦ ⟨(0, y), ⟨rfl, hy⟩, rfl⟩⟩

/-- The canonical model $\sigma$-compact convex set
$M = \ell_2^f \times [0, 1]^{\mathbb{N}} \subseteq \ell_2 \times \mathbb{R}^{\mathbb{N}}$. -/
noncomputable def modelConvexSet : Set (ell2Space × (ℕ → ℝ)) :=
  (TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ unitCubeSeq

/-- Definitional unfolding of `TopologicalSpace.modelConvexSet`. -/
lemma modelConvexSet_def :
    modelConvexSet = (TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ unitCubeSeq := rfl

/-- Membership characterization for `TopologicalSpace.modelConvexSet`. -/
@[simp, grind =]
lemma mem_modelConvexSet_iff {p : ell2Space × (ℕ → ℝ)} :
    p ∈ modelConvexSet ↔ p.1 ∈ TauCeti.finiteSupportL2 ℝ ∧ p.2 ∈ unitCubeSeq := Iff.rfl

/-- `modelConvexSet` is $\sigma$-compact in $\ell_2 \times \mathbb{R}^{\mathbb{N}}$. -/
theorem isSigmaCompact_modelConvexSet : IsSigmaCompact modelConvexSet :=
  isSigmaCompact_prod_of_isCompact isSigmaCompact_finiteSupportL2 isCompact_unitCubeSeq

/-- `TopologicalSpace.modelConvexSet` is convex over $\mathbb{R}$. -/
theorem convex_modelConvexSet : Convex ℝ modelConvexSet :=
  convex_finiteSupportL2.prod convex_unitCubeSeq

/-- The closure of `TopologicalSpace.modelConvexSet` in $\ell_2 \times \mathbb{R}^{\mathbb{N}}$ is
$\ell_2 \times [0, 1]^{\mathbb{N}}$. -/
theorem closure_modelConvexSet : closure modelConvexSet = Set.univ ×ˢ unitCubeSeq := by
  rw [modelConvexSet_def, closure_prod_eq, closure_finiteSupportL2,
    isCompact_unitCubeSeq.isClosed.closure_eq]

private noncomputable def closureModelConvexSetHomeomorph :
    ↥(closure modelConvexSet) ≃ₜ ell2Space × HilbertCube :=
  ((Homeomorph.setCongr closure_modelConvexSet).trans
    (Homeomorph.Set.prod Set.univ unitCubeSeq)).trans
    ((Homeomorph.Set.univ ell2Space).prodCongr unitCubeSeqHomeomorphHilbertCube)

/-- Unconditional model-pair homeomorphism: $(\overline{M}, M) \cong
(\ell_2 \times Q, \ell_2^f \times Q)$ inside $\ell_2 \times \mathbb{R}^{\mathbb{N}}$. -/
theorem isPairHomeomorphic_closure_modelConvexSet :
    IsPairHomeomorphic ↥(closure modelConvexSet)
      ((Subtype.val : ↥(closure modelConvexSet) → ell2Space × (ℕ → ℝ)) ⁻¹' modelConvexSet)
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  rw [isPairHomeomorphic_iff]
  refine ⟨closureModelConvexSetHomeomorph, ?_⟩
  ext ⟨x, z⟩; constructor
  · rintro ⟨⟨⟨x', y'⟩, hcl⟩, hmem, heq⟩
    have hx' : x' = x := congrArg Prod.fst heq; subst hx'
    exact ⟨(mem_modelConvexSet_iff.mp hmem).1, mem_univ z⟩
  · rintro ⟨hx, -⟩
    let y : ℕ → ℝ := (unitCubeSeqHomeomorphHilbertCube.symm z).val
    have hy : y ∈ unitCubeSeq := (unitCubeSeqHomeomorphHilbertCube.symm z).property
    have hcl : (x, y) ∈ closure modelConvexSet := by
      rw [closure_modelConvexSet]; exact ⟨mem_univ x, hy⟩
    exact ⟨⟨(x, y), hcl⟩, mem_modelConvexSet_iff.mpr ⟨hx, hy⟩,
      Prod.ext rfl (unitCubeSeqHomeomorphHilbertCube.apply_symm_apply z)⟩

/-- The closure of `modelConvexSet` is unconditionally in $\mathrm{AR}(\mathcal{M})$. -/
theorem isAbsoluteRetractForMetrizable_closure_modelConvexSet :
    IsAbsoluteRetractForMetrizable ↥(closure modelConvexSet) :=
  (isAbsoluteRetractForMetrizable_ell2Space.prod
    isAbsoluteRetractForMetrizable_hilbertCube).of_homeomorph closureModelConvexSetHomeomorph.symm

/-- The closure of `TopologicalSpace.modelConvexSet` is not locally compact. -/
theorem not_locallyCompactSpace_closure_modelConvexSet :
    ¬ LocallyCompactSpace ↥(closure modelConvexSet) := by
  intro hlc
  have : LocallyCompactSpace (ell2Space × HilbertCube) :=
    closureModelConvexSetHomeomorph.locallyCompactSpace_iff.mp hlc
  have : LocallyCompactSpace ell2Space := locallyCompactSpace_of_prod_left hilbertCubeZero
  exact not_finiteDimensional_ell2Space (FiniteDimensional.of_locallyCompactSpace ℝ)

/-- `modelConvexSet` contains the compact convex slice $\{0\} \times [0, 1]^{\mathbb{N}}$ with
infinite-dimensional affine vector span over $\mathbb{R}$. -/
theorem exists_infiniteDimensional_locallyCompact_subset_modelConvexSet :
    ∃ K : Set (ell2Space × (ℕ → ℝ)),
      K ⊆ modelConvexSet ∧ Convex ℝ K ∧ IsCompact K ∧ LocallyCompactSpace ↥K ∧
        ¬ Module.Finite ℝ (vectorSpan ℝ K) :=
  let ⟨hconv, hcomp, hLC, hinf⟩ := zero_singleton_prod_unitCubeSeq_props (M := ell2Space)
  ⟨{(0 : ell2Space)} ×ˢ unitCubeSeq,
    Set.prod_mono (singleton_subset_iff.mpr (TauCeti.finiteSupportL2 ℝ).zero_mem) Subset.rfl,
    hconv, hcomp, hLC, hinf⟩

/-- Second canonical model $\sigma$-compact convex set
$M \times [0, 1] \subseteq (\ell_2 \times \mathbb{R}^{\mathbb{N}}) \times \mathbb{R}$. -/
noncomputable def modelConvexSetProdUnitInterval : Set ((ell2Space × (ℕ → ℝ)) × ℝ) :=
  modelConvexSet ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `TopologicalSpace.modelConvexSetProdUnitInterval`. -/
lemma modelConvexSetProdUnitInterval_def :
    modelConvexSetProdUnitInterval = modelConvexSet ×ˢ Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `TopologicalSpace.modelConvexSetProdUnitInterval`. -/
@[simp, grind =]
lemma mem_modelConvexSetProdUnitInterval_iff {p : (ell2Space × (ℕ → ℝ)) × ℝ} :
    p ∈ modelConvexSetProdUnitInterval ↔ p.1 ∈ modelConvexSet ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

private lemma closure_modelConvexSetProdUnitInterval :
    closure modelConvexSetProdUnitInterval = closure modelConvexSet ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [modelConvexSetProdUnitInterval_def, closure_prod_eq, isClosed_Icc.closure_eq]

private noncomputable def closureModelConvexSetProdUnitIntervalHomeomorph :
    ↥(closure modelConvexSetProdUnitInterval) ≃ₜ ell2Space × HilbertCube :=
  ((((Homeomorph.setCongr closure_modelConvexSetProdUnitInterval).trans
    (Homeomorph.Set.prod (closure modelConvexSet) (Set.Icc (0 : ℝ) 1))).trans
    (closureModelConvexSetHomeomorph.prodCongr (Homeomorph.refl ↥(Set.Icc (0 : ℝ) 1)))).trans
    (Homeomorph.prodAssoc ell2Space HilbertCube ↥(Set.Icc (0 : ℝ) 1))).trans
    ((Homeomorph.refl ell2Space).prodCongr hilbertCubeProdUnitIntervalHomeomorph)

/-- Unconditional (under standard Lean axioms) base-case verification on $M \times [0, 1]$: using
`TopologicalSpace.hilbertCubeProdUnitIntervalHomeomorph`,
$(\overline{M \times [0, 1]}, M \times [0, 1]) \cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
theorem isPairHomeomorphic_closure_modelConvexSetProdUnitInterval :
    IsPairHomeomorphic ↥(closure modelConvexSetProdUnitInterval)
      ((Subtype.val : ↥(closure modelConvexSetProdUnitInterval) →
        (ell2Space × (ℕ → ℝ)) × ℝ) ⁻¹' modelConvexSetProdUnitInterval)
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  rw [isPairHomeomorphic_iff]
  refine ⟨closureModelConvexSetProdUnitIntervalHomeomorph, ?_⟩
  ext ⟨x, z⟩; constructor
  · rintro ⟨⟨⟨⟨x', y'⟩, t'⟩, hcl⟩, hmem, heq⟩
    have hx' : x' = x := congrArg Prod.fst heq; subst hx'
    exact ⟨(mem_modelConvexSet_iff.mp (mem_modelConvexSetProdUnitInterval_iff.mp hmem).1).1,
      mem_univ z⟩
  · rintro ⟨hx, -⟩
    let p : HilbertCube × Set.Icc (0 : ℝ) 1 := hilbertCubeProdUnitIntervalHomeomorph.symm z
    let y : ℕ → ℝ := (unitCubeSeqHomeomorphHilbertCube.symm p.1).val
    have hy : y ∈ unitCubeSeq := (unitCubeSeqHomeomorphHilbertCube.symm p.1).property
    have hcl : ((x, y), (p.2 : ℝ)) ∈ closure modelConvexSetProdUnitInterval := by
      rw [closure_modelConvexSetProdUnitInterval, closure_modelConvexSet]
      exact ⟨⟨mem_univ x, hy⟩, p.2.property⟩
    refine ⟨⟨((x, y), (p.2 : ℝ)), hcl⟩,
      mem_modelConvexSetProdUnitInterval_iff.mpr
        ⟨mem_modelConvexSet_iff.mpr ⟨hx, hy⟩, p.2.property⟩,
      Prod.ext rfl ?_⟩
    change hilbertCubeProdUnitIntervalHomeomorph
      (unitCubeSeqHomeomorphHilbertCube ⟨y, hy⟩, p.2) = z
    rw [show (⟨y, hy⟩ : ↥unitCubeSeq) = unitCubeSeqHomeomorphHilbertCube.symm p.1 from rfl,
      unitCubeSeqHomeomorphHilbertCube.apply_symm_apply p.1]
    exact hilbertCubeProdUnitIntervalHomeomorph.apply_symm_apply z

/-- Unconditional verification under standard Lean axioms that
`TopologicalSpace.modelConvexSetProdUnitInterval`
satisfies all hypotheses of `TopologicalSpace.curtis_dobrowolski_mogilski` inside
$(\ell_2 \times \mathbb{R}^{\mathbb{N}}) \times \mathbb{R}$. -/
theorem modelConvexSetProdUnitInterval_hypotheses :
    IsSigmaCompact modelConvexSetProdUnitInterval ∧
      Convex ℝ modelConvexSetProdUnitInterval ∧
      IsAbsoluteRetractForMetrizable ↥(closure modelConvexSetProdUnitInterval) ∧
      ¬ LocallyCompactSpace ↥(closure modelConvexSetProdUnitInterval) ∧
      (∃ K : Set ((ell2Space × (ℕ → ℝ)) × ℝ),
        K ⊆ modelConvexSetProdUnitInterval ∧ Convex ℝ K ∧ IsCompact K ∧
          LocallyCompactSpace ↥K ∧ ¬ Module.Finite ℝ (vectorSpan ℝ K)) := by
  have hAR : IsAbsoluteRetractForMetrizable ↥(closure modelConvexSetProdUnitInterval) :=
    (isAbsoluteRetractForMetrizable_ell2Space.prod
      isAbsoluteRetractForMetrizable_hilbertCube).of_homeomorph
      closureModelConvexSetProdUnitIntervalHomeomorph.symm
  have hnotLC : ¬ LocallyCompactSpace ↥(closure modelConvexSetProdUnitInterval) := by
    intro hlc
    have : LocallyCompactSpace (ell2Space × HilbertCube) :=
      closureModelConvexSetProdUnitIntervalHomeomorph.locallyCompactSpace_iff.mp hlc
    have : LocallyCompactSpace ell2Space := locallyCompactSpace_of_prod_left hilbertCubeZero
    exact not_finiteDimensional_ell2Space (FiniteDimensional.of_locallyCompactSpace ℝ)
  obtain ⟨hconv0, hcomp0, _, _⟩ := zero_singleton_prod_unitCubeSeq_props (M := ell2Space)
  let K : Set ((ell2Space × (ℕ → ℝ)) × ℝ) := ({(0 : ell2Space)} ×ˢ unitCubeSeq) ×ˢ {(0 : ℝ)}
  have hcompK : IsCompact K := hcomp0.prod isCompact_singleton
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hcompK
  have hsubK : K ⊆ modelConvexSetProdUnitInterval :=
    Set.prod_mono
      (Set.prod_mono (singleton_subset_iff.mpr (TauCeti.finiteSupportL2 ℝ).zero_mem) Subset.rfl)
      (singleton_subset_iff.mpr (left_mem_Icc.mpr zero_le_one))
  have himgK :
      ((LinearMap.snd ℝ ell2Space (ℕ → ℝ)).comp (LinearMap.fst ℝ (ell2Space × (ℕ → ℝ)) ℝ)) '' K =
        unitCubeSeq :=
    Set.ext fun y ↦
      ⟨fun ⟨_, ⟨⟨_, hy⟩, _⟩, h⟩ ↦ h ▸ hy, fun hy ↦ ⟨((0, y), 0), ⟨⟨rfl, hy⟩, rfl⟩, rfl⟩⟩
  refine ⟨isSigmaCompact_prod_of_isCompact isSigmaCompact_modelConvexSet isCompact_Icc,
    convex_modelConvexSet.prod (convex_Icc 0 1), hAR, hnotLC,
    ⟨K, hsubK, hconv0.prod (convex_singleton 0), hcompK, inferInstance,
      not_module_finite_vectorSpan_of_image _ himgK not_module_finite_vectorSpan_unitCubeSeq⟩⟩

/-- Baire-category incompleteness theorem: `TauCeti.finiteSupportL2 ℝ` ($\ell_2^f \subseteq
\ell_2$) admits no complete compatible metric. -/
theorem not_isCompletelyMetrizableSpace_finiteSupportL2 :
    ¬ IsCompletelyMetrizableSpace ↥(TauCeti.finiteSupportL2 ℝ) := by
  intro hCM
  let F : ℕ → Set ↥(TauCeti.finiteSupportL2 ℝ) := fun N ↦ {x | ∀ k : ℕ, N ≤ k → x.val k = 0}
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := fun N ↦ by
    have heq : F N = ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x | x.val k = 0} := by
      ext x; simp only [F, Set.mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp continuous_subtypeVal)
        continuous_const
  let G : ℕ → Set ↥(TauCeti.finiteSupportL2 ℝ) := fun N ↦ (F N)ᶜ
  have hG_open : ∀ N : ℕ, IsOpen (G N) := fun N ↦ (hF_closed N).isOpen_compl
  have hG_dense : ∀ N : ℕ, Dense (G N) := fun N x ↦ by
    by_cases hxN : x.val N = 0
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let e : ↥(TauCeti.finiteSupportL2 ℝ) :=
        ⟨lp.single 2 N (ε / 2), single_mem_finiteSupportL2 N (ε / 2)⟩
      refine ⟨x + e, fun hmem ↦ ?_, ?_⟩
      · have hval : (x + e).val N = 0 := hmem N le_rfl
        have hcalc : (x + e).val N = ε / 2 := by
          rw [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, hxN, zero_add]
          change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (ε / 2)) N = ε / 2
          rw [lp.single_apply, Pi.single_eq_same]
        linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, ← Submodule.norm_coe]
        change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (ε / 2)‖ < ε
        rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity)]
        linarith
    · exact subset_closure fun hmem ↦ hxN (hmem N le_rfl)
  have hd : Dense (⋂ N : ℕ, G N) := dense_iInter_of_isOpen_nat hG_open hG_dense
  have : Nonempty ↥(TauCeti.finiteSupportL2 ℝ) := ⟨0⟩
  obtain ⟨z, hz⟩ := hd.nonempty
  obtain ⟨N, hN⟩ := mem_finiteSupportL2_iff_exists_forall_ge_eq_zero.mp z.property
  exact mem_iInter.mp hz N hN

end ModelSets

end TopologicalSpace
