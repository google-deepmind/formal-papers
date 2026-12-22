module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.SetTheory.Ordinal.RankBounds

import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.UrysohnsLemma

/-!
# Ordinal Spaces, the Deleted Tychonoff Plank, and Limits at Infinity in $C_0(K)$

This module formalizes the order-topological structure of the ordinal intervals $[0, a]$ and
$[0, a)$, the canonical one-point compactification homeomorphisms
$\alpha([0, a)) \simeq_t [0, a]$, $\alpha([0, \omega_1)) \simeq_t [0, \omega_1]$, and
$\alpha(\mathbb{N}) \simeq_t [0, \omega_0]$, rank-boundedness below $\omega_1$
(`TauCeti.BoundedRankOn` and `TauCeti.UnboundedRankOn`) and precompactness of $\sigma$-compact
subsets in $[0, \omega_1)$, locally compact Hausdorff spaces distinguishing the non-$\sigma$-compact
regimes of dense $\sigma$-compact subsets and precompact $\sigma$-compact subsets (via
`Set.Iio (Ordinal.omega 1)`, `Set.Iio (Ordinal.omega 1) ⊕ ℕ`, and `Ordinal.DeletedPlank`), the
characterization of locally compact Hausdorff spaces in which every $\sigma$-compact subset has
compact closure via eventual constancy and vanishing in $C_0(K, \mathbb{k})$, and the resulting
eventual vanishing and eventual constancy theorems on $[0, \omega_1)$ and $[0, \omega_1]$.

## Main declarations

- `Ordinal.instCompactSpaceIic`, `Ordinal.instWeaklyLocallyCompactSpaceIio`,
  `Ordinal.instLocallyCompactSpaceIio`: compactness of `Set.Iic a` and local compactness of
  `Set.Iio a`.
- `Ordinal.onePointIioHomeomorphIic`, `Ordinal.onePointIioOmegaOneHomeomorphIicOmegaOne`: the
  canonical homeomorphism `OnePoint (Set.Iio a) ≃ₜ Set.Iic a` and its specialization to
  `Ordinal.omega 1`.
- `Ordinal.onePointNatHomeomorphIicOmega0`: the canonical homeomorphism
  `OnePoint ℕ ≃ₜ Set.Iic Ordinal.omega0`.
- `Ordinal.instUncountableIioOmegaOne`, `Ordinal.instUncountableIicOmegaOne`,
  `Ordinal.exists_subset_Iic_of_isSigmaCompact_Iio_omega_one`,
  `Ordinal.boundedRankOn_val_of_isSigmaCompact_Iio_omega_one`,
  `Ordinal.unboundedRankOn_val_univ_Iio_omega_one`,
  `Ordinal.isCompact_closure_of_isSigmaCompact_Iio_omega_one`,
  `Ordinal.not_sigmaCompactSpace_Iio_omega_one`,
  `Ordinal.not_exists_isSigmaCompact_and_dense_Iio_omega_one`: uncountability, rank-boundedness
  below $\omega_1$, and precompactness of $\sigma$-compact subsets of $[0, \omega_1)$,
  non-$\sigma$-compactness, and absence of dense $\sigma$-compact subsets.
- `Ordinal.DeletedPlank`, `Ordinal.exists_isSigmaCompact_and_dense_deletedPlank`,
  `Ordinal.not_sigmaCompactSpace_deletedPlank`,
  `Ordinal.exists_isSigmaCompact_and_not_isCompact_closure_deletedPlank`,
  `Ordinal.not_exists_isSigmaCompact_and_dense_Iio_omega_one_sum_nat`,
  `Ordinal.exists_isSigmaCompact_and_not_isCompact_closure_Iio_omega_one_sum_nat`: locally compact
  Hausdorff witnesses for the non-$\sigma$-compact topological regimes.
- `TopologicalSpace.IsEventuallyConstantZeroAtInfty`,
  `TopologicalSpace.forall_isCompact_closure_iff_isEventuallyConstantZeroAtInfty`,
  `TopologicalSpace.forall_isCompact_closure_isSigmaCompact_tfae`: equivalence between
  precompactness of $\sigma$-compact subsets and eventual constancy/vanishing of functions in
  $C_0(K, \mathbb{k})$.
- `Ordinal.isEventuallyConstantZeroAtInfty_Iio_omega_one`,
  `Ordinal.exists_lt_omega_one_forall_gt_eq_zero_of_zeroAtInfty`,
  `Ordinal.exists_lt_top_forall_ge_eq_top_of_continuousMap`: eventual vanishing on $[0, \omega_1)$
  and eventual constancy of continuous functions on $[0, \omega_1]$.
-/

@[expose] public section

section OrdinalSpaces

open Set Filter Topology OnePoint

namespace Ordinal

/-- Every initial segment `Set.Iic b` of `Ordinal` is open in the order topology. -/
theorem isOpen_Iic_ordinal (b : Ordinal) : IsOpen (Set.Iic b) := by
  rw [← Set.Iio_add_one_eq_Iic]; exact isOpen_Iio

/-- Every initial segment `Set.Iic b` of `Ordinal` is compact in the order topology. -/
theorem isCompact_Iic_ordinal (b : Ordinal) : IsCompact (Set.Iic b) := by
  have h : Set.Iic b = Set.Icc 0 b := by ext x; simp
  exact h ▸ isCompact_Icc

/- Global `CompactSpace`, `WeaklyLocallyCompactSpace`, and `LocallyCompactSpace` instances on
`Set.Iic a` and `Set.Iio a` for `a : Ordinal` are registered for downstream modules constructing
function algebras on ordinal intervals. Because these classes are `Prop`-valued and keyed on the
concrete type `Ordinal`, they cannot create instance diamonds or slow down typeclass search. -/

/-- For every ordinal $a$, the space $[0, a] = \mathrm{Iic}\, a$ is compact. -/
instance instCompactSpaceIic (a : Ordinal) : CompactSpace (Set.Iic a) :=
  isCompact_iff_compactSpace.mp (isCompact_Iic_ordinal a)

/-- In the subspace `Set.Iio a` of ordinals below $a$, every initial segment `Set.Iic b` is
open. -/
theorem isOpen_Iic_Iio {a : Ordinal} (b : Set.Iio a) : IsOpen (Set.Iic b) := by
  have h : Set.Iic b = (Subtype.val : Set.Iio a → Ordinal) ⁻¹' Set.Iic b.val := rfl
  rw [h]
  exact (isOpen_Iic_ordinal b.val).preimage continuous_subtypeVal

/-- In the subspace `Set.Iio a` of ordinals below $a$, every initial segment `Set.Iic b` is
compact. -/
theorem isCompact_Iic_Iio {a : Ordinal} (b : Set.Iio a) : IsCompact (Set.Iic b) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have h : (Subtype.val : Set.Iio a → Ordinal) '' Set.Iic b = Set.Iic b.val := by
    ext x
    simp only [mem_image, mem_Iic, Subtype.exists]
    exact ⟨fun ⟨_, _, hyb, eq⟩ ↦ eq ▸ hyb, fun hxb ↦ ⟨x, hxb.trans_lt b.property, hxb, rfl⟩⟩
  rw [h]
  exact isCompact_Iic_ordinal b.val

/-- For every ordinal $a$, the space $[0, a) = \mathrm{Iio}\, a$ is weakly locally compact. -/
instance instWeaklyLocallyCompactSpaceIio (a : Ordinal) :
    WeaklyLocallyCompactSpace (Set.Iio a) where
  exists_compact_mem_nhds x :=
    ⟨Set.Iic x, isCompact_Iic_Iio x, (isOpen_Iic_Iio x).mem_nhds self_mem_Iic⟩

/-- For every ordinal $a$, the space $[0, a) = \mathrm{Iio}\, a$ is locally compact. -/
instance instLocallyCompactSpaceIio (a : Ordinal) : LocallyCompactSpace (Set.Iio a) :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Any compact subset of `Set.Iio a` (for $a > 0$) is contained in `Set.Iic b` for some
$b < a$. -/
theorem exists_subset_Iic_of_isCompact_Iio {a : Ordinal} (ha : 0 < a) {K : Set (Set.Iio a)}
    (hK : IsCompact K) :
    ∃ b : Set.Iio a, K ⊆ Set.Iic b := by
  have : Nonempty (Set.Iio a) := ⟨⟨0, ha⟩⟩
  have hdir : Directed (· ⊆ ·) (fun b : Set.Iio a ↦ Set.Iic b) :=
    Monotone.directed_le fun _ _ h ↦ Iic_subset_Iic.mpr h
  have hcov : K ⊆ ⋃ b : Set.Iio a, Set.Iic b := fun x _ ↦ mem_iUnion.mpr ⟨x, self_mem_Iic⟩
  exact hK.elim_directed_cover (fun b : Set.Iio a ↦ Set.Iic b) isOpen_Iic_Iio hcov hdir

/-- Canonical bijection between the one-point compactification `OnePoint (Set.Iio a)` and the
closed ordinal interval `Set.Iic a`. -/
noncomputable def onePointIioEquivIic (a : Ordinal) :
    OnePoint (Set.Iio a) ≃ Set.Iic a where
  toFun p := p.elim ⟨a, self_mem_Iic⟩ (fun x ↦ ⟨x.val, mem_Iic.mpr x.property.le⟩)
  invFun q := if h : q.val < a then ((⟨q.val, h⟩ : Set.Iio a) : OnePoint (Set.Iio a)) else ∞
  left_inv p := by
    induction p using OnePoint.rec with
    | infty => simp
    | coe x => simp [mem_Iio.mp x.property]
  right_inv q := by
    by_cases h : q.val < a
    · simp [h]
    · have hq : q = ⟨a, self_mem_Iic⟩ :=
      Subtype.ext (le_antisymm (mem_Iic.mp q.property) (not_lt.mp h))
      simp [hq]

/-- `onePointIioEquivIic a` maps `∞` to the top endpoint `⟨a, self_mem_Iic⟩`. -/
@[simp, grind =]
theorem onePointIioEquivIic_apply_infty (a : Ordinal) :
    onePointIioEquivIic a ∞ = ⟨a, self_mem_Iic⟩ := rfl

/-- `onePointIioEquivIic a` maps `(x : Set.Iio a)` to `⟨x.1, mem_Iic.mpr x.2.le⟩`. -/
@[simp, grind =]
theorem onePointIioEquivIic_apply_coe (a : Ordinal) (x : Set.Iio a) :
    onePointIioEquivIic a x = ⟨x.val, mem_Iic.mpr x.property.le⟩ := rfl

/-- `(onePointIioEquivIic a).symm` maps an element `q` with `q.1 < a` to `⟨q.1, hq⟩`. -/
@[simp, grind =]
theorem onePointIioEquivIic_symm_apply_of_lt (a : Ordinal) {q : Set.Iic a} (hq : q.val < a) :
    (onePointIioEquivIic a).symm q = ((⟨q.val, hq⟩ : Set.Iio a) : OnePoint (Set.Iio a)) := by
  simp [onePointIioEquivIic, hq]

/-- `(onePointIioEquivIic a).symm` maps the top endpoint `⟨a, self_mem_Iic⟩` to `∞`. -/
@[simp, grind =]
theorem onePointIioEquivIic_symm_apply_top (a : Ordinal) :
    (onePointIioEquivIic a).symm ⟨a, self_mem_Iic⟩ = ∞ := by
  simp [onePointIioEquivIic]

/-- The canonical bijection `onePointIioEquivIic a` is continuous. -/
theorem continuous_onePointIioEquivIic (a : Ordinal) : Continuous (onePointIioEquivIic a) := by
  let f : Set.Iio a → Set.Iic a := fun x ↦ ⟨x.val, mem_Iic.mpr x.property.le⟩
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  let y : Set.Iic a := ⟨a, self_mem_Iic⟩
  have hy : range f = {y}ᶜ := by
    ext z
    simp [f, y, Subtype.ext_iff, lt_iff_le_and_ne, mem_Iic.mp z.property]
  have htend : Tendsto f (coclosedCompact (Set.Iio a)) (𝓝 y) := by
    rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_left_iff]
    intro N hN
    obtain ⟨U, hU₁, hU₂, hU₃⟩ := mem_nhds_iff.mp hN
    refine ⟨f ⁻¹' Uᶜ, ?_, by simpa using (mapsTo_preimage f U).mono_right hU₁⟩
    rw [hf.isCompact_iff, image_preimage_eq_iff.mpr (by simpa [hy])]
    exact (isClosed_compl_iff.mpr hU₂).isCompact
  exact (OnePoint.continuous_iff (onePointIioEquivIic a)).mpr ⟨htend, hf.continuous⟩

/-- Canonical homeomorphism between the one-point compactification `OnePoint (Set.Iio a)` and the
closed ordinal interval `Set.Iic a`. -/
noncomputable def onePointIioHomeomorphIic (a : Ordinal) :
    OnePoint (Set.Iio a) ≃ₜ Set.Iic a where
  toEquiv := onePointIioEquivIic a
  continuous_toFun := continuous_onePointIioEquivIic a
  continuous_invFun :=
    (Continuous.homeoOfEquivCompactToT2 (continuous_onePointIioEquivIic a)).continuous_invFun

/-- `onePointIioHomeomorphIic a` maps `∞` to the top endpoint `⟨a, self_mem_Iic⟩`. -/
@[simp, grind =]
theorem onePointIioHomeomorphIic_apply_infty (a : Ordinal) :
    onePointIioHomeomorphIic a ∞ = ⟨a, self_mem_Iic⟩ := rfl

/-- `onePointIioHomeomorphIic a` maps `(x : Set.Iio a)` to `⟨x.1, mem_Iic.mpr x.2.le⟩`. -/
@[simp, grind =]
theorem onePointIioHomeomorphIic_apply_coe (a : Ordinal) (x : Set.Iio a) :
    onePointIioHomeomorphIic a x = ⟨x.val, mem_Iic.mpr x.property.le⟩ := rfl

/-- `(onePointIioHomeomorphIic a).symm` maps an element `q` with `q.1 < a` to `⟨q.1, hq⟩`. -/
@[simp, grind =]
theorem onePointIioHomeomorphIic_symm_apply_of_lt (a : Ordinal) {q : Set.Iic a} (hq : q.val < a) :
    (onePointIioHomeomorphIic a).symm q = ((⟨q.val, hq⟩ : Set.Iio a) : OnePoint (Set.Iio a)) :=
  onePointIioEquivIic_symm_apply_of_lt a hq

/-- `(onePointIioHomeomorphIic a).symm` maps the top endpoint `⟨a, self_mem_Iic⟩` to `∞`. -/
@[simp, grind =]
theorem onePointIioHomeomorphIic_symm_apply_top (a : Ordinal) :
    (onePointIioHomeomorphIic a).symm ⟨a, self_mem_Iic⟩ = ∞ :=
  onePointIioEquivIic_symm_apply_top a

/-- Canonical homeomorphism between `OnePoint (Set.Iio (Ordinal.omega 1))` and
`Set.Iic (Ordinal.omega 1)`, identifying $[0, \omega_1]$ with the one-point compactification of
$[0, \omega_1)$. -/
noncomputable abbrev onePointIioOmegaOneHomeomorphIicOmegaOne :
    OnePoint (Set.Iio (Ordinal.omega 1)) ≃ₜ Set.Iic (Ordinal.omega 1) :=
  onePointIioHomeomorphIic (Ordinal.omega 1)

/-- Canonical bijection between `OnePoint ℕ` and the ordinal interval `Set.Iic Ordinal.omega0`. -/
noncomputable def onePointNatEquivIicOmega0 : OnePoint ℕ ≃ Set.Iic Ordinal.omega0 where
  toFun p := p.elim ⟨Ordinal.omega0, self_mem_Iic⟩
    (fun n : ℕ ↦ ⟨(n : Ordinal), mem_Iic.mpr (Ordinal.natCast_lt_omega0 n).le⟩)
  invFun q :=
    if h : q.val < Ordinal.omega0 then
      ((Classical.choose (Ordinal.lt_omega0.mp h) : ℕ) : OnePoint ℕ)
    else ∞
  left_inv p := by
    induction p using OnePoint.rec with
    | infty => simp
    | coe n =>
      have hn : (n : Ordinal) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
      simp only [OnePoint.elim_some, Ordinal.natCast_lt_omega0, ↓reduceDIte, OnePoint.coe_eq_coe]
      exact Nat.cast_injective (Classical.choose_spec (Ordinal.lt_omega0.mp hn)).symm
  right_inv q := by
    by_cases h : q.val < Ordinal.omega0
    · have hspec := Classical.choose_spec (Ordinal.lt_omega0.mp h)
      ext
      simp [h, ← hspec]
    · have hq : q = ⟨Ordinal.omega0, self_mem_Iic⟩ :=
        Subtype.ext (le_antisymm (mem_Iic.mp q.property) (not_lt.mp h))
      simp [hq]

/-- `onePointNatEquivIicOmega0` sends `∞` to `⟨Ordinal.omega0, self_mem_Iic⟩`. -/
@[simp, grind =]
theorem onePointNatEquivIicOmega0_apply_infty :
    onePointNatEquivIicOmega0 ∞ = ⟨Ordinal.omega0, self_mem_Iic⟩ := rfl

/-- `onePointNatEquivIicOmega0` maps `(n : ℕ)` to the finite ordinal `(n : Ordinal)` in
`Set.Iic Ordinal.omega0`. -/
@[simp, grind =]
theorem onePointNatEquivIicOmega0_apply_coe (n : ℕ) :
    onePointNatEquivIicOmega0 ↑n =
      ⟨(n : Ordinal), mem_Iic.mpr (Ordinal.natCast_lt_omega0 n).le⟩ := rfl

/-- `onePointNatEquivIicOmega0.symm` maps `⟨Ordinal.omega0, self_mem_Iic⟩` to `∞`. -/
@[simp, grind =]
theorem onePointNatEquivIicOmega0_symm_apply_top :
    onePointNatEquivIicOmega0.symm ⟨Ordinal.omega0, self_mem_Iic⟩ = ∞ := by
  simp [onePointNatEquivIicOmega0]

/-- `onePointNatEquivIicOmega0.symm` maps a finite ordinal `n` to `(n : OnePoint ℕ)`. -/
@[simp, grind =]
theorem onePointNatEquivIicOmega0_symm_apply_natCast (n : ℕ) :
    onePointNatEquivIicOmega0.symm
        ⟨(n : Ordinal), mem_Iic.mpr (Ordinal.natCast_lt_omega0 n).le⟩ =
      ↑n :=
  (onePointNatEquivIicOmega0.symm_apply_eq).mpr
    (onePointNatEquivIicOmega0_apply_coe n).symm

/-- The canonical bijection `onePointNatEquivIicOmega0` is continuous. -/
theorem continuous_onePointNatEquivIicOmega0 : Continuous onePointNatEquivIicOmega0 := by
  rw [OnePoint.continuous_iff_from_nat, IsInducing.subtypeVal.tendsto_nhds_iff]
  simp only [Function.comp_def, onePointNatEquivIicOmega0_apply_coe,
    onePointNatEquivIicOmega0_apply_infty, ← Ordinal.iSup_natCast]
  exact tendsto_atTop_ciSup Nat.mono_cast bddAbove_of_small

/-- Canonical homeomorphism `OnePoint ℕ ≃ₜ Set.Iic Ordinal.omega0`. -/
noncomputable def onePointNatHomeomorphIicOmega0 : OnePoint ℕ ≃ₜ Set.Iic Ordinal.omega0 where
  toEquiv := onePointNatEquivIicOmega0
  continuous_toFun := continuous_onePointNatEquivIicOmega0
  continuous_invFun :=
    (Continuous.homeoOfEquivCompactToT2 continuous_onePointNatEquivIicOmega0).continuous_invFun

/-- `onePointNatHomeomorphIicOmega0` sends `∞` to `⟨Ordinal.omega0, self_mem_Iic⟩`. -/
@[simp, grind =]
theorem onePointNatHomeomorphIicOmega0_apply_infty :
    onePointNatHomeomorphIicOmega0 ∞ = ⟨Ordinal.omega0, self_mem_Iic⟩ := rfl

/-- `onePointNatHomeomorphIicOmega0` maps `(n : ℕ)` to the finite ordinal `(n : Ordinal)` in
`Set.Iic Ordinal.omega0`. -/
@[simp, grind =]
theorem onePointNatHomeomorphIicOmega0_apply_coe (n : ℕ) :
    onePointNatHomeomorphIicOmega0 ↑n =
      ⟨(n : Ordinal), mem_Iic.mpr (Ordinal.natCast_lt_omega0 n).le⟩ := rfl

/-- `onePointNatHomeomorphIicOmega0.symm` maps `⟨Ordinal.omega0, self_mem_Iic⟩` to `∞`. -/
@[simp, grind =]
theorem onePointNatHomeomorphIicOmega0_symm_apply_top :
    onePointNatHomeomorphIicOmega0.symm ⟨Ordinal.omega0, self_mem_Iic⟩ = ∞ :=
  onePointNatEquivIicOmega0_symm_apply_top

/-- `onePointNatHomeomorphIicOmega0.symm` maps a finite ordinal `n` to `(n : OnePoint ℕ)`. -/
@[simp, grind =]
theorem onePointNatHomeomorphIicOmega0_symm_apply_natCast (n : ℕ) :
    onePointNatHomeomorphIicOmega0.symm
        ⟨(n : Ordinal), mem_Iic.mpr (Ordinal.natCast_lt_omega0 n).le⟩ =
      ↑n :=
  onePointNatEquivIicOmega0_symm_apply_natCast n

/- Global `Nontrivial` and `Uncountable` instances on `Set.Iio (Ordinal.omega 1)` and
`Set.Iic (Ordinal.omega 1)` are registered for downstream modules working with $[0, \omega_1)$ and
$[0, \omega_1]$. Since both classes are `Prop`-valued and keyed on the concrete ordinal
`Ordinal.omega 1`, these instances cannot create diamonds or slow down typeclass search. -/

/-- The ordinal space $[0, \omega_1) = \mathrm{Iio}\, (\mathrm{Ordinal.omega}\, 1)$ is
nontrivial. -/
instance instNontrivialIioOmegaOne : Nontrivial (Set.Iio (Ordinal.omega 1)) :=
  ⟨⟨0, Ordinal.omega_pos 1⟩,
   ⟨1, by simpa using (Ordinal.natCast_lt_omega0 1).trans_le (Ordinal.omega0_le_omega 1)⟩,
   fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- The closed ordinal space $[0, \omega_1] = \mathrm{Iic}\, (\mathrm{Ordinal.omega}\, 1)$ is
nontrivial. -/
instance instNontrivialIicOmegaOne : Nontrivial (Set.Iic (Ordinal.omega 1)) :=
  ⟨⟨0, mem_Iic.mpr (Ordinal.omega_pos 1).le⟩,
   ⟨1, mem_Iic.mpr
     (by simpa using ((Ordinal.natCast_lt_omega0 1).trans_le (Ordinal.omega0_le_omega 1)).le)⟩,
   fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- The half-open ordinal space $[0, \omega_1)$ is uncountable. -/
theorem not_countable_Iio_omega_one : ¬ Countable (Set.Iio (Ordinal.omega 1)) := by
  intro hcount
  have hlt : (⨆ x : Set.Iio (Ordinal.omega 1), (x : Ordinal)) < Ordinal.omega 1 :=
    Ordinal.iSup_lt_omega_one fun x ↦ x.property
  let B : Ordinal := ⨆ x : Set.Iio (Ordinal.omega 1), (x : Ordinal)
  have hB1 : B + 1 < Ordinal.omega 1 := (Cardinal.isSuccLimit_omega 1).add_one_lt hlt
  have hle : B + 1 ≤ B :=
    le_ciSup (f := fun x : Set.Iio (Ordinal.omega 1) ↦ (x : Ordinal))
      bddAbove_of_small ⟨B + 1, hB1⟩
  exact (lt_add_one B).not_ge hle

/-- Uncountability typeclass instance for the half-open ordinal space $[0, \omega_1)$. -/
instance instUncountableIioOmegaOne : Uncountable (Set.Iio (Ordinal.omega 1)) :=
  not_countable_iff.mp not_countable_Iio_omega_one

/-- The closed ordinal space $[0, \omega_1] = \mathrm{Iic}\, (\mathrm{Ordinal.omega}\, 1)$ is
uncountable. -/
theorem not_countable_Iic_omega_one : ¬ Countable (Set.Iic (Ordinal.omega 1)) := by
  intro hcount
  have hinj : Function.Injective
      (Set.inclusion (Iio_subset_Iic_self :
        Set.Iio (Ordinal.omega 1) ⊆ Set.Iic (Ordinal.omega 1))) :=
    Set.inclusion_injective Iio_subset_Iic_self
  exact not_countable_Iio_omega_one (Function.Injective.countable hinj)

/-- Uncountability typeclass instance for the closed ordinal space $[0, \omega_1]$. -/
instance instUncountableIicOmegaOne : Uncountable (Set.Iic (Ordinal.omega 1)) :=
  not_countable_iff.mp not_countable_Iic_omega_one

/-- Every $\sigma$-compact subset of $[0, \omega_1)$ is contained in $[0, b]$ for some
$b < \omega_1$. -/
theorem exists_subset_Iic_of_isSigmaCompact_Iio_omega_one
    {s : Set (Set.Iio (Ordinal.omega 1))} (hs : IsSigmaCompact s) :
    ∃ b : Set.Iio (Ordinal.omega 1), s ⊆ Set.Iic b := by
  rcases hs with ⟨K, hKcomp, rfl⟩
  choose b hb using fun n ↦ exists_subset_Iic_of_isCompact_Iio (Ordinal.omega_pos 1) (hKcomp n)
  have hB : (⨆ n : ℕ, (b n : Ordinal)) < Ordinal.omega 1 :=
    Ordinal.iSup_lt_omega_one fun n ↦ (b n).property
  refine ⟨⟨⨆ n : ℕ, (b n : Ordinal), hB⟩, iUnion_subset fun n x hx ↦ mem_Iic.mpr ?_⟩
  exact (mem_Iic.mp (hb n hx)).trans
    (le_ciSup (f := fun m : ℕ ↦ (b m : Ordinal)) bddAbove_of_small n)

/-- Every $\sigma$-compact subset of $[0, \omega_1)$ has ordinal values strictly bounded below
$\omega_1$ (`TauCeti.BoundedRankOn Subtype.val s`). -/
theorem boundedRankOn_val_of_isSigmaCompact_Iio_omega_one
    {s : Set (Set.Iio (Ordinal.omega 1))} (hs : IsSigmaCompact s) :
    TauCeti.BoundedRankOn Subtype.val s := by
  obtain ⟨b, hb⟩ := exists_subset_Iic_of_isSigmaCompact_Iio_omega_one hs
  refine TauCeti.boundedRankOn_iff.mpr
    ⟨(b : Ordinal) + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt b.property, fun x hx ↦ ?_⟩
  exact (Subtype.coe_le_coe.mpr (mem_Iic.mp (hb hx))).trans_lt (lt_add_one (b : Ordinal))

/-- The full half-open ordinal interval $[0, \omega_1)$ is rank-unbounded below $\omega_1$
(`TauCeti.UnboundedRankOn Subtype.val Set.univ`). -/
theorem unboundedRankOn_val_univ_Iio_omega_one :
    TauCeti.UnboundedRankOn (Subtype.val : Set.Iio (Ordinal.omega 1) → Ordinal) Set.univ := by
  rw [TauCeti.unboundedRankOn_iff]
  intro β hβ
  exact ⟨⟨β, hβ⟩, mem_univ _, le_rfl⟩

/-- Every $\sigma$-compact subset of $[0, \omega_1)$ has compact closure in $[0, \omega_1)$. -/
theorem isCompact_closure_of_isSigmaCompact_Iio_omega_one
    (s : Set (Set.Iio (Ordinal.omega 1))) (hs : IsSigmaCompact s) :
    IsCompact (closure s) := by
  obtain ⟨b, hb⟩ := exists_subset_Iic_of_isSigmaCompact_Iio_omega_one hs
  exact (isCompact_Iic_Iio b).of_isClosed_subset isClosed_closure
    (closure_minimal hb (isCompact_Iic_Iio b).isClosed)

/-- The ordinal space $[0, \omega_1) = \mathrm{Iio}\, (\mathrm{Ordinal.omega}\, 1)$ is not
$\sigma$-compact. -/
theorem not_sigmaCompactSpace_Iio_omega_one : ¬ SigmaCompactSpace (Set.Iio (Ordinal.omega 1)) :=
  fun hsig ↦ (TauCeti.unboundedRankOn_iff_not_boundedRankOn.mp
    unboundedRankOn_val_univ_Iio_omega_one)
    (boundedRankOn_val_of_isSigmaCompact_Iio_omega_one (isSigmaCompact_univ_iff.mpr hsig))

/-- The ordinal space $[0, \omega_1) = \mathrm{Iio}\, (\mathrm{Ordinal.omega}\, 1)$ admits no dense
$\sigma$-compact subset. -/
theorem not_exists_isSigmaCompact_and_dense_Iio_omega_one :
    ¬ ∃ s : Set (Set.Iio (Ordinal.omega 1)), IsSigmaCompact s ∧ Dense s := by
  rintro ⟨s, hs, hd⟩
  have hcomp : IsCompact (Set.univ : Set (Set.Iio (Ordinal.omega 1))) :=
    hd.closure_eq ▸ isCompact_closure_of_isSigmaCompact_Iio_omega_one s hs
  exact not_sigmaCompactSpace_Iio_omega_one (isSigmaCompact_univ_iff.mp hcomp.isSigmaCompact)

/-- The disjoint union $\mathrm{Iio}\, (\mathrm{Ordinal.omega}\, 1) \oplus \mathbb{N}$ admits no
dense $\sigma$-compact subset. -/
theorem not_exists_isSigmaCompact_and_dense_Iio_omega_one_sum_nat :
    ¬ ∃ s : Set (Set.Iio (Ordinal.omega 1) ⊕ ℕ), IsSigmaCompact s ∧ Dense s := by
  rintro ⟨s, hs, hd⟩
  let r : Set.Iio (Ordinal.omega 1) ⊕ ℕ → Set.Iio (Ordinal.omega 1) :=
    Sum.elim id (fun _ ↦ ⟨0, Ordinal.omega_pos 1⟩)
  have hr : Continuous r := continuous_id.sumElim continuous_const
  obtain ⟨b, hb⟩ := exists_subset_Iic_of_isSigmaCompact_Iio_omega_one (hs.image hr)
  let b1 : Set.Iio (Ordinal.omega 1) :=
    ⟨(b : Ordinal) + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt b.property⟩
  have hUopen : IsOpen (Sum.inl '' (Set.Iic b)ᶜ : Set (Set.Iio (Ordinal.omega 1) ⊕ ℕ)) :=
    isOpenMap_inl _ (isCompact_Iic_Iio b).isClosed.isOpen_compl
  have hUnonempty : (Sum.inl '' (Set.Iic b)ᶜ :
      Set (Set.Iio (Ordinal.omega 1) ⊕ ℕ)).Nonempty :=
    ⟨Sum.inl b1, b1, fun hle ↦ (lt_add_one (b : Ordinal)).not_ge (mem_Iic.mp hle), rfl⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hzs⟩ := hd.inter_open_nonempty _ hUopen hUnonempty
  exact hy (hb ⟨Sum.inl y, hzs, rfl⟩)

/-- The disjoint union $\mathrm{Iio}\, (\mathrm{Ordinal.omega}\, 1) \oplus \mathbb{N}$ possesses a
$\sigma$-compact subset (the discrete summand $\mathbb{N}$) whose closure is not compact. -/
theorem exists_isSigmaCompact_and_not_isCompact_closure_Iio_omega_one_sum_nat :
    ∃ s : Set (Set.Iio (Ordinal.omega 1) ⊕ ℕ), IsSigmaCompact s ∧ ¬ IsCompact (closure s) := by
  refine ⟨range Sum.inr, ?_, ?_⟩
  · rw [← image_univ]
    exact isSigmaCompact_univ.image continuous_inr
  · intro hc
    let p : Set.Iio (Ordinal.omega 1) ⊕ ℕ → ℕ := Sum.elim (fun _ ↦ 0) id
    have hp : Continuous p := continuous_const.sumElim continuous_id
    have huniv : p '' closure (range Sum.inr) = Set.univ := by
      ext n
      exact ⟨fun _ ↦ mem_univ n, fun _ ↦ ⟨Sum.inr n, subset_closure ⟨n, rfl⟩, rfl⟩⟩
    have hcomp : IsCompact (Set.univ : Set ℕ) := huniv ▸ hc.image hp
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    exact (Nat.lt_succ_self M).not_ge (hM (mem_univ (M + 1)))

/-- The disjoint union $\mathrm{Iio}\, (\mathrm{Ordinal.omega}\, 1) \oplus \mathbb{N}$ is not
$\sigma$-compact. -/
theorem not_sigmaCompactSpace_Iio_omega_one_sum_nat :
    ¬ SigmaCompactSpace (Set.Iio (Ordinal.omega 1) ⊕ ℕ) :=
  fun hsig ↦ not_exists_isSigmaCompact_and_dense_Iio_omega_one_sum_nat
    ⟨Set.univ, isSigmaCompact_univ_iff.mpr hsig, dense_univ⟩

/- We specialize `Ordinal.omega.{0} 1` to universe `0` in `DeletedPlank` so that the concrete
witness space `DeletedPlank` lives in `Type 1` with no free universe parameter. -/

/-- The deleted Tychonoff plank, defined as the open subspace of
`OnePoint (Set.Iio (Ordinal.omega 1)) × OnePoint ℕ` obtained by removing the corner point
`(∞, ∞)`. -/
def DeletedPlank : Type 1 :=
  {p : OnePoint (Set.Iio (Ordinal.omega.{0} 1)) × OnePoint ℕ // p ≠ (∞, ∞)}

/-- Underlying point of `DeletedPlank` in `OnePoint (Set.Iio (Ordinal.omega 1)) × OnePoint ℕ`. -/
def DeletedPlank.val (z : DeletedPlank) :
    OnePoint (Set.Iio (Ordinal.omega.{0} 1)) × OnePoint ℕ := Subtype.val z

/-- Every point of `DeletedPlank` is distinct from the removed corner `(∞, ∞)`. -/
theorem DeletedPlank.val_ne_infty (z : DeletedPlank) : z.val ≠ (∞, ∞) := z.property

/-- Extensionality for points of `DeletedPlank` via `DeletedPlank.val`. -/
@[ext]
theorem DeletedPlank.ext {z w : DeletedPlank} (h : z.val = w.val) : z = w := Subtype.ext h

/-- Constructor for `DeletedPlank` from a point distinct from `(∞, ∞)`. -/
def DeletedPlank.mk (p : OnePoint (Set.Iio (Ordinal.omega.{0} 1)) × OnePoint ℕ)
    (hp : p ≠ (∞, ∞)) : DeletedPlank := ⟨p, hp⟩

/-- Underlying coordinate pair of `DeletedPlank.mk p hp`. -/
@[simp, grind =]
theorem DeletedPlank.val_mk (p : OnePoint (Set.Iio (Ordinal.omega.{0} 1)) × OnePoint ℕ)
    (hp : p ≠ (∞, ∞)) : (DeletedPlank.mk p hp).val = p := rfl

/- Global topological and `Nontrivial` instances on the dedicated definition `DeletedPlank` cannot
create instance diamonds or slow down typeclass search. -/

/-- Subspace topology on `DeletedPlank` induced from the product compactification. -/
instance instTopologicalSpaceDeletedPlank : TopologicalSpace DeletedPlank :=
  TopologicalSpace.induced DeletedPlank.val inferInstance

/-- The canonical inclusion `DeletedPlank.val` is an open topological embedding. -/
theorem DeletedPlank.isOpenEmbedding_val : IsOpenEmbedding DeletedPlank.val where
  toIsInducing := ⟨rfl⟩
  injective := Subtype.val_injective
  isOpen_range := by
    have h : range DeletedPlank.val = {(∞, ∞)}ᶜ := by
      ext p
      exact ⟨by rintro ⟨z, rfl⟩; exact z.val_ne_infty, fun hp ↦ ⟨DeletedPlank.mk p hp, rfl⟩⟩
    rw [h]
    exact isClosed_singleton.isOpen_compl

/-- The deleted Tychonoff plank `DeletedPlank` is a Hausdorff topological space. -/
instance instT2SpaceDeletedPlank : T2Space DeletedPlank :=
  DeletedPlank.isOpenEmbedding_val.t2Space

/-- The deleted Tychonoff plank `DeletedPlank` is a locally compact topological space. -/
instance instLocallyCompactSpaceDeletedPlank : LocallyCompactSpace DeletedPlank :=
  DeletedPlank.isOpenEmbedding_val.locallyCompactSpace

/-- The deleted Tychonoff plank `DeletedPlank` is a nontrivial type. -/
instance instNontrivialDeletedPlank : Nontrivial DeletedPlank :=
  ⟨DeletedPlank.mk (∞, ((0 : ℕ) : OnePoint ℕ)) (by simp),
   DeletedPlank.mk (∞, ((1 : ℕ) : OnePoint ℕ)) (by simp),
   fun h ↦ by
     have h1 : ((0 : ℕ) : OnePoint ℕ) = ((1 : ℕ) : OnePoint ℕ) :=
       congrArg (fun z : DeletedPlank ↦ z.val.2) h
     exact Nat.zero_ne_one (OnePoint.coe_eq_coe.mp h1)⟩

/-- The $n$-th horizontal slice inclusion into `DeletedPlank`. -/
def deletedPlankRow (n : ℕ) (x : OnePoint (Set.Iio (Ordinal.omega.{0} 1))) : DeletedPlank :=
  DeletedPlank.mk (x, ↑n) (by simp)

/-- Definitional unfolding of `Ordinal.deletedPlankRow`. -/
theorem deletedPlankRow_def (n : ℕ) (x : OnePoint (Set.Iio (Ordinal.omega.{0} 1))) :
    deletedPlankRow n x = DeletedPlank.mk (x, ↑n) (by simp) := rfl

/-- First coordinate of `deletedPlankRow n x`. -/
@[simp, grind =]
theorem deletedPlankRow_fst (n : ℕ) (x : OnePoint (Set.Iio (Ordinal.omega.{0} 1))) :
    (deletedPlankRow n x).val.1 = x := rfl

/-- Second coordinate of `deletedPlankRow n x`. -/
@[simp, grind =]
theorem deletedPlankRow_snd (n : ℕ) (x : OnePoint (Set.Iio (Ordinal.omega.{0} 1))) :
    (deletedPlankRow n x).val.2 = ↑n := rfl

/-- For each $n \in \mathbb{N}$, the $n$-th horizontal slice inclusion `deletedPlankRow n` is
continuous. -/
theorem continuous_deletedPlankRow (n : ℕ) : Continuous (deletedPlankRow n) :=
  DeletedPlank.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    (continuous_id.prodMk continuous_const)

/-- The deleted Tychonoff plank `DeletedPlank` is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_deletedPlank : ¬ SigmaCompactSpace DeletedPlank := by
  intro hsig
  let F : Set DeletedPlank := {z : DeletedPlank | z.val.2 = ∞}
  have hF : IsClosed F :=
    isClosed_singleton.preimage (continuous_snd.comp DeletedPlank.isOpenEmbedding_val.continuous)
  rcases isSigmaCompact_univ_iff.mpr hsig with ⟨K, hKcomp, hKcov⟩
  have hFsig : IsSigmaCompact F :=
    ⟨fun n ↦ K n ∩ F, fun n ↦ (hKcomp n).inter_right hF,
      by rw [← iUnion_inter, hKcov, Set.univ_inter]⟩
  let r : DeletedPlank → OnePoint (Set.Iio (Ordinal.omega.{0} 1)) := fun z ↦ z.val.1
  have hr : Continuous r := continuous_fst.comp DeletedPlank.isOpenEmbedding_val.continuous
  have hrange : r '' F = range (OnePoint.some :
      Set.Iio (Ordinal.omega.{0} 1) → OnePoint (Set.Iio (Ordinal.omega.{0} 1))) := by
    ext x
    constructor
    · rintro ⟨z, hFmem, rfl⟩
      have hz : z.val.2 = ∞ := hFmem
      have ha : z.val.1 ≠ ∞ := fun h ↦ z.val_ne_infty (Prod.ext h hz)
      exact OnePoint.ne_infty_iff_exists.mp ha
    · rintro ⟨a, rfl⟩
      exact ⟨DeletedPlank.mk (a, ∞) (by simp), rfl, rfl⟩
  have hcoe_sig : IsSigmaCompact (range (OnePoint.some :
      Set.Iio (Ordinal.omega.{0} 1) → OnePoint (Set.Iio (Ordinal.omega.{0} 1)))) :=
    hrange ▸ hFsig.image hr
  rw [← image_univ, ← OnePoint.isOpenEmbedding_coe.isEmbedding.isSigmaCompact_iff] at hcoe_sig
  exact not_sigmaCompactSpace_Iio_omega_one (isSigmaCompact_univ_iff.mp hcoe_sig)

/-- The deleted Tychonoff plank `DeletedPlank` admits a dense $\sigma$-compact subset (the union of
its horizontal rows $\alpha([0, \omega_1)) \times \{n\}$ for $n \in \mathbb{N}$). -/
theorem exists_isSigmaCompact_and_dense_deletedPlank :
    ∃ s : Set DeletedPlank, IsSigmaCompact s ∧ Dense s := by
  refine ⟨⋃ n : ℕ, range (deletedPlankRow n), ?_, ?_⟩
  · exact ⟨fun n ↦ range (deletedPlankRow n),
      fun n ↦ isCompact_range (continuous_deletedPlankRow n), rfl⟩
  · rw [dense_iff_inter_open]
    intro U hU ⟨z, hz⟩
    have hUopen : IsOpen (DeletedPlank.val '' U) :=
      DeletedPlank.isOpenEmbedding_val.isOpenMap U hU
    obtain ⟨V₁, V₂, hV₁, hV₂, hz₁, hz₂, hsub⟩ :=
      isOpen_prod_iff.mp hUopen z.val.1 z.val.2 ⟨z, hz, rfl⟩
    have hex : ∃ n : ℕ, (n : OnePoint ℕ) ∈ V₂ := by
      rcases eq_or_ne z.val.2 ∞ with hinf | hfin
      · have hcomp : IsCompact ((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' V₂)ᶜ :=
          ((OnePoint.isOpen_iff_of_mem (hinf ▸ hz₂)).mp hV₂).2
        obtain ⟨M, hM⟩ := hcomp.bddAbove
        refine ⟨M + 1, ?_⟩
        by_contra hnot
        exact (Nat.lt_succ_self M).not_ge (hM hnot)
      · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hfin
        exact ⟨n, hn.symm ▸ hz₂⟩
    obtain ⟨n, hn⟩ := hex
    have hmem : (z.val.1, (n : OnePoint ℕ)) ∈ V₁ ×ˢ V₂ := ⟨hz₁, hn⟩
    obtain ⟨w, hwU, hw_eq⟩ := hsub hmem
    have hw_row : w = deletedPlankRow n z.val.1 := DeletedPlank.ext hw_eq
    exact ⟨w, hwU, mem_iUnion.mpr ⟨n, z.val.1, hw_row.symm⟩⟩

/-- The deleted Tychonoff plank `DeletedPlank` possesses a $\sigma$-compact subset whose closure is
not compact. -/
theorem exists_isSigmaCompact_and_not_isCompact_closure_deletedPlank :
    ∃ s : Set DeletedPlank, IsSigmaCompact s ∧ ¬ IsCompact (closure s) := by
  obtain ⟨s, hs, hd⟩ := exists_isSigmaCompact_and_dense_deletedPlank
  refine ⟨s, hs, fun hcomp ↦ not_sigmaCompactSpace_deletedPlank ?_⟩
  rw [hd.closure_eq] at hcomp
  exact isSigmaCompact_univ_iff.mp hcomp.isSigmaCompact

end Ordinal

end OrdinalSpaces

section PrecompactnessAndLimitAtInfinityProperties

open Set Filter OnePoint ZeroAtInftyContinuousMap
open scoped Topology BoundedContinuousFunction ZeroAtInfty

namespace TopologicalSpace

/-- Predicate asserting that every continuous function on $K$ tending to zero at infinity
(`f : C₀(K, 𝕜)`) is constant outside some compact subset $K' \subseteq K$. -/
def IsEventuallyConstantZeroAtInfty (K 𝕜 : Type*) [TopologicalSpace K]
    [TopologicalSpace 𝕜] [Zero 𝕜] : Prop :=
  ∀ f : C₀(K, 𝕜), ∃ K' : Set K, IsCompact K' ∧ ∃ c : 𝕜, ∀ x ∉ K', f x = c

/-- Unfolding lemma for `IsEventuallyConstantZeroAtInfty`. -/
@[simp, grind =]
theorem isEventuallyConstantZeroAtInfty_iff (K 𝕜 : Type*) [TopologicalSpace K]
    [TopologicalSpace 𝕜] [Zero 𝕜] :
    IsEventuallyConstantZeroAtInfty K 𝕜 ↔
      ∀ f : C₀(K, 𝕜), ∃ K' : Set K, IsCompact K' ∧ ∃ c : 𝕜, ∀ x ∉ K', f x = c := Iff.rfl

/-- On a topological space $K$ with a Hausdorff codomain $\mathbb{k}$, every `f : C₀(K, 𝕜)` is
constant outside a compact set if and only if every `f : C₀(K, 𝕜)` vanishes outside a compact
set. -/
theorem isEventuallyConstantZeroAtInfty_iff_forall_eq_zero
    {K 𝕜 : Type*} [TopologicalSpace K] [TopologicalSpace 𝕜] [T2Space 𝕜] [Zero 𝕜] :
    IsEventuallyConstantZeroAtInfty K 𝕜 ↔
      ∀ f : C₀(K, 𝕜), ∃ K' : Set K, IsCompact K' ∧ ∀ x ∉ K', f x = 0 := by
  constructor
  · intro h f
    obtain ⟨K', hK', c, hfc⟩ := h f
    by_cases hcomp : CompactSpace K
    · exact ⟨Set.univ, isCompact_univ, fun x hx ↦ (hx (mem_univ x)).elim⟩
    · have hne : (cocompact K).NeBot := cocompact_neBot_iff.mpr (not_compactSpace_iff.mp hcomp)
      have hev : (f : K → 𝕜) =ᶠ[cocompact K] fun _ ↦ c :=
        eventually_of_mem (mem_cocompact.mpr ⟨K', hK', Subset.rfl⟩) hfc
      have htc : Tendsto f (cocompact K) (𝓝 c) := tendsto_const_nhds.congr' hev.symm
      have hc0 : c = 0 := tendsto_nhds_unique htc f.zero_at_infty'
      exact ⟨K', hK', fun x hx ↦ (hfc x hx).trans hc0⟩
  · intro h f
    obtain ⟨K', hK', hf0⟩ := h f
    exact ⟨K', hK', 0, hf0⟩

/-- If every $\sigma$-compact subset of $K$ has compact closure, then every `f : C₀(K, 𝕜)` vanishes
(and hence is constant) outside a compact set. -/
theorem isEventuallyConstantZeroAtInfty_of_forall_isCompact_closure
    {K 𝕜 : Type*} [TopologicalSpace K] [NormedAddCommGroup 𝕜]
    (h : ∀ s : Set K, IsSigmaCompact s → IsCompact (closure s)) :
    IsEventuallyConstantZeroAtInfty K 𝕜 := by
  intro f
  let A : ℕ → Set K := fun n ↦ {x : K | (n + 1 : ℝ)⁻¹ ≤ ‖f x‖}
  have hA : ∀ n, IsCompact (A n) := by
    intro n
    have hball : Metric.ball (0 : 𝕜) (n + 1 : ℝ)⁻¹ ∈ 𝓝 (0 : 𝕜) :=
      Metric.ball_mem_nhds 0 (by positivity)
    obtain ⟨C, hCcomp, hCsub⟩ :=
      mem_cocompact.mp (f.zero_at_infty' hball)
    have hAn_closed : IsClosed (A n) := isClosed_le continuous_const f.continuous.norm
    refine hCcomp.of_isClosed_subset hAn_closed fun x hx ↦ ?_
    by_contra hxC
    have hmem : f x ∈ Metric.ball (0 : 𝕜) (n + 1 : ℝ)⁻¹ := hCsub hxC
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hxle : (n + 1 : ℝ)⁻¹ ≤ ‖f x‖ := hx
    exact not_lt_of_ge hxle hmem
  have hsig : IsSigmaCompact (⋃ n : ℕ, A n) := ⟨A, hA, rfl⟩
  refine ⟨closure (⋃ n : ℕ, A n), h _ hsig, 0, fun x hx ↦ ?_⟩
  have hxA : ∀ n : ℕ, ‖f x‖ < (n + 1 : ℝ)⁻¹ := by
    intro n
    by_contra hge
    exact hx (subset_closure (mem_iUnion.mpr ⟨n, not_lt.mp hge⟩))
  by_contra hne
  have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  rw [one_div] at hn
  exact not_lt_of_ge hn.le (hxA n)

private lemma exists_zeroAtInfty_cutoff_of_isCompact
    {K : Type*} [TopologicalSpace K] [LocallyCompactSpace K] [RegularSpace K]
    {s : Set K} (hs : IsCompact s) :
    ∃ g : C₀(K, ℝ), (∀ x ∈ s, g x = 1) ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨K', hK', hsK'⟩ := exists_compact_superset hs
  obtain ⟨f, hf1, hf0, hfIcc⟩ := exists_continuous_zero_one_of_isCompact hs
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hsK')
  have h_ev : (fun x : K ↦ 1 - f x) =ᶠ[cocompact K] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem hK'.compl_mem_cocompact fun x hx ↦
      sub_eq_zero.mpr (hf0 (fun h ↦ hx (interior_subset h))).symm
  refine ⟨⟨⟨fun x ↦ 1 - f x, continuous_const.sub f.continuous⟩,
    tendsto_const_nhds.congr' h_ev.symm⟩, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · change (1 : ℝ) - f x = 1
    exact sub_eq_self.mpr (hf1 hx)
  · exact ⟨sub_nonneg.mpr (hfIcc x).2, sub_le_self 1 (hfIcc x).1⟩

/-- Given a sequence of compact subsets `C n` of a locally compact regular space $K$, the weighted
series $\sum_{n=0}^\infty 2^{-n} g_n$ of Urysohn cutoff functions defines a function in `C₀(K, ℝ)`
that is strictly positive on $\bigcup_n C_n$. -/
theorem exists_zeroAtInfty_pos_on_iUnion_of_isCompact
    {K : Type*} [TopologicalSpace K] [LocallyCompactSpace K] [RegularSpace K]
    {C : ℕ → Set K} (hC : ∀ n, IsCompact (C n)) :
    ∃ G : C₀(K, ℝ), ∀ n, ∀ x ∈ C n, 0 < G x := by
  choose g hg1 hgIcc using fun n ↦ exists_zeroAtInfty_cutoff_of_isCompact (hC n)
  let u : ℕ → (K →ᵇ ℝ) := fun n ↦ ((1 / 2 : ℝ) ^ n) • (g n).toBCF
  have hg_norm : ∀ n, ‖(g n).toBCF‖ ≤ 1 := fun n ↦
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
      rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_of_nonneg (hgIcc n x).1]
      exact (hgIcc n x).2
  have hu_norm : ∀ n, ‖u n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hg_norm n)
  have hu_sum : Summable u := Summable.of_norm_bounded summable_geometric_two hu_norm
  let F : K →ᵇ ℝ := ∑' n : ℕ, u n
  have hF_tendsto : Tendsto F (cocompact K) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_sum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
    have hS_tendsto : Tendsto (fun x : K ↦ (∑ n ∈ Finset.range N, u n) x) (cocompact K) (𝓝 0) := by
      have hsum : Tendsto (fun x : K ↦ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * (g n) x)
          (cocompact K) (𝓝 (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * (0 : ℝ))) :=
        tendsto_finsetSum (Finset.range N) fun n _ ↦
          (g n).zero_at_infty'.const_mul ((1 / 2 : ℝ) ^ n)
      have heq : (fun x : K ↦ (∑ n ∈ Finset.range N, u n) x) =
          fun x : K ↦ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * (g n) x := by
        ext x
        simp [u]
      rw [heq]
      simpa using hsum
    have hS : {x : K | dist ((∑ n ∈ Finset.range N, u n) x) 0 < ε / 2} ∈ cocompact K :=
      Metric.tendsto_nhds.mp hS_tendsto (ε / 2) (half_pos hε)
    filter_upwards [hS] with x hx
    calc dist (F x) 0
      _ ≤ dist (F x) ((∑ n ∈ Finset.range N, u n) x) +
          dist ((∑ n ∈ Finset.range N, u n) x) 0 := dist_triangle _ _ _
      _ ≤ dist F (∑ n ∈ Finset.range N, u n) +
          dist ((∑ n ∈ Finset.range N, u n) x) 0 := by
        gcongr
        exact BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ hx
        rw [dist_comm]
        exact hN N le_rfl
      _ = ε := add_halves ε
  refine ⟨⟨F.toContinuousMap, hF_tendsto⟩, fun m x hx ↦ ?_⟩
  have hFx : F x = ∑' n : ℕ, u n x := (BoundedContinuousFunction.evalCLM ℝ x).map_tsum hu_sum
  have hu_pt : Summable (fun n : ℕ ↦ u n x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).summable hu_sum
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n x := fun n ↦
    mul_nonneg (by positivity) (hgIcc n x).1
  have hle : u m x ≤ F x := hFx ▸ hu_pt.le_tsum m (fun n _ ↦ hu_nonneg n)
  have hum : 0 < u m x := by
    simp only [u, _root_.smul_apply, smul_eq_mul,
      ZeroAtInftyContinuousMap.toBCF_apply, hg1 m x hx, mul_one]
    positivity
  exact hum.trans_le hle

/-- On a locally compact Hausdorff space $K$, if every `f : C₀(K, 𝕜)` is constant outside a compact
set, then every $\sigma$-compact subset of $K$ has compact closure. -/
theorem IsEventuallyConstantZeroAtInfty.isCompact_closure
    {K : Type*} (𝕜 : Type*) [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]
    [RCLike 𝕜] (h : IsEventuallyConstantZeroAtInfty K 𝕜) {s : Set K} (hs : IsSigmaCompact s) :
    IsCompact (closure s) := by
  rcases hs with ⟨C, hC, rfl⟩
  obtain ⟨G, hG⟩ := exists_zeroAtInfty_pos_on_iUnion_of_isCompact hC
  have hcont_alg : Continuous (algebraMap ℝ 𝕜) := RCLike.continuous_ofReal
  have htend_alg : Tendsto (fun x : K ↦ algebraMap ℝ 𝕜 (G x)) (cocompact K) (𝓝 0) := by
    simpa [Function.comp_def] using (hcont_alg.tendsto 0).comp G.zero_at_infty'
  let G𝕜 : C₀(K, 𝕜) := ⟨⟨fun x ↦ algebraMap ℝ 𝕜 (G x), hcont_alg.comp G.continuous⟩, htend_alg⟩
  obtain ⟨K', hK', hG0⟩ := isEventuallyConstantZeroAtInfty_iff_forall_eq_zero.mp h G𝕜
  refine hK'.of_isClosed_subset isClosed_closure
    (closure_minimal (iUnion_subset fun n x hx ↦ ?_) hK'.isClosed)
  by_contra hxK'
  have hzero : algebraMap ℝ 𝕜 (G x) = 0 := hG0 x hxK'
  have hGx : G x = 0 := RCLike.ofReal_eq_zero.mp hzero
  exact (hG n x hx).ne' hGx

/-- On a locally compact Hausdorff space $K$ over $\mathbb{k}$ (`RCLike 𝕜`), every $\sigma$-compact
subset of $K$ has compact closure if and only if every `f : C₀(K, 𝕜)` is constant outside a compact
subset of $K$. -/
theorem forall_isCompact_closure_iff_isEventuallyConstantZeroAtInfty
    {K : Type*} (𝕜 : Type*) [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]
    [RCLike 𝕜] :
    (∀ s : Set K, IsSigmaCompact s → IsCompact (closure s)) ↔
      IsEventuallyConstantZeroAtInfty K 𝕜 :=
  ⟨isEventuallyConstantZeroAtInfty_of_forall_isCompact_closure,
   fun h _ hs ↦ h.isCompact_closure 𝕜 hs⟩

/-- Three-way characterization of precompactness of $\sigma$-compact subsets on a locally compact
Hausdorff space $K$ over $\mathbb{k}$ (`RCLike 𝕜`):
(1) every $\sigma$-compact subset of $K$ has compact closure;
(2) every `f : C₀(K, 𝕜)` is constant outside some compact subset of $K$;
(3) every `f : C₀(K, 𝕜)` vanishes identically outside some compact subset of $K$. -/
theorem forall_isCompact_closure_isSigmaCompact_tfae
    {K : Type*} (𝕜 : Type*) [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]
    [RCLike 𝕜] :
    List.TFAE
      [∀ s : Set K, IsSigmaCompact s → IsCompact (closure s),
       IsEventuallyConstantZeroAtInfty K 𝕜,
       ∀ f : C₀(K, 𝕜), ∃ K' : Set K, IsCompact K' ∧ ∀ x ∉ K', f x = 0] := by
  tfae_have 1 ↔ 2 := forall_isCompact_closure_iff_isEventuallyConstantZeroAtInfty 𝕜
  tfae_have 2 ↔ 3 := isEventuallyConstantZeroAtInfty_iff_forall_eq_zero
  tfae_finish

/-- The discrete space `ℕ` possesses a $\sigma$-compact subset whose closure is not compact. -/
theorem exists_isSigmaCompact_and_not_isCompact_closure_nat :
    ∃ s : Set ℕ, IsSigmaCompact s ∧ ¬ IsCompact (closure s) := by
  refine ⟨Set.univ, isSigmaCompact_univ, fun hcomp ↦ ?_⟩
  rw [closure_univ] at hcomp
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  exact (Nat.lt_succ_self M).not_ge (hM (mem_univ (M + 1)))

/-- The discrete space `ℕ` does not satisfy `IsEventuallyConstantZeroAtInfty`. -/
theorem not_isEventuallyConstantZeroAtInfty_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsEventuallyConstantZeroAtInfty ℕ 𝕜 := by
  intro h
  obtain ⟨s, hs, hnc⟩ := exists_isSigmaCompact_and_not_isCompact_closure_nat
  exact hnc (h.isCompact_closure 𝕜 hs)

end TopologicalSpace

namespace Ordinal

/- Explicit universe variable `u` ties `Set.Iio (Ordinal.omega.{u} 1)` and
`Set.Iic (Ordinal.omega.{u} 1)` to the same ordinal universe across the compactification bridge. -/
universe u

/-- The non-compact ordinal space `[0, ω₁) = Set.Iio (Ordinal.omega 1)` satisfies
`TopologicalSpace.IsEventuallyConstantZeroAtInfty` over any normed additive commutative group. -/
theorem isEventuallyConstantZeroAtInfty_Iio_omega_one
    (𝕜 : Type*) [NormedAddCommGroup 𝕜] :
    TopologicalSpace.IsEventuallyConstantZeroAtInfty (Set.Iio (Ordinal.omega.{u} 1)) 𝕜 :=
  TopologicalSpace.isEventuallyConstantZeroAtInfty_of_forall_isCompact_closure
    isCompact_closure_of_isSigmaCompact_Iio_omega_one

/-- Every continuous function vanishing at infinity on `[0, ω₁)` vanishes identically strictly
above some ordinal threshold `b < ω₁`. -/
theorem exists_lt_omega_one_forall_gt_eq_zero_of_zeroAtInfty
    {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : C₀(Set.Iio (Ordinal.omega.{u} 1), 𝕜)) :
    ∃ b : Set.Iio (Ordinal.omega.{u} 1), ∀ x : Set.Iio (Ordinal.omega.{u} 1), b < x → f x = 0 := by
  obtain ⟨K', hK', hf0⟩ :=
    (TopologicalSpace.isEventuallyConstantZeroAtInfty_iff_forall_eq_zero.mp
      (isEventuallyConstantZeroAtInfty_Iio_omega_one 𝕜)) f
  obtain ⟨b, hb⟩ := exists_subset_Iic_of_isCompact_Iio (Ordinal.omega_pos 1) hK'
  exact ⟨b, fun x hbx ↦ hf0 x fun hxK' ↦ hbx.not_ge (mem_Iic.mp (hb hxK'))⟩

/-- Every continuous map `f : C(Set.Iic (Ordinal.omega 1), 𝕜)` into a normed additive commutative
group is eventually constant and equal to `f ⊤` on `[α, ω₁]` for some `α < ω₁`. -/
theorem exists_lt_top_forall_ge_eq_top_of_continuousMap
    {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : C(Set.Iic (Ordinal.omega.{u} 1), 𝕜)) :
    ∃ α : Set.Iic (Ordinal.omega.{u} 1), α < ⊤ ∧
      ∀ β : Set.Iic (Ordinal.omega.{u} 1), α ≤ β → f β = f ⊤ := by
  let hhomeo := onePointIioHomeomorphIic (Ordinal.omega.{u} 1)
  let F : OnePoint (Set.Iio (Ordinal.omega.{u} 1)) → 𝕜 := fun p ↦ f (hhomeo p) - f ⊤
  have hF_cont : Continuous F := (f.continuous.comp hhomeo.continuous).sub continuous_const
  have hF_inf : F ∞ = 0 := _root_.sub_self (f ⊤)
  have h_tendsto :
      Tendsto (F ∘ OnePoint.some) (cocompact (Set.Iio (Ordinal.omega.{u} 1))) (𝓝 0) := by
    rw [← coclosedCompact_eq_cocompact, ← hF_inf]
    exact ((OnePoint.continuous_iff F).mp hF_cont).1
  let g : C₀(Set.Iio (Ordinal.omega.{u} 1), 𝕜) :=
    ⟨⟨F ∘ OnePoint.some, hF_cont.comp OnePoint.continuous_coe⟩, h_tendsto⟩
  obtain ⟨b, hb⟩ := exists_lt_omega_one_forall_gt_eq_zero_of_zeroAtInfty g
  have hb1 : (b : Ordinal.{u}) + 1 < Ordinal.omega.{u} 1 :=
    (Cardinal.isSuccLimit_omega 1).add_one_lt b.property
  refine ⟨⟨(b : Ordinal.{u}) + 1, mem_Iic.mpr hb1.le⟩, Subtype.mk_lt_mk.mpr hb1, fun β hβ ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : β ≤ ⊤) with rfl | hβ_lt
  · rfl
  · have hβ_ord : β.val < Ordinal.omega.{u} 1 := Subtype.mk_lt_mk.mp hβ_lt
    have hbx : b < (⟨β.val, hβ_ord⟩ : Set.Iio (Ordinal.omega.{u} 1)) :=
      Subtype.mk_lt_mk.mpr ((lt_add_one (b : Ordinal.{u})).trans_le (Subtype.mk_le_mk.mp hβ))
    have hval : f ⟨β.val, mem_Iic.mpr hβ_ord.le⟩ - f ⊤ = 0 := hb ⟨β.val, hβ_ord⟩ hbx
    exact sub_eq_zero.mp hval

end Ordinal

end PrecompactnessAndLimitAtInfinityProperties
