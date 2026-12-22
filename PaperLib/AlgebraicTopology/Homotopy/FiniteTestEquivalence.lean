module

public import PaperLib.Topology.CWComplex.Connectedness
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.CWComplex.Classical.Circle
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Finite-CW Test Identities and the Finite-Test Homotopy Equivalence Conjecture

For a continuous self-map `f : C(K, K)` of a topological space `K : Type u`, we study the
finite-CW test-identity property (`AlgebraicTopology.IsFiniteCWTestIdentity f`), requiring that
`(f.comp g).Homotopic g` for every Hausdorff finite classical CW complex `L : Type u` and every
continuous map `g : C(L, K)`.

By transporting finite CW structures across homeomorphisms and constructing small `Type 0` models
of arbitrary finite CW complexes from finite disjoint unions of closed Euclidean balls, we prove
that `IsFiniteCWTestIdentity f` is equivalent to testing only against `Type 0` finite Hausdorff CW
complexes (`AlgebraicTopology.isFiniteCWTestIdentity_iff_typeZero`) and consequently holds against
finite Hausdorff CW complexes in any universe `v`
(`AlgebraicTopology.IsFiniteCWTestIdentity.homotopic_comp`). We establish closure under identity,
composition, homotopy, and conjugation across homotopy equivalences `K ≃ₕ K'` across arbitrary
universes, together with path-component preservation (`Joined (f x) x`).

Following Jerzy Dydak (2024), *Splitting of homotopy idempotents revisited*, we formulate the
canonical open conjecture `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv` (and its
`Type 0` specialization `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture`) asking whether
every finite-CW test identity on a finite-dimensional Hausdorff CW complex upgrades to a homotopy
equivalence `K ≃ₕ K`. Under standard Lean axioms, we prove the property unconditionally for:

1. all finite Hausdorff CW complexes and, more generally, all spaces of finite CW type
   (`TauCeti.FiniteCWType`), where `f` is homotopic to `ContinuousMap.id K`;
2. all Hausdorff zero-dimensional CW complexes (`cellDim (univ : Set K) ≤ 0`), including arbitrary
   infinite zero-dimensional complexes, where `K` is discrete and `f = ContinuousMap.id K`;
3. concrete witnesses: the infinite zero-dimensional CW complex `ℤ` (positive infinite-complex
   witness where `ContinuousMap.id ℤ` is the unique finite-CW test identity) and the constant map
   `ContinuousMap.const Circle 1` on `Circle` (negative sharpness witness).

All proofs in this module depend only on standard Lean axioms.

## Main declarations

- `AlgebraicTopology.IsFiniteCWTestIdentity`, `AlgebraicTopology.isFiniteCWTestIdentity_def`,
  `AlgebraicTopology.isFiniteCWTestIdentity_iff`: finite-CW test-identity predicate and basic API.
- `AlgebraicTopology.isFiniteCWTestIdentity_iff_typeZero`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.homotopic_comp`: reduction to `Type 0` finite CW test
  spaces and universe-polymorphic finite-CW test property.
- `AlgebraicTopology.IsFiniteCWTestIdentity.id`, `AlgebraicTopology.IsFiniteCWTestIdentity.comp`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.of_homotopic`,
  `AlgebraicTopology.isFiniteCWTestIdentity_iff_of_homotopic`,
  `AlgebraicTopology.isFiniteCWTestIdentity_conj_iff`,
  `AlgebraicTopology.isFiniteCWTestIdentity_symm_conj_iff`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.joined`: closure, homotopy invariance, conjugation
  invariance, and path-component preservation.
- `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv`,
  `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture`: universe-polymorphic and `Type 0`
  formulations of the finite-test homotopy equivalence conjecture.
- `AlgebraicTopology.IsFiniteCWTestIdentity.homotopic_id_of_finite`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.exists_homotopyEquiv_of_finite`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.homotopic_id_of_finiteCWType`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.exists_homotopyEquiv_of_finiteCWType`: unconditional
  homotopy-equivalence theorems on finite CW complexes and spaces of finite CW type.
- `AlgebraicTopology.discreteTopology_of_cellDim_univ_le_zero`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.eq_id_of_cellDim_le_zero`,
  `AlgebraicTopology.IsFiniteCWTestIdentity.exists_homotopyEquiv_of_cellDim_le_zero`: discreteness
  and strict identity rigidity on arbitrary zero-dimensional Hausdorff CW complexes.
- `AlgebraicTopology.infinite_zeroDim_isFiniteCWTestIdentity_int`,
  `AlgebraicTopology.not_isFiniteCWTestIdentity_const_circle`,
  `AlgebraicTopology.not_exists_homotopyEquiv_const_circle`: non-vacuity witness on `ℤ` and
  sharpness counterexample on `Circle`.
-/

public section

open Set Topology Topology.RelCWComplex TauCeti
open scoped ContinuousMap

namespace AlgebraicTopology

universe u v

/-! ### Private universe-transfer helpers for finite CW complexes -/

section FiniteCWTransfer

private noncomputable def homeomorphCellMap {Y : Type u} [TopologicalSpace Y] (C : Set Y)
    [CWComplex C] {L' : Type v} [TopologicalSpace L'] (e : C ≃ₜ L') (n : ℕ) (j : cell C n) :
    PartialEquiv (Fin n → ℝ) L' := by
  classical
  have htarget_eq : (map (C := C) n j).target = openCell (C := C) n j := by
    rw [← (map (C := C) n j).image_source_eq_target, RelCWComplex.source_eq (C := C) n j]
    rfl
  refine
    { toFun := fun x ↦
        if hx : x ∈ Metric.closedBall 0 1 then
          e ⟨map (C := C) n j x, closedCell_subset_complex n j ⟨x, hx, rfl⟩⟩
        else
          e ⟨map (C := C) n j 0, closedCell_subset_complex n j (map_zero_mem_closedCell n j)⟩
      invFun := fun y ↦ (map (C := C) n j).symm (e.symm y).val
      source := Metric.ball 0 1
      target := {y : L' | (e.symm y).val ∈ openCell (C := C) n j}
      map_source' := fun x hx ↦ by
        have hxc : x ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hx
        simp only [hxc, ↓reduceDIte, mem_ofPred_eq, Homeomorph.symm_apply_apply]
        exact ⟨x, hx, rfl⟩
      map_target' := fun y hy ↦ by
        rw [← RelCWComplex.source_eq (C := C) n j]
        exact (map (C := C) n j).map_target (htarget_eq.symm ▸ hy)
      left_inv' := fun x hx ↦ by
        have hxc : x ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hx
        simp only [hxc, ↓reduceDIte, Homeomorph.symm_apply_apply]
        exact (map (C := C) n j).left_inv ((RelCWComplex.source_eq (C := C) n j).symm ▸ hx)
      right_inv' := fun y hy ↦ by
        have hinv : (map (C := C) n j).symm (e.symm y).val ∈ Metric.closedBall 0 1 := by
          apply Metric.ball_subset_closedBall
          rw [← RelCWComplex.source_eq (C := C) n j]
          exact (map (C := C) n j).map_target (htarget_eq.symm ▸ hy)
        simp only [hinv, ↓reduceDIte]
        have hval : map (C := C) n j ((map (C := C) n j).symm (e.symm y).val) = (e.symm y).val :=
          (map (C := C) n j).right_inv (htarget_eq.symm ▸ hy)
        have hsub :
            (⟨map (C := C) n j ((map (C := C) n j).symm (e.symm y).val),
              closedCell_subset_complex n j ⟨_, hinv, rfl⟩⟩ : C) = e.symm y :=
          Subtype.ext hval
        rw [hsub, e.apply_symm_apply] }

private theorem homeomorphCellMap_apply_of_mem {Y : Type u} [TopologicalSpace Y] (C : Set Y)
    [CWComplex C] {L' : Type v} [TopologicalSpace L'] (e : C ≃ₜ L') (n : ℕ) (j : cell C n)
    {x : Fin n → ℝ} (hx : x ∈ Metric.closedBall 0 1) :
    homeomorphCellMap C e n j x =
      e ⟨map (C := C) n j x, closedCell_subset_complex n j ⟨x, hx, rfl⟩⟩ := by
  classical
  change (if hx' : x ∈ Metric.closedBall 0 1 then
      e ⟨map (C := C) n j x, closedCell_subset_complex n j ⟨x, hx', rfl⟩⟩
    else _) = _
  simp only [hx, ↓reduceDIte]

private theorem homeomorphCellMap_image_ball {Y : Type u} [TopologicalSpace Y] (C : Set Y)
    [CWComplex C] {L' : Type v} [TopologicalSpace L'] (e : C ≃ₜ L') (n : ℕ) (j : cell C n) :
    homeomorphCellMap C e n j '' Metric.ball 0 1 =
      {y : L' | (e.symm y).val ∈ openCell (C := C) n j} :=
  (homeomorphCellMap C e n j).image_source_eq_target

private theorem homeomorphCellMap_image_closedBall {Y : Type u} [TopologicalSpace Y] (C : Set Y)
    [CWComplex C] {L' : Type v} [TopologicalSpace L'] (e : C ≃ₜ L') (n : ℕ) (j : cell C n) :
    homeomorphCellMap C e n j '' Metric.closedBall 0 1 =
      {y : L' | (e.symm y).val ∈ closedCell (C := C) n j} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [homeomorphCellMap_apply_of_mem C e n j hx]
    simp only [mem_ofPred_eq, Homeomorph.symm_apply_apply]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    rw [homeomorphCellMap_apply_of_mem C e n j hx]
    apply e.symm.injective
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext hxy

private theorem exists_finiteCW_of_homeomorph {Y : Type u} [TopologicalSpace Y] (C : Set Y)
    [CWComplex C] [hF : RelCWComplex.Finite C] {L' : Type v} [TopologicalSpace L'] (e : C ≃ₜ L')
    (cell' : ℕ → Type v) (ec : ∀ n, cell' n ≃ cell C n) :
    ∃ (_ : CWComplex (univ : Set L')), RelCWComplex.Finite (univ : Set L') := by
  classical
  have hev : ∀ᶠ n in Filter.atTop, IsEmpty (cell' n) :=
    hF.eventually_isEmpty_cell.mono fun n hn ↦ ⟨fun i ↦ hn.false (ec n i)⟩
  have hfin : ∀ n : ℕ, _root_.Finite (cell' n) := fun n ↦ by
    have := hF.finite_cell n
    exact Finite.of_equiv (cell C n) (ec n).symm
  let map' : (n : ℕ) → cell' n → PartialEquiv (Fin n → ℝ) L' :=
    fun n i ↦ homeomorphCellMap C e n (ec n i)
  have hsrc : ∀ (n : ℕ) (i : cell' n), (map' n i).source = Metric.ball 0 1 :=
    fun _ _ ↦ rfl
  have hcont : ∀ (n : ℕ) (i : cell' n), ContinuousOn (map' n i) (Metric.closedBall 0 1) := by
    intro n i
    let j := ec n i
    let g : (Fin n → ℝ) → C := fun x ↦
      if hx : x ∈ Metric.closedBall 0 1 then
        ⟨map (C := C) n j x, closedCell_subset_complex n j ⟨x, hx, rfl⟩⟩
      else
        ⟨map (C := C) n j 0, closedCell_subset_complex n j (map_zero_mem_closedCell n j)⟩
    have hg : ContinuousOn g (Metric.closedBall 0 1) := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      refine (RelCWComplex.continuousOn (C := C) n j).congr fun x hx ↦ ?_
      simp only [Function.comp_apply, g, hx, ↓reduceDIte]
    refine (e.continuous.comp_continuousOn hg).congr fun x hx ↦ ?_
    dsimp only [map', Function.comp_apply, g]
    simp only [hx, ↓reduceDIte]
    exact homeomorphCellMap_apply_of_mem C e n j hx
  have hcont_symm :
      ∀ (n : ℕ) (i : cell' n), ContinuousOn (map' n i).symm (map' n i).target := by
    intro n i
    let j := ec n i
    have htarget_eq : (map (C := C) n j).target = openCell (C := C) n j := by
      rw [← (map (C := C) n j).image_source_eq_target, RelCWComplex.source_eq (C := C) n j]
      rfl
    exact (RelCWComplex.continuousOn_symm (C := C) n j).comp
      (continuous_subtypeVal.comp e.symm.continuous).continuousOn
      fun y hy ↦ htarget_eq.symm ▸ hy
  have hdisj :
      (univ : Set (Σ n, cell' n)).PairwiseDisjoint
        (fun ni ↦ map' ni.1 ni.2 '' Metric.ball 0 1) := by
    rintro ⟨n, i⟩ - ⟨m, k⟩ - hne
    simp only [Function.onFun, map', homeomorphCellMap_image_ball]
    have hne' : (⟨n, ec n i⟩ : Σ r, cell C r) ≠ ⟨m, ec m k⟩ := by
      intro heq
      obtain rfl : n = m := congrArg Sigma.fst heq
      exact hne (congrArg (Sigma.mk n) ((ec n).injective (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)))
    have hd := RelCWComplex.pairwiseDisjoint (C := C) (mem_univ ⟨n, ec n i⟩)
      (mem_univ ⟨m, ec m k⟩) hne'
    exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ Set.disjoint_left.mp hd hy₁ hy₂
  have hmaps : ∀ (n : ℕ) (i : cell' n),
      MapsTo (map' n i) (Metric.sphere 0 1)
        (⋃ (m < n) (k : cell' m), map' m k '' Metric.closedBall 0 1) := by
    intro n i x hx
    have hxs : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := Metric.sphere_subset_closedBall hx
    obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := C) n (ec n i)
    have hmem := hI hx
    simp only [mem_iUnion] at hmem ⊢
    obtain ⟨m, hmn, j, _, hj⟩ := hmem
    refine ⟨m, hmn, (ec m).symm j, ?_⟩
    dsimp only [map']
    rw [homeomorphCellMap_image_closedBall, Equiv.apply_symm_apply,
      homeomorphCellMap_apply_of_mem C e n (ec n i) hxs]
    simp only [mem_ofPred_eq, Homeomorph.symm_apply_apply]
    exact hj
  have hunion : ⋃ (n : ℕ) (k : cell' n), map' n k '' Metric.closedBall 0 1 = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true, map', homeomorphCellMap_image_closedBall,
      mem_ofPred_eq]
    have hyC : (e.symm y).val ∈ ⋃ (n : ℕ) (j : cell C n), closedCell (C := C) n j := by
      rw [CWComplex.union (C := C)]
      exact (e.symm y).property
    obtain ⟨n, j, hj⟩ := mem_iUnion₂.mp hyC
    exact ⟨n, (ec n).symm j, by simpa only [Equiv.apply_symm_apply] using hj⟩
  let cw := CWComplex.mkFinite (univ : Set L') cell' map' hev hfin hsrc hcont hcont_symm hdisj
    hmaps hunion
  exact ⟨cw, CWComplex.finite_mkFinite (univ : Set L') cell' map' hev hfin hsrc hcont hcont_symm
    hdisj hmaps hunion⟩

private theorem exists_typeZero_homeomorph_of_finiteCW (L : Type u) [TopologicalSpace L]
    [T2Space L] [CWComplex (univ (α := L))] [hF : RelCWComplex.Finite (univ (α := L))] :
    ∃ (L₀ : Type) (_ : TopologicalSpace L₀) (_ : T2Space L₀) (_ : CWComplex (univ : Set L₀))
      (_ : RelCWComplex.Finite (univ : Set L₀)), Nonempty (L₀ ≃ₜ L) := by
  classical
  have hfc : ∀ n : ℕ, _root_.Finite (cell (univ : Set L) n) := hF.finite_cell
  choose k hne_ec using fun n : ℕ ↦ Finite.exists_equiv_fin (cell (univ : Set L) n)
  let ec : ∀ n : ℕ, cell (univ : Set L) n ≃ Fin (k n) := fun n ↦ (hne_ec n).some
  let D : Type := Σ (n : ℕ) (_ : Fin (k n)), Metric.closedBall (0 : Fin n → ℝ) 1
  let Φ : D → L := fun ⟨n, m, x⟩ ↦ map (C := (univ : Set L)) n ((ec n).symm m) x.val
  have hΦ : Function.Surjective Φ := fun y ↦ by
    have hy : y ∈ ⋃ (n : ℕ) (j : cell (univ : Set L) n),
        closedCell (C := (univ : Set L)) n j := by
      rw [CWComplex.union (C := (univ : Set L))]
      exact mem_univ y
    obtain ⟨n, j, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    exact ⟨⟨n, ec n j, ⟨x, hx⟩⟩, by simp [Φ]⟩
  let s : L → D := Function.surjInv hΦ
  have hs_inj : Function.Injective s := Function.injective_surjInv hΦ
  let L₀ : Type := Set.range s
  let eqv : L ≃ L₀ := Equiv.ofInjective s hs_inj
  let τ₀ : TopologicalSpace L₀ := TopologicalSpace.induced eqv.symm ‹TopologicalSpace L›
  let e : L₀ ≃ₜ L :=
    @Equiv.toHomeomorphOfIsInducing L₀ L τ₀ _ eqv.symm ⟨rfl⟩
  have ht2 : @T2Space L₀ τ₀ := @Homeomorph.t2Space L L₀ _ τ₀ ‹T2Space L› e.symm
  let eC : (univ : Set L) ≃ₜ L₀ :=
    @Homeomorph.trans (univ : Set L) L L₀ _ _ τ₀ (Homeomorph.Set.univ L) e.symm
  obtain ⟨cw₀, hfin₀⟩ := @exists_finiteCW_of_homeomorph L _ (univ : Set L) _ _ L₀ τ₀ eC
    (fun n ↦ Fin (k n)) (fun n ↦ (ec n).symm)
  exact ⟨L₀, τ₀, ht2, cw₀, hfin₀, ⟨e⟩⟩

end FiniteCWTransfer

/-! ### Finite-CW test identities and small-universe invariance -/

/-- A continuous self-map `f : C(K, K)` of a topological space `K : Type u` is a *finite-CW test
identity* if `(f.comp g).Homotopic g` holds for every Hausdorff space `L : Type u` equipped with a
finite classical CW complex structure on `univ : Set L` and every continuous map `g : C(L, K)`. -/
def IsFiniteCWTestIdentity {K : Type u} [TopologicalSpace K] (f : C(K, K)) : Prop :=
  ∀ (L : Type u) [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]
    [RelCWComplex.Finite (univ : Set L)] (g : C(L, K)), (f.comp g).Homotopic g

/-- Definitional unfolding of `AlgebraicTopology.IsFiniteCWTestIdentity`. -/
theorem isFiniteCWTestIdentity_def {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    IsFiniteCWTestIdentity f =
      ∀ (L : Type u) [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]
        [RelCWComplex.Finite (univ : Set L)] (g : C(L, K)), (f.comp g).Homotopic g := by
  rw [IsFiniteCWTestIdentity]

/-- Logical characterization of `AlgebraicTopology.IsFiniteCWTestIdentity`. -/
@[simp, grind =]
theorem isFiniteCWTestIdentity_iff {K : Type u} [TopologicalSpace K] {f : C(K, K)} :
    IsFiniteCWTestIdentity f ↔
      ∀ (L : Type u) [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]
        [RelCWComplex.Finite (univ : Set L)] (g : C(L, K)), (f.comp g).Homotopic g :=
  Iff.rfl

/-- A continuous self-map `f : C(K, K)` of `K : Type u` is a finite-CW test identity if and only
if `(f.comp g).Homotopic g` holds for all `Type 0` Hausdorff finite CW complexes `L : Type` and
all continuous maps `g : C(L, K)`. -/
theorem isFiniteCWTestIdentity_iff_typeZero {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    IsFiniteCWTestIdentity f ↔
      ∀ (L : Type) [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]
        [RelCWComplex.Finite (univ : Set L)] (g : C(L, K)), (f.comp g).Homotopic g := by
  rw [isFiniteCWTestIdentity_iff]
  constructor
  · intro hf L _ _ _ _ g
    let e : (univ : Set L) ≃ₜ ULift.{u} L :=
      (Homeomorph.Set.univ L).trans Homeomorph.ulift.symm
    have ht2 : T2Space (ULift.{u} L) :=
      (Homeomorph.ulift.{u, 0} (X := L)).symm.t2Space
    obtain ⟨cw', hfin'⟩ := exists_finiteCW_of_homeomorph (univ : Set L) e
      (fun n ↦ ULift.{u} (cell (univ : Set L) n)) (fun _ ↦ Equiv.ulift)
    let uL : C(ULift.{u} L, L) := Homeomorph.ulift.toContinuousMap
    let uSymm : C(L, ULift.{u} L) := Homeomorph.ulift.symm.toContinuousMap
    let g' : C(ULift.{u} L, K) := g.comp uL
    have hh : (f.comp g').Homotopic g' := @hf (ULift.{u} L) _ ht2 cw' hfin' g'
    have hcomp := hh.comp (ContinuousMap.Homotopic.refl uSymm)
    have hgu : g'.comp uSymm = g := by ext x; rfl
    have hfgu : (f.comp g').comp uSymm = f.comp g := by ext x; rfl
    simpa only [hfgu, hgu] using hcomp
  · intro hf L _ _ _ _ g
    obtain ⟨L₀, τ₀, ht2, cw₀, hfin₀, ⟨e⟩⟩ := exists_typeZero_homeomorph_of_finiteCW L
    let _ : TopologicalSpace L₀ := τ₀
    let eMap : C(L₀, L) := e.toContinuousMap
    let eSymm : C(L, L₀) := e.symm.toContinuousMap
    have hh : (f.comp (g.comp eMap)).Homotopic (g.comp eMap) :=
      @hf L₀ τ₀ ht2 cw₀ hfin₀ (g.comp eMap)
    have hcomp := hh.comp (ContinuousMap.Homotopic.refl eSymm)
    have hge : (g.comp eMap).comp eSymm = g := by ext x; simp [eMap, eSymm]
    have hfge : (f.comp (g.comp eMap)).comp eSymm = f.comp g := by ext x; simp [eMap, eSymm]
    simpa only [hfge, hge] using hcomp

/-- Universe-polymorphic elimination for `AlgebraicTopology.IsFiniteCWTestIdentity`: if `f` is a
finite-CW test identity on `K : Type u`, then `(f.comp g).Homotopic g` holds for every Hausdorff
finite CW complex `L : Type v` in an arbitrary universe `v` and every `g : C(L, K)`. -/
theorem IsFiniteCWTestIdentity.homotopic_comp {K : Type u} [TopologicalSpace K] {f : C(K, K)}
    (hf : IsFiniteCWTestIdentity f) (L : Type v) [TopologicalSpace L] [T2Space L]
    [CWComplex (univ (α := L))] [RelCWComplex.Finite (univ (α := L))] (g : C(L, K)) :
    (f.comp g).Homotopic g := by
  have hf₀ := (isFiniteCWTestIdentity_iff_typeZero f).mp hf
  obtain ⟨L₀, τ₀, ht2, cw₀, hfin₀, ⟨e⟩⟩ := exists_typeZero_homeomorph_of_finiteCW L
  let _ : TopologicalSpace L₀ := τ₀
  let eMap : C(L₀, L) := e.toContinuousMap
  let eSymm : C(L, L₀) := e.symm.toContinuousMap
  have hh : (f.comp (g.comp eMap)).Homotopic (g.comp eMap) :=
    @hf₀ L₀ τ₀ ht2 cw₀ hfin₀ (g.comp eMap)
  have hcomp := hh.comp (ContinuousMap.Homotopic.refl eSymm)
  have hge : (g.comp eMap).comp eSymm = g := by ext x; simp [eMap, eSymm]
  have hfge : (f.comp (g.comp eMap)).comp eSymm = f.comp g := by ext x; simp [eMap, eSymm]
  simpa only [hfge, hge] using hcomp

/-! ### Algebraic closure, homotopy invariance, conjugation, and path components -/

/-- The identity map `ContinuousMap.id K` is a finite-CW test identity on every topological space
`K`. -/
theorem IsFiniteCWTestIdentity.id (K : Type u) [TopologicalSpace K] :
    IsFiniteCWTestIdentity (.id K) := by
  rw [isFiniteCWTestIdentity_iff]
  intro L _ _ _ _ g
  simpa using ContinuousMap.Homotopic.refl g

/-- Finite-CW test identities are closed under composition. -/
theorem IsFiniteCWTestIdentity.comp {K : Type u} [TopologicalSpace K] {f₁ f₂ : C(K, K)}
    (hf₁ : IsFiniteCWTestIdentity f₁) (hf₂ : IsFiniteCWTestIdentity f₂) :
    IsFiniteCWTestIdentity (f₁.comp f₂) := by
  rw [isFiniteCWTestIdentity_iff]
  intro L _ _ _ _ g
  rw [ContinuousMap.comp_assoc]
  exact (hf₁.homotopic_comp L (f₂.comp g)).trans (hf₂.homotopic_comp L g)

/-- `AlgebraicTopology.IsFiniteCWTestIdentity` is preserved under homotopy of self-maps. -/
theorem IsFiniteCWTestIdentity.of_homotopic {K : Type u} [TopologicalSpace K] {f f' : C(K, K)}
    (hf : IsFiniteCWTestIdentity f) (h : f.Homotopic f') :
    IsFiniteCWTestIdentity f' := by
  rw [isFiniteCWTestIdentity_iff]
  intro L _ _ _ _ g
  exact (h.symm.comp (.refl g)).trans (hf.homotopic_comp L g)

/-- Homotopic continuous self-maps satisfy `IsFiniteCWTestIdentity` simultaneously. -/
theorem isFiniteCWTestIdentity_iff_of_homotopic {K : Type u} [TopologicalSpace K]
    {f f' : C(K, K)} (h : f.Homotopic f') :
    IsFiniteCWTestIdentity f ↔ IsFiniteCWTestIdentity f' :=
  ⟨fun hf ↦ hf.of_homotopic h, fun hf' ↦ hf'.of_homotopic h.symm⟩

private theorem isFiniteCWTestIdentity_conj_imp {K : Type u} {K' : Type v} [TopologicalSpace K]
    [TopologicalSpace K'] (e : K ≃ₕ K') {f : C(K, K)} (hf : IsFiniteCWTestIdentity f) :
    IsFiniteCWTestIdentity (e.toFun.comp (f.comp e.symm.toFun)) := by
  rw [isFiniteCWTestIdentity_iff_typeZero]
  intro L _ _ _ _ g
  have h₁ : ((e.toFun.comp (f.comp e.symm.toFun)).comp g) =
      e.toFun.comp (f.comp (e.symm.toFun.comp g)) := by
    ext x
    rfl
  rw [h₁]
  have h₂ : (e.toFun.comp (f.comp (e.symm.toFun.comp g))).Homotopic
      (e.toFun.comp (e.symm.toFun.comp g)) :=
    (ContinuousMap.Homotopic.refl e.toFun).comp (hf.homotopic_comp L (e.symm.toFun.comp g))
  have hsymm : e.symm.toFun = e.invFun := rfl
  have h₃ : (e.toFun.comp (e.symm.toFun.comp g)).Homotopic g := by
    rw [hsymm, ← ContinuousMap.comp_assoc]
    simpa using e.right_inv.comp (ContinuousMap.Homotopic.refl g)
  exact h₂.trans h₃

/-- Conjugation invariance of `IsFiniteCWTestIdentity` along a homotopy equivalence
`e : K ≃ₕ K'` (even across distinct universes `u` and `v`). -/
theorem isFiniteCWTestIdentity_conj_iff {K : Type u} {K' : Type v} [TopologicalSpace K]
    [TopologicalSpace K'] (e : K ≃ₕ K') (f : C(K, K)) :
    IsFiniteCWTestIdentity f ↔
      IsFiniteCWTestIdentity (e.toFun.comp (f.comp e.symm.toFun)) := by
  constructor
  · exact isFiniteCWTestIdentity_conj_imp e
  · intro hf'
    have hback := isFiniteCWTestIdentity_conj_imp e.symm hf'
    have hsymm : e.symm.toFun = e.invFun := rfl
    have hsymm₂ : e.symm.symm.toFun = e.toFun := rfl
    have hhom :
        (e.symm.toFun.comp ((e.toFun.comp (f.comp e.symm.toFun)).comp e.symm.symm.toFun)).Homotopic
          f := by
      have heq :
          e.symm.toFun.comp ((e.toFun.comp (f.comp e.symm.toFun)).comp e.symm.symm.toFun) =
            (e.invFun.comp e.toFun).comp (f.comp (e.invFun.comp e.toFun)) := by
        rw [hsymm, hsymm₂]
        ext x
        rfl
      rw [heq]
      simpa using e.left_inv.comp ((ContinuousMap.Homotopic.refl f).comp e.left_inv)
    exact hback.of_homotopic hhom

/-- Dual conjugation invariance of `IsFiniteCWTestIdentity` along a homotopy equivalence
`e : K' ≃ₕ K`. -/
theorem isFiniteCWTestIdentity_symm_conj_iff {K : Type u} {K' : Type v} [TopologicalSpace K]
    [TopologicalSpace K'] (e : K' ≃ₕ K) (f : C(K, K)) :
    IsFiniteCWTestIdentity f ↔
      IsFiniteCWTestIdentity (e.symm.toFun.comp (f.comp e.toFun)) :=
  isFiniteCWTestIdentity_conj_iff e.symm f

/-- Every finite-CW test identity preserves path components: `Joined (f x) x` for all `x : K`. -/
theorem IsFiniteCWTestIdentity.joined {K : Type u} [TopologicalSpace K] {f : C(K, K)}
    (hf : IsFiniteCWTestIdentity f) (x : K) :
    Joined (f x) x := by
  have hh := hf.homotopic_comp PUnit.{1} (ContinuousMap.const PUnit.{1} x)
  obtain ⟨H⟩ := hh
  exact ⟨H.evalAt PUnit.unit⟩

/-! ### The Finite-Test Homotopy Equivalence Conjecture -/

/-- Universe-polymorphic formulation of the *Finite-Test Homotopy Equivalence Conjecture*
(Jerzy Dydak (2024), *Splitting of homotopy idempotents revisited*): on every Hausdorff space
`K : Type u` carrying a finite-dimensional CW complex structure, every continuous self-map
`f : C(K, K)` satisfying `IsFiniteCWTestIdentity f` is the forward map of a homotopy equivalence
`K ≃ₕ K`. -/
def FiniteTestHomotopyEquivalenceConjectureUniv.{w} : Prop :=
  ∀ (K : Type w) [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
    [RelCWComplex.FiniteDimensional (univ : Set K)] (f : C(K, K)),
    IsFiniteCWTestIdentity f → ∃ e : K ≃ₕ K, e.toFun = f

/-- Definitional unfolding of `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv`. -/
theorem finiteTestHomotopyEquivalenceConjectureUniv_def :
    FiniteTestHomotopyEquivalenceConjectureUniv.{u} =
      ∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
        [RelCWComplex.FiniteDimensional (univ : Set K)] (f : C(K, K)),
        IsFiniteCWTestIdentity f → ∃ e : K ≃ₕ K, e.toFun = f := by
  rw [FiniteTestHomotopyEquivalenceConjectureUniv]

/-- Logical characterization of
`AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv`. -/
@[simp, grind =]
theorem finiteTestHomotopyEquivalenceConjectureUniv_iff :
    FiniteTestHomotopyEquivalenceConjectureUniv.{u} ↔
      ∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
        [RelCWComplex.FiniteDimensional (univ : Set K)] (f : C(K, K)),
        IsFiniteCWTestIdentity f → ∃ e : K ≃ₕ K, e.toFun = f :=
  Iff.rfl

/-- Base-universe (`Type 0`) formulation of the *Finite-Test Homotopy Equivalence Conjecture*
(Jerzy Dydak (2024), *Splitting of homotopy idempotents revisited*). -/
def FiniteTestHomotopyEquivalenceConjecture : Prop :=
  FiniteTestHomotopyEquivalenceConjectureUniv.{0}

/-- Definitional unfolding of `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture`. -/
theorem finiteTestHomotopyEquivalenceConjecture_def :
    FiniteTestHomotopyEquivalenceConjecture =
      FiniteTestHomotopyEquivalenceConjectureUniv.{0} := by
  rw [FiniteTestHomotopyEquivalenceConjecture]

/-- Logical characterization of `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture`. -/
@[simp, grind =]
theorem finiteTestHomotopyEquivalenceConjecture_iff :
    FiniteTestHomotopyEquivalenceConjecture ↔
      ∀ (K : Type) [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
        [RelCWComplex.FiniteDimensional (univ : Set K)] (f : C(K, K)),
        IsFiniteCWTestIdentity f → ∃ e : K ≃ₕ K, e.toFun = f :=
  Iff.rfl

/-! ### Unconditional cases: finite CW complexes, finite CW type, and zero-dimensional complexes -/

/-- On a Hausdorff finite CW complex `K`, every finite-CW test identity `f : C(K, K)` is homotopic
to `ContinuousMap.id K`. -/
theorem IsFiniteCWTestIdentity.homotopic_id_of_finite {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ (α := K))] [RelCWComplex.Finite (univ (α := K))] {f : C(K, K)}
    (hf : IsFiniteCWTestIdentity f) :
    f.Homotopic (.id K) := by
  simpa using hf.homotopic_comp K (.id K)

/-- On a Hausdorff finite CW complex `K`, every finite-CW test identity `f : C(K, K)` upgrades to
a homotopy equivalence `e : K ≃ₕ K` with `e.toFun = f`. -/
theorem IsFiniteCWTestIdentity.exists_homotopyEquiv_of_finite {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ (α := K))] [RelCWComplex.Finite (univ (α := K))] {f : C(K, K)}
    (hf : IsFiniteCWTestIdentity f) :
    ∃ e : K ≃ₕ K, e.toFun = f :=
  ⟨{ toFun := f
     invFun := .id K
     left_inv := by simpa using hf.homotopic_id_of_finite
     right_inv := by simpa using hf.homotopic_id_of_finite }, rfl⟩

/-- On any space `K` of finite CW type (`TauCeti.FiniteCWType K`), every finite-CW test identity
`f : C(K, K)` is homotopic to `ContinuousMap.id K`. -/
theorem IsFiniteCWTestIdentity.homotopic_id_of_finiteCWType {K : Type u} [TopologicalSpace K]
    [FiniteCWType K] {f : C(K, K)} (hf : IsFiniteCWTestIdentity f) :
    f.Homotopic (.id K) := by
  obtain ⟨Y, τY, ht2Y, C, cwC, hfinC, ⟨e⟩⟩ := FiniteCWType.exists_homotopyEquiv (X := K)
  let _ : TopologicalSpace Y := τY
  have _ : T2Space Y := ht2Y
  let _ : CWComplex C := cwC
  have _ : RelCWComplex.Finite C := hfinC
  obtain ⟨cwSub, hfinSub⟩ := exists_finiteCW_of_homeomorph C (Homeomorph.refl C)
    (cell C) (fun _ ↦ Equiv.refl _)
  have hfC : IsFiniteCWTestIdentity (e.toFun.comp (f.comp e.symm.toFun)) :=
    (isFiniteCWTestIdentity_conj_iff e f).mp hf
  have hhomC : (e.toFun.comp (f.comp e.symm.toFun)).Homotopic (.id C) :=
    @IsFiniteCWTestIdentity.homotopic_id_of_finite C _ inferInstance cwSub hfinSub _ hfC
  have hsymm : e.symm.toFun = e.invFun := rfl
  have h₁ : f.Homotopic ((e.invFun.comp e.toFun).comp (f.comp (e.invFun.comp e.toFun))) := by
    have hl := e.left_inv.symm
    simpa using hl.comp ((ContinuousMap.Homotopic.refl f).comp hl)
  have h₂ : ((e.invFun.comp e.toFun).comp (f.comp (e.invFun.comp e.toFun))) =
      e.symm.toFun.comp ((e.toFun.comp (f.comp e.symm.toFun)).comp e.toFun) := by
    rw [hsymm]
    ext x
    rfl
  rw [h₂] at h₁
  have h₃ : (e.symm.toFun.comp ((e.toFun.comp (f.comp e.symm.toFun)).comp e.toFun)).Homotopic
      (e.invFun.comp e.toFun) := by
    have h₃' : ((e.toFun.comp (f.comp e.symm.toFun)).comp e.toFun).Homotopic e.toFun := by
      simpa using hhomC.comp (ContinuousMap.Homotopic.refl e.toFun)
    have h₃'' := (ContinuousMap.Homotopic.refl e.symm.toFun).comp h₃'
    simpa only [hsymm] using h₃''
  exact (h₁.trans h₃).trans e.left_inv

/-- On any space `K` of finite CW type (`TauCeti.FiniteCWType K`), every finite-CW test identity
`f : C(K, K)` upgrades to a homotopy equivalence `e : K ≃ₕ K` with `e.toFun = f`. -/
theorem IsFiniteCWTestIdentity.exists_homotopyEquiv_of_finiteCWType {K : Type u}
    [TopologicalSpace K] [FiniteCWType K] {f : C(K, K)} (hf : IsFiniteCWTestIdentity f) :
    ∃ e : K ≃ₕ K, e.toFun = f :=
  ⟨{ toFun := f
     invFun := .id K
     left_inv := by simpa using hf.homotopic_id_of_finiteCWType
     right_inv := by simpa using hf.homotopic_id_of_finiteCWType }, rfl⟩

/-- Every Hausdorff CW complex `K` of cellular dimension at most `0` (`cellDim (univ : Set K) ≤ 0`)
carries the discrete topology. -/
theorem discreteTopology_of_cellDim_univ_le_zero {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (hdim : cellDim (univ : Set K) ≤ (0 : ℕ∞)) :
    DiscreteTopology K := by
  have hskel : (skeleton (univ : Set K) 0 : Set K) = univ :=
    (RelCWComplex.cellDim_le_natCast_iff_skeleton_eq (C := (univ : Set K)) 0).mp
      (by simpa using hdim)
  have hskelLT : (skeletonLT (univ : Set K) ((1 : ℕ) : ℕ∞) : Set K) = univ := by
    simpa [skeleton] using hskel
  let e : ↑(skeletonLT (univ : Set K) ((1 : ℕ) : ℕ∞)) ≃ₜ K :=
    (Homeomorph.setCongr hskelLT).trans (Homeomorph.Set.univ K)
  exact e.symm.isEmbedding.discreteTopology

/-- On any Hausdorff CW complex `K` of cellular dimension at most `0` (including infinite
`0`-complexes), every finite-CW test identity `f : C(K, K)` equals `ContinuousMap.id K`. -/
theorem IsFiniteCWTestIdentity.eq_id_of_cellDim_le_zero {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ : Set K)] (hdim : cellDim (univ : Set K) ≤ (0 : ℕ∞))
    {f : C(K, K)} (hf : IsFiniteCWTestIdentity f) :
    f = .id K := by
  have _ : DiscreteTopology K := discreteTopology_of_cellDim_univ_le_zero hdim
  ext x
  obtain ⟨γ⟩ := hf.joined x
  have hclopen : IsClopen (γ ⁻¹' {γ 0}) :=
    ⟨(isClosed_discrete {γ 0}).preimage γ.continuous,
      (isOpen_discrete {γ 0}).preimage γ.continuous⟩
  have huniv : γ ⁻¹' {γ 0} = univ := hclopen.eq_univ ⟨0, rfl⟩
  have h1 : (1 : unitInterval) ∈ γ ⁻¹' {γ 0} := huniv.symm ▸ mem_univ 1
  simpa using h1.symm

/-- On any Hausdorff CW complex `K` of cellular dimension at most `0` (including infinite
`0`-complexes), every finite-CW test identity `f : C(K, K)` upgrades to a homotopy equivalence
`e : K ≃ₕ K` with `e.toFun = f`. -/
theorem IsFiniteCWTestIdentity.exists_homotopyEquiv_of_cellDim_le_zero {K : Type u}
    [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
    (hdim : cellDim (univ : Set K) ≤ (0 : ℕ∞)) {f : C(K, K)} (hf : IsFiniteCWTestIdentity f) :
    ∃ e : K ≃ₕ K, e.toFun = f :=
  ⟨ContinuousMap.HomotopyEquiv.refl K, (hf.eq_id_of_cellDim_le_zero hdim).symm⟩

/-! ### Non-vacuity and sharpness witnesses on `ℤ` and `Circle` -/

/-- Positive infinite-complex witness on `ℤ` with its discrete topology and discrete CW structure:
`ℤ` is infinite, has cellular dimension `0`, and `ContinuousMap.id ℤ` is the unique continuous
self-map of `ℤ` satisfying `IsFiniteCWTestIdentity`. -/
theorem infinite_zeroDim_isFiniteCWTestIdentity_int :
    Infinite ℤ ∧ cellDim (univ : Set ℤ) = 0 ∧ IsFiniteCWTestIdentity (.id ℤ) ∧
      ∀ f : C(ℤ, ℤ), IsFiniteCWTestIdentity f ↔ f = .id ℤ := by
  have hdim : cellDim (univ : Set ℤ) = 0 := CWComplex.cellDim_univ_of_discreteTopology
  refine ⟨inferInstance, hdim, IsFiniteCWTestIdentity.id ℤ, fun f ↦ ⟨fun hf ↦ ?_, ?_⟩⟩
  · exact hf.eq_id_of_cellDim_le_zero (by simp [hdim])
  · rintro rfl
    exact IsFiniteCWTestIdentity.id ℤ

/-- Sharpness witness on `Circle`: the constant map `ContinuousMap.const Circle 1` does not extend
to any homotopy equivalence `Circle ≃ₕ Circle`. -/
theorem not_exists_homotopyEquiv_const_circle :
    ¬ ∃ e : Circle ≃ₕ Circle, e.toFun = ContinuousMap.const Circle (1 : Circle) := by
  rintro ⟨e, he⟩
  have hleft : (e.invFun.comp (ContinuousMap.const Circle (1 : Circle))).Homotopic (.id Circle) :=
    he ▸ e.left_inv
  have hconst : e.invFun.comp (ContinuousMap.const Circle (1 : Circle)) =
      ContinuousMap.const Circle (e.invFun 1) := by
    ext z
    rfl
  rw [hconst] at hleft
  have hcontr : ContractibleSpace Circle :=
    (contractible_iff_id_nullhomotopic Circle).mpr ⟨e.invFun 1, hleft.symm⟩
  exact Circle.not_contractibleSpace hcontr

/-- Sharpness witness on `Circle`: the constant map `ContinuousMap.const Circle 1` is not a
finite-CW test identity. -/
theorem not_isFiniteCWTestIdentity_const_circle :
    ¬ IsFiniteCWTestIdentity (ContinuousMap.const Circle (1 : Circle)) :=
  fun hf ↦ not_exists_homotopyEquiv_const_circle hf.exists_homotopyEquiv_of_finiteCWType

end AlgebraicTopology
