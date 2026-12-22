module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraphons, Homomorphism Densities, and Step Hypergraphons

This module defines `k`-hypergraphons on finite products of the unit interval `[0, 1)` equipped
with `TauCeti.UniformHypergraph.unitIntervalMeasure`, following Elek–Szegedy (2012) and
Zhao (2015):

1. **Coordinate index types (`BoundedSubIdx`, `FullSubIdx`, `ProperSubIdx`)**: nonempty subsets of
   a finite vertex set `V` of cardinality at most `m` (`r(V, m)`), all nonempty subsets (`r(V)`),
   and proper nonempty subsets of `Fin k` (`r_<[k]`), with permutation action `permAct` and edge
   restriction `restrictEdge`.
2. **`k`-hypergraphons and homomorphism densities (`Hypergraphon`, `homDensity`)**: symmetric
   Borel-measurable functions `W : (ProperSubIdx k → ℝ) → ℝ` taking values in `[0, 1]`, together
   with homomorphism density `t(F, W)` for finite `k`-uniform hypergraphs `F`, bounds in `[0, 1]`,
   and isomorphism invariance.
3. **Finite hypergraphs as step hypergraphons (`toHypergraphon`)**: embedding a finite `k`-uniform
   hypergraph `G` on `Fin n` as a step hypergraphon `W^G` satisfying `t(F, W^G) = t(F, G)` for
   `0 < n`.

## Main declarations

* `UniformHypergraphon.BoundedSubIdx`, `UniformHypergraphon.FullSubIdx`,
  `UniformHypergraphon.ProperSubIdx`
* `UniformHypergraphon.Hypergraphon`, `UniformHypergraphon.Hypergraphon.homDensity`
* `UniformHypergraphon.toHypergraphon`, `UniformHypergraphon.homDensity_toHypergraphon`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal

namespace UniformHypergraphon

/-! ### Coordinate index sets and restriction maps -/

section IndexSets

/-- Nonempty subsets of `V` of cardinality at most `m`, corresponding to `r(V, m)`. -/
abbrev BoundedSubIdx (V : Type*) (m : ℕ) : Type _ :=
  {S : Finset V // 1 ≤ #S ∧ #S ≤ m}

/-- Nonempty subsets of `V`, corresponding to `r(V)`. -/
abbrev FullSubIdx (V : Type*) : Type _ :=
  {S : Finset V // 1 ≤ #S}

/-- Proper nonempty subsets of `Fin k`, corresponding to `r_<[k] = r([k], k - 1)`. -/
abbrev ProperSubIdx (k : ℕ) : Type :=
  BoundedSubIdx (Fin k) (k - 1)

/-- Action of a permutation `σ : Equiv.Perm (Fin k)` on `ProperSubIdx k → ℝ`. -/
def permAct {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : ProperSubIdx k → ℝ) :
    ProperSubIdx k → ℝ :=
  fun S ↦ x ⟨S.val.map σ.toEmbedding, by simpa using S.property⟩

/-- Pointwise evaluation of `permAct`. -/
@[simp]
lemma permAct_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : ProperSubIdx k → ℝ)
    (S : ProperSubIdx k) :
    permAct σ x S = x ⟨S.val.map σ.toEmbedding, by simpa using S.property⟩ := rfl

/-- `permAct` of the identity permutation is the identity. -/
@[simp]
lemma permAct_refl {k : ℕ} (x : ProperSubIdx k → ℝ) :
    permAct (Equiv.refl (Fin k)) x = x := by
  ext S
  simp [permAct]

/-- `permAct` composes contravariantly with permutation multiplication. -/
lemma permAct_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ProperSubIdx k → ℝ) :
    permAct (σ * τ) x = permAct τ (permAct σ x) := by
  ext S
  simp only [permAct_apply]
  congr 1
  ext i
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨τ a, ⟨a, ha, rfl⟩, hEq⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩⟩

/-- Restriction of a coordinate tuple `x : BoundedSubIdx V (k - 1) → ℝ` to a `k`-element subset
`e : Finset V` along an enumeration `φ : Fin k ≃ e`. -/
def restrictEdge {V : Type*} {k : ℕ} (e : Finset V) (φ : Fin k ≃ e)
    (x : BoundedSubIdx V (k - 1) → ℝ) : ProperSubIdx k → ℝ :=
  fun S ↦ x ⟨S.val.map (φ.toEmbedding.trans (Function.Embedding.subtype _)), by
    simpa using S.property⟩

/-- Pointwise evaluation of `restrictEdge`. -/
@[simp]
lemma restrictEdge_apply {V : Type*} {k : ℕ} (e : Finset V) (φ : Fin k ≃ e)
    (x : BoundedSubIdx V (k - 1) → ℝ) (S : ProperSubIdx k) :
    restrictEdge e φ x S =
      x ⟨S.val.map (φ.toEmbedding.trans (Function.Embedding.subtype _)), by
        simpa using S.property⟩ := rfl

/-- Precomposing `φ` with `σ : Equiv.Perm (Fin k)` acts on `restrictEdge` by `permAct σ`. -/
lemma restrictEdge_comp_perm {V : Type*} {k : ℕ} (e : Finset V)
    (φ : Fin k ≃ e) (σ : Equiv.Perm (Fin k)) (x : BoundedSubIdx V (k - 1) → ℝ) :
    restrictEdge e (σ.trans φ) x = permAct σ (restrictEdge e φ x) := by
  ext S
  simp only [restrictEdge_apply, permAct_apply]
  congr 1
  ext v
  simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.trans_apply, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨σ a, ⟨a, ha, rfl⟩, hEq⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩⟩

/-- `restrictEdge` is measurable with respect to the product Borel σ-algebras. -/
lemma measurable_restrictEdge {V : Type*} {k : ℕ} (e : Finset V) (φ : Fin k ≃ e) :
    Measurable (restrictEdge e φ) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- `permAct σ` is measurable with respect to the product Borel σ-algebra. -/
lemma measurable_permAct {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measurable (permAct σ) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- `permAct σ` preserves the product unit-interval measure. -/
lemma measurePreserving_permAct {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (permAct σ)
      (Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure)
      (Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure) := by
  let eIdx : ProperSubIdx k ≃ ProperSubIdx k :=
    { toFun := fun S ↦ ⟨S.val.map σ.toEmbedding, by simpa using S.property⟩
      invFun := fun S ↦ ⟨S.val.map σ.symm.toEmbedding, by simpa using S.property⟩
      left_inv := fun S ↦ by ext i; simp
      right_inv := fun S ↦ by ext i; simp }
  refine ⟨measurable_permAct σ, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_permAct σ) (MeasurableSet.univ_pi hs)]
  have hpre : permAct σ ⁻¹' Set.univ.pi s = Set.univ.pi (fun S ↦ s (eIdx.symm S)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, permAct_apply]
    constructor
    · intro hx S
      have h1 : eIdx (eIdx.symm S) = S := eIdx.apply_symm_apply S
      have h2 := hx (eIdx.symm S)
      rwa [show (⟨(eIdx.symm S).val.map σ.toEmbedding, _⟩ : ProperSubIdx k) =
        eIdx (eIdx.symm S) from rfl, h1] at h2
    · intro hx S
      have h1 : eIdx.symm (eIdx S) = S := eIdx.symm_apply_apply S
      have h2 := hx (eIdx S)
      rwa [h1] at h2
  rw [hpre, Measure.pi_pi (fun _ ↦ unitIntervalMeasure) (fun S ↦ s (eIdx.symm S))]
  exact Fintype.prod_bijective eIdx.symm eIdx.symm.bijective _ _ fun _ ↦ rfl

end IndexSets

/-! ### `k`-hypergraphons and homomorphism densities -/

section HypergraphonDefs

private lemma prod_Icc_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    nlinarith [ha'.1, ha'.2]

/-- A **`k`-hypergraphon**: a symmetric Borel-measurable function `W : (ProperSubIdx k → ℝ) → ℝ`
taking values in `[0, 1]`. -/
@[ext]
structure Hypergraphon (k : ℕ) where
  /-- Underlying function on proper nonempty subset coordinates. -/
  toFun : (ProperSubIdx k → ℝ) → ℝ
  /-- Borel measurability of `toFun`. -/
  measurable_toFun : Measurable toFun
  /-- Every value lies in `[0, 1]`. -/
  mem_Icc : ∀ x, toFun x ∈ Set.Icc (0 : ℝ) 1
  /-- Symmetry under permutations of `Fin k`. -/
  symm : ∀ (σ : Equiv.Perm (Fin k)) (x : ProperSubIdx k → ℝ), toFun (permAct σ x) = toFun x

instance instCoeFunHypergraphon (k : ℕ) :
    CoeFun (Hypergraphon k) (fun _ ↦ (ProperSubIdx k → ℝ) → ℝ) where
  coe W := W.toFun

/-- Every value of a `k`-hypergraphon is nonnegative. -/
lemma Hypergraphon.nonneg {k : ℕ} (W : Hypergraphon k) (x : ProperSubIdx k → ℝ) :
    0 ≤ W x :=
  (W.mem_Icc x).1

/-- Every value of a `k`-hypergraphon is at most `1`. -/
lemma Hypergraphon.le_one {k : ℕ} (W : Hypergraphon k) (x : ProperSubIdx k → ℝ) :
    W x ≤ 1 :=
  (W.mem_Icc x).2

/-- Permutation invariance stated using coercion to function. -/
@[simp]
lemma Hypergraphon.apply_permAct {k : ℕ} (W : Hypergraphon k) (σ : Equiv.Perm (Fin k))
    (x : ProperSubIdx k → ℝ) :
    W (permAct σ x) = W x :=
  W.symm σ x

/-- The constant `k`-hypergraphon with value `c ∈ [0, 1]`. -/
def Hypergraphon.const (k : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Hypergraphon k where
  toFun := fun _ ↦ c
  measurable_toFun := measurable_const
  mem_Icc := fun _ ↦ ⟨hc0, hc1⟩
  symm := fun _ _ ↦ rfl

@[simp]
lemma Hypergraphon.const_apply (k : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (x : ProperSubIdx k → ℝ) :
    Hypergraphon.const k c hc0 hc1 x = c := rfl

/-- The identically zero `k`-hypergraphon. -/
def Hypergraphon.zero (k : ℕ) : Hypergraphon k :=
  Hypergraphon.const k 0 le_rfl zero_le_one

@[simp]
lemma Hypergraphon.zero_apply (k : ℕ) (x : ProperSubIdx k → ℝ) :
    Hypergraphon.zero k x = 0 := rfl

/-- Symmetrization of a Borel-measurable `[0, 1]`-valued function on `ProperSubIdx k → ℝ`
by averaging over `Equiv.Perm (Fin k)`. -/
noncomputable def Hypergraphon.symmetrize {k : ℕ} (f : (ProperSubIdx k → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Hypergraphon k where
  toFun := fun x ↦
    (∑ σ : Equiv.Perm (Fin k), f (permAct σ x)) / (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  measurable_toFun :=
    (Finset.measurable_sum Finset.univ fun σ _ ↦
      hf_meas.comp (measurable_permAct σ)).div_const _
  mem_Icc := fun x ↦ by
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin k))
    refine ⟨div_nonneg (Finset.sum_nonneg fun σ _ ↦ (hf_Icc _).1) hcard_pos.le, ?_⟩
    rw [div_le_one hcard_pos]
    calc ∑ σ : Equiv.Perm (Fin k), f (permAct σ x)
        ≤ ∑ _σ : Equiv.Perm (Fin k), (1 : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦ (hf_Icc _).2
      _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by simp
  symm := fun τ x ↦ by
    congr 1
    exact Fintype.sum_bijective (τ * ·) (Group.mulLeft_bijective τ) _ _ fun σ ↦ by
      rw [permAct_mul]

/-- Pointwise evaluation of `Hypergraphon.symmetrize`. -/
@[simp]
lemma Hypergraphon.symmetrize_apply {k : ℕ} (f : (ProperSubIdx k → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : ProperSubIdx k → ℝ) :
    Hypergraphon.symmetrize f hf_meas hf_Icc x =
      (∑ σ : Equiv.Perm (Fin k), f (permAct σ x)) /
        (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := rfl

/-- Canonical evaluation of `W` on a `k`-element subset `e : Finset V`, independent of the
chosen enumeration of `e`. -/
noncomputable def Hypergraphon.edgeEval {k : ℕ} (W : Hypergraphon k) {V : Type*}
    (e : Finset V) (he : #e = k) (x : BoundedSubIdx V (k - 1) → ℝ) : ℝ :=
  W (restrictEdge e (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm x)

/-- Definitional unfolding of `W.edgeEval`. -/
lemma Hypergraphon.edgeEval_def {k : ℕ} (W : Hypergraphon k) {V : Type*}
    (e : Finset V) (he : #e = k) (x : BoundedSubIdx V (k - 1) → ℝ) :
    W.edgeEval e he x =
      W (restrictEdge e
        (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm x) := rfl

/-- `edgeEval` of a constant hypergraphon equals the constant value. -/
@[simp]
lemma Hypergraphon.const_edgeEval (k : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {V : Type*}
    (e : Finset V) (he : #e = k) (x : BoundedSubIdx V (k - 1) → ℝ) :
    (Hypergraphon.const k c hc0 hc1).edgeEval e he x = c := rfl

@[simp]
lemma Hypergraphon.zero_edgeEval (k : ℕ) {V : Type*} (e : Finset V) (he : #e = k)
    (x : BoundedSubIdx V (k - 1) → ℝ) :
    (Hypergraphon.zero k).edgeEval e he x = 0 := rfl

/-- `W.edgeEval` agrees with `W (restrictEdge e φ x)` for any bijection `φ : Fin k ≃ e`. -/
lemma Hypergraphon.edgeEval_eq_of_equiv {k : ℕ} (W : Hypergraphon k) {V : Type*}
    (e : Finset V) (he : #e = k) (φ : Fin k ≃ e) (x : BoundedSubIdx V (k - 1) → ℝ) :
    W.edgeEval e he x = W (restrictEdge e φ x) := by
  let ψ : Fin k ≃ e := (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm
  let σ : Equiv.Perm (Fin k) := ψ.trans φ.symm
  have hφ : σ.trans φ = ψ := by
    ext i
    simp [σ]
  change W (restrictEdge e ψ x) = W (restrictEdge e φ x)
  rw [← hφ, restrictEdge_comp_perm, W.apply_permAct]

/-- `W.edgeEval e he` is measurable on `BoundedSubIdx V (k - 1) → ℝ`. -/
lemma Hypergraphon.measurable_edgeEval {k : ℕ} (W : Hypergraphon k) {V : Type*}
    (e : Finset V) (he : #e = k) :
    Measurable (W.edgeEval e he) :=
  W.measurable_toFun.comp (measurable_restrictEdge e _)

/-- `W.edgeEval e he x` always lies in `[0, 1]`. -/
lemma Hypergraphon.edgeEval_mem_Icc {k : ℕ} (W : Hypergraphon k) {V : Type*}
    (e : Finset V) (he : #e = k) (x : BoundedSubIdx V (k - 1) → ℝ) :
    W.edgeEval e he x ∈ Set.Icc (0 : ℝ) 1 :=
  W.mem_Icc _

/-- The **homomorphism density** `t(F, W)` of a finite `k`-uniform hypergraph `F` in a
`k`-hypergraphon `W`. -/
noncomputable def Hypergraphon.homDensity {k : ℕ} (W : Hypergraphon k) {V : Type*} [Fintype V]
    (F : UniformHypergraph k V) : ℝ :=
  ∫ x : BoundedSubIdx V (k - 1) → ℝ,
    ∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) x
    ∂(Measure.pi fun _ : BoundedSubIdx V (k - 1) ↦ unitIntervalMeasure)

/-- Definitional unfolding of `W.homDensity F`. -/
lemma Hypergraphon.homDensity_def {k : ℕ} (W : Hypergraphon k) {V : Type*} [Fintype V]
    (F : UniformHypergraph k V) :
    W.homDensity F =
      ∫ x : BoundedSubIdx V (k - 1) → ℝ,
        ∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) x
        ∂(Measure.pi fun _ : BoundedSubIdx V (k - 1) ↦ unitIntervalMeasure) := rfl

/-- `W.homDensity F` is always nonnegative. -/
lemma Hypergraphon.homDensity_nonneg {k : ℕ} (W : Hypergraphon k) {V : Type*} [Fintype V]
    (F : UniformHypergraph k V) :
    0 ≤ W.homDensity F := by
  refine integral_nonneg fun x ↦ Finset.prod_nonneg fun e _ ↦ ?_
  exact (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).1

/-- `W.homDensity F` is always at most `1`. -/
lemma Hypergraphon.homDensity_le_one {k : ℕ} (W : Hypergraphon k) {V : Type*} [Fintype V]
    (F : UniformHypergraph k V) :
    W.homDensity F ≤ 1 := by
  let μ := Measure.pi fun _ : BoundedSubIdx V (k - 1) ↦ unitIntervalMeasure
  have hle : ∀ x : BoundedSubIdx V (k - 1) → ℝ,
      (∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) x) ≤ 1 := fun x ↦
    prod_Icc_le_one F.edges.attach _ fun e _ ↦
      W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x
  have hint_le := integral_mono_of_nonneg (μ := μ)
    (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun e _ ↦ (W.edgeEval_mem_Icc e.val _ x).1)
    (integrable_const (1 : ℝ)) (Eventually.of_forall hle)
  exact hint_le.trans (by simp [μ, Measure.real_def])

/-- The empty `k`-uniform hypergraph has homomorphism density `1` in every `k`-hypergraphon. -/
@[simp]
lemma Hypergraphon.homDensity_empty {k : ℕ} (W : Hypergraphon k) (V : Type*) [Fintype V] :
    W.homDensity (empty k V) = 1 := by
  rw [Hypergraphon.homDensity_def]
  have hemp : (empty k V).edges.attach = ∅ :=
    Finset.attach_eq_empty_iff.mpr (by ext e; simp)
  rw [hemp]
  simp [Measure.real_def]

/-- Homomorphism density in `W` is invariant under hypergraph isomorphism. -/
lemma Hypergraphon.homDensity_congr {k : ℕ} (W : Hypergraphon k) {U V : Type*}
    [Fintype U] [Fintype V]
    {F₁ : UniformHypergraph k U} {F₂ : UniformHypergraph k V} (h : F₁.IsIso F₂) :
    W.homDensity F₁ = W.homDensity F₂ := by
  classical
  rcases isIso_iff.mp h with ⟨ψ⟩
  let σV : U ≃ V := ψ.toEquiv
  let eIdx : BoundedSubIdx U (k - 1) ≃ BoundedSubIdx V (k - 1) :=
    { toFun := fun S ↦ ⟨S.val.map σV.toEmbedding, by simpa using S.property⟩
      invFun := fun S ↦ ⟨S.val.map σV.symm.toEmbedding, by simpa using S.property⟩
      left_inv := fun S ↦ by ext u; simp
      right_inv := fun S ↦ by ext v; simp }
  let pull : (BoundedSubIdx V (k - 1) → ℝ) → (BoundedSubIdx U (k - 1) → ℝ) :=
    fun y S ↦ y (eIdx S)
  have hmp : MeasurePreserving pull
      (Measure.pi fun _ : BoundedSubIdx V (k - 1) ↦ unitIntervalMeasure)
      (Measure.pi fun _ : BoundedSubIdx U (k - 1) ↦ unitIntervalMeasure) := by
    refine ⟨Measurable.of_eval fun S ↦ measurable_pi_apply (eIdx S), ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval fun S ↦ measurable_pi_apply (eIdx S))
      (MeasurableSet.univ_pi hs)]
    have hpre : pull ⁻¹' Set.univ.pi s = Set.univ.pi (fun T ↦ s (eIdx.symm T)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, pull]
      constructor
      · intro hy T
        have h1 : eIdx (eIdx.symm T) = T := eIdx.apply_symm_apply T
        have h2 := hy (eIdx.symm T)
        rwa [h1] at h2
      · intro hy S
        have h1 : eIdx.symm (eIdx S) = S := eIdx.symm_apply_apply S
        have h2 := hy (eIdx S)
        rwa [h1] at h2
    rw [hpre, Measure.pi_pi (fun _ ↦ unitIntervalMeasure) (fun T ↦ s (eIdx.symm T))]
    exact Fintype.prod_bijective eIdx.symm eIdx.symm.bijective _ _ fun _ ↦ rfl
  have hemb : MeasurableEmbedding pull := by
    have hEq : pull = ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eIdx.symm) := by
      ext y S
      simp [pull, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hEq]
    exact (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eIdx.symm).measurableEmbedding
  have hint :
      (∫ y, (∏ e ∈ F₁.edges.attach, W.edgeEval e.val (F₁.edge_card e.val e.property) (pull y))
        ∂(Measure.pi fun _ : BoundedSubIdx V (k - 1) ↦ unitIntervalMeasure)) =
      ∫ x, ∏ e ∈ F₁.edges.attach, W.edgeEval e.val (F₁.edge_card e.val e.property) x
        ∂(Measure.pi fun _ : BoundedSubIdx U (k - 1) ↦ unitIntervalMeasure) :=
    hmp.integral_comp hemb
      (fun x : BoundedSubIdx U (k - 1) → ℝ ↦
        ∏ e ∈ F₁.edges.attach, W.edgeEval e.val (F₁.edge_card e.val e.property) x)
  rw [Hypergraphon.homDensity_def, ← hint, Hypergraphon.homDensity_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine Finset.prod_bij (fun e _ ↦
      ⟨e.val.map σV.toEmbedding, ψ.map_mem_edges_iff.mpr e.property⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro e₁ _ e₂ _ hEq
    have h1 : e₁.val.map σV.toEmbedding = e₂.val.map σV.toEmbedding :=
      congrArg Subtype.val hEq
    exact Subtype.ext (Finset.map_injective σV.toEmbedding h1)
  · intro e₂ _
    have hback : (e₂.val.map σV.symm.toEmbedding).map σV.toEmbedding = e₂.val := by
      ext v; simp
    refine ⟨⟨e₂.val.map σV.symm.toEmbedding,
        ψ.map_mem_edges_iff.mp (hback.symm ▸ e₂.property)⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext hback
  · intro e _
    let φ₁ : Fin k ≃ e.val :=
      (Fintype.equivFinOfCardEq
        ((Fintype.card_coe e.val).trans (F₁.edge_card e.val e.property))).symm
    let e₂ := e.val.map σV.toEmbedding
    have he₂ : #e₂ = k := by simp [e₂, F₁.edge_card e.val e.property]
    let φ₂ : Fin k ≃ e₂ := φ₁.trans
      { toFun := fun u ↦ ⟨σV u.val, Finset.mem_map_of_mem _ u.property⟩
        invFun := fun v ↦ ⟨σV.symm v.val, by
          rcases Finset.mem_map.mp v.property with ⟨u, hu, hEq⟩
          rw [← hEq]
          simpa using hu⟩
        left_inv := fun u ↦ by ext; simp
        right_inv := fun v ↦ by ext; simp }
    rw [W.edgeEval_eq_of_equiv e₂ he₂ φ₂ y]
    dsimp only [Hypergraphon.edgeEval]
    congr 1
    ext S
    simp only [restrictEdge_apply, pull, eIdx, Equiv.coe_fn_mk]
    congr 1
    ext v
    simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, Equiv.trans_apply, φ₂]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hEq⟩
      exact ⟨a, ha, hEq⟩
    · rintro ⟨a, ha, hEq⟩
      exact ⟨(φ₁ a).val, ⟨a, ha, rfl⟩, hEq⟩

end HypergraphonDefs

/-! ### Finite hypergraphs as step hypergraphons -/

section StepHypergraphon

/-- Cell index in `Fin n` for `t ∈ [0, 1)` when `0 < n`. -/
noncomputable def cellIndexFin {n : ℕ} (hn : 0 < n) (t : ℝ) : Fin n :=
  ⟨min (n - 1) ⌊t * (n : ℝ)⌋₊, lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn Nat.zero_lt_one)⟩

private lemma measurableSet_preimage_cellIndexFin_singleton {n : ℕ} (hn : 0 < n) (i : Fin n) :
    MeasurableSet (cellIndexFin hn ⁻¹' ({i} : Set (Fin n))) := by
  have hpre : cellIndexFin hn ⁻¹' ({i} : Set (Fin n)) =
      {t : ℝ | min (n - 1) ⌊t * (n : ℝ)⌋₊ = i.val} := by
    ext t
    simp [cellIndexFin, Fin.ext_iff]
  rw [hpre]
  exact measurableSet_eq_fun (measurable_const.min ((Nat.measurable_floor (R := ℝ)).comp
    (measurable_id.mul_const _))) measurable_const

lemma measurable_cellIndexFin {n : ℕ} (hn : 0 < n) : Measurable (cellIndexFin hn) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦
    measurableSet_preimage_cellIndexFin_singleton hn i

lemma unitIntervalMeasure_preimage_cellIndexFin {n : ℕ} (hn : 0 < n) (i : Fin n) :
    unitIntervalMeasure (cellIndexFin hn ⁻¹' ({i} : Set (Fin n))) =
      ENNReal.ofReal (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hset : cellIndexFin hn ⁻¹' ({i} : Set (Fin n)) ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, cellIndexFin,
      Fin.ext_iff, Set.mem_Ico]
    constructor
    · rintro ⟨hmin, ht0, ht1⟩
      have hfl_lt : ⌊t * (n : ℝ)⌋₊ < n :=
        (Nat.floor_lt (mul_nonneg ht0 hnpos.le)).mpr (by nlinarith)
      have hfl_eq : ⌊t * (n : ℝ)⌋₊ = i.val := by omega
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hnpos, ← hfl_eq]
        exact Nat.floor_le (mul_nonneg ht0 hnpos.le)
      · rw [lt_div_iff₀ hnpos, ← hfl_eq]
        exact Nat.lt_floor_add_one _
    · rintro ⟨hlo, hhi⟩
      have ht0 : 0 ≤ t := le_trans (by positivity) hlo
      have h1 : (i.val : ℝ) ≤ t * (n : ℝ) := (div_le_iff₀ hnpos).mp hlo
      have h2 : t * (n : ℝ) < (i.val : ℝ) + 1 := (lt_div_iff₀ hnpos).mp hhi
      have hfl : ⌊t * (n : ℝ)⌋₊ = i.val :=
        (Nat.floor_eq_iff (mul_nonneg ht0 hnpos.le)).mpr ⟨h1, h2⟩
      have ht1 : t < 1 := by
        have hi1 : ((i.val : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hdiv : ((i.val : ℝ) + 1) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr hi1
        exact lt_of_lt_of_le hhi hdiv
      refine ⟨?_, ht0, ht1⟩
      omega
  rw [unitIntervalMeasure_def,
    Measure.restrict_apply (measurableSet_preimage_cellIndexFin_singleton hn i), hset,
    Real.volume_Ico]
  congr 1
  field_simp [hnpos.ne']
  ring

/-- The step `k`-hypergraphon `W^G` associated to a finite `k`-uniform hypergraph `G` on `Fin n`. -/
noncomputable def toHypergraphon {k n : ℕ} (G : UniformHypergraph k (Fin n)) : Hypergraphon k :=
  if hk : 2 ≤ k then
    if hn : 0 < n then
      let vMap : (ProperSubIdx k → ℝ) → (Fin k → Fin n) :=
        fun x i ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩)
      let S_good : Set (Fin k → Fin n) :=
        {f | Function.Injective f ∧ (Finset.univ.image f) ∈ G.edges}
      { toFun := (vMap ⁻¹' S_good).indicator (fun _ ↦ (1 : ℝ))
        measurable_toFun := by
          classical
          have hv_meas : Measurable vMap :=
            Measurable.of_eval fun i ↦ (measurable_cellIndexFin hn).comp (measurable_pi_apply _)
          have hset : MeasurableSet S_good := Set.Finite.measurableSet (Set.toFinite _)
          exact measurable_const.indicator (hv_meas hset)
        mem_Icc := fun x ↦ by
          by_cases hx : x ∈ vMap ⁻¹' S_good <;> simp [hx]
        symm := fun σ x ↦ by
          have hv'_eq : vMap (permAct σ x) = vMap x ∘ σ := by
            ext i
            simp [vMap, permAct_apply]
          have hmem : permAct σ x ∈ vMap ⁻¹' S_good ↔ x ∈ vMap ⁻¹' S_good := by
            simp only [Set.mem_preimage, S_good, Set.mem_ofPred_eq, hv'_eq]
            have hinj : Function.Injective (vMap x ∘ σ) ↔ Function.Injective (vMap x) := by
              refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ σ.injective (h hab)⟩
              have h' : (vMap x ∘ σ) (σ.symm a) = (vMap x ∘ σ) (σ.symm b) := by simp [hab]
              simpa using h h'
            have himg : Finset.univ.image (vMap x ∘ σ) = Finset.univ.image (vMap x) := by
              rw [Finset.image_comp]
              simp
            simp only [hinj, himg]
          by_cases hx : x ∈ vMap ⁻¹' S_good
          · have hx' : permAct σ x ∈ vMap ⁻¹' S_good := hmem.mpr hx
            simp [hx, hx']
          · have hx' : permAct σ x ∉ vMap ⁻¹' S_good := fun h ↦ hx (hmem.mp h)
            simp [hx, hx'] }
    else
      Hypergraphon.zero k
  else if hk1 : k = 1 then
    if hn : 0 < n then
      Hypergraphon.const k ((#G.edges : ℝ) / (n : ℝ)) (by positivity)
        (by
          have h1 : #G.edges ≤ n := by
            subst hk1
            simpa using G.card_edges_le
          rw [div_le_one (Nat.cast_pos.mpr hn)]
          exact_mod_cast h1)
    else
      Hypergraphon.zero k
  else
    Hypergraphon.const k (#G.edges : ℝ) (Nat.cast_nonneg _)
      (by
        have hk0 : k = 0 := by omega
        have h1 : #G.edges ≤ 1 := by
          subst hk0
          simpa using G.card_edges_le
        exact_mod_cast h1)

/-- For `k = 1` and `0 < n`, `toHypergraphon G` is the constant hypergraphon `#G.edges / n`. -/
lemma toHypergraphon_eq_const_one {n : ℕ} (hn : 0 < n) (G : UniformHypergraph 1 (Fin n))
    (hc1 : (#G.edges : ℝ) / (n : ℝ) ≤ 1) :
    toHypergraphon G =
      Hypergraphon.const 1 ((#G.edges : ℝ) / (n : ℝ)) (by positivity) hc1 := by
  dsimp only [toHypergraphon]
  simp [hn]

/-- Pointwise formula for `(toHypergraphon G).toFun` when `2 ≤ k` and `0 < n`. -/
lemma toHypergraphon_apply_two_le {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (G : UniformHypergraph k (Fin n)) (x : ProperSubIdx k → ℝ) :
    (toHypergraphon G).toFun x =
      if Function.Injective (fun i : Fin k ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩)) ∧
          (Finset.univ.image (fun i : Fin k ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩))) ∈
            G.edges then 1 else 0 := by
  classical
  dsimp only [toHypergraphon]
  simp only [hk, ↓reduceDIte, hn]
  by_cases h : Function.Injective (fun i : Fin k ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩)) ∧
      (Finset.univ.image (fun i : Fin k ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩))) ∈ G.edges
  · have hmem : x ∈ (fun x (i : Fin k) ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩)) ⁻¹'
        {f | Function.Injective f ∧ Finset.univ.image f ∈ G.edges} := h
    rw [Set.indicator_of_mem hmem]
    simp [h]
  · have hnot : x ∉ (fun x (i : Fin k) ↦ cellIndexFin hn (x ⟨{i}, by simp; omega⟩)) ⁻¹'
        {f | Function.Injective f ∧ Finset.univ.image f ∈ G.edges} := h
    rw [Set.indicator_of_notMem hnot]
    simp [h]

/-- **Finite-graph compatibility**: for `0 < n` and any finite `k`-uniform hypergraph `F`,
`t(F, W^G) = t(F, G)`. -/
theorem homDensity_toHypergraphon {k n : ℕ} (hn : 0 < n) (G : UniformHypergraph k (Fin n))
    {V : Type*} [Fintype V] [DecidableEq V] (F : UniformHypergraph k V) :
    (toHypergraphon G).homDensity F = (F.homDensity G : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hk2 : 2 ≤ k
  · let singIdx (u : V) : BoundedSubIdx V (k - 1) := ⟨{u}, by simp; omega⟩
    have hsing_inj : Function.Injective singIdx := fun u₁ u₂ h ↦
      Finset.singleton_injective (congrArg Subtype.val h)
    let μ := Measure.pi fun _ : BoundedSubIdx V (k - 1) ↦ unitIntervalMeasure
    let cellOf (f : V → Fin n) : Set (BoundedSubIdx V (k - 1) → ℝ) :=
      ⋂ u : V, (fun x : BoundedSubIdx V (k - 1) → ℝ ↦ cellIndexFin hn (x (singIdx u))) ⁻¹'
        ({f u} : Set (Fin n))
    have hcell_meas : ∀ f : V → Fin n, MeasurableSet (cellOf f) := fun f ↦
      MeasurableSet.iInter fun u ↦
        (measurable_cellIndexFin hn).comp (measurable_pi_apply (singIdx u))
          (measurableSet_singleton _)
    have hcell_disj : Pairwise (Function.onFun Disjoint cellOf) := by
      intro f₁ f₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      apply hne
      funext u
      have h1 := Set.mem_iInter.mp hx1 u
      have h2 := Set.mem_iInter.mp hx2 u
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      rw [← h1, ← h2]
    have hcell_union : (⋃ f : V → Fin n, cellOf f) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, cellOf, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun u ↦ cellIndexFin hn (x (singIdx u)), fun _ ↦ rfl⟩
    have hcell_meas_val : ∀ f : V → Fin n,
        μ (cellOf f) = ENNReal.ofReal ((1 / (n : ℝ)) ^ Fintype.card V) := by
      intro f
      let s : BoundedSubIdx V (k - 1) → Set ℝ := fun S ↦
        if h : ∃ u : V, singIdx u = S then
          cellIndexFin hn ⁻¹' ({f (Classical.choose h)} : Set (Fin n))
        else Set.univ
      have hpre : cellOf f = Set.univ.pi s := by
        ext x
        simp only [cellOf, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_univ_pi, s]
        constructor
        · intro hx S
          split_ifs with h
          · obtain ⟨u, rfl⟩ := h
            have hch : Classical.choose (⟨u, rfl⟩ : ∃ u', singIdx u' = singIdx u) = u :=
              hsing_inj (Classical.choose_spec (⟨u, rfl⟩ : ∃ u', singIdx u' = singIdx u))
            rw [hch]
            exact hx u
          · trivial
        · intro hx u
          have hu := hx (singIdx u)
          have hex : ∃ u', singIdx u' = singIdx u := ⟨u, rfl⟩
          simp only [hex, ↓reduceDIte] at hu
          have hch : Classical.choose hex = u := hsing_inj (Classical.choose_spec hex)
          rwa [hch] at hu
      rw [hpre, Measure.pi_pi (fun _ ↦ unitIntervalMeasure) s]
      have hprod : (∏ S : BoundedSubIdx V (k - 1), unitIntervalMeasure (s S)) =
          ∏ u : V, unitIntervalMeasure (s (singIdx u)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image singIdx))]
        · exact Finset.prod_image fun a _ b _ h ↦ hsing_inj h
        · intro S _ hnot
          have hnot' : ¬ ∃ u, singIdx u = S := fun ⟨u, hu⟩ ↦
            hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
          dsimp only [s]
          simp [hnot']
      rw [hprod]
      have hfac : ∀ u : V,
          unitIntervalMeasure (s (singIdx u)) = ENNReal.ofReal (1 / (n : ℝ)) := fun u ↦ by
        have hex : ∃ u', singIdx u' = singIdx u := ⟨u, rfl⟩
        have hch : Classical.choose hex = u := hsing_inj (Classical.choose_spec hex)
        simp only [s, hex, ↓reduceDIte, hch]
        exact unitIntervalMeasure_preimage_cellIndexFin hn (f u)
      simp_rw [hfac, Finset.prod_const, Finset.card_univ]
      rw [← ENNReal.ofReal_pow (by positivity)]
    have hconst_on_cell : ∀ (f : V → Fin n) (x : BoundedSubIdx V (k - 1) → ℝ),
        x ∈ cellOf f →
        (∏ e ∈ F.edges.attach, (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x) =
          if F.IsHom G f then 1 else 0 := by
      intro f x hx
      have hxv : ∀ u : V, cellIndexFin hn (x (singIdx u)) = f u := fun u ↦ by
        simpa [cellOf] using Set.mem_iInter.mp hx u
      have hterm : ∀ e : F.edges,
          (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x =
            if Function.Injective (fun u : e.val ↦ f u.val) ∧ (e.val.image f) ∈ G.edges then 1
            else 0 := by
        intro e
        dsimp only [Hypergraphon.edgeEval, toHypergraphon]
        simp only [hk2, ↓reduceDIte, hn]
        let φ : Fin k ≃ e.val :=
          (Fintype.equivFinOfCardEq
            ((Fintype.card_coe e.val).trans (F.edge_card e.val e.property))).symm
        let v : Fin k → Fin n := fun i ↦
          cellIndexFin hn ((restrictEdge e.val φ x) ⟨{i}, by simp; omega⟩)
        have hv_eq : v = fun i ↦ f (φ i).val := by
          ext i
          have hsub :
              ({i} : Finset (Fin k)).map (φ.toEmbedding.trans (Function.Embedding.subtype _)) =
                {(φ i).val} := by ext w; simp
          have hidx :
              (⟨({i} : Finset (Fin k)).map (φ.toEmbedding.trans (Function.Embedding.subtype _)),
                by simp; omega⟩ : BoundedSubIdx V (k - 1)) = singIdx (φ i).val :=
            Subtype.ext hsub
          simp only [v, restrictEdge_apply, hidx, hxv]
        have hinj_eq : Function.Injective v ↔ Function.Injective (fun u : e.val ↦ f u.val) := by
          rw [hv_eq]
          exact ⟨fun h a b hab ↦ φ.symm.injective (h (by simpa using hab)),
            fun h a b hab ↦ φ.injective (h hab)⟩
        have himg_eq : Finset.univ.image v = e.val.image f := by
          rw [hv_eq]
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨(φ i).val, (φ i).property, hi⟩,
            fun ⟨u, hu, hfu⟩ ↦ ⟨φ.symm ⟨u, hu⟩, by simpa using hfu⟩⟩
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
        change (if Function.Injective v ∧ (Finset.univ.image v) ∈ G.edges then (1 : ℝ) else 0) = _
        simp only [hinj_eq, himg_eq]
      have hprod_iff :
          (∏ e ∈ F.edges.attach,
              (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x) =
            if ∀ e ∈ F.edges,
                Function.Injective (fun u : e ↦ f u.val) ∧ (e.image f) ∈ G.edges then 1
            else 0 := by
        simp_rw [hterm]
        split_ifs with hall
        · exact Finset.prod_eq_one fun e _ ↦ by simp [hall e.val e.property]
        · push Not at hall
          rcases hall with ⟨e₀, he₀, hnot⟩
          refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨e₀, he₀⟩) ?_
          by_cases hinj0 : Function.Injective (fun u : e₀ ↦ f u.val)
          · simp [hinj0, hnot hinj0]
          · simp [hinj0]
      rw [hprod_iff]
      congr 1
      refine propext ⟨fun hall ↦ isHom_iff.mpr fun e he ↦ (hall e he).2, fun hhom e he ↦ ?_⟩
      have hedge : e.image f ∈ G.edges := (isHom_iff.mp hhom) e he
      refine ⟨?_, hedge⟩
      have hcard_eq : #(e.image f) = #e := by
        rw [G.edge_card _ hedge, F.edge_card _ he]
      have hinj_on := Finset.injOn_of_card_image_eq hcard_eq
      intro a b hab
      exact Subtype.ext (hinj_on a.property b.property hab)
    rw [Hypergraphon.homDensity_def]
    have hsplit_int :
        (∫ x, ∏ e ∈ F.edges.attach,
            (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x ∂μ) =
        ∑ f : V → Fin n, ∫ x in cellOf f,
          ∏ e ∈ F.edges.attach,
            (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x ∂μ := by
      have hint_all : Integrable
          (fun x : BoundedSubIdx V (k - 1) → ℝ ↦
            ∏ e ∈ F.edges.attach,
              (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x) μ :=
        Integrable.of_bound
          (Finset.aestronglyMeasurable_fun_prod Finset.univ fun e _ ↦
            ((toHypergraphon G).measurable_edgeEval e.val _).aestronglyMeasurable) 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ ↦
              ((toHypergraphon G).edgeEval_mem_Icc e.val _ x).1)]
            exact prod_Icc_le_one F.edges.attach _ fun e _ ↦
              (toHypergraphon G).edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x)
      have huniv_fin : (⋃ f ∈ (Finset.univ : Finset (V → Fin n)), cellOf f) = Set.univ := by
        simpa using hcell_union
      rw [← integral_biUnion_finset Finset.univ (fun f _ ↦ hcell_meas f)
        (fun f₁ _ f₂ _ hne ↦ hcell_disj hne) (fun f _ ↦ hint_all.integrableOn),
        huniv_fin, setIntegral_univ]
    rw [hsplit_int]
    have hcell_int : ∀ f : V → Fin n,
        (∫ x in cellOf f,
          ∏ e ∈ F.edges.attach,
            (toHypergraphon G).edgeEval e.val (F.edge_card e.val e.property) x ∂μ) =
        (if F.IsHom G f then 1 else 0) * ((1 / (n : ℝ)) ^ Fintype.card V) := fun f ↦ by
      rw [setIntegral_congr_fun (hcell_meas f) (hconst_on_cell f), setIntegral_const,
        Measure.real_def, hcell_meas_val f, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        mul_comm]
    simp_rw [hcell_int, ← Finset.sum_mul]
    have hsum_cnt : (∑ f : V → Fin n, if F.IsHom G f then (1 : ℝ) else 0) =
        (#(Finset.univ.filter fun f : V → Fin n ↦ F.IsHom G f) : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_cnt, homDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast,
      Fintype.card_fin, homCount_def]
    simp [div_eq_mul_inv, inv_pow]
  · push Not at hk2
    by_cases hk1 : k = 1
    · subst hk1
      have hc1 : (#G.edges : ℝ) / (n : ℝ) ≤ 1 := by
        have h1 := G.card_edges_le
        rw [Fintype.card_fin, Nat.choose_one_right] at h1
        rw [div_le_one hnpos]
        exact_mod_cast h1
      have hG_eq : toHypergraphon G =
          Hypergraphon.const 1 ((#G.edges : ℝ) / (n : ℝ)) (by positivity) hc1 := by
        dsimp only [toHypergraphon]
        simp [hn]
      rw [hG_eq, Hypergraphon.homDensity_def]
      have hprod_const : ∀ x : BoundedSubIdx V 0 → ℝ,
          (∏ e ∈ F.edges.attach,
            (Hypergraphon.const 1 ((#G.edges : ℝ) / (n : ℝ)) (by positivity) hc1).edgeEval e.val
              (F.edge_card e.val e.property) x) =
          ((#G.edges : ℝ) / (n : ℝ)) ^ #F.edges := fun x ↦ by
        simp [Hypergraphon.edgeEval, div_pow]
      simp_rw [hprod_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_smul]
      let actVerts : Finset V := F.edges.biUnion id
      have hhom_iff : ∀ f : V → Fin n, F.IsHom G f ↔ ∀ v ∈ actVerts, {f v} ∈ G.edges := fun f ↦ by
        rw [isHom_iff]
        constructor
        · intro h v hv
          rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
          rcases Finset.card_eq_one.mp (F.edge_card e he) with ⟨w, rfl⟩
          have hvw : v = w := Finset.mem_singleton.mp hve
          subst hvw
          simpa using h {v} he
        · intro h e he
          rcases Finset.card_eq_one.mp (F.edge_card e he) with ⟨v, rfl⟩
          simpa using h v (Finset.mem_biUnion.mpr ⟨{v}, he, Finset.mem_singleton_self v⟩)
      have hcard_act : #actVerts = #F.edges := by
        have hbij : #F.edges = #actVerts := by
          refine Finset.card_bij
            (fun e he ↦ Classical.choose (Finset.card_eq_one.mp (F.edge_card e he)))
            (fun e he ↦ Finset.mem_biUnion.mpr ⟨e, he, by
              set c := Classical.choose (Finset.card_eq_one.mp (F.edge_card e he))
              have hspec : e = {c} :=
                Classical.choose_spec (Finset.card_eq_one.mp (F.edge_card e he))
              rw [hspec]
              exact Finset.mem_singleton_self c⟩) ?_ ?_
          · intro e₁ he₁ e₂ he₂ hEq
            have h1 := Classical.choose_spec (Finset.card_eq_one.mp (F.edge_card e₁ he₁))
            have h2 := Classical.choose_spec (Finset.card_eq_one.mp (F.edge_card e₂ he₂))
            rw [h1, h2, hEq]
          · intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
            rcases Finset.card_eq_one.mp (F.edge_card e he) with ⟨w, rfl⟩
            have hvw : v = w := Finset.mem_singleton.mp hve
            subst hvw
            have hspec := Classical.choose_spec (Finset.card_eq_one.mp (F.edge_card {v} he))
            exact ⟨{v}, he, Finset.singleton_injective hspec.symm⟩
        exact hbij.symm
      let goodVerts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ {i} ∈ G.edges
      have hcard_good : #goodVerts = #G.edges := by
        refine Finset.card_bij (fun i _ ↦ ({i} : Finset (Fin n)))
          (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Finset.singleton_injective h) ?_
        intro e he
        rcases Finset.card_eq_one.mp (G.edge_card e he) with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      have hhom_count : F.homCount G = #G.edges ^ #F.edges * n ^ (Fintype.card V - #F.edges) := by
        rw [homCount_def]
        let splitF : (V → Fin n) ≃
            (actVerts → Fin n) × ((Finset.univ \ actVerts : Finset V) → Fin n) :=
          { toFun := fun f ↦ (fun u ↦ f u.val, fun u ↦ f u.val)
            invFun := fun p v ↦
              if hv : v ∈ actVerts then p.1 ⟨v, hv⟩
              else p.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
            left_inv := fun f ↦ by funext v; by_cases hv : v ∈ actVerts <;> simp [hv]
            right_inv := fun p ↦ Prod.ext
              (funext fun u ↦ by simp [u.property])
              (funext fun u ↦ by
                have hnot : u.val ∉ actVerts := (Finset.mem_sdiff.mp u.property).2
                simp [hnot]) }
        have hbij_cnt : #{f : V → Fin n | F.IsHom G f} =
            #((Finset.univ.filter fun g : actVerts → Fin n ↦ ∀ u, g u ∈ goodVerts) ×ˢ
              (Finset.univ : Finset ((Finset.univ \ actVerts : Finset V) → Fin n))) := by
          refine Finset.card_bij (fun f _ ↦ splitF f) ?_ (fun _ _ _ _ h ↦ splitF.injective h) ?_
          · intro f hf
            have hh := (hhom_iff f).mp (Finset.mem_filter.mp hf).2
            simp only [splitF, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_filter,
              Finset.mem_univ, true_and, goodVerts]
            exact ⟨fun u ↦ hh u.val u.property, trivial⟩
          · rintro ⟨g, h⟩ hgh
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
              goodVerts] at hgh
            refine ⟨splitF.symm (g, h), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hhom_iff _).mpr fun v hv ↦ ?_⟩, splitF.apply_symm_apply _⟩
            simpa [splitF, hv] using hgh.1 ⟨v, hv⟩
        rw [hbij_cnt, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_act]
        have hact_box : #(Finset.univ.filter fun g : actVerts → Fin n ↦ ∀ u, g u ∈ goodVerts) =
            #goodVerts ^ #F.edges := by
          have hbox : (Finset.univ.filter fun g : actVerts → Fin n ↦ ∀ u, g u ∈ goodVerts) =
              Fintype.piFinset fun _ : actVerts ↦ goodVerts := by
            ext g; simp
          rw [hbox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            hcard_act]
        rw [hact_box, hcard_good]
      rw [homDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast,
        Fintype.card_fin, hhom_count, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have hcard_le : #F.edges ≤ Fintype.card V := by
        rw [← hcard_act]
        exact Finset.card_le_univ actVerts
      have hpow_split : (n : ℝ) ^ Fintype.card V =
          (n : ℝ) ^ #F.edges * (n : ℝ) ^ (Fintype.card V - #F.edges) := by
        rw [← pow_add, Nat.add_sub_of_le hcard_le]
      rw [hpow_split, div_pow]
      have hne1 : (n : ℝ) ^ #F.edges ≠ 0 := pow_ne_zero _ hnpos.ne'
      have hne2 : (n : ℝ) ^ (Fintype.card V - #F.edges) ≠ 0 := pow_ne_zero _ hnpos.ne'
      field_simp [hne1, hne2]
    · have hk0 : k = 0 := by omega
      subst hk0
      have hc1 : (#G.edges : ℝ) ≤ 1 := by
        have h1 := G.card_edges_le
        rw [Fintype.card_fin, Nat.choose_zero_right] at h1
        exact_mod_cast h1
      have hG_eq : toHypergraphon G =
          Hypergraphon.const 0 (#G.edges : ℝ) (Nat.cast_nonneg _) hc1 := by
        dsimp only [toHypergraphon]
        simp
      rw [hG_eq, Hypergraphon.homDensity_def]
      have hprod_const : ∀ x : BoundedSubIdx V 0 → ℝ,
          (∏ e ∈ F.edges.attach,
            (Hypergraphon.const 0 (#G.edges : ℝ) (Nat.cast_nonneg _) hc1).edgeEval e.val
              (F.edge_card e.val e.property) x) =
          (#G.edges : ℝ) ^ #F.edges := fun x ↦ by
        simp [Hypergraphon.edgeEval]
      simp_rw [hprod_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_smul]
      by_cases hFemp : F.edges = ∅
      · rw [homDensity_def, homCount_def, hFemp, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_natCast, Fintype.card_fin]
        have hall : #{f : V → Fin n | F.IsHom G f} = n ^ Fintype.card V := by
          simp [isHom_iff, hFemp]
        rw [hall, Nat.cast_pow, div_self (pow_ne_zero _ hnpos.ne')]
        simp
      · have hFne : F.edges.Nonempty := Finset.ne_empty_iff_nonempty.mp hFemp
        have hF_edges : F.edges = {∅} := by
          ext e
          refine ⟨fun he ↦ Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (F.edge_card e he)),
            fun he ↦ ?_⟩
          rw [Finset.mem_singleton.mp he]
          rcases hFne with ⟨e₀, he₀⟩
          have he₀_emp : e₀ = ∅ := Finset.card_eq_zero.mp (F.edge_card e₀ he₀)
          rwa [← he₀_emp]
        have hhom_iff : ∀ f : V → Fin n, F.IsHom G f ↔ ∅ ∈ G.edges := fun f ↦ by
          rw [isHom_iff, hF_edges]
          simp
        rw [homDensity_def, homCount_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_natCast, Fintype.card_fin, hF_edges, Finset.card_singleton, pow_one]
        by_cases hGemp : ∅ ∈ G.edges
        · have hG_edges : G.edges = {∅} := by
            ext e
            exact ⟨fun he ↦ Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (G.edge_card e he)),
              fun he ↦ (Finset.mem_singleton.mp he) ▸ hGemp⟩
          have hall : #{f : V → Fin n | F.IsHom G f} = n ^ Fintype.card V := by
            simp [hhom_iff, hGemp]
          rw [hall, hG_edges, Finset.card_singleton, Nat.cast_pow, Nat.cast_one,
            div_self (pow_ne_zero _ hnpos.ne')]
        · have hG_edges : G.edges = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            intro he
            exact hGemp ((Finset.card_eq_zero.mp (G.edge_card e he)) ▸ he)
          have hnone : #{f : V → Fin n | F.IsHom G f} = 0 := by
            simp [hhom_iff, hGemp]
          rw [hnone, hG_edges, Finset.card_empty, Nat.cast_zero, zero_div]

end StepHypergraphon

end UniformHypergraphon
