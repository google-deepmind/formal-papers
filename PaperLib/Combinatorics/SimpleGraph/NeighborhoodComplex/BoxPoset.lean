module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrderComplexHomotopy
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodComplex.Basic
public import PaperLib.Topology.BorsukUlam.AntipodalSphere
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import PaperLib.Topology.BorsukUlam.ConnectedEquivariantMap
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# The Complete-Bipartite Box Poset of a Simple Graph

For any simple graph `X : SimpleGraph V` on an arbitrary vertex type `V : Type u` (possibly
infinite, possibly with isolated vertices or no edges), this module constructs:

1. the poset `SimpleGraph.CompleteBipartitePair X` of pairs `(A, B)` of nonempty finite vertex
   subsets such that every vertex in `A` is adjacent to every vertex in `B`, ordered by
   `(A₁, B₁) ≤ (A₂, B₂) ↔ A₁ ⊆ A₂ ∧ B₂ ⊆ B₁` and equipped with the order-reversing swap involution
   (`Multiplicative (ZMod 2)`-action);
2. the geometric realization `X.BoxPosetRealization` of the order complex of
   `CompleteBipartitePair X`, equipped with its canonical weak topology and continuous
   `Multiplicative (ZMod 2)`-action;
3. for every proper `(k + 2)`-coloring `C : X.Coloring (Fin (k + 2))`, a continuous
   `Multiplicative (ZMod 2)`-equivariant map
   `SimpleGraph.boxPosetRealizationEquivariantMapOfColoring C` from `X.BoxPosetRealization` to
   `AntipodalSphere (k + 1)`;
4. the sphere-nullhomotopy transfer theorem
   `SimpleGraph.boxPosetRealization_sphereMap_nullhomotopic`, showing that whenever
   `X.NeighborhoodRealization` is `k`-connected, every continuous map
   `AntipodalSphere (m + 1) → X.BoxPosetRealization` with `m ≤ k` is nullhomotopic (proved via
   compact-support factorization into a finite common-neighbor subposet and Quillen's monotone
   homotopy lemma);
5. positive and negative witnesses on `completeGraph (Fin 2)` and `⊥ : SimpleGraph V`.

All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.CompleteBipartitePair`: poset of nonempty complete bipartite pairs in `X`.
* `SimpleGraph.CompleteBipartitePair.swap`: order-reversing swap involution `(A, B) ↦ (B, A)`.
* `SimpleGraph.BoxPosetRealization`: geometric realization of the order complex of
  `CompleteBipartitePair X`.
* `SimpleGraph.boxPosetRealizationEquivariantMapOfColoring`: continuous `ℤ/2`-equivariant map
  `X.BoxPosetRealization →_{ℤ/2} AntipodalSphere (k + 1)` induced by a proper `(k + 2)`-coloring.
* `SimpleGraph.boxPosetRealization_nonempty_of_neighborhoodRealization_nonempty`: nonemptiness
  transfer from `X.NeighborhoodRealization` to `X.BoxPosetRealization`.
* `SimpleGraph.boxPosetRealization_sphereMap_nullhomotopic`: nullhomotopy transfer for sphere maps
  of dimension `≤ k` when `X.NeighborhoodRealization` is `k`-connected.
* `SimpleGraph.nonempty_boxPosetRealization_completeGraph_two`: positive witness on `K_2`.
* `SimpleGraph.isEmpty_boxPosetRealization_bot`: negative witness on edgeless graphs.

## References

* Mike Krebs, Maya Sankar, *Abelian groups without 3-chromatic Cayley graphs*, arXiv:2410.11028
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike
open scoped ContinuousMap

universe u

namespace SimpleGraph

variable {V : Type u} (X : SimpleGraph V)

/-! ### 1. Complete bipartite pairs and `BoxPosetRealization` -/

/-- A **complete bipartite pair** in a simple graph `X` consists of two nonempty finite vertex sets
`fst` and `snd` such that every vertex in `fst` is adjacent in `X` to every vertex in `snd`. -/
@[ext]
structure CompleteBipartitePair (X : SimpleGraph V) : Type u where
  /-- Left vertex set of the complete bipartite pair. -/
  fst : Finset V
  /-- Right vertex set of the complete bipartite pair. -/
  snd : Finset V
  /-- The left vertex set is nonempty. -/
  fst_nonempty : fst.Nonempty
  /-- The right vertex set is nonempty. -/
  snd_nonempty : snd.Nonempty
  /-- Every vertex in `fst` is adjacent to every vertex in `snd`. -/
  adj : ∀ a ∈ fst, ∀ b ∈ snd, X.Adj a b

namespace CompleteBipartitePair

variable {X}

instance instPartialOrder : PartialOrder (CompleteBipartitePair X) where
  le p q := p.fst ⊆ q.fst ∧ q.snd ⊆ p.snd
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩
  le_antisymm _ _ hpq hqp :=
    CompleteBipartitePair.ext (Finset.Subset.antisymm hpq.1 hqp.1)
      (Finset.Subset.antisymm hqp.2 hpq.2)

/-- Characterization of the partial order on `CompleteBipartitePair X`: inclusion in `fst` and
reverse inclusion in `snd`. -/
@[simp, grind =]
theorem le_iff {p q : CompleteBipartitePair X} :
    p ≤ q ↔ p.fst ⊆ q.fst ∧ q.snd ⊆ p.snd :=
  Iff.rfl

/-- The order-reversing swap involution `(A, B) ↦ (B, A)` on `CompleteBipartitePair X`. -/
def swap (p : CompleteBipartitePair X) : CompleteBipartitePair X where
  fst := p.snd
  snd := p.fst
  fst_nonempty := p.snd_nonempty
  snd_nonempty := p.fst_nonempty
  adj := fun b hb a ha ↦ (p.adj a ha b hb).symm

@[simp, grind =]
theorem swap_fst (p : CompleteBipartitePair X) : p.swap.fst = p.snd := by
  cases p
  rfl

@[simp, grind =]
theorem swap_snd (p : CompleteBipartitePair X) : p.swap.snd = p.fst := by
  cases p
  rfl

@[simp, grind =]
theorem swap_swap (p : CompleteBipartitePair X) : p.swap.swap = p := by
  ext <;> simp

/-- `CompleteBipartitePair.swap` reverses the partial order on `CompleteBipartitePair X`. -/
theorem swap_antitone : Antitone (swap (X := X)) :=
  fun _ _ h ↦ ⟨h.2, h.1⟩

instance instMulActionZMod2 : MulAction (Multiplicative (ZMod 2)) (CompleteBipartitePair X) where
  smul g p := if g = 1 then p else p.swap
  one_smul p := by
    change (if (1 : Multiplicative (ZMod 2)) = 1 then p else p.swap) = p
    simp
  mul_smul g₁ g₂ p := by
    change (if g₁ * g₂ = 1 then p else p.swap) =
      if g₁ = 1 then (if g₂ = 1 then p else p.swap) else (if g₂ = 1 then p else p.swap).swap
    rcases eq_or_ne g₁ 1 with rfl | hg₁
    · simp
    · rcases eq_or_ne g₂ 1 with rfl | hg₂
      · simp [hg₁]
      · have h₁ : g₁ = Multiplicative.ofAdd (1 : ZMod 2) := eq_ofAdd_one_of_ne_one hg₁
        have h₂ : g₂ = Multiplicative.ofAdd (1 : ZMod 2) := eq_ofAdd_one_of_ne_one hg₂
        subst h₁ h₂
        have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
          decide
        simp [hmul, hg₁]

/-- Definitional formula for the `Multiplicative (ZMod 2)`-action on `CompleteBipartitePair X`. -/
theorem smul_def (g : Multiplicative (ZMod 2)) (p : CompleteBipartitePair X) :
    g • p = if g = 1 then p else p.swap := by
  cases p
  rfl

@[simp, grind =]
theorem gen_smul (p : CompleteBipartitePair X) :
    Multiplicative.ofAdd (1 : ZMod 2) • p = p.swap := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  rw [smul_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

end CompleteBipartitePair

/-- The geometric realization of the order complex of `CompleteBipartitePair X`. -/
@[expose]
def BoxPosetRealization (X : SimpleGraph V) : Type u :=
  AbstractSimplicialComplex.Realization
    (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))

instance instTopologicalSpaceBoxPosetRealization : TopologicalSpace X.BoxPosetRealization :=
  inferInstanceAs
    (TopologicalSpace
      (AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))))

private def boxPosetSmulMap (X : SimpleGraph V) [DecidableEq (CompleteBipartitePair X)]
    (g : Multiplicative (ZMod 2)) :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (CompleteBipartitePair X)).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (CompleteBipartitePair X)).toPreAbstractSimplicialComplex :=
  if g = 1 then
    PreAbstractSimplicialComplex.SimplicialMap.id _
  else
    PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone
      (CompleteBipartitePair.swap (X := X)) CompleteBipartitePair.swap_antitone

private theorem coe_boxPosetSmulMap (X : SimpleGraph V) [DecidableEq (CompleteBipartitePair X)]
    (g : Multiplicative (ZMod 2)) :
    ⇑(boxPosetSmulMap X g) = fun p : CompleteBipartitePair X ↦ g • p := by
  funext p
  dsimp only [boxPosetSmulMap]
  by_cases hg : g = 1
  · subst hg
    simp
  · simp [hg, CompleteBipartitePair.smul_def]

instance instMulActionBoxPosetRealization :
    MulAction (Multiplicative (ZMod 2)) X.BoxPosetRealization where
  smul g x := by
    classical
    exact (if g = 1 then
      PreAbstractSimplicialComplex.SimplicialMap.id
        (TauCeti.AbstractSimplicialComplex.orderComplex
          (CompleteBipartitePair X)).toPreAbstractSimplicialComplex
    else
      PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone
        (CompleteBipartitePair.swap (X := X)) CompleteBipartitePair.swap_antitone).realizationMap x
  one_smul x := by
    classical
    let y : AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)) := x
    apply Subtype.ext
    change ((boxPosetSmulMap X 1).realizationMap y).val = y.val
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_boxPosetSmulMap]
    have hfun : (fun p : CompleteBipartitePair X ↦ (1 : Multiplicative (ZMod 2)) • p) = id :=
      funext fun p ↦ one_smul _ p
    rw [hfun, Finsupp.mapDomain_id]
  mul_smul g₁ g₂ x := by
    classical
    let y : AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)) := x
    apply Subtype.ext
    change ((boxPosetSmulMap X (g₁ * g₂)).realizationMap y).val =
      ((boxPosetSmulMap X g₁).realizationMap ((boxPosetSmulMap X g₂).realizationMap y)).val
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_boxPosetSmulMap, coe_boxPosetSmulMap, coe_boxPosetSmulMap, ← Finsupp.mapDomain_comp]
    congr 1
    funext p
    exact mul_smul g₁ g₂ p

instance instContinuousConstSMulBoxPosetRealization :
    ContinuousConstSMul (Multiplicative (ZMod 2)) X.BoxPosetRealization where
  continuous_const_smul g := by
    classical
    exact (if g = 1 then
      PreAbstractSimplicialComplex.SimplicialMap.id
        (TauCeti.AbstractSimplicialComplex.orderComplex
          (CompleteBipartitePair X)).toPreAbstractSimplicialComplex
    else
      PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone
        (CompleteBipartitePair.swap (X := X))
        CompleteBipartitePair.swap_antitone).realizationMap.continuous

private theorem boxPosetSmul_val (g : Multiplicative (ZMod 2)) (x : X.BoxPosetRealization) :
    (g • x : AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))).val =
      Finsupp.mapDomain (fun p ↦ g • p)
        (x : AbstractSimplicialComplex.Realization
          (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))).val := by
  classical
  let y : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)) := x
  change ((boxPosetSmulMap X g).realizationMap y).val = Finsupp.mapDomain (fun p ↦ g • p) y.val
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_boxPosetSmulMap]

/-! ### 2. Equivariant coloring map `X.BoxPosetRealization →_{ℤ/2} AntipodalSphere (k + 1)` -/

private theorem continuous_finset_sum' {α β M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset β) {f : β → α → M} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : M)))
  | insert a t hat ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a t, f b x) = fun x ↦ f a x + ∑ b ∈ t, f b x := by
      funext x
      exact Finset.sum_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma exists_min_of_mem_orderComplex {P : Type*} [Preorder P]
    {σ : Finset P} (hσ : σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex P) :
    ∃ p₀ ∈ σ, ∀ p ∈ σ, p₀ ≤ p := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ
  obtain ⟨hne, hchain⟩ := hσ
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ le_rfl⟩
  | cons a s ha hs ih =>
    have hchain_s : ∀ p ∈ s, ∀ q ∈ s, p ≤ q ∨ q ≤ p :=
      fun p hp q hq ↦ hchain p (Finset.mem_cons_of_mem hp) q (Finset.mem_cons_of_mem hq)
    obtain ⟨p₀, hp₀s, hmin⟩ := ih hchain_s
    rcases hchain a (Finset.mem_cons_self a s) p₀ (Finset.mem_cons_of_mem hp₀s) with hle | hle
    · refine ⟨a, Finset.mem_cons_self a s, fun p hp ↦ ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hps
      · exact le_rfl
      · exact hle.trans (hmin p hps)
    · refine ⟨p₀, Finset.mem_cons_of_mem hp₀s, fun p hp ↦ ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hps
      · exact hle
      · exact hmin p hps

private def colorVec {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (p : CompleteBipartitePair X) : EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 (fun i : Fin (k + 2) ↦
    (if i ∈ p.fst.image C then ((p.fst.image C).card : ℝ)⁻¹ else 0) -
      (if i ∈ p.snd.image C then ((p.snd.image C).card : ℝ)⁻¹ else 0))

private theorem colorVec_apply {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (p : CompleteBipartitePair X) (i : Fin (k + 2)) :
    colorVec X C p i =
      (if i ∈ p.fst.image C then ((p.fst.image C).card : ℝ)⁻¹ else 0) -
        (if i ∈ p.snd.image C then ((p.snd.image C).card : ℝ)⁻¹ else 0) :=
  rfl

private theorem colorVec_sum {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (p : CompleteBipartitePair X) :
    ∑ i : Fin (k + 2), colorVec X C p i = 0 := by
  have hA : ((p.fst.image C).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (p.fst_nonempty.image C).card_pos.ne'
  have hB : ((p.snd.image C).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (p.snd_nonempty.image C).card_pos.ne'
  simp only [colorVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hA, mul_inv_cancel₀ hB, sub_self]

private theorem colorVec_swap {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (p : CompleteBipartitePair X) :
    colorVec X C p.swap = -colorVec X C p := by
  ext i
  simp [colorVec_apply]

private theorem colorVec_smul {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (g : Multiplicative (ZMod 2)) (p : CompleteBipartitePair X) :
    colorVec X C (g • p) = zmod2Sign g • colorVec X C p := by
  by_cases hg : g = 1
  · subst hg
    simp [SignCharacter.zmod2Sign_one]
  · rw [CompleteBipartitePair.smul_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hg),
      SignCharacter.zmod2Sign_of_ne_one hg, neg_one_smul, colorVec_swap]

private def coloringAmbientMap {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  x.val.sum (fun p r ↦ r • colorVec X C p)

private theorem continuous_coloringAmbientMap {k : ℕ} (C : X.Coloring (Fin (k + 2))) :
    Continuous (coloringAmbientMap X C) := by
  let L := TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion (K := L)]
  intro σ
  have hfun : coloringAmbientMap X C ∘ AbstractSimplicialComplex.faceInclusion L σ =
      fun z : AbstractSimplicialComplex.StandardSimplex σ.val ↦
        ∑ p ∈ σ.val, (z.val p) • colorVec X C p := by
    funext z
    simp only [Function.comp_apply, coloringAmbientMap,
      AbstractSimplicialComplex.faceInclusion_val]
    exact Finsupp.sum_of_support_subset z.val
      (AbstractSimplicialComplex.StandardSimplex.support_subset z) _ (fun _ _ ↦ zero_smul _ _)
  rw [hfun]
  refine continuous_finset_sum' σ.val fun p _ ↦ ?_
  have hcoord : Continuous (fun z : AbstractSimplicialComplex.StandardSimplex σ.val ↦ z.val p) :=
    (continuous_apply p).comp continuous_induced_dom
  exact hcoord.smul continuous_const

private theorem coloringAmbientMap_smul {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (g : Multiplicative (ZMod 2)) (x : X.BoxPosetRealization) :
    coloringAmbientMap X C (g • x) = zmod2Sign g • coloringAmbientMap X C x := by
  let y : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)) := x
  have hval : (g • x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))).val =
      Finsupp.mapDomain (fun p ↦ g • p) y.val :=
    boxPosetSmul_val X g x
  dsimp only [coloringAmbientMap]
  change (g • x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))).val.sum
        (fun p r ↦ r • colorVec X C p) =
      zmod2Sign g • y.val.sum (fun p r ↦ r • colorVec X C p)
  rw [hval]
  rw [Finsupp.sum_mapDomain_index (h := fun p r ↦ r • colorVec X C p)
    (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]
  simp only [Finsupp.sum, colorVec_smul, smul_comm _ (zmod2Sign g), ← Finset.smul_sum]

private theorem coloringAmbientMap_apply {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)))
    (i : Fin (k + 2)) :
    coloringAmbientMap X C x i = ∑ p ∈ x.val.support, x.val p * colorVec X C p i := by
  simp only [coloringAmbientMap, Finsupp.sum]
  induction x.val.support using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp [Finset.sum_cons, ih]

private theorem coloringAmbientMap_sum {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))) :
    ∑ i : Fin (k + 2), coloringAmbientMap X C x i = 0 := by
  simp only [coloringAmbientMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Finset.mul_sum, colorVec_sum, mul_zero]

private theorem coloringAmbientMap_ne_zero {k : ℕ} (C : X.Coloring (Fin (k + 2)))
    (x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))) :
    coloringAmbientMap X C x ≠ 0 := by
  let L := TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)
  have hsup : x.val.support ∈ L := AbstractSimplicialComplex.support_mem L x
  obtain ⟨pmin, hpmin, hle⟩ := exists_min_of_mem_orderComplex hsup
  obtain ⟨a₀, ha₀⟩ := pmin.fst_nonempty
  set i₀ : Fin (k + 2) := C a₀
  have hpos : 0 < coloringAmbientMap X C x i₀ := by
    rw [coloringAmbientMap_apply]
    refine Finset.sum_pos (fun p hp ↦ ?_) ⟨pmin, hpmin⟩
    have hxp : 0 < x.val p := AbstractSimplicialComplex.Realization.pos_of_mem_support L x hp
    have ha_in : a₀ ∈ p.fst := (hle p hp).1 ha₀
    have hi_in : i₀ ∈ p.fst.image C := Finset.mem_image.mpr ⟨a₀, ha_in, rfl⟩
    have hi_not : i₀ ∉ p.snd.image C := by
      intro hmem
      obtain ⟨b, hb, hCb⟩ := Finset.mem_image.mp hmem
      exact C.valid (p.adj a₀ ha_in b hb) hCb.symm
    have hcv : 0 < colorVec X C p i₀ := by
      simp only [colorVec_apply, hi_in, hi_not, ↓reduceIte, sub_zero, inv_pos]
      exact Nat.cast_pos.mpr (p.fst_nonempty.image C).card_pos
    exact mul_pos hxp hcv
  intro hzero
  rw [hzero] at hpos
  simp at hpos

private def dropLastCoord {k : ℕ} (w : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (fun i : Fin (k + 1) ↦ w i.castSucc)

private theorem continuous_dropLastCoord {k : ℕ} :
    Continuous (dropLastCoord (k := k)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact PiLp.continuous_apply 2 _ i.castSucc

private theorem dropLastCoord_smul {k : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (k + 2))) :
    dropLastCoord (c • w) = c • dropLastCoord w := by
  ext i
  rfl

private theorem dropLastCoord_ne_zero {k : ℕ} {w : EuclideanSpace ℝ (Fin (k + 2))}
    (hsum : ∑ j : Fin (k + 2), w j = 0) (hne : w ≠ 0) :
    dropLastCoord w ≠ 0 := by
  intro hzero
  apply hne
  have hcast : ∀ i : Fin (k + 1), w i.castSucc = 0 := fun i ↦ by
    have := congrFun (congrArg WithLp.ofLp hzero) i
    simpa [dropLastCoord] using this
  have hlast : w (Fin.last (k + 1)) = 0 := by
    rw [Fin.sum_univ_castSucc] at hsum
    simpa [hcast] using hsum
  ext j
  refine Fin.lastCases ?_ ?_ j
  · exact hlast
  · exact hcast

/-- Every proper `(k + 2)`-coloring of `X` induces a continuous
`Multiplicative (ZMod 2)`-equivariant map from `X.BoxPosetRealization` to
`AntipodalSphere (k + 1)`. -/
def boxPosetRealizationEquivariantMapOfColoring {k : ℕ} (C : X.Coloring (Fin (k + 2))) :
    EquivariantMap (Multiplicative (ZMod 2)) X.BoxPosetRealization (AntipodalSphere (k + 1)) where
  toContinuousMap :=
    { toFun := fun x ↦
        ⟨‖dropLastCoord (coloringAmbientMap X C x)‖⁻¹ • dropLastCoord (coloringAmbientMap X C x),
          by
            have hne : dropLastCoord (coloringAmbientMap X C x) ≠ 0 :=
              dropLastCoord_ne_zero (coloringAmbientMap_sum X C x)
                (coloringAmbientMap_ne_zero X C x)
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
      continuous_toFun := by
        have hcomp : Continuous (fun x : X.BoxPosetRealization ↦
            dropLastCoord (coloringAmbientMap X C x)) :=
          continuous_dropLastCoord.comp (continuous_coloringAmbientMap X C)
        have hnorm : Continuous (fun x : X.BoxPosetRealization ↦
            ‖dropLastCoord (coloringAmbientMap X C x)‖⁻¹) :=
          hcomp.norm.inv₀ fun x ↦
            norm_ne_zero_iff.mpr (dropLastCoord_ne_zero (coloringAmbientMap_sum X C x)
              (coloringAmbientMap_ne_zero X C x))
        exact Continuous.subtype_mk (hnorm.smul hcomp) _ }
  map_smul' g x := by
    apply Subtype.ext
    rw [AntipodalSphere.val_smul]
    change ‖dropLastCoord (coloringAmbientMap X C (g • x))‖⁻¹ •
        dropLastCoord (coloringAmbientMap X C (g • x)) =
      zmod2Sign g •
        (‖dropLastCoord (coloringAmbientMap X C x)‖⁻¹ • dropLastCoord (coloringAmbientMap X C x))
    rw [coloringAmbientMap_smul, dropLastCoord_smul, norm_smul, Real.norm_eq_abs, abs_zmod2Sign,
      one_mul, smul_comm]

/-! ### 3. Sphere-nullhomotopy transfer to `X.BoxPosetRealization` -/

section NullhomotopyTransfer

private def orderComplexRestrictHomeomorph {Q : Type u} [PartialOrder Q] (s : Set Q) :
    AbstractSimplicialComplex.Realization (TauCeti.AbstractSimplicialComplex.orderComplex ↥s) ≃ₜ
      { x : AbstractSimplicialComplex.Realization
          (TauCeti.AbstractSimplicialComplex.orderComplex Q) //
        (x.val.support : Set Q) ⊆ s } := by
  classical
  let K := TauCeti.AbstractSimplicialComplex.orderComplex Q
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex ↥s).toPreAbstractSimplicialComplex
      (K.restrict s).toPreAbstractSimplicialComplex :=
    { toFun := id
      map_face' := by
        intro σ hσ
        rw [Finset.image_id]
        change σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex ↥s at hσ
        change σ ∈ K.restrict s
        rw [AbstractSimplicialComplex.mem_restrict_iff]
        rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
        refine ⟨hσ.1.image Subtype.val, ?_⟩
        intro y₁ hy₁ y₂ hy₂
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
        exact hσ.2 x₁ hx₁ x₂ hx₂ }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (K.restrict s).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex ↥s).toPreAbstractSimplicialComplex :=
    { toFun := id
      map_face' := by
        intro σ hσ
        rw [Finset.image_id]
        change σ ∈ K.restrict s at hσ
        change σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex ↥s
        rw [AbstractSimplicialComplex.mem_restrict_iff,
          TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ
        rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
        refine ⟨Finset.image_nonempty.mp hσ.1, ?_⟩
        intro x₁ hx₁ x₂ hx₂
        exact hσ.2 x₁.val (Finset.mem_image_of_mem _ hx₁) x₂.val (Finset.mem_image_of_mem _ hx₂) }
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun x ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      rfl
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun x ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      rfl
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph f g hgf hfg).trans
    (K.restrictRealizationHomeomorph s)

private theorem orderComplexRestrictHomeomorph_val {Q : Type u} [PartialOrder Q] (s : Set Q)
    (x : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex ↥s)) :
    (orderComplexRestrictHomeomorph s x).val =
      (by
        classical
        exact (TauCeti.AbstractSimplicialComplex.orderComplexMap
          (⟨Subtype.val, fun _ _ h ↦ h⟩ : ↥s →o Q)).realizationMap x) := by
  classical
  apply Subtype.ext
  dsimp only [orderComplexRestrictHomeomorph, Homeomorph.trans_apply]
  rw [AbstractSimplicialComplex.restrictRealizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    AbstractSimplicialComplex.coe_restrictInclusion,
    TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
  change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain id x.val) =
    Finsupp.mapDomain Subtype.val x.val
  rw [Finsupp.mapDomain_id]

private def barycentricToOrderComplexHomeomorph {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (Face K)) ≃ₜ
      AbstractSimplicialComplex.Realization K := by
  classical
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex (Face K)).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
    { toFun := id
      map_face' := by
        intro σ hσ
        rw [Finset.image_id]
        change σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex (Face K) at hσ
        change σ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex
        rwa [TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex] }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex (Face K)).toPreAbstractSimplicialComplex :=
    { toFun := id
      map_face' := by
        intro σ hσ
        rw [Finset.image_id]
        change σ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex at hσ
        change σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex (Face K)
        rwa [TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex] at hσ }
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun x ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      rfl
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun x ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      rfl
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph f g hgf hfg).trans
    K.barycentricSubdivisionRealizationHomeomorph

private theorem homotopic_comp_left {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (g : C(B, C)) {f₁ f₂ : C(A, B)} (h : ContinuousMap.Homotopic f₁ f₂) :
    ContinuousMap.Homotopic (g.comp f₁) (g.comp f₂) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toContinuousMap := g.comp H.toContinuousMap
    map_zero_left := fun a ↦ congrArg g (H.apply_zero a)
    map_one_left := fun a ↦ congrArg g (H.apply_one a) }⟩

private theorem homotopic_comp_right {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {g₁ g₂ : C(B, C)} (h : ContinuousMap.Homotopic g₁ g₂) (f : C(A, B)) :
    ContinuousMap.Homotopic (g₁.comp f) (g₂.comp f) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toContinuousMap := H.toContinuousMap.comp (ContinuousMap.prodMap (ContinuousMap.id _) f)
    map_zero_left := fun a ↦ H.apply_zero (f a)
    map_one_left := fun a ↦ H.apply_one (f a) }⟩

private theorem boxPosetRealization_sphereMap_nullhomotopic_of_exists_adj
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {k m : ℕ}
    (hconn : TopologicalSpace.IsNConnected k X.NeighborhoodRealization)
    (hm : m ≤ k)
    (f : C(AntipodalSphere (m + 1), X.BoxPosetRealization)) :
    ∃ y₀ : X.BoxPosetRealization,
      ContinuousMap.Homotopic f (ContinuousMap.const (AntipodalSphere (m + 1)) y₀) := by
  classical
  let K := X.neighborhoodComplex hdom
  let eN : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (Face K)) ≃ₜ X.NeighborhoodRealization :=
    (barycentricToOrderComplexHomeomorph K).trans (X.neighborhoodRealizationHomeomorph hdom).symm
  let eNMap : C(AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (Face K)), X.NeighborhoodRealization) :=
    ⟨eN, eN.continuous⟩
  let eNSymmMap : C(X.NeighborhoodRealization, AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (Face K))) :=
    ⟨eN.symm, eN.symm.continuous⟩
  let fstHom : CompleteBipartitePair X →o Face K :=
    { toFun := fun p ↦
        ⟨p.fst, (X.mem_neighborhoodComplex_iff hdom).mpr
          ⟨p.fst_nonempty, by
            obtain ⟨b, hb⟩ := p.snd_nonempty
            exact ⟨b, fun a ha ↦ (p.adj a ha b hb).symm⟩⟩⟩
      monotone' := fun _ _ hpq ↦ hpq.1 }
  let fstMap : C(AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)),
      AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (Face K))) :=
    (TauCeti.AbstractSimplicialComplex.orderComplexMap fstHom).realizationMap
  let f' : C(AntipodalSphere (m + 1), AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))) := f
  obtain ⟨yN, ⟨HN⟩⟩ :=
    PaperLib.TopologicalSpace.IsNConnected.sphereMap_nullhomotopic hconn hm
      (eNMap.comp (fstMap.comp f'))
  let Hsd : C(unitInterval × AntipodalSphere (m + 1),
      AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex (Face K))) :=
    eNSymmMap.comp HN.toContinuousMap
  have hHsd0 : ∀ z : AntipodalSphere (m + 1), Hsd (0, z) = fstMap (f' z) := fun z ↦ by
    change eN.symm (HN (0, z)) = fstMap (f' z)
    rw [HN.apply_zero z]
    exact eN.symm_apply_apply (fstMap (f' z))
  have hHsd1 : ∀ z : AntipodalSphere (m + 1), Hsd (1, z) = eN.symm yN := fun z ↦ by
    change eN.symm (HN (1, z)) = eN.symm yN
    rw [HN.apply_one z]
    rfl
  obtain ⟨P₀, hP₀⟩ := AbstractSimplicialComplex.exists_finset_support_subset_of_isCompact
    (K := TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X))
    (isCompact_range f'.continuous)
  obtain ⟨F₀, hF₀⟩ := AbstractSimplicialComplex.exists_finset_support_subset_of_isCompact
    (K := TauCeti.AbstractSimplicialComplex.orderComplex (Face K))
    (isCompact_range Hsd.continuous)
  let chooseNbr : Face K → V := fun σ ↦
    Classical.choose ((X.mem_neighborhoodComplex_iff hdom).mp σ.property).2
  have hchooseNbr : ∀ (σ : Face K) (a : V), a ∈ σ.val → X.Adj a (chooseNbr σ) := fun σ a ha ↦
    (Classical.choose_spec ((X.mem_neighborhoodComplex_iff hdom).mp σ.property).2 a ha).symm
  let W : Finset V := P₀.biUnion (fun p ↦ p.snd) ∪ F₀.image chooseNbr
  let SP : Set (CompleteBipartitePair X) := { p | p.snd ⊆ W }
  let SF : Set (Face K) := { σ | ∃ b ∈ W, ∀ a ∈ σ.val, X.Adj a b }
  let eSP := orderComplexRestrictHomeomorph SP
  let eSF := orderComplexRestrictHomeomorph SF
  have hf_sub : ∀ z : AntipodalSphere (m + 1),
      ((f' z).val.support : Set (CompleteBipartitePair X)) ⊆ SP := fun z p hp ↦ by
    have hp0 : p ∈ P₀ := hP₀ (f' z) ⟨z, rfl⟩ hp
    exact (Finset.subset_biUnion_of_mem (fun q : CompleteBipartitePair X ↦ q.snd) hp0).trans
      Finset.subset_union_left
  have hH_sub : ∀ t : unitInterval × AntipodalSphere (m + 1),
      ((Hsd t).val.support : Set (Face K)) ⊆ SF := fun t σ hσ ↦ by
    have hσ0 : σ ∈ F₀ := hF₀ (Hsd t) ⟨t, rfl⟩ hσ
    exact ⟨chooseNbr σ, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσ0),
      hchooseNbr σ⟩
  let fW : C(AntipodalSphere (m + 1),
      AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex ↥SP)) :=
    (⟨eSP.symm, eSP.symm.continuous⟩ : C(_, _)).comp
      ⟨fun z ↦ ⟨f' z, hf_sub z⟩, Continuous.subtype_mk f'.continuous _⟩
  let HW : C(unitInterval × AntipodalSphere (m + 1),
      AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex ↥SF)) :=
    (⟨eSF.symm, eSF.symm.continuous⟩ : C(_, _)).comp
      ⟨fun t ↦ ⟨Hsd t, hH_sub t⟩, Continuous.subtype_mk Hsd.continuous _⟩
  let ιP : ↥SP →o CompleteBipartitePair X := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let ιF : ↥SF →o Face K := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let fstW : ↥SP →o ↥SF :=
    { toFun := fun p ↦
        ⟨fstHom p.val, by
          obtain ⟨b, hb⟩ := p.val.snd_nonempty
          exact ⟨b, p.property hb, fun a ha ↦ p.val.adj a ha b hb⟩⟩
      monotone' := fun _ _ hpq ↦ hpq.1 }
  let gW : ↥SF →o ↥SP :=
    { toFun := fun σ ↦
        ⟨{ fst := σ.val.val
           snd := W.filter (fun b ↦ ∀ a ∈ σ.val.val, X.Adj a b)
           fst_nonempty := ((X.mem_neighborhoodComplex_iff hdom).mp σ.val.property).1
           snd_nonempty := by
             obtain ⟨b, hbW, hbadj⟩ := σ.property
             exact ⟨b, Finset.mem_filter.mpr ⟨hbW, hbadj⟩⟩
           adj := fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha },
          Finset.filter_subset _ _⟩
      monotone' := fun σ τ hστ ↦
        ⟨hστ, fun b hb ↦
          Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hb).1, fun a ha ↦ (Finset.mem_filter.mp hb).2 a (hστ ha)⟩⟩ }
  have hcomp_le : gW.comp fstW ≤ OrderHom.id := fun p ↦
    ⟨Finset.Subset.refl _, fun b hb ↦
      Finset.mem_filter.mpr ⟨p.property hb, fun a ha ↦ p.val.adj a ha b hb⟩⟩
  have hhom_id : ContinuousMap.Homotopic
      ((TauCeti.AbstractSimplicialComplex.orderComplexMap (gW.comp fstW)).realizationMap)
      (ContinuousMap.id _) := by
    have hid : (TauCeti.AbstractSimplicialComplex.orderComplexMap
        (OrderHom.id : ↥SP →o ↥SP)).realizationMap = ContinuousMap.id _ := by
      rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_id,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
    rw [← hid]
    exact PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le hcomp_le
  let ιPMap := (TauCeti.AbstractSimplicialComplex.orderComplexMap ιP).realizationMap
  let ιFMap := (TauCeti.AbstractSimplicialComplex.orderComplexMap ιF).realizationMap
  let fstWMap := (TauCeti.AbstractSimplicialComplex.orderComplexMap fstW).realizationMap
  let gWMap := (TauCeti.AbstractSimplicialComplex.orderComplexMap gW).realizationMap
  have hf_eq : f' = ιPMap.comp fW := by
    apply ContinuousMap.ext
    intro z
    change f' z = ιPMap (fW z)
    rw [← orderComplexRestrictHomeomorph_val SP (fW z)]
    have hval : (eSP (fW z)).val = f' z :=
      congrArg Subtype.val (eSP.apply_symm_apply ⟨f' z, hf_sub z⟩)
    rw [hval]
  have hHW0 : ∀ z : AntipodalSphere (m + 1), HW (0, z) = fstWMap (fW z) := fun z ↦ by
    apply eSF.injective
    apply Subtype.ext
    have h1 : (eSF (HW (0, z))).val = Hsd (0, z) :=
      congrArg Subtype.val (eSF.apply_symm_apply ⟨Hsd (0, z), hH_sub (0, z)⟩)
    rw [h1, hHsd0 z, orderComplexRestrictHomeomorph_val SF (fstWMap (fW z))]
    have hcomm : ιF.comp fstW = fstHom.comp ιP := OrderHom.ext _ _ rfl
    have hmap : ιFMap.comp fstWMap = fstMap.comp ιPMap := by
      dsimp only [ιFMap, fstWMap, fstMap, ιPMap]
      rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
        ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
        ← TauCeti.AbstractSimplicialComplex.orderComplexMap_comp,
        ← TauCeti.AbstractSimplicialComplex.orderComplexMap_comp, hcomm]
    have hcomp_z := congrFun (congrArg DFunLike.coe hmap) (fW z)
    dsimp only [ContinuousMap.comp_apply] at hcomp_z
    rw [hf_eq, ContinuousMap.comp_apply, ← hcomp_z]
    apply Subtype.ext
    simp only [ιFMap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
    rfl
  have hyN_sub : ((eN.symm yN).val.support : Set (Face K)) ⊆ SF := by
    obtain ⟨z₀⟩ : Nonempty (AntipodalSphere (m + 1)) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    simpa [hHsd1 z₀] using hH_sub (1, z₀)
  let y₀W : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex ↥SF) :=
    eSF.symm ⟨eN.symm yN, hyN_sub⟩
  have hHW1 : ∀ z : AntipodalSphere (m + 1), HW (1, z) = y₀W := fun z ↦ by
    apply eSF.injective
    apply Subtype.ext
    have h1 : (eSF (HW (1, z))).val = Hsd (1, z) :=
      congrArg Subtype.val (eSF.apply_symm_apply ⟨Hsd (1, z), hH_sub (1, z)⟩)
    have h2 : (eSF y₀W).val = eN.symm yN :=
      congrArg Subtype.val (eSF.apply_symm_apply ⟨eN.symm yN, hyN_sub⟩)
    rw [h1, h2, hHsd1 z]
  have h1 : ContinuousMap.Homotopic f' ((ιPMap.comp gWMap).comp (fstWMap.comp fW)) := by
    have hfg_eq : (ιPMap.comp gWMap).comp (fstWMap.comp fW) =
        ιPMap.comp (((TauCeti.AbstractSimplicialComplex.orderComplexMap
          (gW.comp fstW)).realizationMap).comp fW) := by
      apply ContinuousMap.ext
      intro z
      simp only [ContinuousMap.comp_apply, gWMap, fstWMap]
      rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_comp,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
      rfl
    rw [hfg_eq, hf_eq]
    have hstep : ContinuousMap.Homotopic ((ContinuousMap.id _).comp fW)
        (((TauCeti.AbstractSimplicialComplex.orderComplexMap (gW.comp fstW)).realizationMap).comp
          fW) :=
      homotopic_comp_right (ContinuousMap.Homotopic.symm hhom_id) fW
    exact homotopic_comp_left ιPMap hstep
  let H2 : ContinuousMap.Homotopy (fstWMap.comp fW)
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀W) :=
    { toContinuousMap := HW
      map_zero_left := hHW0
      map_one_left := hHW1 }
  have h2 : ContinuousMap.Homotopic ((ιPMap.comp gWMap).comp (fstWMap.comp fW))
      (ContinuousMap.const (AntipodalSphere (m + 1)) (ιPMap (gWMap y₀W))) := by
    have hconst : (ιPMap.comp gWMap).comp (ContinuousMap.const (AntipodalSphere (m + 1)) y₀W) =
        ContinuousMap.const (AntipodalSphere (m + 1)) (ιPMap (gWMap y₀W)) := by
      ext z; rfl
    rw [← hconst]
    exact homotopic_comp_left (ιPMap.comp gWMap) ⟨H2⟩
  exact ⟨ιPMap (gWMap y₀W), h1.trans h2⟩

private def completeBipartitePairInduceOrderIso :
    CompleteBipartitePair X ≃o
      CompleteBipartitePair (X.induce { v : V | ∃ u : V, X.Adj u v }) := by
  classical
  let S : Set V := { v : V | ∃ u : V, X.Adj u v }
  let X₀ : SimpleGraph S := X.induce S
  let toFun : CompleteBipartitePair X → CompleteBipartitePair X₀ := fun p ↦
    { fst := p.fst.subtype (· ∈ S)
      snd := p.snd.subtype (· ∈ S)
      fst_nonempty := by
        obtain ⟨a, ha⟩ := p.fst_nonempty
        obtain ⟨b, hb⟩ := p.snd_nonempty
        exact ⟨⟨a, b, (p.adj a ha b hb).symm⟩, Finset.mem_subtype.mpr ha⟩
      snd_nonempty := by
        obtain ⟨a, ha⟩ := p.fst_nonempty
        obtain ⟨b, hb⟩ := p.snd_nonempty
        exact ⟨⟨b, a, p.adj a ha b hb⟩, Finset.mem_subtype.mpr hb⟩
      adj := fun a ha b hb ↦ p.adj a.val (Finset.mem_subtype.mp ha) b.val
          (Finset.mem_subtype.mp hb) }
  let invFun : CompleteBipartitePair X₀ → CompleteBipartitePair X := fun q ↦
    { fst := q.fst.map (Function.Embedding.subtype _)
      snd := q.snd.map (Function.Embedding.subtype _)
      fst_nonempty := q.fst_nonempty.map
      snd_nonempty := q.snd_nonempty.map
      adj := fun a ha b hb ↦ by
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        exact q.adj a' ha' b' hb' }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        ext v
        · simp only [invFun, toFun, Finset.mem_map, Finset.mem_subtype,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
          · intro hv
            obtain ⟨b, hb⟩ := p.snd_nonempty
            exact ⟨⟨v, b, (p.adj v hv b hb).symm⟩, hv, rfl⟩
        · simp only [invFun, toFun, Finset.mem_map, Finset.mem_subtype,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
          · intro hv
            obtain ⟨a, ha⟩ := p.fst_nonempty
            exact ⟨⟨v, a, p.adj a ha v hv⟩, hv, rfl⟩
      right_inv := fun q ↦ by
        ext v
        · simp [invFun, toFun]
        · simp [invFun, toFun]
      map_rel_iff' := by
        intro p q
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
          · obtain ⟨b, hb⟩ := p.snd_nonempty
            have hmem : (⟨a, b, (p.adj a ha b hb).symm⟩ : S) ∈ (toFun p).fst :=
              Finset.mem_subtype.mpr ha
            exact Finset.mem_subtype.mp (h1 hmem)
          · obtain ⟨a, ha⟩ := q.fst_nonempty
            have hmem : (⟨b, a, q.adj a ha b hb⟩ : S) ∈ (toFun q).snd :=
              Finset.mem_subtype.mpr hb
            exact Finset.mem_subtype.mp (h2 hmem)
        · rintro ⟨h1, h2⟩
          exact ⟨fun a ha ↦ Finset.mem_subtype.mpr (h1 (Finset.mem_subtype.mp ha)),
            fun b hb ↦ Finset.mem_subtype.mpr (h2 (Finset.mem_subtype.mp hb))⟩ }

private def boxPosetRealizationInduceHomeomorph :
    X.BoxPosetRealization ≃ₜ
      (X.induce { v : V | ∃ u : V, X.Adj u v }).BoxPosetRealization := by
  classical
  let e := completeBipartitePairInduceOrderIso X
  let f : CompleteBipartitePair X →o
      CompleteBipartitePair (X.induce { v : V | ∃ u : V, X.Adj u v }) :=
    ⟨e, e.monotone⟩
  let g : CompleteBipartitePair (X.induce { v : V | ∃ u : V, X.Adj u v }) →o
      CompleteBipartitePair X :=
    ⟨e.symm, e.symm.monotone⟩
  refine PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
    (TauCeti.AbstractSimplicialComplex.orderComplexMap g) ?_ ?_
  · rw [← TauCeti.AbstractSimplicialComplex.orderComplexMap_comp]
    have hcomp : g.comp f = OrderHom.id := OrderHom.ext _ _ (funext fun p ↦ e.left_inv p)
    rw [hcomp, TauCeti.AbstractSimplicialComplex.orderComplexMap_id]
  · rw [← TauCeti.AbstractSimplicialComplex.orderComplexMap_comp]
    have hcomp : f.comp g = OrderHom.id := OrderHom.ext _ _ (funext fun q ↦ e.right_inv q)
    rw [hcomp, TauCeti.AbstractSimplicialComplex.orderComplexMap_id]

private def neighborhoodRealizationInduceHomeomorph :
    (X.induce { v : V | ∃ u : V, X.Adj u v }).NeighborhoodRealization ≃ₜ
      X.NeighborhoodRealization := by
  classical
  let S : Set V := { v : V | ∃ u : V, X.Adj u v }
  let X₀ : SimpleGraph S := X.induce S
  let f : S ↪ V := Function.Embedding.subtype _
  have hmap : X₀.neighborhoodPrecomplex.map f = X.neighborhoodPrecomplex := by
    ext σ
    change σ ∈ X₀.neighborhoodPrecomplex.map f ↔ σ ∈ X.neighborhoodPrecomplex
    rw [PreAbstractSimplicialComplex.mem_map_iff, SimpleGraph.mem_neighborhoodPrecomplex_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rw [SimpleGraph.mem_neighborhoodPrecomplex_iff] at hτ
      obtain ⟨hτne, u, hu⟩ := hτ
      refine ⟨hτne.image f, u.val, fun w hw ↦ ?_⟩
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      exact hu w' hw'
    · rintro ⟨hσne, u, hu⟩
      obtain ⟨w₀, hw₀⟩ := hσne
      have huS : u ∈ S := ⟨w₀, (hu w₀ hw₀).symm⟩
      let τ : Finset S := σ.subtype (· ∈ S)
      have hτ_img : τ.image f = σ := by
        ext v
        simp only [τ, f, Finset.mem_image, Finset.mem_subtype, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
        · intro hv; exact ⟨⟨v, u, hu v hv⟩, hv, rfl⟩
      refine ⟨τ, (SimpleGraph.mem_neighborhoodPrecomplex_iff _).mpr ⟨?_, ⟨u, huS⟩,
        fun w hw ↦ hu w.val (Finset.mem_subtype.mp hw)⟩, hτ_img⟩
      exact ⟨⟨w₀, u, hu w₀ hw₀⟩, Finset.mem_subtype.mpr hw₀⟩
  have hset :
      { y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex V) |
          y.val.support ∈ X₀.neighborhoodPrecomplex.map f } =
      { y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex V) |
          y.val.support ∈ X.neighborhoodPrecomplex } := by
    rw [hmap]
  exact (X₀.neighborhoodPrecomplex.relabelingHomeomorph f
    (PreAbstractSimplicialComplex.le_top _)
    (PreAbstractSimplicialComplex.le_top _)).trans
    (Homeomorph.setCongr hset)

/-- If `X.NeighborhoodRealization` is nonempty, then `X.BoxPosetRealization` is nonempty. -/
theorem boxPosetRealization_nonempty_of_neighborhoodRealization_nonempty
    (hne : Nonempty X.NeighborhoodRealization) :
    Nonempty X.BoxPosetRealization := by
  obtain ⟨y⟩ := hne
  obtain ⟨hsupp_ne, u, hu⟩ := (X.mem_neighborhoodPrecomplex_iff).mp y.property
  let p : CompleteBipartitePair X :=
    { fst := y.val.val.support
      snd := {u}
      fst_nonempty := hsupp_ne
      snd_nonempty := Finset.singleton_nonempty u
      adj := fun a ha b hb ↦ (Finset.mem_singleton.mp hb ▸ hu a ha).symm }
  exact ⟨AbstractSimplicialComplex.vertex
    (TauCeti.AbstractSimplicialComplex.orderComplex (CompleteBipartitePair X)) p⟩

/-- If `X.NeighborhoodRealization` is `k`-connected, then for every `m ≤ k` every continuous map
`AntipodalSphere (m + 1) → X.BoxPosetRealization` is nullhomotopic (for arbitrary `X`, possibly
infinite and possibly having isolated vertices). -/
theorem boxPosetRealization_sphereMap_nullhomotopic {k m : ℕ}
    (hconn : TopologicalSpace.IsNConnected k X.NeighborhoodRealization)
    (hm : m ≤ k)
    (f : C(AntipodalSphere (m + 1), X.BoxPosetRealization)) :
    ∃ y₀ : X.BoxPosetRealization,
      ContinuousMap.Homotopic f (ContinuousMap.const (AntipodalSphere (m + 1)) y₀) := by
  let S : Set V := { v : V | ∃ u : V, X.Adj u v }
  let X₀ : SimpleGraph S := X.induce S
  have hdom₀ : ∀ v : S, ∃ u : S, X₀.Adj u v := fun v ↦ by
    obtain ⟨u, huv⟩ := v.property
    exact ⟨⟨u, v.val, huv.symm⟩, huv⟩
  have hconn₀ : TopologicalSpace.IsNConnected k X₀.NeighborhoodRealization :=
    (neighborhoodRealizationInduceHomeomorph X).isNConnected_space_iff.mpr hconn
  let eB := boxPosetRealizationInduceHomeomorph X
  let eBMap : C(X.BoxPosetRealization, X₀.BoxPosetRealization) := ⟨eB, eB.continuous⟩
  let eBSymmMap : C(X₀.BoxPosetRealization, X.BoxPosetRealization) :=
    ⟨eB.symm, eB.symm.continuous⟩
  obtain ⟨y₀, hhom⟩ :=
    boxPosetRealization_sphereMap_nullhomotopic_of_exists_adj X₀ hdom₀ hconn₀ hm (eBMap.comp f)
  refine ⟨eB.symm y₀, ?_⟩
  have hleft : eBSymmMap.comp (eBMap.comp f) = f := by
    ext z
    exact eB.symm_apply_apply (f z)
  have hright : eBSymmMap.comp (ContinuousMap.const (AntipodalSphere (m + 1)) y₀) =
      ContinuousMap.const (AntipodalSphere (m + 1)) (eB.symm y₀) := by
    ext z; rfl
  rw [← hleft, ← hright]
  exact homotopic_comp_left eBSymmMap hhom

end NullhomotopyTransfer

/-! ### 4. Positive and negative witnesses -/

/-- Positive witness: the box poset realization of `K_2` is nonempty. -/
theorem nonempty_boxPosetRealization_completeGraph_two :
    Nonempty (completeGraph (Fin 2)).BoxPosetRealization := by
  let p : CompleteBipartitePair (completeGraph (Fin 2)) :=
    { fst := {0}
      snd := {1}
      fst_nonempty := Finset.singleton_nonempty 0
      snd_nonempty := Finset.singleton_nonempty 1
      adj := fun a ha b hb ↦ by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        decide }
  exact ⟨AbstractSimplicialComplex.vertex
    (TauCeti.AbstractSimplicialComplex.orderComplex
      (CompleteBipartitePair (completeGraph (Fin 2)))) p⟩

/-- Negative witness: the box poset realization of the edgeless graph `⊥` on any vertex type `V` is
empty. -/
theorem isEmpty_boxPosetRealization_bot (V : Type u) :
    IsEmpty (⊥ : SimpleGraph V).BoxPosetRealization := by
  refine ⟨fun x ↦ ?_⟩
  let L := TauCeti.AbstractSimplicialComplex.orderComplex
    (CompleteBipartitePair (⊥ : SimpleGraph V))
  obtain ⟨p, _⟩ := (L.isRelLowerSet_faces (L.support_mem x)).1
  obtain ⟨a, ha⟩ := p.fst_nonempty
  obtain ⟨b, hb⟩ := p.snd_nonempty
  exact p.adj a ha b hb

end SimpleGraph
