module

public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import PaperLib.LinearAlgebra.Projectivization.FlagKneser
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Arcs, Multi-Arcs, Completeness, and the Universal Maximal-Arc Bound

This module develops the foundational definitions and general counting bounds for `(n, r)`-arcs
and `(n, r)`-multi-arcs in projective spaces `ℙ F V` over fields and division rings (primarily
`V = Fin k → F` over a finite field `F` of cardinality `q = Nat.card F`, corresponding to
`PG(k - 1, q)`):

1. **Point-set indicator multisets and projective hyperplanes**:
   `PaperLib.Projectivization.pointMultisetOfSet` (identifying `K : Set (ℙ F V)` with its
   `{0, 1}`-valued `TauCeti.PointMultiset F V`), `PaperLib.Projectivization.IsProjectiveHyperplane`,
   and subspace extension lemmas `exists_submodule_le_finrank_eq`,
   `exists_hyperplane_le_of_finrank_lt`, and `exists_submodule_finrank_eq_of_finset_card_le`.
2. **Projective `(n, r)`-arcs and `(n, r)`-multi-arcs**:
   `PaperLib.Projectivization.IsProjectiveArc`, `PaperLib.Projectivization.IsProjectiveMultiArc`,
   hyperplane classifications (`IsSecantHyperplane`, `IsTangentHyperplane`,
   `IsExternalHyperplane`), completeness (`IsCompleteProjectiveArc`), greedy extension to a
   complete arc (`exists_complete_superset_of_isProjectiveArc`), maximal arcs
   (`IsMaximalProjectiveArc`), and the extremal size function
   `PaperLib.Projectivization.maxProjectiveArcSize` (`m^s(k, q)`).
3. **Quotient-pencil inequality and universal maximal-arc bound**:
   every `(n, k + s - 1)`-(multi-)arc in `ℙ F (Fin k → F)` (`k ≥ 2`) satisfies
   `n ≤ (s + 1) * (q + 1) + k - 2`, whence
   `maxProjectiveArcSize F k s ≤ (s + 1) * (q + 1) + k - 2` and every maximal arc is complete.
4. **Concrete non-vacuity witness**:
   explicit maximal `(4, 2)`-arc (hyperoval) in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` witnessing
   `IsMaximalProjectiveArc`, `IsCompleteProjectiveArc`, and
   `maxProjectiveArcSize (ZMod 2) 3 0 = 4` under standard Lean axioms.

## Main definitions

* `PaperLib.Projectivization.pointMultisetOfSet`: canonical bridge between `Set (ℙ F V)` and
  `TauCeti.PointMultiset F V`.
* `PaperLib.Projectivization.IsProjectiveHyperplane`: codimension-`1` projective subspaces.
* `PaperLib.Projectivization.IsProjectiveArc`, `PaperLib.Projectivization.IsProjectiveMultiArc`,
  `PaperLib.Projectivization.IsSecantHyperplane`, `PaperLib.Projectivization.IsTangentHyperplane`,
  `PaperLib.Projectivization.IsExternalHyperplane`,
  `PaperLib.Projectivization.IsCompleteProjectiveArc`,
  `PaperLib.Projectivization.IsMaximalProjectiveArc`,
  `PaperLib.Projectivization.maxProjectiveArcSize`: projective arc definitions and `m^s(k, q)`.

## Main results

* `PaperLib.Projectivization.evalSubspace_pointMultisetOfSet`,
  `PaperLib.Projectivization.card_pointMultisetOfSet`,
  `PaperLib.Projectivization.eq_pointMultisetOfSet_iff_maxMult_le_one`: indicator-multiset API.
* `PaperLib.Projectivization.exists_submodule_le_finrank_eq`,
  `PaperLib.Projectivization.exists_hyperplane_le_of_finrank_lt`,
  `PaperLib.Projectivization.exists_submodule_finrank_eq_of_finset_card_le`: subspace dimension
  extension and hyperplane containment.
* `PaperLib.Projectivization.isCompleteProjectiveArc_iff_forall_exists_secant`,
  `PaperLib.Projectivization.exists_complete_superset_of_isProjectiveArc`: secant covering and
  greedy completion.
* `PaperLib.Projectivization.card_add_card_mul_evalSubspace_le_of_forall_hyperplane_le`,
  `PaperLib.Projectivization.card_le_maximal_arc_bound_of_isProjectiveMultiArc`,
  `PaperLib.Projectivization.card_le_maximal_arc_bound_of_isProjectiveArc`,
  `PaperLib.Projectivization.maxProjectiveArcSize_le`: quotient-pencil counting inequality and the
  universal maximal-arc bound `n ≤ (s + 1) * (q + 1) + k - 2`.
* `PaperLib.Projectivization.exists_complete_isProjectiveArc_zmod_two`,
  `PaperLib.Projectivization.maxProjectiveArcSize_zmod_two_three_zero`:
  concrete hyperoval witness in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`.

## References

* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* J. W. P. Hirschfeld and L. Storme, *The packing problem in statistics, coding theory and
  finite projective spaces*, J. Statist. Plann. Inference **72** (1998), 355–380,
  `doi:10.1016/s0378-3758(98)00043-3`.
* B. Segre, *Ovals in a Finite Projective Plane*, Canad. J. Math. **7** (1955), 414–416,
  `doi:10.4153/cjm-1955-045-x`.
* R. H. F. Denniston, *Some maximal arcs in finite projective planes*, J. Combin. Theory **6**
  (1969), 317–319, `doi:10.1016/s0021-9800(69)80095-5`.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

section PointMultisetOfSet

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Indicator `TauCeti.PointMultiset F V` of a subset `K : Set (ℙ F V)`. -/
noncomputable def pointMultisetOfSet (K : Set (ℙ F V)) : TauCeti.PointMultiset F V := by
  classical exact fun P ↦ if P ∈ K then 1 else 0

theorem pointMultisetOfSet_def (K : Set (ℙ F V)) :
    pointMultisetOfSet K = fun P ↦ @ite ℕ (P ∈ K) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =]
theorem pointMultisetOfSet_apply (K : Set (ℙ F V)) (P : ℙ F V) [Decidable (P ∈ K)] :
    pointMultisetOfSet K P = if P ∈ K then 1 else 0 := by
  classical rw [congrFun (pointMultisetOfSet_def K) P]; split_ifs <;> rfl

theorem pointMultisetOfSet_le_one (K : Set (ℙ F V)) (P : ℙ F V) :
    pointMultisetOfSet K P ≤ 1 := by
  classical rw [pointMultisetOfSet_apply]; split_ifs <;> omega

theorem pointMultisetOfSet_injective :
    Function.Injective (pointMultisetOfSet (F := F) (V := V)) := by
  classical
  intro K₁ K₂ h
  ext P
  have hP := congrFun h P
  simp only [pointMultisetOfSet_apply] at hP
  by_cases h1 : P ∈ K₁ <;> by_cases h2 : P ∈ K₂ <;> simp [h1, h2] at hP ⊢

section FiniteProjective

variable [Fintype (ℙ F V)]

@[simp, grind =]
theorem evalSubspace_pointMultisetOfSet (K : Set (ℙ F V)) (S : Submodule F V) :
    (pointMultisetOfSet K).evalSubspace S = (K ∩ (S.projectivization : Set (ℙ F V))).ncard := by
  classical
  rw [TauCeti.PointMultiset.evalSubspace_def]
  have hsum :
      (∑ P : ℙ F V, if P.submodule ≤ S then pointMultisetOfSet K P else 0) =
        (Finset.univ.filter fun P : ℙ F V ↦ P ∈ K ∧ P.submodule ≤ S).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [pointMultisetOfSet_apply]
    by_cases hPK : P ∈ K <;> by_cases hPS : P.submodule ≤ S <;> simp [hPK, hPS]
  rw [hsum, ← Set.ncard_coe_finset]
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
    SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le]

theorem card_pointMultisetOfSet (K : Set (ℙ F V)) :
    (pointMultisetOfSet K).card = K.ncard := by
  rw [TauCeti.PointMultiset.card_def, evalSubspace_pointMultisetOfSet,
    Submodule.projectivization.map_top, Subspace.coe_top, Set.inter_univ]

theorem maxMult_pointMultisetOfSet_le_one (K : Set (ℙ F V)) :
    (pointMultisetOfSet K).maxMult ≤ 1 :=
  TauCeti.PointMultiset.maxMult_le_iff.mpr (pointMultisetOfSet_le_one K)

/-- A `TauCeti.PointMultiset` equals `pointMultisetOfSet K` for some set `K` iff
`M.maxMult ≤ 1`. -/
theorem eq_pointMultisetOfSet_iff_maxMult_le_one (M : TauCeti.PointMultiset F V) :
    (∃ K : Set (ℙ F V), M = pointMultisetOfSet K) ↔ M.maxMult ≤ 1 := by
  constructor
  · rintro ⟨K, rfl⟩
    exact maxMult_pointMultisetOfSet_le_one K
  · intro hmax
    refine ⟨{P : ℙ F V | M P = 1}, ?_⟩
    classical
    ext P
    have hP : M P ≤ 1 := TauCeti.PointMultiset.maxMult_le_iff.mp hmax P
    rw [pointMultisetOfSet_apply]
    by_cases h1 : M P = 1
    · simp [h1]
    · have h0 : M P = 0 := by omega
      simp [h0]

end FiniteProjective

end PointMultisetOfSet

section Hyperplane

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A projective subspace `H` of `ℙ F V` is a *hyperplane* when its underlying `F`-submodule has
codimension `1`: `Module.finrank F H.submodule + 1 = Module.finrank F V`. -/
def IsProjectiveHyperplane (H : Projectivization.Subspace F V) : Prop :=
  Module.finrank F H.submodule + 1 = Module.finrank F V

theorem isProjectiveHyperplane_def (H : Projectivization.Subspace F V) :
    IsProjectiveHyperplane H = (Module.finrank F H.submodule + 1 = Module.finrank F V) := by rfl

@[simp, grind =]
theorem isProjectiveHyperplane_iff {H : Projectivization.Subspace F V} :
    IsProjectiveHyperplane H ↔ Module.finrank F H.submodule + 1 = Module.finrank F V := by rfl

theorem IsProjectiveHyperplane.finrank_submodule {H : Projectivization.Subspace F V}
    (hH : IsProjectiveHyperplane H) :
    Module.finrank F H.submodule + 1 = Module.finrank F V := by exact hH

/-- A hyperplane cannot be the whole space `⊤`. -/
theorem IsProjectiveHyperplane.lt_top {H : Projectivization.Subspace F V}
    (hH : IsProjectiveHyperplane H) :
    H < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  rw [isProjectiveHyperplane_iff, htop, Subspace.submodule.map_top, finrank_top] at hH
  omega

/-- Every submodule `U ≤ V` of dimension at most `d` (`d ≤ finrank F V`) in a finite-dimensional
vector space is contained in a submodule of exact dimension `d`. -/
theorem exists_submodule_le_finrank_eq [FiniteDimensional F V] {U : Submodule F V} {d : ℕ}
    (hUd : Module.finrank F U ≤ d) (hdV : d ≤ Module.finrank F V) :
    ∃ W : Submodule F V, U ≤ W ∧ Module.finrank F W = d := by
  obtain ⟨W₀, hUW₀⟩ := U.exists_isCompl
  have hsum : Module.finrank F U + Module.finrank F W₀ = Module.finrank F V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W₀
    rw [hUW₀.sup_eq_top, hUW₀.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := W₀)
    (n := d - Module.finrank F U) (by omega)
  let S₀ : Submodule F W₀ := Submodule.span F (Set.range v)
  let W₁ : Submodule F V := S₀.map W₀.subtype
  have hdisj : Disjoint U W₁ :=
    hUW₀.disjoint.mono_right (Submodule.map_subtype_le W₀ _)
  have hW₁_dim : Module.finrank F W₁ = d - Module.finrank F U := by
    dsimp only [W₁]
    rw [← (Submodule.equivMapOfInjective W₀.subtype W₀.subtype_injective S₀).finrank_eq]
    simpa [S₀, Fintype.card_fin] using finrank_span_eq_card hv
  refine ⟨U ⊔ W₁, le_sup_left, ?_⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W₁
  rw [hdisj.eq_bot, finrank_bot, add_zero, hW₁_dim] at hgrass
  omega

/-- Every projective subspace `L` with `Module.finrank F L.submodule < Module.finrank F V` is
contained in a hyperplane of `ℙ F V`. -/
theorem exists_hyperplane_le_of_finrank_lt [FiniteDimensional F V]
    {L : Projectivization.Subspace F V}
    (hL : Module.finrank F L.submodule < Module.finrank F V) :
    ∃ H : Projectivization.Subspace F V, L ≤ H ∧ IsProjectiveHyperplane H := by
  obtain ⟨W, hLW, hWdim⟩ :=
    exists_submodule_le_finrank_eq (U := L.submodule) (d := Module.finrank F V - 1)
      (by omega) (Nat.sub_le _ _)
  refine ⟨W.projectivization, ?_, ?_⟩
  · rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply]
    exact hLW
  · rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply]
    omega

private lemma finrank_sup_point_le [FiniteDimensional F V] (U : Submodule F V)
    (P : ℙ F V) : Module.finrank F ↥(U ⊔ P.submodule) ≤ Module.finrank F U + 1 := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U P.submodule
  rw [P.finrank_submodule] at hgrass
  omega

/-- Given `S : Finset (ℙ F V)` and `d : ℕ` with `S.card ≤ d` and `d ≤ Module.finrank F V`, there
exists a subspace `W` of dimension `d` containing `P.submodule` for every `P ∈ S`. -/
theorem exists_submodule_finrank_eq_of_finset_card_le [FiniteDimensional F V]
    (S : Finset (ℙ F V)) {d : ℕ} (hSd : S.card ≤ d) (hdV : d ≤ Module.finrank F V) :
    ∃ W : Submodule F V, (∀ P ∈ S, P.submodule ≤ W) ∧ Module.finrank F W = d := by
  classical
  have hdim_sup : ∀ T : Finset (ℙ F V),
      Module.finrank F ↥(T.sup Projectivization.submodule) ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sup_insert, sup_comm]
      exact (finrank_sup_point_le _ a).trans (by omega)
  obtain ⟨W, hUW, hWdim⟩ :=
    exists_submodule_le_finrank_eq (U := S.sup Projectivization.submodule)
      ((hdim_sup S).trans hSd) hdV
  exact ⟨W, fun P hP ↦ (Finset.le_sup hP : P.submodule ≤ S.sup _).trans hUW, hWdim⟩

end Hyperplane

section ArcDefinitions

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- An `(n, r)`-arc in `ℙ F V`: a set `K` of `n > r ≥ dim V - 1` points such that every
hyperplane meets `K` in at most `r` points and at least one hyperplane meets `K` in `r` points. -/
def IsProjectiveArc (K : Set (ℙ F V)) (n r : ℕ) : Prop :=
  Module.finrank F V - 1 ≤ r ∧ r < n ∧ K.ncard = n ∧
    (∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H → (K ∩ H).ncard ≤ r) ∧
    (∃ H : Projectivization.Subspace F V, IsProjectiveHyperplane H ∧ (K ∩ H).ncard = r)

theorem isProjectiveArc_def (K : Set (ℙ F V)) (n r : ℕ) :
    IsProjectiveArc K n r =
      (Module.finrank F V - 1 ≤ r ∧ r < n ∧ K.ncard = n ∧
        (∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H → (K ∩ H).ncard ≤ r) ∧
        (∃ H : Projectivization.Subspace F V, IsProjectiveHyperplane H ∧ (K ∩ H).ncard = r)) := by
          rfl

@[grind =]
theorem isProjectiveArc_iff {K : Set (ℙ F V)} {n r : ℕ} :
    IsProjectiveArc K n r ↔
      Module.finrank F V - 1 ≤ r ∧ r < n ∧ K.ncard = n ∧
        (∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H → (K ∩ H).ncard ≤ r) ∧
        (∃ H : Projectivization.Subspace F V, IsProjectiveHyperplane H ∧ (K ∩ H).ncard = r) := by
          rfl

/-- An `(n, r)`-multi-arc in `ℙ F V`: a point multiset `M` of total weight `n > r ≥ dim V - 1`
such that every hyperplane has weight at most `r` and some hyperplane has weight `r`. -/
def IsProjectiveMultiArc [Fintype (ℙ F V)] (M : TauCeti.PointMultiset F V) (n r : ℕ) : Prop :=
  Module.finrank F V - 1 ≤ r ∧ r < n ∧ M.card = n ∧
    (∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H →
      M.evalSubspace H.submodule ≤ r) ∧
    (∃ H : Projectivization.Subspace F V, IsProjectiveHyperplane H ∧ M.evalSubspace H.submodule = r)

theorem isProjectiveMultiArc_def [Fintype (ℙ F V)]
    (M : TauCeti.PointMultiset F V) (n r : ℕ) :
    IsProjectiveMultiArc M n r =
      (Module.finrank F V - 1 ≤ r ∧ r < n ∧ M.card = n ∧
        (∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H →
          M.evalSubspace H.submodule ≤ r) ∧
        (∃ H : Projectivization.Subspace F V, IsProjectiveHyperplane H ∧
          M.evalSubspace H.submodule = r)) := by rfl

@[grind =]
theorem isProjectiveMultiArc_iff [Fintype (ℙ F V)]
    {M : TauCeti.PointMultiset F V} {n r : ℕ} :
    IsProjectiveMultiArc M n r ↔
      Module.finrank F V - 1 ≤ r ∧ r < n ∧ M.card = n ∧
        (∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H →
          M.evalSubspace H.submodule ≤ r) ∧
        (∃ H : Projectivization.Subspace F V, IsProjectiveHyperplane H ∧
          M.evalSubspace H.submodule = r) := by rfl

/-- Converting a set `K` to `pointMultisetOfSet K` preserves `(n, r)`-arc structure. -/
theorem isProjectiveMultiArc_pointMultisetOfSet_iff [Fintype (ℙ F V)]
    {K : Set (ℙ F V)} {n r : ℕ} :
    IsProjectiveMultiArc (pointMultisetOfSet K) n r ↔ IsProjectiveArc K n r := by
  simp only [isProjectiveMultiArc_iff, isProjectiveArc_iff, card_pointMultisetOfSet,
    evalSubspace_pointMultisetOfSet, Subspace.submodule.symm_apply_apply]

/-- Every `(n, r)`-arc induces an `(n, r)`-multi-arc via `pointMultisetOfSet`. -/
theorem IsProjectiveArc.toIsProjectiveMultiArc [Fintype (ℙ F V)]
    {K : Set (ℙ F V)} {n r : ℕ} (hK : IsProjectiveArc K n r) :
    IsProjectiveMultiArc (pointMultisetOfSet K) n r :=
  isProjectiveMultiArc_pointMultisetOfSet_iff.mpr hK

/-- A hyperplane `H` is *secant* to a point set `K` of parameter `r` if `(K ∩ H).ncard = r`. -/
def IsSecantHyperplane (K : Set (ℙ F V)) (r : ℕ) (H : Projectivization.Subspace F V) : Prop :=
  IsProjectiveHyperplane H ∧ (K ∩ H).ncard = r

theorem isSecantHyperplane_def (K : Set (ℙ F V)) (r : ℕ) (H : Projectivization.Subspace F V) :
    IsSecantHyperplane K r H = (IsProjectiveHyperplane H ∧ (K ∩ H).ncard = r) := by rfl

@[grind =]
theorem isSecantHyperplane_iff {K : Set (ℙ F V)} {r : ℕ} {H : Projectivization.Subspace F V} :
    IsSecantHyperplane K r H ↔ IsProjectiveHyperplane H ∧ (K ∩ H).ncard = r := by rfl

/-- A hyperplane `H` is *tangent* to a point set `K` of parameter `r` if
`0 < (K ∩ H).ncard < r`. -/
def IsTangentHyperplane (K : Set (ℙ F V)) (r : ℕ) (H : Projectivization.Subspace F V) : Prop :=
  IsProjectiveHyperplane H ∧ 0 < (K ∩ H).ncard ∧ (K ∩ H).ncard < r

theorem isTangentHyperplane_def (K : Set (ℙ F V)) (r : ℕ) (H : Projectivization.Subspace F V) :
    IsTangentHyperplane K r H =
      (IsProjectiveHyperplane H ∧ 0 < (K ∩ H).ncard ∧ (K ∩ H).ncard < r) := by rfl

@[grind =]
theorem isTangentHyperplane_iff {K : Set (ℙ F V)} {r : ℕ} {H : Projectivization.Subspace F V} :
    IsTangentHyperplane K r H ↔
      IsProjectiveHyperplane H ∧ 0 < (K ∩ H).ncard ∧ (K ∩ H).ncard < r := by
  rfl

/-- A hyperplane `H` is *external* to a point set `K` if `(K ∩ H).ncard = 0`. -/
def IsExternalHyperplane (K : Set (ℙ F V)) (H : Projectivization.Subspace F V) : Prop :=
  IsProjectiveHyperplane H ∧ (K ∩ H).ncard = 0

theorem isExternalHyperplane_def (K : Set (ℙ F V)) (H : Projectivization.Subspace F V) :
    IsExternalHyperplane K H = (IsProjectiveHyperplane H ∧ (K ∩ H).ncard = 0) := by rfl

@[grind =]
theorem isExternalHyperplane_iff {K : Set (ℙ F V)} {H : Projectivization.Subspace F V} :
    IsExternalHyperplane K H ↔ IsProjectiveHyperplane H ∧ (K ∩ H).ncard = 0 := by rfl

/-- Trichotomy of hyperplanes relative to an `(n, r)`-arc `K`: every hyperplane is secant,
tangent, or external. -/
theorem isSecant_or_isTangent_or_isExternal_of_isProjectiveArc {K : Set (ℙ F V)} {n r : ℕ}
    (hK : IsProjectiveArc K n r) {H : Projectivization.Subspace F V} (hH : IsProjectiveHyperplane H)
      :
    IsSecantHyperplane K r H ∨ IsTangentHyperplane K r H ∨ IsExternalHyperplane K H := by
  have hle := hK.2.2.2.1 H hH
  by_cases h0 : (K ∩ H).ncard = 0
  · exact Or.inr (Or.inr ⟨hH, h0⟩)
  · by_cases hr : (K ∩ H).ncard = r
    · exact Or.inl ⟨hH, hr⟩
    · exact Or.inr (Or.inl ⟨hH, Nat.pos_of_ne_zero h0, lt_of_le_of_ne hle hr⟩)

/-- An `(n, r)`-arc `K` is *complete* if no additional point `P ∉ K` can be adjoined to form an
`(K.ncard + 1, r)`-arc. -/
def IsCompleteProjectiveArc (K : Set (ℙ F V)) (r : ℕ) : Prop :=
  ∀ P : ℙ F V, P ∉ K → ¬ IsProjectiveArc (insert P K) (K.ncard + 1) r

theorem isCompleteProjectiveArc_def (K : Set (ℙ F V)) (r : ℕ) :
    IsCompleteProjectiveArc K r =
      (∀ P : ℙ F V, P ∉ K → ¬ IsProjectiveArc (insert P K) (K.ncard + 1) r) := by rfl

@[grind =]
theorem isCompleteProjectiveArc_iff {K : Set (ℙ F V)} {r : ℕ} :
    IsCompleteProjectiveArc K r ↔
      ∀ P : ℙ F V, P ∉ K → ¬ IsProjectiveArc (insert P K) (K.ncard + 1) r := by rfl

/-- Characterization of completeness for an `(n, r)`-arc `K` over a finite field `F`: `K` is
complete iff every point outside `K` lies on at least one secant hyperplane of `K`. -/
theorem isCompleteProjectiveArc_iff_forall_exists_secant [Finite F] [FiniteDimensional F V]
    {K : Set (ℙ F V)} {n r : ℕ} (hK : IsProjectiveArc K n r) :
    IsCompleteProjectiveArc K r ↔
      ∀ P : ℙ F V, P ∉ K →
        ∃ H : Projectivization.Subspace F V, IsSecantHyperplane K r H ∧ P ∈ H := by
  have : Finite V := Module.finite_of_finite F
  constructor
  · intro hcomp P hPK
    by_contra hnone
    push Not at hnone
    refine hcomp P hPK ⟨hK.1, lt_trans hK.2.1 (by rw [hK.2.2.1]; omega), ?_, ?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem hPK (Set.toFinite K)]
    · intro H hH
      by_cases hPH : P ∈ H
      · have hlt : (K ∩ H).ncard < r :=
          lt_of_le_of_ne (hK.2.2.2.1 H hH) fun heq ↦ hnone H ⟨hH, heq⟩ hPH
        rw [Set.insert_inter_of_mem hPH,
          Set.ncard_insert_of_notMem (fun h : P ∈ K ∩ ↑H ↦ hPK h.1) (Set.toFinite _)]
        omega
      · rw [Set.insert_inter_of_notMem hPH]
        exact hK.2.2.2.1 H hH
    · obtain ⟨H₀, hH₀, hH₀r⟩ := hK.2.2.2.2
      have hPH₀ : P ∉ H₀ := fun h ↦ hnone H₀ ⟨hH₀, hH₀r⟩ h
      refine ⟨H₀, hH₀, ?_⟩
      rwa [Set.insert_inter_of_notMem hPH₀]
  · intro hsec P hPK hadd
    obtain ⟨H, ⟨hH, hHr⟩, hPH⟩ := hsec P hPK
    have hle := hadd.2.2.2.1 H hH
    rw [Set.insert_inter_of_mem hPH,
      Set.ncard_insert_of_notMem (fun h : P ∈ K ∩ ↑H ↦ hPK h.1) (Set.toFinite _), hHr] at hle
    omega

/-- Adding a point `P ∉ K` that avoids all secant hyperplanes of an `(n, r)`-arc `K` yields an
`(n + 1, r)`-arc `insert P K`. -/
theorem isProjectiveArc_insert_of_notMem_secant [Finite F] [FiniteDimensional F V]
    {K : Set (ℙ F V)} {n r : ℕ} (hK : IsProjectiveArc K n r) {P : ℙ F V} (hPK : P ∉ K)
    (havoid : ∀ H : Projectivization.Subspace F V, IsSecantHyperplane K r H → P ∉ H) :
    IsProjectiveArc (insert P K) (n + 1) r := by
  have : Finite V := Module.finite_of_finite F
  have hrn : r < n := hK.2.1
  refine ⟨hK.1, by omega, ?_, ?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem hPK (Set.toFinite K), hK.2.2.1]
  · intro H hH
    by_cases hPH : P ∈ H
    · have hlt : (K ∩ H).ncard < r :=
        lt_of_le_of_ne (hK.2.2.2.1 H hH) fun heq ↦ havoid H ⟨hH, heq⟩ hPH
      rw [Set.insert_inter_of_mem hPH,
        Set.ncard_insert_of_notMem (fun h : P ∈ K ∩ ↑H ↦ hPK h.1) (Set.toFinite _)]
      omega
    · rw [Set.insert_inter_of_notMem hPH]
      exact hK.2.2.2.1 H hH
  · obtain ⟨H₀, hH₀, hH₀r⟩ := hK.2.2.2.2
    have hPH₀ : P ∉ H₀ := havoid H₀ ⟨hH₀, hH₀r⟩
    refine ⟨H₀, hH₀, ?_⟩
    rwa [Set.insert_inter_of_notMem hPH₀]

/-- Every `(n, r)`-arc `K` in `ℙ F V` over a finite field `F` extends to a complete `(n', r)`-arc
`K'` with `K ⊆ K'` and `n ≤ n'`. -/
theorem exists_complete_superset_of_isProjectiveArc [Finite F] [FiniteDimensional F V]
    {K : Set (ℙ F V)} {n r : ℕ} (hK : IsProjectiveArc K n r) :
    ∃ (K' : Set (ℙ F V)) (n' : ℕ), K ⊆ K' ∧ n ≤ n' ∧
      IsProjectiveArc K' n' r ∧ IsCompleteProjectiveArc K' r := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
  let N := Fintype.card (ℙ F V)
  have haux : ∀ m : ℕ, ∀ (L : Set (ℙ F V)) (t : ℕ),
      N - L.ncard ≤ m → K ⊆ L → n ≤ t → IsProjectiveArc L t r →
      ∃ (K' : Set (ℙ F V)) (n' : ℕ), K ⊆ K' ∧ n ≤ n' ∧
        IsProjectiveArc K' n' r ∧ IsCompleteProjectiveArc K' r := by
    intro m
    induction m with
    | zero =>
      intro L t hm hKL hnt hL
      refine ⟨L, t, hKL, hnt, hL, fun P hPL _ ↦ ?_⟩
      have hsub : L ⊂ Set.univ :=
        Set.ssubset_univ_iff.mpr fun huniv ↦ hPL (huniv ▸ Set.mem_univ P)
      have hlt : L.ncard < (Set.univ : Set (ℙ F V)).ncard :=
        Set.ncard_lt_ncard hsub (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
      omega
    | succ m ih =>
      intro L t hm hKL hnt hL
      by_cases hcomp : IsCompleteProjectiveArc L r
      · exact ⟨L, t, hKL, hnt, hL, hcomp⟩
      · rw [isCompleteProjectiveArc_iff_forall_exists_secant hL] at hcomp
        push Not at hcomp
        obtain ⟨P, hPL, hPav⟩ := hcomp
        have hins := isProjectiveArc_insert_of_notMem_secant hL hPL hPav
        have hm' : N - (insert P L).ncard ≤ m := by
          rw [Set.ncard_insert_of_notMem hPL (Set.toFinite L)]
          have hsub : L ⊂ Set.univ :=
            Set.ssubset_univ_iff.mpr fun huniv ↦ hPL (huniv ▸ Set.mem_univ P)
          have hlt : L.ncard < (Set.univ : Set (ℙ F V)).ncard :=
            Set.ncard_lt_ncard hsub (Set.toFinite _)
          rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
          omega
        exact ih (insert P L) (t + 1) hm' (hKL.trans (Set.subset_insert P L)) (by omega) hins
  exact haux N K n (Nat.sub_le N K.ncard) Set.Subset.rfl le_rfl hK

end ArcDefinitions

section FinSpaceArcDefinitions

/-- A point set `K` in `ℙ F (Fin k → F)` over a finite field `F` is a *maximal arc* of defect
parameter `s` if it is an `((s + 1) * (q + 1) + k - 2, k + s - 1)`-arc. -/
def IsMaximalProjectiveArc (F : Type*) [Field F] {k : ℕ} (K : Set (ℙ F (Fin k → F)))
    (s : ℕ) : Prop :=
  IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 2) (k + s - 1)

theorem isMaximalProjectiveArc_def (F : Type*) [Field F] {k : ℕ}
    (K : Set (ℙ F (Fin k → F))) (s : ℕ) :
    IsMaximalProjectiveArc F K s =
      IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 2) (k + s - 1) := by rfl

@[simp, grind =]
theorem isMaximalProjectiveArc_iff {F : Type*} [Field F] {k : ℕ}
    {K : Set (ℙ F (Fin k → F))} {s : ℕ} :
    IsMaximalProjectiveArc F K s ↔
      IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 2) (k + s - 1) := by rfl

/-- `maxProjectiveArcSize F k s` (written `m^s(k, q)` in finite geometry) is the maximum size of a
complete `(n, k + s - 1)`-arc in `ℙ F (Fin k → F)`, and `0` if no such arc exists. -/
noncomputable def maxProjectiveArcSize (F : Type*) [Field F] (k s : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ K : Set (ℙ F (Fin k → F)),
    IsProjectiveArc K n (k + s - 1) ∧ IsCompleteProjectiveArc K (k + s - 1)}

theorem maxProjectiveArcSize_def (F : Type*) [Field F] (k s : ℕ) :
    maxProjectiveArcSize F k s =
      sSup {n : ℕ | ∃ K : Set (ℙ F (Fin k → F)),
        IsProjectiveArc K n (k + s - 1) ∧ IsCompleteProjectiveArc K (k + s - 1)} := by rfl

end FinSpaceArcDefinitions

section CountingAndBounds

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Quotient-pencil counting inequality**: for any point multiset `M : TauCeti.PointMultiset F V`
satisfying `M.evalSubspace H.submodule ≤ r` on every hyperplane `H` and any codimension-`2`
subspace `W : Submodule F V` (`Module.finrank F W + 2 = Module.finrank F V`),
`M.card + Nat.card F * M.evalSubspace W ≤ (Nat.card F + 1) * r`. -/
theorem card_add_card_mul_evalSubspace_le_of_forall_hyperplane_le [Fintype (ℙ F V)]
    (M : TauCeti.PointMultiset F V) {r : ℕ}
    (hH_le : ∀ H : Projectivization.Subspace F V, IsProjectiveHyperplane H →
      M.evalSubspace H.submodule ≤ r)
    {W : Submodule F V} (hW : Module.finrank F W + 2 = Module.finrank F V) :
    M.card + Nat.card F * M.evalSubspace W ≤ (Nat.card F + 1) * r := by
  have : Finite (V ⧸ W) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (V ⧸ W)) := Fintype.ofFinite (ℙ F (V ⧸ W))
  have hquot_dim : Module.finrank F (V ⧸ W) = 2 := by
    have hadd := W.finrank_quotient_add_finrank
    omega
  have hcard_Q : Fintype.card (ℙ F (V ⧸ W)) = Nat.card F + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Projectivization.card_of_finrank_two F (V ⧸ W) hquot_dim
  have hQ_le : ∀ Q : ℙ F (V ⧸ W),
      (M.project W) Q + M.evalSubspace W ≤ r := by
    intro Q
    let Hsub : Submodule F V := (Submodule.quotPointEquiv W).symm Q.submodule
    have hWH : W ≤ Hsub := ((Submodule.quotPointEquiv W).symm Q.submodule).property
    have hH_map : Hsub.map W.mkQ = Q.submodule :=
      (Submodule.quotPointEquiv W).apply_symm_apply Q.submodule
    have hH_dim : Module.finrank F Hsub + 1 = Module.finrank F V := by
      have hfm := Submodule.finrank_map_mkQ_eq hWH
      rw [hH_map, Q.finrank_submodule] at hfm
      have hW_le : Module.finrank F W ≤ Module.finrank F Hsub := Submodule.finrank_mono hWH
      omega
    have hH_hyp : IsProjectiveHyperplane Hsub.projectivization := by
      rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply]
      exact hH_dim
    have hproj := M.evalSubspace_project_add hWH
    rw [hH_map] at hproj
    have heval_Q : (M.project W).evalSubspace Q.submodule = (M.project W) Q := by
      classical
      rw [TauCeti.PointMultiset.evalSubspace_def, Finset.sum_eq_single Q]
      · simp
      · intro Q' _ hne
        have hnot : ¬ Q'.submodule ≤ Q.submodule := fun hle ↦ hne <| submodule_injective <|
          Submodule.eq_of_le_of_finrank_eq hle
            (Q'.finrank_submodule.trans Q.finrank_submodule.symm)
        simp [hnot]
      · intro hmem; exact absurd (Finset.mem_univ Q) hmem
    rw [heval_Q] at hproj
    have hle_r := hH_le Hsub.projectivization hH_hyp
    rw [Subspace.submodule.apply_symm_apply] at hle_r
    omega
  have hsum_le :
      (M.project W).card + (Nat.card F + 1) * M.evalSubspace W ≤ (Nat.card F + 1) * r := by
    rw [TauCeti.PointMultiset.card_eq_sum]
    have h1 : ∑ Q : ℙ F (V ⧸ W), ((M.project W) Q + M.evalSubspace W) ≤
        ∑ _Q : ℙ F (V ⧸ W), r := Finset.sum_le_sum fun Q _ ↦ hQ_le Q
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard_Q,
      smul_eq_mul, smul_eq_mul] at h1
    exact h1
  rw [Nat.add_one_mul] at hsum_le
  have hcard_eq := M.card_project_add (K := W)
  omega

end CountingAndBounds

section FinSpaceBounds

variable {F : Type*} [Field F] [Finite F]

private lemma exists_finset_card_le_and_le_sum {α : Type*} (M : α → ℕ) :
    ∀ (t : ℕ) (S : Finset α), t ≤ ∑ P ∈ S, M P → ∃ T ⊆ S, T.card ≤ t ∧ t ≤ ∑ P ∈ T, M P
  | 0, _, _ => ⟨∅, Finset.empty_subset _, by simp⟩
  | t + 1, S, hS => by
    classical
    obtain ⟨T, hTS, hTcard, hTsum⟩ := exists_finset_card_le_and_le_sum M t S (by omega)
    by_cases hgt : t + 1 ≤ ∑ P ∈ T, M P
    · exact ⟨T, hTS, by omega, hgt⟩
    · have hdiff : ∃ P ∈ S, P ∉ T ∧ 0 < M P := by
        by_contra hnone
        push Not at hnone
        have hle_sum : ∑ P ∈ S, M P ≤ ∑ P ∈ T, M P := by
          rw [← Finset.sum_subset hTS]
          intro P hPS hPT
          exact Nat.eq_zero_of_le_zero (hnone P hPS hPT)
        omega
      obtain ⟨P, hPS, hPT, _⟩ := hdiff
      refine ⟨insert P T, Finset.insert_subset_iff.mpr ⟨hPS, hTS⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hPT]; omega
      · rw [Finset.sum_insert hPT]; omega

/-- **Universal maximal-arc bound (multi-arc form)**: for `k ≥ 2`, every `(n, k + s - 1)`-multi-arc
in `ℙ F (Fin k → F)` satisfies `n ≤ (s + 1) * (Nat.card F + 1) + k - 2`. -/
theorem card_le_maximal_arc_bound_of_isProjectiveMultiArc {k n s : ℕ}
    [Fintype (ℙ F (Fin k → F))] {M : TauCeti.PointMultiset F (Fin k → F)} (hk : 2 ≤ k)
    (hM : IsProjectiveMultiArc M n (k + s - 1)) :
    n ≤ (s + 1) * (Nat.card F + 1) + k - 2 := by
  classical
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hM_card : M.card = n := hM.2.2.1
  have hM_gt : k + s - 1 < n := hM.2.1
  have hk2_le_n : k - 2 ≤ M.card := by omega
  obtain ⟨S, -, hScard, hSsum⟩ := exists_finset_card_le_and_le_sum M (k - 2) Finset.univ (by
    rw [← TauCeti.PointMultiset.card_eq_sum]; exact hk2_le_n)
  have hdimV : k - 2 ≤ Module.finrank F (Fin k → F) := by simp
  obtain ⟨W, hSW, hWdim⟩ := exists_submodule_finrank_eq_of_finset_card_le S hScard hdimV
  have hW_codim2 : Module.finrank F W + 2 = Module.finrank F (Fin k → F) := by
    rw [hWdim, Module.finrank_fin_fun]; omega
  have hW_eval : k - 2 ≤ M.evalSubspace W := by
    rw [TauCeti.PointMultiset.evalSubspace_def]
    calc k - 2 ≤ ∑ P ∈ S, M P := hSsum
      _ = ∑ P ∈ S, (if P.submodule ≤ W then M P else 0) :=
          Finset.sum_congr rfl fun P hP ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hSW P hP) h).symm
      _ ≤ ∑ P : ℙ F (Fin k → F), (if P.submodule ≤ W then M P else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hcount := card_add_card_mul_evalSubspace_le_of_forall_hyperplane_le M hM.2.2.2.1 hW_codim2
  have hmul : Nat.card F * (k - 2) ≤ Nat.card F * M.evalSubspace W :=
    Nat.mul_le_mul_left (Nat.card F) hW_eval
  have h1 : n + Nat.card F * (k - 2) ≤ (Nat.card F + 1) * (k + s - 1) := by
    rw [← hM_card]; omega
  zify [hk, show 1 ≤ k + s from by omega,
    show 2 ≤ (s + 1) * (Nat.card F + 1) + k by nlinarith] at h1 ⊢
  nlinarith

/-- **Universal maximal-arc bound (arc form)**: for `k ≥ 2`, every `(n, k + s - 1)`-arc in
`ℙ F (Fin k → F)` satisfies `n ≤ (s + 1) * (Nat.card F + 1) + k - 2`. -/
theorem card_le_maximal_arc_bound_of_isProjectiveArc {k n s : ℕ}
    {K : Set (ℙ F (Fin k → F))} (hk : 2 ≤ k)
    (hK : IsProjectiveArc K n (k + s - 1)) :
    n ≤ (s + 1) * (Nat.card F + 1) + k - 2 := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
  exact card_le_maximal_arc_bound_of_isProjectiveMultiArc hk hK.toIsProjectiveMultiArc

variable (F) in
/-- Boundedness above of complete `(n, k + s - 1)`-arc sizes in `ℙ F (Fin k → F)` (`k ≥ 2`). -/
theorem bddAbove_completeProjectiveArc_sizes {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    BddAbove {n : ℕ | ∃ K : Set (ℙ F (Fin k → F)),
      IsProjectiveArc K n (k + s - 1) ∧ IsCompleteProjectiveArc K (k + s - 1)} :=
  ⟨(s + 1) * (Nat.card F + 1) + k - 2, fun _ ⟨_, hK, _⟩ ↦
    card_le_maximal_arc_bound_of_isProjectiveArc hk hK⟩

variable (F) in
/-- Universal upper bound on `maxProjectiveArcSize F k s` for `k ≥ 2`:
`maxProjectiveArcSize F k s ≤ (s + 1) * (Nat.card F + 1) + k - 2`. -/
theorem maxProjectiveArcSize_le {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    maxProjectiveArcSize F k s ≤ (s + 1) * (Nat.card F + 1) + k - 2 := by
  rw [maxProjectiveArcSize_def]
  set S : Set ℕ := {n : ℕ | ∃ K : Set (ℙ F (Fin k → F)),
    IsProjectiveArc K n (k + s - 1) ∧ IsCompleteProjectiveArc K (k + s - 1)}
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ ⟨_, hK, _⟩ ↦ card_le_maximal_arc_bound_of_isProjectiveArc hk hK
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le _

/-- Every `(n, k + s - 1)`-arc in `ℙ F (Fin k → F)` (`k ≥ 2`) satisfies
`n ≤ maxProjectiveArcSize F k s`. -/
theorem le_maxProjectiveArcSize_of_isProjectiveArc {k n s : ℕ} (hk : 2 ≤ k)
    {K : Set (ℙ F (Fin k → F))} (hK : IsProjectiveArc K n (k + s - 1)) :
    n ≤ maxProjectiveArcSize F k s := by
  obtain ⟨K', n', -, hnn', hK', hcomp⟩ := exists_complete_superset_of_isProjectiveArc hK
  have hmem : n' ∈ {m : ℕ | ∃ L : Set (ℙ F (Fin k → F)),
      IsProjectiveArc L m (k + s - 1) ∧ IsCompleteProjectiveArc L (k + s - 1)} :=
    ⟨K', hK', hcomp⟩
  rw [maxProjectiveArcSize_def]
  exact hnn'.trans (le_csSup (bddAbove_completeProjectiveArc_sizes F hk s) hmem)

/-- Every maximal arc in `ℙ F (Fin k → F)` (`k ≥ 2`) is complete. -/
theorem IsMaximalProjectiveArc.isComplete {k s : ℕ} (hk : 2 ≤ k)
    {K : Set (ℙ F (Fin k → F))} (hK : IsMaximalProjectiveArc F K s) :
    IsCompleteProjectiveArc K (k + s - 1) := by
  rw [isMaximalProjectiveArc_iff] at hK
  intro P _hPK hadd
  have hle := card_le_maximal_arc_bound_of_isProjectiveArc hk hadd
  rw [hK.2.2.1] at hle
  omega

/-- Every maximal arc in `ℙ F (Fin k → F)` (`k ≥ 2`) achieves
`maxProjectiveArcSize F k s = (s + 1) * (Nat.card F + 1) + k - 2`. -/
theorem IsMaximalProjectiveArc.maxProjectiveArcSize_eq {k s : ℕ} (hk : 2 ≤ k)
    {K : Set (ℙ F (Fin k → F))} (hK : IsMaximalProjectiveArc F K s) :
    maxProjectiveArcSize F k s = (s + 1) * (Nat.card F + 1) + k - 2 :=
  le_antisymm (maxProjectiveArcSize_le F hk s)
    (le_maxProjectiveArcSize_of_isProjectiveArc hk (isMaximalProjectiveArc_iff.mp hK))

/-- If `m ≤ maxProjectiveArcSize F k s` and `0 < m`, there exists a complete `(n, k + s - 1)`-arc
in `ℙ F (Fin k → F)` with `n = maxProjectiveArcSize F k s`. -/
theorem exists_complete_isProjectiveArc_of_le_maxProjectiveArcSize {k m s : ℕ} (hk : 2 ≤ k)
    (hm_pos : 0 < m) (hm : m ≤ maxProjectiveArcSize F k s) :
    ∃ K : Set (ℙ F (Fin k → F)),
      IsProjectiveArc K (maxProjectiveArcSize F k s) (k + s - 1) ∧
      IsCompleteProjectiveArc K (k + s - 1) := by
  set S : Set ℕ := {n : ℕ | ∃ K : Set (ℙ F (Fin k → F)),
    IsProjectiveArc K n (k + s - 1) ∧ IsCompleteProjectiveArc K (k + s - 1)}
  have hne : S.Nonempty := by
    by_contra h
    rw [maxProjectiveArcSize_def] at hm
    change m ≤ sSup S at hm
    rw [Set.not_nonempty_iff_eq_empty.mp h, sSup_empty, Nat.bot_eq_zero] at hm
    omega
  rw [maxProjectiveArcSize_def]
  exact Nat.sSup_mem hne (bddAbove_completeProjectiveArc_sizes F hk s)

end FinSpaceBounds

section Witnesses

private lemma fin3_vec_ne {F : Type*} [Zero F] {v : Fin 3 → F} (i : Fin 3) (h : v i ≠ 0) :
    v ≠ 0 :=
  fun h0 ↦ h (by rw [h0]; rfl)

private lemma fin3_mk_ne_of_det {F : Type*} [Field F] {u v : Fin 3 → F}
    {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3) (hdet : u i * v j ≠ u j * v i) :
    mk F u hu ≠ mk F v hv := by
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F u v hu hv).mp h
  have hi : c * v i = u i := congrFun hc i
  have hj : c * v j = u j := congrFun hc j
  exact hdet (by rw [← hi, ← hj]; ring)

private lemma fin3_notMem_joinLine {F : Type*} [Field F] {u v w : Fin 3 → F}
    {hu : u ≠ 0} {hv : v ≠ 0} {hw : w ≠ 0} (k : Fin 3) (hu0 : u k = 0) (hv0 : v k = 0)
    (hw0 : w k ≠ 0) :
    mk F w hw ∉ joinLine (mk F u hu) (mk F v hv) := by
  intro hmem
  rw [← Subspace.mem_submodule_iff _ hw, submodule_joinLine, submodule_mk, submodule_mk,
    Submodule.mem_sup] at hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hk := congrFun hxy k
  simp [hu0, hv0] at hk
  exact hw0 hk.symm

private lemma fin3_hyperplane_linearForm {F : Type*} [Field F] {k : ℕ}
    {H : Projectivization.Subspace F (Fin k → F)} (hH : IsProjectiveHyperplane H) :
    ∃ φ : (Fin k → F) →ₗ[F] F, φ ≠ 0 ∧ ∀ P : ℙ F (Fin k → F), P ∈ H → φ P.rep = 0 := by
  have hdimH : Module.finrank F H.submodule + 1 = k := by
    simpa [Module.finrank_fin_fun] using hH.finrank_submodule
  have hq_dim : Module.finrank F ((Fin k → F) ⧸ H.submodule) = 1 := by
    have := H.submodule.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at this
    omega
  let e : ((Fin k → F) ⧸ H.submodule) ≃ₗ[F] F :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hq_dim, Module.finrank_self])
  let φ : (Fin k → F) →ₗ[F] F := e.toLinearMap.comp H.submodule.mkQ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := (e.surjective.comp (Submodule.mkQ_surjective _)) 1
    have hx0 : φ x = 0 := by rw [h0]; rfl
    exact one_ne_zero (hx.symm.trans hx0)
  refine ⟨φ, hφ_ne, fun P hPH ↦ ?_⟩
  have hrep : P.rep ∈ H.submodule := (Subspace.mem_submodule_iff H P.rep_ne_zero).mpr (by
    rw [P.mk_rep]; exact hPH)
  simp [φ, (Submodule.Quotient.mk_eq_zero H.submodule).mpr hrep]

private lemma zmod2_oval_zero_count_le {a b c : ZMod 2} (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
      (if c = 0 then 1 else 0) + (if a + b + c = 0 then 1 else 0) ≤ 2 := by
  revert a b c hne; decide

private def zmod2Oval : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
  { mk (ZMod 2) ![1, 0, 0] (fin3_vec_ne 0 one_ne_zero),
    mk (ZMod 2) ![0, 1, 0] (fin3_vec_ne 1 one_ne_zero),
    mk (ZMod 2) ![0, 0, 1] (fin3_vec_ne 2 one_ne_zero),
    mk (ZMod 2) ![1, 1, 1] (fin3_vec_ne 0 one_ne_zero) }

/-- Positive non-vacuity witness: there exists a complete maximal `(4, 2)`-arc in
`ℙ (ZMod 2) (Fin 3 → ZMod 2)`, witnessing `IsMaximalProjectiveArc`, `IsCompleteProjectiveArc`,
and `maxProjectiveArcSize (ZMod 2) 3 0 = 4`. -/
theorem exists_complete_isProjectiveArc_zmod_two :
    ∃ K : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      IsMaximalProjectiveArc (ZMod 2) K 0 ∧ IsCompleteProjectiveArc K 2 := by
  classical
  let v0 : Fin 3 → ZMod 2 := ![1, 0, 0]
  let v1 : Fin 3 → ZMod 2 := ![0, 1, 0]
  let v2 : Fin 3 → ZMod 2 := ![0, 0, 1]
  let v3 : Fin 3 → ZMod 2 := ![1, 1, 1]
  let P0 := mk (ZMod 2) v0 (fin3_vec_ne 0 one_ne_zero)
  let P1 := mk (ZMod 2) v1 (fin3_vec_ne 1 one_ne_zero)
  let P2 := mk (ZMod 2) v2 (fin3_vec_ne 2 one_ne_zero)
  let P3 := mk (ZMod 2) v3 (fin3_vec_ne 0 one_ne_zero)
  have h01 : P0 ≠ P1 := fin3_mk_ne_of_det 0 1 (by decide)
  have h02 : P0 ≠ P2 := fin3_mk_ne_of_det 0 2 (by decide)
  have h03 : P0 ≠ P3 := fin3_mk_ne_of_det 0 1 (by decide)
  have h12 : P1 ≠ P2 := fin3_mk_ne_of_det 1 2 (by decide)
  have h13 : P1 ≠ P3 := fin3_mk_ne_of_det 0 1 (by decide)
  have h23 : P2 ≠ P3 := fin3_mk_ne_of_det 0 2 (by decide)
  have hcard : zmod2Oval.ncard = 4 := by
    change ({P0, P1, P2, P3} : Set _).ncard = 4
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
      Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  have hmax : IsMaximalProjectiveArc (ZMod 2) zmod2Oval 0 := by
    rw [isMaximalProjectiveArc_iff, isProjectiveArc_iff, Nat.card_zmod]
    refine ⟨by simp, by omega, hcard, ?_, ?_⟩
    · intro H hH
      obtain ⟨φ, hφ_ne, hker⟩ := fin3_hyperplane_linearForm hH
      have himp : ∀ (v : Fin 3 → ZMod 2) (hv : v ≠ 0),
          mk (ZMod 2) v hv ∈ H → φ v = 0 := fun v hv hm ↦ by
        obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep (ZMod 2) v hv
        have h0 : (c : ZMod 2) • φ v = 0 := by
          rw [← map_smul, ← Units.smul_def, hc, hker _ hm]
        exact (smul_eq_zero.mp h0).resolve_left c.ne_zero
      have hnot_all : ¬ (φ v0 = 0 ∧ φ v1 = 0 ∧ φ v2 = 0) := fun ⟨h0, h1, h2⟩ ↦ hφ_ne <| by
        refine LinearMap.ext fun x ↦ ?_
        have hx : x = x 0 • v0 + x 1 • v1 + x 2 • v2 := by
          ext i; fin_cases i <;> simp [v0, v1, v2]
        conv_lhs => rw [hx]
        simp [map_add, map_smul, h0, h1, h2]
      have hv3 : φ v3 = φ v0 + φ v1 + φ v2 := by
        have hsum : v0 + v1 + v2 = v3 := by decide
        rw [← hsum, map_add, map_add]
      let Of : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := {P0, P1, P2, P3}
      have hz_eq : zmod2Oval = ({P0, P1, P2, P3} : Set _) := rfl
      have hncard_eq : (zmod2Oval ∩ (H : Set _)).ncard = (Of.filter (· ∈ H)).card := by
        rw [← Set.ncard_coe_finset, hz_eq]
        congr 1; ext P
        simp [Of]
      rw [hncard_eq, Finset.card_filter, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      have hi0 : (if P0 ∈ H then 1 else 0) ≤ (if φ v0 = 0 then 1 else 0) := by
        by_cases h : P0 ∈ H <;> [simp [h, himp v0 _ h]; simp [h]]
      have hi1 : (if P1 ∈ H then 1 else 0) ≤ (if φ v1 = 0 then 1 else 0) := by
        by_cases h : P1 ∈ H <;> [simp [h, himp v1 _ h]; simp [h]]
      have hi2 : (if P2 ∈ H then 1 else 0) ≤ (if φ v2 = 0 then 1 else 0) := by
        by_cases h : P2 ∈ H <;> [simp [h, himp v2 _ h]; simp [h]]
      have hi3 : (if P3 ∈ H then 1 else 0) ≤ (if φ v0 + φ v1 + φ v2 = 0 then 1 else 0) := by
        rw [← hv3]; by_cases h : P3 ∈ H <;> [simp [h, himp v3 _ h]; simp [h]]
      have h2 := zmod2_oval_zero_count_le hnot_all
      omega
    · refine ⟨joinLine P0 P1, ?_, ?_⟩
      · rw [isProjectiveHyperplane_iff, finrank_submodule_joinLine_eq_two_iff.mpr h01,
          Module.finrank_fin_fun]
      · have h0L : P0 ∈ joinLine P0 P1 := mem_joinLine_left P0 P1
        have h1L : P1 ∈ joinLine P0 P1 := mem_joinLine_right P0 P1
        have h2L : P2 ∉ joinLine P0 P1 := fin3_notMem_joinLine 2 rfl rfl one_ne_zero
        have h3L : P3 ∉ joinLine P0 P1 := fin3_notMem_joinLine 2 rfl rfl one_ne_zero
        have heq : zmod2Oval ∩ (joinLine P0 P1 : Set _) = {P0, P1} := by
          ext P
          simp only [zmod2Oval, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hP⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hP h2L
            · exact absurd hP h3L
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h0L⟩
            · exact ⟨Or.inr (Or.inl rfl), h1L⟩
        rw [heq, Set.ncard_pair h01]
  exact ⟨zmod2Oval, hmax, hmax.isComplete (by omega)⟩

/-- Exact value `maxProjectiveArcSize (ZMod 2) 3 0 = 4`. -/
theorem maxProjectiveArcSize_zmod_two_three_zero :
    maxProjectiveArcSize (ZMod 2) 3 0 = 4 := by
  obtain ⟨K, hmax, _⟩ := exists_complete_isProjectiveArc_zmod_two
  have heq := hmax.maxProjectiveArcSize_eq (by omega)
  rw [Nat.card_zmod] at heq
  simpa using heq

end Witnesses

end PaperLib.Projectivization
