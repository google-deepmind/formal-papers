module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
public import PaperLib.Optimization.Conic.VolumeLP

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Correlative Sparsity and Sparse Putinar's Positivstellensatz

This module develops correlative sparsity tree decompositions and the Grimm–Netzer–Schweighofer
sparse Putinar Positivstellensatz (both with inequality constraints alone and with equality plus
inequality constraints) on basic closed semialgebraic sets over `ℝ`.

## Main declarations

- `IsCorrelativeSparsityDecompOn`, `IsCorrelativeSparsityDecomp`, `cliqueLift`,
  `IsCliqueArchimedean`, `sparseFeasible`, `isCompact_sparseFeasible`.
- `sparse_putinar_on`, `sparse_putinar`, `mem_quadraticModuleClosure_union_neg_iff`,
  `sparseEqFeasible`, `isCompact_sparseEqFeasible`, `sparse_putinar_with_eq`.
- `boxCliques23`, `boxCliqueConstraints23`, `isCorrelativeSparsityDecomp_fin2_fin3`,
  `isCliqueArchimedean_box_fin2_fin3`, `not_isCliqueArchimedean_sumSq_fin2_fin3`,
  `not_isCorrelativeSparsityDecomp_rip_failure`.

## References

* Llorenç Balada Gaggioli, Didier Henrion, Milan Korda, *Global optimization of low-rank
  polynomials*, arXiv:2512.08394 (2025) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Correlative Sparsity Tree Decompositions and Clique Embeddings -/

section CorrelativeSparsity

variable {σ ι : Type*}

/-- A tree decomposition `(T, I)` is a *correlative sparsity decomposition on* `V : Set σ` if `T`
is a tree, `⋃ a, I a = V`, and for each `v : σ`, `T.induce {a | v ∈ I a}` is preconnected. -/
@[expose] def IsCorrelativeSparsityDecompOn (V : Set σ) (T : SimpleGraph ι)
    (I : ι → Finset σ) : Prop :=
  T.IsTree ∧ (⋃ a : ι, (I a : Set σ)) = V ∧
    ∀ v : σ, (T.induce {a : ι | v ∈ I a}).Preconnected

theorem isCorrelativeSparsityDecompOn_def (V : Set σ) (T : SimpleGraph ι) (I : ι → Finset σ) :
    IsCorrelativeSparsityDecompOn V T I = (T.IsTree ∧ (⋃ a : ι, (I a : Set σ)) = V ∧
      ∀ v : σ, (T.induce {a : ι | v ∈ I a}).Preconnected) := rfl

@[simp, grind =] theorem isCorrelativeSparsityDecompOn_iff {V : Set σ} {T : SimpleGraph ι}
    {I : ι → Finset σ} : IsCorrelativeSparsityDecompOn V T I ↔ T.IsTree ∧
      (⋃ a : ι, (I a : Set σ)) = V ∧ ∀ v : σ, (T.induce {a : ι | v ∈ I a}).Preconnected :=
  Iff.rfl

theorem IsCorrelativeSparsityDecompOn.isTree {V : Set σ} {T : SimpleGraph ι} {I : ι → Finset σ}
    (h : IsCorrelativeSparsityDecompOn V T I) : T.IsTree := h.1

theorem IsCorrelativeSparsityDecompOn.iUnion_eq {V : Set σ} {T : SimpleGraph ι} {I : ι → Finset σ}
    (h : IsCorrelativeSparsityDecompOn V T I) : (⋃ a : ι, (I a : Set σ)) = V := h.2.1

theorem IsCorrelativeSparsityDecompOn.preconnected {V : Set σ} {T : SimpleGraph ι}
    {I : ι → Finset σ} (h : IsCorrelativeSparsityDecompOn V T I) (v : σ) :
    (T.induce {a : ι | v ∈ I a}).Preconnected := h.2.2 v

/-- A tree decomposition `(T, I)` is a *correlative sparsity decomposition* if `T` is a tree,
`⋃ a, I a = Set.univ`, and for each `v : σ`, `T.induce {a | v ∈ I a}` is preconnected. -/
@[expose] def IsCorrelativeSparsityDecomp (T : SimpleGraph ι) (I : ι → Finset σ) : Prop :=
  T.IsTree ∧ (⋃ a : ι, (I a : Set σ)) = Set.univ ∧
    ∀ v : σ, (T.induce {a : ι | v ∈ I a}).Preconnected

theorem isCorrelativeSparsityDecomp_def (T : SimpleGraph ι) (I : ι → Finset σ) :
    IsCorrelativeSparsityDecomp T I = (T.IsTree ∧ (⋃ a : ι, (I a : Set σ)) = Set.univ ∧
      ∀ v : σ, (T.induce {a : ι | v ∈ I a}).Preconnected) := rfl

@[simp, grind =] theorem isCorrelativeSparsityDecomp_iff {T : SimpleGraph ι} {I : ι → Finset σ} :
    IsCorrelativeSparsityDecomp T I ↔ T.IsTree ∧ (⋃ a : ι, (I a : Set σ)) = Set.univ ∧
      ∀ v : σ, (T.induce {a : ι | v ∈ I a}).Preconnected := Iff.rfl

theorem isCorrelativeSparsityDecomp_iff_on {T : SimpleGraph ι} {I : ι → Finset σ} :
    IsCorrelativeSparsityDecomp T I ↔ IsCorrelativeSparsityDecompOn Set.univ T I := Iff.rfl

theorem IsCorrelativeSparsityDecomp.on_univ {T : SimpleGraph ι} {I : ι → Finset σ}
    (h : IsCorrelativeSparsityDecomp T I) : IsCorrelativeSparsityDecompOn Set.univ T I := h

/-- Canonical `ℝ`-algebra embedding `MvPolynomial (I a) ℝ →ₐ[ℝ] MvPolynomial σ ℝ`. -/
@[expose] noncomputable def cliqueLift (I : ι → Finset σ) (a : ι) :
    MvPolynomial (I a) ℝ →ₐ[ℝ] MvPolynomial σ ℝ := MvPolynomial.rename Subtype.val

theorem cliqueLift_def (I : ι → Finset σ) (a : ι) :
    cliqueLift I a = MvPolynomial.rename Subtype.val := rfl

theorem cliqueLift_injective (I : ι → Finset σ) (a : ι) :
    Function.Injective (cliqueLift I a) := MvPolynomial.rename_injective _ Subtype.val_injective

theorem cliqueLift_C (I : ι → Finset σ) (a : ι) (r : ℝ) :
    cliqueLift I a (C r) = C r := by simp [cliqueLift_def]

@[simp] theorem cliqueLift_X (I : ι → Finset σ) (a : ι) (v : I a) :
    cliqueLift I a (X v) = X v.val := by simp [cliqueLift_def]

@[simp, grind =] theorem eval_cliqueLift (I : ι → Finset σ) (a : ι)
    (p : MvPolynomial (I a) ℝ) (x : σ → ℝ) :
    eval x (cliqueLift I a p) = eval (fun v : I a ↦ x v.val) p := by
  rw [cliqueLift_def, MvPolynomial.eval_rename]
  rfl

theorem vars_cliqueLift_subset (I : ι → Finset σ) (a : ι) (p : MvPolynomial (I a) ℝ) :
    ((cliqueLift I a p).vars : Set σ) ⊆ (I a : Set σ) := by
  rw [MvPolynomial.coe_vars_subset_iff]
  exact ⟨p, rfl⟩

theorem totalDegree_cliqueLift_le (I : ι → Finset σ) (a : ι) (p : MvPolynomial (I a) ℝ) :
    (cliqueLift I a p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le Subtype.val p

@[simp] theorem totalDegree_cliqueLift (I : ι → Finset σ) (a : ι) (p : MvPolynomial (I a) ℝ) :
    (cliqueLift I a p).totalDegree = p.totalDegree := by
  classical
  refine le_antisymm (totalDegree_cliqueLift_le I a p) (Finset.sup_le fun s hs ↦ ?_)
  have hs' : s.mapDomain Subtype.val ∈ (cliqueLift I a p).support := by
    rw [mem_support_iff, cliqueLift_def,
      MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective]
    exact mem_support_iff.mp hs
  exact (Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm.trans_le
    (MvPolynomial.le_totalDegree hs')

/-- Every clique constraint family `g a` generates an Archimedean quadratic module. -/
@[expose] def IsCliqueArchimedean {I : ι → Finset σ} {J : ι → Type*}
    (g : ∀ a : ι, J a → MvPolynomial (I a) ℝ) : Prop :=
  ∀ a : ι, (AddSubmonoid.quadraticModuleClosure (Set.range (g a))).IsArchimedeanQuadraticModule

theorem isCliqueArchimedean_def {I : ι → Finset σ} {J : ι → Type*}
    (g : ∀ a : ι, J a → MvPolynomial (I a) ℝ) : IsCliqueArchimedean g = ∀ a : ι,
      (AddSubmonoid.quadraticModuleClosure (Set.range (g a))).IsArchimedeanQuadraticModule := rfl

@[simp, grind =] theorem isCliqueArchimedean_iff {I : ι → Finset σ} {J : ι → Type*}
    {g : ∀ a : ι, J a → MvPolynomial (I a) ℝ} : IsCliqueArchimedean g ↔ ∀ a : ι,
      (AddSubmonoid.quadraticModuleClosure (Set.range (g a))).IsArchimedeanQuadraticModule :=
  Iff.rfl

/-- The feasible semialgebraic locus cut out by clique inequality constraints `g`. -/
@[expose] def sparseFeasible (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a : ι, J a → MvPolynomial (I a) ℝ) : Set (σ → ℝ) :=
  {x : σ → ℝ | ∀ a j, 0 ≤ eval (fun v : I a ↦ x v.val) (g a j)}

theorem sparseFeasible_def (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a : ι, J a → MvPolynomial (I a) ℝ) :
    sparseFeasible I g = {x : σ → ℝ | ∀ a j, 0 ≤ eval (fun v : I a ↦ x v.val) (g a j)} := rfl

@[simp, grind =] theorem mem_sparseFeasible_iff {I : ι → Finset σ} {J : ι → Type*}
    {g : ∀ a : ι, J a → MvPolynomial (I a) ℝ} {x : σ → ℝ} :
    x ∈ sparseFeasible I g ↔ ∀ a j, 0 ≤ eval (fun v : I a ↦ x v.val) (g a j) := Iff.rfl

theorem sparseFeasible_eq_iInter_basicClosedSet (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a : ι, J a → MvPolynomial (I a) ℝ) : sparseFeasible I g =
      ⋂ a : ι, {x : σ → ℝ | (fun v : I a ↦ x v.val) ∈ basicClosedSet (Set.range (g a))} := by
  ext x
  simp [mem_basicClosedSet_iff, Set.mem_range]

theorem sparseFeasible_eq_basicClosedSet_range (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a : ι, J a → MvPolynomial (I a) ℝ) : sparseFeasible I g =
      basicClosedSet (Set.range fun p : Σ a, J a ↦ cliqueLift I p.1 (g p.1 p.2)) := by
  ext x
  simp only [mem_sparseFeasible_iff, mem_basicClosedSet_iff, Set.mem_range]
  refine ⟨?_, fun h a j ↦ by simpa using h (cliqueLift I a (g a j)) ⟨⟨a, j⟩, rfl⟩⟩
  rintro h _ ⟨⟨a, j⟩, rfl⟩
  simpa using h a j

/-- On a covered variable set, `sparseFeasible I g` is compact when `IsCliqueArchimedean g`. -/
theorem isCompact_cliqueFeasibleOn {ι : Type*} {I : ι → Finset σ} {J : ι → Type*}
    {g : ∀ a : ι, J a → MvPolynomial (I a) ℝ} (hArch : IsCliqueArchimedean g) {V : Set σ}
    (hcov : (⋃ a : ι, (I a : Set σ)) = V) : IsCompact {y : V → ℝ | ∀ a j,
      0 ≤ eval (fun s : I a ↦ y ⟨s.val, hcov ▸ Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) (g a j)} := by
  classical
  let K : Set (V → ℝ) := {y : V → ℝ | ∀ a j,
    0 ≤ eval (fun s : I a ↦ y ⟨s.val, hcov ▸ Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) (g a j)}
  have hcl : IsClosed K := by
    have hK_eq : K = ⋂ a : ι, ⋂ j : J a, {y : V → ℝ |
        0 ≤ eval (fun s : I a ↦ y ⟨s.val, hcov ▸ Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) (g a j)} := by
      ext y
      simp [K]
    rw [hK_eq]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
      ((continuous_eval _).comp (continuous_pi fun s ↦ continuous_apply _))
  have hbound : ∀ v : V, ∃ lo hi : ℝ, ∀ y ∈ K, y v ∈ Set.Icc lo hi := fun v ↦ by
    have hv : v.val ∈ ⋃ a : ι, (I a : Set σ) := hcov ▸ v.property
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
    have himg : IsCompact
        ((fun z : I a → ℝ ↦ z ⟨v.val, ha⟩) '' basicClosedSet (Set.range (g a))) :=
      ((basicClosedSet_quadraticModuleClosure (Set.range (g a))) ▸
        (hArch a).isCompact_basicClosedSet).image (continuous_apply (⟨v.val, ha⟩ : I a))
    obtain ⟨lo, hlo⟩ := himg.bddBelow
    obtain ⟨hi, hhi⟩ := himg.bddAbove
    refine ⟨lo, hi, fun y hy ↦ ?_⟩
    have hyK : (fun s : I a ↦ y ⟨s.val, hcov ▸ Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) ∈
        basicClosedSet (Set.range (g a)) := by
      rintro _ ⟨j, hj⟩
      rw [← hj]
      exact hy a j
    exact ⟨hlo ⟨_, hyK, rfl⟩, hhi ⟨_, hyK, rfl⟩⟩
  choose lo hi hlu using hbound
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun v ↦ isCompact_Icc (a := lo v) (b := hi v)) hcl fun y hy v _ ↦ hlu v y hy

/-- On a covered variable set, `sparseFeasible I g` is compact when `IsCliqueArchimedean g`. -/
theorem isCompact_sparseFeasible {I : ι → Finset σ} {J : ι → Type*}
    {g : ∀ a : ι, J a → MvPolynomial (I a) ℝ} (hcov : (⋃ a : ι, (I a : Set σ)) = Set.univ)
    (hArch : IsCliqueArchimedean g) : IsCompact (sparseFeasible I g) := by
  let e : (Set.univ → ℝ) ≃ₜ (σ → ℝ) := Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (Equiv.Set.univ σ)
  have heq : sparseFeasible I g = e '' {y : Set.univ → ℝ | ∀ a j,
      0 ≤ eval (fun s : I a ↦ y ⟨s.val, hcov ▸ Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) (g a j)} := by
    ext x
    refine ⟨fun hx ↦ ⟨fun v ↦ x v.val, hx, funext fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨y, hy, hxy⟩ a j
    rw [← hxy]
    exact hy a j
  rw [heq]
  exact (isCompact_cliqueFeasibleOn hArch hcov).image e.continuous

end CorrelativeSparsity

/-! ### Grimm–Netzer–Schweighofer Sparse Putinar Theorem -/

section SparsePutinar

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (F : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ F, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ F, f b a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun b' hb' ↦ hf b' (Finset.mem_insert_of_mem hb'))

private lemma sum_erase_eq_subtype {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (v : ι) (f : ι → M) : ∑ a ∈ Finset.univ.erase v, f a = ∑ a : {a : ι // a ≠ v}, f a.val :=
  Finset.sum_bij (fun a ha ↦ ⟨a, Finset.ne_of_mem_erase ha⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private theorem bridgeReachSet_eq_ne_of_posComp_singleton {ι : Type*} {T : SimpleGraph ι}
    (hT : T.IsTree) {u v : ι} (hadj : T.Adj u v) (hsing : T.bridgeReachSet v u = {v}) :
    T.bridgeReachSet u v = {a : ι | a ≠ v} := by
  ext a
  have hiff := hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hT.isBridge_of_adj hadj) a
  rw [hsing, Set.mem_singleton_iff] at hiff
  simp only [Set.mem_ofPred_eq]
  tauto

private theorem isCorrelativeSparsityDecompOn_induce_ne {σ ι : Type*} {V : Set σ}
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecompOn V T I)
    {u v : ι} (hadj : T.Adj u v) (hsing : T.bridgeReachSet v u = {v}) :
    IsCorrelativeSparsityDecompOn (⋃ a : {a : ι // a ≠ v}, (I a.val : Set σ))
      (T.induce {a : ι | a ≠ v}) (fun a : {a : ι // a ≠ v} ↦ I a.val) := by
  have hreach := bridgeReachSet_eq_ne_of_posComp_singleton hDecomp.isTree hadj hsing
  have htree : (T.induce {a : ι | a ≠ v}).IsTree := by
    rw [← hreach]
    exact hDecomp.isTree.isTree_induce_bridgeReachSet u v
  refine ⟨htree, rfl, fun w ↦ ?_⟩
  have hprec := ((hDecomp.isTree.isTreeCut_bridgeReachSet hadj).preconnected_induce_iff.mp
    (hDecomp.preconnected w)).1
  let e : T.induce ({a : ι | w ∈ I a} ∩ T.bridgeReachSet u v) ≃g
      (T.induce {a : ι | a ≠ v}).induce {a : {a : ι // a ≠ v} | w ∈ I a.val} :=
    { toFun := fun x ↦ ⟨⟨x.val, (Set.ext_iff.mp hreach x.val).mp x.property.2⟩, x.property.1⟩
      invFun := fun y ↦ ⟨y.val.val, y.property,
          (Set.ext_iff.mp hreach y.val.val).mpr y.val.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact e.preconnected_iff.mp hprec

private theorem inter_iUnion_subset_separator {σ ι : Type*} [DecidableEq σ] {V : Set σ}
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecompOn V T I)
    {u v : ι} (hadj : T.Adj u v) (hsing : T.bridgeReachSet v u = {v}) :
    (I v : Set σ) ∩ (⋃ a : {a : ι // a ≠ v}, (I a.val : Set σ)) ⊆ (I u ∩ I v : Finset σ) := by
  intro w ⟨hwv, hwa⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hwa
  have hreach := bridgeReachSet_eq_ne_of_posComp_singleton hDecomp.isTree hadj hsing
  have hcross := ((hDecomp.isTree.isTreeCut_bridgeReachSet hadj).preconnected_induce_iff.mp
    (hDecomp.preconnected w)).2.2
  have hcompl_v : v ∈ (T.bridgeReachSet u v)ᶜ := by
    rw [hDecomp.isTree.connected.preconnected.compl_bridgeReachSet
      (hDecomp.isTree.isBridge_of_adj hadj), hsing]
    rfl
  have huw : u ∈ {b : ι | w ∈ I b} :=
    (hcross ⟨a.val, ha, (Set.ext_iff.mp hreach a.val).mpr a.property⟩ ⟨v, hwv, hcompl_v⟩).1
  exact Finset.mem_inter.mpr ⟨huw, hwv⟩

private theorem exists_separator_poly {σ : Type*} {V' : Set σ} {Iv S : Finset σ}
    {Kv : Set (Iv → ℝ)} (hKv : IsCompact Kv) {Krest : Set (V' → ℝ)} (hKrest : IsCompact Krest)
    (πv : (Iv → ℝ) → (S → ℝ)) (hπv : Continuous πv)
    (πrest : (V' → ℝ) → (S → ℝ)) (hπrest : Continuous πrest)
    (fv : (Iv → ℝ) → ℝ) (hfv : Continuous fv) (Frest : (V' → ℝ) → ℝ) (hFrest : Continuous Frest)
    (hsep : ∀ yv ∈ Kv, ∀ yr ∈ Krest, πv yv = πrest yr → -Frest yr < fv yv) :
    ∃ pS : MvPolynomial S ℝ, (∀ yv ∈ Kv, eval (πv yv) pS < fv yv) ∧
      (∀ yr ∈ Krest, 0 < Frest yr + eval (πrest yr) pS) := by
  classical
  let KS : Set (S → ℝ) := πv '' Kv ∪ πrest '' Krest
  have hKS : IsCompact KS := (hKv.image hπv).union (hKrest.image hπrest)
  rcases KS.eq_empty_or_nonempty with hemp | hKS_ne
  · exact ⟨0, fun _ hy ↦ absurd (Set.mem_union_left _ (Set.mem_image_of_mem πv hy))
        (hemp ▸ Set.notMem_empty _),
      fun _ hy ↦ absurd (Set.mem_union_right _ (Set.mem_image_of_mem πrest hy))
        (hemp ▸ Set.notMem_empty _)⟩
  · have hpt : ∀ z : KS, ∃ c r : ℝ, 0 < r ∧
        (∀ yv ∈ Kv, πv yv ∈ Metric.ball z.val r → c < fv yv) ∧
        (∀ yr ∈ Krest, πrest yr ∈ Metric.ball z.val r → -Frest yr < c) := fun z ↦ by
      have hc_ex : ∃ c : ℝ, (∀ yv ∈ Kv, πv yv = z.val → c < fv yv) ∧
          (∀ yr ∈ Krest, πrest yr = z.val → -Frest yr < c) := by
        by_cases hzv : z.val ∈ πv '' Kv
        · obtain ⟨yv₁, hyv₁, hyveq₁⟩ := hzv
          obtain ⟨yv₀, hy₀, hmin⟩ :=
            (hKv.inter_right (isClosed_singleton.preimage hπv)).exists_isMinOn
              ⟨yv₁, hyv₁, hyveq₁⟩ hfv.continuousOn
          by_cases hzr : z.val ∈ πrest '' Krest
          · obtain ⟨yr₁, hyr₁, hyreq₁⟩ := hzr
            obtain ⟨yr₀, hr₀, hmax⟩ := (hKrest.inter_right
              (isClosed_singleton.preimage hπrest)).exists_isMaxOn
              ⟨yr₁, hyr₁, hyreq₁⟩ hFrest.neg.continuousOn
            have hlt := hsep yv₀ hy₀.1 yr₀ hr₀.1 (hy₀.2.trans hr₀.2.symm)
            refine ⟨(-Frest yr₀ + fv yv₀) / 2, fun _ hyv hyeq ↦ ?_, fun _ hyr hyeq ↦ ?_⟩
            · have h : fv yv₀ ≤ fv _ := hmin ⟨hyv, hyeq⟩
              linarith
            · have h : -Frest _ ≤ -Frest yr₀ := hmax ⟨hyr, hyeq⟩
              linarith
          · refine ⟨fv yv₀ - 1, fun _ hyv hyeq ↦ ?_, fun yr hyr hyeq ↦ (hzr ⟨yr, hyr, hyeq⟩).elim⟩
            have h : fv yv₀ ≤ fv _ := hmin ⟨hyv, hyeq⟩
            linarith
        · obtain ⟨yr₁, hyr₁, hyreq₁⟩ := z.property.resolve_left hzv
          obtain ⟨yr₀, hr₀, hmax⟩ := (hKrest.inter_right
            (isClosed_singleton.preimage hπrest)).exists_isMaxOn
            ⟨yr₁, hyr₁, hyreq₁⟩ hFrest.neg.continuousOn
          refine ⟨-Frest yr₀ + 1, fun yv hyv hyeq ↦ (hzv ⟨yv, hyv, hyeq⟩).elim, fun _ hyr hyeq ↦ ?_⟩
          have h : -Frest _ ≤ -Frest yr₀ := hmax ⟨hyr, hyeq⟩
          linarith
      obtain ⟨c, hcv, hcr⟩ := hc_ex
      have hCv : IsClosed (πv '' (Kv ∩ {yv | fv yv ≤ c})) :=
        ((hKv.inter_right (isClosed_le hfv continuous_const)).image hπv).isClosed
      have hCr : IsClosed (πrest '' (Krest ∩ {yr | c ≤ -Frest yr})) :=
        ((hKrest.inter_right (isClosed_le continuous_const hFrest.neg)).image hπrest).isClosed
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        (hCv.isOpen_compl.inter hCr.isOpen_compl) z.val
        ⟨fun ⟨yv, ⟨hyv, hle⟩, hyeq⟩ ↦ (hcv yv hyv hyeq).not_ge hle,
         fun ⟨yr, ⟨hyr, hle⟩, hyeq⟩ ↦ (hcr yr hyr hyeq).not_ge hle⟩
      refine ⟨c, r, hr_pos, fun yv hyv hball ↦ ?_, fun yr hyr hball ↦ ?_⟩
      · by_contra! hle
        exact (hr_sub hball).1 ⟨yv, ⟨hyv, hle⟩, rfl⟩
      · by_contra! hle
        exact (hr_sub hball).2 ⟨yr, ⟨hyr, hle⟩, rfl⟩
    choose cz rz hrz_pos hzv_gt hzr_lt using hpt
    obtain ⟨F, hF⟩ := hKS.elim_finite_subcover (fun z : KS ↦ Metric.ball z.val (rz z))
      (fun _ ↦ Metric.isOpen_ball) fun w hw ↦
        Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrz_pos ⟨w, hw⟩)⟩
    let d : KS → (S → ℝ) → ℝ := fun z w ↦ max (rz z - dist w z.val) 0
    have hd_cont : ∀ z : KS, Continuous (d z) := fun z ↦
      Continuous.max (continuous_const.sub (continuous_id.dist continuous_const)) continuous_const
    have hd_pos : ∀ z w, 0 < d z w ↔ w ∈ Metric.ball z.val (rz z) := fun z w ↦ by
      simp [d, Metric.mem_ball, sub_pos]
    let ψ : (S → ℝ) → ℝ := fun w ↦ ∑ z ∈ F, d z w
    have hψ_cont : Continuous ψ := continuous_sum_finset F d fun z _ ↦ hd_cont z
    have hψ_pos : ∀ w ∈ KS, 0 < ψ w := fun w hw ↦ by
      have hwU := hF hw
      simp only [Set.mem_iUnion] at hwU
      obtain ⟨z, hzF, hzw⟩ := hwU
      exact Finset.sum_pos' (fun z' _ ↦ le_max_right _ _) ⟨z, hzF, (hd_pos z w).mpr hzw⟩
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hKS.exists_isMinOn hKS_ne hψ_cont.continuousOn
    let φ : C(S → ℝ, ℝ) :=
      { toFun := fun w ↦ (∑ z ∈ F, cz z * d z w) / max (ψ w) (ψ w₀ / 2)
        continuous_toFun := (continuous_sum_finset F (fun z w ↦ cz z * d z w) fun z _ ↦
          continuous_const.mul (hd_cont z)).div (hψ_cont.max continuous_const)
          fun w ↦ (lt_of_lt_of_le (half_pos (hψ_pos w₀ hw₀_mem)) (le_max_right _ _)).ne' }
    have hφ_eq : ∀ w ∈ KS, φ w = (∑ z ∈ F, cz z * d z w) / ψ w := fun w hw ↦ by
      simp [φ, max_eq_left ((half_lt_self (hψ_pos w₀ hw₀_mem)).le.trans (hw₀_min hw))]
    have hφ_lt : ∀ (w : S → ℝ), w ∈ KS → ∀ a : ℝ,
        (∀ z ∈ F, w ∈ Metric.ball z.val (rz z) → cz z < a) → φ w < a := fun w hwKS a ha ↦ by
      rw [hφ_eq w hwKS, div_lt_iff₀ (hψ_pos w hwKS)]
      have hwU := hF hwKS
      simp only [Set.mem_iUnion] at hwU
      obtain ⟨z₀, hz₀F, hz₀⟩ := hwU
      calc ∑ z ∈ F, cz z * d z w < ∑ z ∈ F, a * d z w := Finset.sum_lt_sum (fun z hz ↦ by
              by_cases hdz : d z w = 0
              · simp [hdz]
              · have hdz_pos := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hdz)
                exact mul_le_mul_of_nonneg_right
                  (ha z hz ((hd_pos z w).mp hdz_pos)).le hdz_pos.le)
            ⟨z₀, hz₀F, mul_lt_mul_of_pos_right (ha z₀ hz₀F hz₀) ((hd_pos z₀ w).mpr hz₀)⟩
        _ = a * ψ w := (Finset.mul_sum F (fun z ↦ d z w) a).symm
    have hφ_gt : ∀ (w : S → ℝ), w ∈ KS → ∀ a : ℝ,
        (∀ z ∈ F, w ∈ Metric.ball z.val (rz z) → a < cz z) → a < φ w := fun w hwKS a ha ↦ by
      rw [hφ_eq w hwKS, lt_div_iff₀ (hψ_pos w hwKS)]
      have hwU := hF hwKS
      simp only [Set.mem_iUnion] at hwU
      obtain ⟨z₀, hz₀F, hz₀⟩ := hwU
      calc a * ψ w = ∑ z ∈ F, a * d z w := Finset.mul_sum F (fun z ↦ d z w) a
        _ < ∑ z ∈ F, cz z * d z w := Finset.sum_lt_sum (fun z hz ↦ by
              by_cases hdz : d z w = 0
              · simp [hdz]
              · have hdz_pos := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hdz)
                exact mul_le_mul_of_nonneg_right
                  (ha z hz ((hd_pos z w).mp hdz_pos)).le hdz_pos.le)
            ⟨z₀, hz₀F, mul_lt_mul_of_pos_right (ha z₀ hz₀F hz₀) ((hd_pos z₀ w).mpr hz₀)⟩
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ : ∃ ε₁ > 0, ∀ yv ∈ Kv, ε₁ ≤ fv yv - φ (πv yv) := by
      rcases Kv.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun _ hy ↦ (hemp ▸ hy).elim⟩
      · obtain ⟨yv₀, hy₀, hmin⟩ :=
          hKv.exists_isMinOn hne (hfv.sub (φ.continuous.comp hπv)).continuousOn
        exact ⟨fv yv₀ - φ (πv yv₀), sub_pos.mpr (hφ_lt (πv yv₀)
          (Set.mem_union_left _ (Set.mem_image_of_mem πv hy₀)) _ fun z _ ↦ hzv_gt z yv₀ hy₀),
          fun _ hy ↦ hmin hy⟩
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ : ∃ ε₂ > 0, ∀ yr ∈ Krest, ε₂ ≤ Frest yr + φ (πrest yr) := by
      rcases Krest.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun _ hy ↦ (hemp ▸ hy).elim⟩
      · obtain ⟨yr₀, hr₀, hmin⟩ :=
          hKrest.exists_isMinOn hne (hFrest.add (φ.continuous.comp hπrest)).continuousOn
        exact ⟨Frest yr₀ + φ (πrest yr₀), by
          linarith [hφ_gt (πrest yr₀) (Set.mem_union_right _ (Set.mem_image_of_mem πrest hr₀))
            _ fun z _ ↦ hzr_lt z yr₀ hr₀], fun _ hy ↦ hmin hy⟩
    let alg : MvPolynomial S ℝ →ₐ[ℝ] C(S → ℝ, ℝ) :=
      MvPolynomial.aeval fun s : S ↦ ⟨fun w : S → ℝ ↦ w s, continuous_apply s⟩
    have halg : ∀ (p : MvPolynomial S ℝ) (w : S → ℝ), alg p w = eval w p := fun p w ↦ by
      induction p using MvPolynomial.induction_on with
      | C r => simp [alg] | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p s hp => simp [alg, map_mul, hp]
    have hsep_alg : alg.range.SeparatesPoints := fun w₁ w₂ hw ↦ by
      obtain ⟨s, hs⟩ : ∃ s : S, w₁ s ≠ w₂ s := by
        by_contra hall
        push Not at hall
        exact hw (funext hall)
      exact ⟨alg (X s), ⟨alg (X s), ⟨X s, rfl⟩, rfl⟩, by simpa [halg] using hs⟩
    obtain ⟨_, ⟨pS, rfl⟩, hap⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hsep_alg φ hKS (lt_min hε₁_pos hε₂_pos)
    refine ⟨pS, fun yv hyv ↦ ?_, fun yr hyr ↦ ?_⟩
    · have hw := hap (πv yv) (Set.mem_union_left _ (Set.mem_image_of_mem πv hyv))
      simp only [Real.norm_eq_abs, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, halg] at hw
      linarith [(abs_lt.mp hw).2, hε₁ yv hyv, min_le_left ε₁ ε₂]
    · have hw := hap (πrest yr) (Set.mem_union_right _ (Set.mem_image_of_mem πrest hyr))
      simp only [Real.norm_eq_abs, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, halg] at hw
      linarith [(abs_lt.mp hw).1, hε₂ yr hyr, min_le_right ε₁ ε₂]

/-- **Grimm–Netzer–Schweighofer Sparse Putinar Theorem** on any covered variable subset `V : Set σ`
(without requiring `[Finite σ]` or finite constraint families `J a`). -/
theorem sparse_putinar_on {σ : Type*} :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {V : Set σ}
      {T : SimpleGraph ι} {I : ι → Finset σ},
      Fintype.card ι = n → IsCorrelativeSparsityDecompOn V T I →
      ∀ {J : ι → Type*} (g : ∀ a, J a → MvPolynomial (I a) ℝ),
      IsCliqueArchimedean g → ∀ (f_a : ∀ a, MvPolynomial (I a) ℝ),
      (∀ x ∈ sparseFeasible I g, 0 < eval x (∑ a, cliqueLift I a (f_a a))) →
      ∃ q : ∀ a, MvPolynomial (I a) ℝ,
        (∀ a, q a ∈ AddSubmonoid.quadraticModuleClosure (Set.range (g a))) ∧
        ∑ a, cliqueLift I a (f_a a) = ∑ a, cliqueLift I a (q a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ V T I hn hDecomp J g hArch f_a hf
    classical
    rcases subsingleton_or_nontrivial ι with hsub | hnt
    · obtain ⟨a₀⟩ := ‹Nonempty ι›
      have ha₀ : ∀ a : ι, a = a₀ := fun a ↦ Subsingleton.elim a a₀
      have hpos : ∀ y ∈ basicClosedSet (AddSubmonoid.quadraticModuleClosure (Set.range (g a₀)) :
          Set (MvPolynomial (I a₀) ℝ)), 0 < eval y (f_a a₀) := fun y hy ↦ by
        rw [basicClosedSet_quadraticModuleClosure] at hy
        let x : σ → ℝ := fun s ↦ if hs : s ∈ I a₀ then y ⟨s, hs⟩ else 0
        have hx_eq : (fun s : I a₀ ↦ x s.val) = y := funext fun s ↦ by simp [x, s.property]
        have hfx := hf x fun a j ↦ by
          obtain rfl := ha₀ a
          rw [hx_eq]
          exact hy _ ⟨j, rfl⟩
        rw [Fintype.sum_eq_single a₀ (fun a ha ↦ (ha (ha₀ a)).elim), eval_cliqueLift, hx_eq] at hfx
        exact hfx
      exact ⟨f_a, fun a ↦ (ha₀ a).symm ▸
        mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule (hArch a₀) hpos, rfl⟩
    · obtain ⟨r₀⟩ := ‹Nonempty ι›
      obtain ⟨u, v, hadj, _, hsing⟩ := hDecomp.isTree.exists_oriented_bridge_posComp_singleton r₀
      let ι' := {a : ι // a ≠ v}
      have hne' : Nonempty ι' := ⟨⟨u, hadj.ne⟩⟩
      let I' : ι' → Finset σ := fun a ↦ I a.val
      let V' : Set σ := ⋃ a : ι', (I' a : Set σ)
      have hDecomp' := isCorrelativeSparsityDecompOn_induce_ne hDecomp hadj hsing
      let g' : ∀ a : ι', J a.val → MvPolynomial (I' a) ℝ := fun a ↦ g a.val
      have hArch' : IsCliqueArchimedean g' := fun a ↦ hArch a.val
      let S : Finset σ := I u ∩ I v
      have hSV' : (S : Set σ) ⊆ V' := by
        dsimp only [S]
        rw [Finset.coe_inter]
        exact Set.inter_subset_left.trans
          (Set.subset_iUnion (fun a : ι' ↦ (I' a : Set σ)) ⟨u, hadj.ne⟩)
      have hinter_sub := inter_iUnion_subset_separator hDecomp hadj hsing
      let Kv : Set (I v → ℝ) := basicClosedSet (Set.range (g v))
      have hKv : IsCompact Kv := by
        dsimp only [Kv]
        rw [← basicClosedSet_quadraticModuleClosure]
        exact (hArch v).isCompact_basicClosedSet
      let Krest : Set (V' → ℝ) := {y : V' → ℝ | ∀ (a : ι') (j : J a.val),
        0 ≤ eval (fun s : I' a ↦ y ⟨s.val, Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) (g' a j)}
      let πv : (I v → ℝ) → (S → ℝ) := fun y s ↦ y ⟨s.val, Finset.inter_subset_right s.property⟩
      let πrest : (V' → ℝ) → (S → ℝ) := fun y s ↦ y ⟨s.val, hSV' s.property⟩
      let Frest : (V' → ℝ) → ℝ := fun y ↦
        ∑ a : ι', eval (fun s : I' a ↦ y ⟨s.val, Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) (f_a a.val)
      have hsep : ∀ yv ∈ Kv, ∀ yr ∈ Krest, πv yv = πrest yr → -Frest yr < eval yv (f_a v) := by
        intro yv hyv yr hyr hπ
        let x : σ → ℝ := fun s ↦
          if hs1 : s ∈ I v then yv ⟨s, hs1⟩ else if hs2 : s ∈ V' then yr ⟨s, hs2⟩ else 0
        have hxv : (fun s : I v ↦ x s.val) = yv := funext fun s ↦ by simp [x, s.property]
        have hx_rest : ∀ (s : σ) (hs : s ∈ V'), x s = yr ⟨s, hs⟩ := fun s hs ↦ by
          by_cases hsv : s ∈ I v
          · have heq := congrFun hπ ⟨s, hinter_sub ⟨hsv, hs⟩⟩
            simp only [x, hsv, ↓reduceDIte, πv, πrest] at heq ⊢
            exact heq
          · simp [x, hsv, hs]
        have hfx := hf x fun a j ↦ by
          by_cases hav : a = v
          · subst hav
            rw [hxv]
            exact hyv _ ⟨j, rfl⟩
          · have hxa : (fun s : I a ↦ x s.val) =
                (fun s : I' ⟨a, hav⟩ ↦ yr ⟨s.val, Set.mem_iUnion.mpr ⟨⟨a, hav⟩, s.property⟩⟩) :=
              funext fun s ↦ hx_rest s.val (Set.mem_iUnion.mpr ⟨⟨a, hav⟩, s.property⟩)
            rw [hxa]
            exact hyr ⟨a, hav⟩ j
        have hsum_eq : ∑ a : ι', eval x (cliqueLift I a.val (f_a a.val)) = Frest yr :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [eval_cliqueLift]
            have hxa : (fun s : I a.val ↦ x s.val) =
                (fun s : I' a ↦ yr ⟨s.val, Set.mem_iUnion.mpr ⟨a, s.property⟩⟩) :=
              funext fun s ↦ hx_rest s.val (Set.mem_iUnion.mpr ⟨a, s.property⟩)
            rw [hxa]
        rw [map_sum, ← Finset.add_sum_erase Finset.univ
          (fun a ↦ eval x (cliqueLift I a (f_a a))) (Finset.mem_univ v),
          sum_erase_eq_subtype v, eval_cliqueLift, hxv, hsum_eq] at hfx
        linarith
      obtain ⟨pS, hpS_v, hpS_r⟩ := exists_separator_poly hKv
        (isCompact_cliqueFeasibleOn hArch' rfl) πv (continuous_pi fun _ ↦ continuous_apply _)
        πrest (continuous_pi fun _ ↦ continuous_apply _) (fun y ↦ eval y (f_a v))
        (MvPolynomial.continuous_eval _) Frest (continuous_sum_finset Finset.univ _ fun _ _ ↦
          (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ ↦ continuous_apply _)) hsep
      let pSv : MvPolynomial (I v) ℝ :=
        MvPolynomial.rename (Set.inclusion Finset.inter_subset_right) pS
      let pSu : MvPolynomial (I u) ℝ :=
        MvPolynomial.rename (Set.inclusion Finset.inter_subset_left) pS
      have hqv_mem : f_a v - pSv ∈ AddSubmonoid.quadraticModuleClosure (Set.range (g v)) :=
        mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule (hArch v) fun y hy ↦ by
          rw [basicClosedSet_quadraticModuleClosure] at hy
          have heval_pSv : eval y pSv = eval (πv y) pS := by
            simp [pSv, MvPolynomial.eval_rename, πv, Function.comp_def, Set.inclusion]
            rfl
          rw [map_sub, sub_pos, heval_pSv]
          exact hpS_v y hy
      let pSu_at : ∀ a : ι', MvPolynomial (I a.val) ℝ :=
          fun a ↦ if h : a.val = u then h ▸ pSu else 0
      have hlift_pSu_at : ∀ a : ι', cliqueLift I' a (pSu_at a) =
          if a = ⟨u, hadj.ne⟩ then cliqueLift I u pSu else 0 := fun a ↦ by
        by_cases hau : a.val = u
        · have haeq : a = ⟨u, hadj.ne⟩ := Subtype.ext hau
          subst haeq
          simp [pSu_at, I']
          rfl
        · simp [pSu_at, hau, show a ≠ ⟨u, hadj.ne⟩ from fun h ↦ hau (congrArg Subtype.val h)]
      let f_a' : ∀ a : ι', MvPolynomial (I' a) ℝ := fun a ↦ f_a a.val + pSu_at a
      have hrest_pos : ∀ x ∈ sparseFeasible I' g',
          0 < eval x (∑ a : ι', cliqueLift I' a (f_a' a)) := fun x hx ↦ by
        let yr : V' → ℝ := fun s ↦ x s.val
        have heval_f' : eval x (∑ a : ι', cliqueLift I' a (f_a' a)) =
            Frest yr + eval (πrest yr) pS := by
          simp only [f_a', map_add, Finset.sum_add_distrib, map_sum, hlift_pSu_at,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1
          · exact Finset.sum_congr rfl fun a _ ↦ by simp [yr]
          · simp [pSu, cliqueLift_def, MvPolynomial.eval_rename, πrest, yr, Function.comp_def]
            rfl
        rw [heval_f']
        exact hpS_r yr (fun a j ↦ hx a j)
      have hcard' : Fintype.card ι' < n := by
        rw [← hn, show Fintype.card ι' = (Finset.univ.erase v).card by
          rw [Fintype.card_subtype, Finset.filter_ne']]
        exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)
      obtain ⟨q', hq'_mem, hq'_eq⟩ :=
        ih (Fintype.card ι') hcard' rfl hDecomp' g' hArch' f_a' hrest_pos
      refine ⟨fun a ↦ if h : a = v then h ▸ (f_a v - pSv) else q' ⟨a, h⟩, fun a ↦ ?_, ?_⟩
      · by_cases hav : a = v
        · subst hav
          simpa using hqv_mem
        · simp only [hav, ↓reduceDIte]
          exact hq'_mem ⟨a, hav⟩
      · have hsplit_rhs : ∑ a : ι, cliqueLift I a
            (if h : a = v then h ▸ (f_a v - pSv) else q' ⟨a, h⟩) =
            cliqueLift I v (f_a v - pSv) + ∑ a : ι', cliqueLift I' a (q' a) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), sum_erase_eq_subtype v]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [a.property]
            rfl
        have hsplit_lhs : ∑ a : ι, cliqueLift I a (f_a a) =
            cliqueLift I v (f_a v) + ∑ a : ι', cliqueLift I' a (f_a a.val) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), sum_erase_eq_subtype v]
          rfl
        have hsum_f' : ∑ a : ι', cliqueLift I' a (f_a' a) =
            (∑ a : ι', cliqueLift I' a (f_a a.val)) + cliqueLift I u pSu := by
          simp only [f_a', map_add, Finset.sum_add_distrib, hlift_pSu_at, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        have hlift_pS : cliqueLift I v pSv = cliqueLift I u pSu := by
          simp only [cliqueLift_def, pSv, pSu, MvPolynomial.rename_rename]
          rfl
        rw [hsplit_rhs, ← hq'_eq, hsum_f', map_sub, hsplit_lhs, hlift_pS]
        ring

/-- **Grimm–Netzer–Schweighofer Sparse Putinar Theorem**. -/
theorem sparse_putinar {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J : ι → Type*} [∀ a, Finite (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (hArch : IsCliqueArchimedean g) {f : MvPolynomial σ ℝ} (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hf_eq : f = ∑ a, cliqueLift I a (f_a a))
    (hf_pos : ∀ x ∈ sparseFeasible I g, 0 < eval x f) :
    ∃ q : ∀ a, MvPolynomial (I a) ℝ,
      (∀ a, q a ∈ AddSubmonoid.quadraticModuleClosure (Set.range (g a))) ∧
      f = ∑ a, cliqueLift I a (q a) := by
  have _ : Finite σ := inferInstance
  have _ : ∀ a, Finite (J a) := inferInstance
  obtain ⟨q, hqm, hqe⟩ := sparse_putinar_on (Fintype.card ι) rfl hDecomp.on_univ g hArch f_a
    (fun x hx ↦ hf_eq ▸ hf_pos x hx)
  exact ⟨q, hqm, hf_eq.trans hqe⟩

/-- **Quadratic-Module Equality Characterization**: adding `±h e` yields `q + ∑ e, τ e * h e`. -/
theorem mem_quadraticModuleClosure_union_neg_iff {σ J H : Type*}
    (g : J → MvPolynomial σ ℝ) (h : H → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ) :
    p ∈ AddSubmonoid.quadraticModuleClosure
        (Set.range g ∪ Set.range h ∪ Set.range (fun e ↦ -h e)) ↔
      ∃ q ∈ AddSubmonoid.quadraticModuleClosure (Set.range g),
        ∃ τ : H →₀ MvPolynomial σ ℝ, p = q + ∑ e ∈ τ.support, τ e * h e := by
  classical
  constructor
  · intro hp
    let M : AddSubmonoid (MvPolynomial σ ℝ) :=
      { carrier := {p | ∃ q ∈ AddSubmonoid.quadraticModuleClosure (Set.range g),
          ∃ τ : H →₀ MvPolynomial σ ℝ, p = q + ∑ e ∈ τ.support, τ e * h e}
        zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨q₁, hq₁, τ₁, rfl⟩ ⟨q₂, hq₂, τ₂, rfl⟩
          refine ⟨q₁ + q₂, add_mem hq₁ hq₂, τ₁ + τ₂, ?_⟩
          have hs : ∀ (τ : H →₀ MvPolynomial σ ℝ) {S : Finset H}, τ.support ⊆ S →
              ∑ e ∈ τ.support, τ e * h e = ∑ e ∈ S, τ e * h e := fun τ S hS ↦
            Finset.sum_subset hS fun e _ he ↦ by rw [Finsupp.notMem_support_iff.mp he, zero_mul]
          rw [hs (τ₁ + τ₂) Finsupp.support_add,
            hs τ₁ (S := τ₁.support ∪ τ₂.support) Finset.subset_union_left,
            hs τ₂ (S := τ₁.support ∪ τ₂.support) Finset.subset_union_right]
          simp only [FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          abel }
    have hM_qm : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨1, (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem, 0, by simp⟩, by
        rintro a _ ⟨q, hq, τ, rfl⟩
        let τ' : H →₀ MvPolynomial σ ℝ := τ.mapRange (fun t ↦ a ^ 2 * t) (by simp)
        refine ⟨a ^ 2 * q,
          (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).sq_mul_mem a hq, τ', ?_⟩
        rw [mul_add, Finset.sum_subset Finsupp.support_mapRange fun e _ he ↦ by
            rw [Finsupp.notMem_support_iff.mp he, zero_mul], Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun e _ ↦ by simp [τ', mul_assoc]⟩
    refine (AddSubmonoid.quadraticModuleClosure_le_iff hM_qm).mpr ?_ hp
    rintro y ((⟨j, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩)
    · exact ⟨g j, AddSubmonoid.subset_quadraticModuleClosure _ ⟨j, rfl⟩, 0, by simp⟩
    · exact ⟨0, zero_mem _, Finsupp.single e 1, by simp⟩
    · exact ⟨0, zero_mem _, Finsupp.single e (-1), by simp⟩
  · rintro ⟨q, hq, τ, rfl⟩
    let M := AddSubmonoid.quadraticModuleClosure
      (Set.range g ∪ Set.range h ∪ Set.range (fun e ↦ -h e))
    have hqm : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
    refine add_mem ((AddSubmonoid.quadraticModuleClosure_le_iff hqm).mpr
      (fun _ hy ↦ AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inl hy))) hq)
      (sum_mem fun e _ ↦ ?_)
    have hid : (C (2⁻¹ : ℝ) * (τ e + 1)) ^ 2 * h e +
        (C (2⁻¹ : ℝ) * (τ e - 1)) ^ 2 * (-h e) = τ e * h e := by
      have hsq : (C (2⁻¹ : ℝ) : MvPolynomial σ ℝ) ^ 2 = C (4⁻¹ : ℝ) := by
        rw [← map_pow]
        norm_num
      have hC4 : (C (4⁻¹ : ℝ) : MvPolynomial σ ℝ) * 4 = 1 := by
        rw [← map_ofNat C 4, ← map_mul]
        norm_num
      calc _ = C (4⁻¹ : ℝ) * ((τ e + 1) ^ 2 - (τ e - 1) ^ 2) * h e := by
              rw [mul_pow, mul_pow, hsq]
              ring
        _ = (C (4⁻¹ : ℝ) * 4) * (τ e * h e) := by ring
        _ = τ e * h e := by rw [hC4, one_mul]
    exact hid ▸ add_mem
      (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inr ⟨e, rfl⟩))))
      (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (Or.inr ⟨e, rfl⟩)))

/-- The equality-and-inequality feasible locus. -/
@[expose] def sparseEqFeasible {σ ι : Type*} (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ) : Set (σ → ℝ) :=
  {x : σ → ℝ | x ∈ sparseFeasible I g ∧ ∀ a e, eval (fun v : I a ↦ x v.val) (h a e) = 0}

theorem sparseEqFeasible_def {σ ι : Type*} (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ) :
    sparseEqFeasible I g h = {x : σ → ℝ | x ∈ sparseFeasible I g ∧
      ∀ a e, eval (fun v : I a ↦ x v.val) (h a e) = 0} := rfl

@[simp, grind =] theorem mem_sparseEqFeasible_iff {σ ι : Type*} {I : ι → Finset σ} {J H : ι → Type*}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ} {x : σ → ℝ} :
    x ∈ sparseEqFeasible I g h ↔
      x ∈ sparseFeasible I g ∧ ∀ a e, eval (fun v : I a ↦ x v.val) (h a e) = 0 := Iff.rfl

private noncomputable def eqAugGenerators {σ ι : Type*} {I : ι → Finset σ} {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ) :
    ∀ a, J a ⊕ H a ⊕ H a → MvPolynomial (I a) ℝ :=
  fun a ↦ Sum.elim (g a) (Sum.elim (h a) (fun e ↦ -h a e))

private lemma range_eqAugGenerators {σ ι : Type*} {I : ι → Finset σ} {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ) (a : ι) :
    Set.range (eqAugGenerators g h a) =
      Set.range (g a) ∪ Set.range (h a) ∪ Set.range (fun e ↦ -h a e) := by
  ext p
  simp only [eqAugGenerators, Set.mem_range, Set.mem_union, Sum.exists, Sum.elim_inl,
    Sum.elim_inr]
  tauto

private lemma sparseEqFeasible_eq_sparseFeasible_eqAug {σ ι : Type*} (I : ι → Finset σ)
    {J H : ι → Type*} (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ) :
    sparseEqFeasible I g h = sparseFeasible I (eqAugGenerators g h) := by
  ext x
  simp only [mem_sparseEqFeasible_iff, mem_sparseFeasible_iff, eqAugGenerators]
  refine ⟨fun ⟨hg, hh⟩ a x' ↦ ?_, fun hall ↦ ⟨fun a j ↦ hall a (Sum.inl j), fun a e ↦ ?_⟩⟩
  · rcases x' with j | e | e
    · exact hg a j
    · exact (hh a e).ge
    · simp [(hh a e).le]
  · have h1 := hall a (Sum.inr (Sum.inl e))
    have h2 := hall a (Sum.inr (Sum.inr e))
    simp only [Sum.elim_inr, Sum.elim_inl, map_neg, neg_nonneg] at h1 h2
    exact le_antisymm h2 h1

theorem isCompact_sparseEqFeasible {σ ι : Type*} {I : ι → Finset σ} {J H : ι → Type*}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    (hcov : (⋃ a : ι, (I a : Set σ)) = Set.univ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g a) ∪ Set.range (h a) ∪
      Set.range (fun e ↦ -h a e))).IsArchimedeanQuadraticModule) :
    IsCompact (sparseEqFeasible I g h) := by
  rw [sparseEqFeasible_eq_sparseFeasible_eqAug]
  refine isCompact_sparseFeasible hcov fun a ↦ ?_
  rw [range_eqAugGenerators]
  exact hArch a

/-- **Equality-Constrained Sparse Putinar Theorem**. -/
theorem sparse_putinar_with_eq {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Finite (J a)] [∀ a, Finite (H a)]
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g a) ∪ Set.range (h a) ∪
      Set.range (fun e ↦ -h a e))).IsArchimedeanQuadraticModule)
    {f : MvPolynomial σ ℝ} (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hf_eq : f = ∑ a, cliqueLift I a (f_a a))
    (hf_pos : ∀ x ∈ sparseEqFeasible I g h, 0 < eval x f) :
    ∃ (q : ∀ a, MvPolynomial (I a) ℝ) (τ : ∀ a, H a →₀ MvPolynomial (I a) ℝ),
      (∀ a, q a ∈ AddSubmonoid.quadraticModuleClosure (Set.range (g a))) ∧
      f = ∑ a, cliqueLift I a (q a + ∑ e ∈ (τ a).support, τ a e * h a e) := by
  have hArch_aug : IsCliqueArchimedean (eqAugGenerators g h) := fun a ↦ by
    rw [range_eqAugGenerators]
    exact hArch a
  obtain ⟨q_aug, hq_aug_mem, hq_aug_eq⟩ := sparse_putinar hDecomp (eqAugGenerators g h)
    hArch_aug f_a hf_eq
    (fun x hx ↦ hf_pos x (by rwa [sparseEqFeasible_eq_sparseFeasible_eqAug]))
  choose q hq_mem τ hq_eq using fun a ↦
    (mem_quadraticModuleClosure_union_neg_iff (g a) (h a) (q_aug a)).mp
      (range_eqAugGenerators g h a ▸ hq_aug_mem a)
  exact ⟨q, τ, hq_mem, hq_aug_eq.trans (Finset.sum_congr rfl fun a _ ↦
    congrArg (cliqueLift I a) (hq_eq a))⟩

end SparsePutinar

/-! ### Concrete Witnesses -/

section Witnesses

/-- Standard 2-clique path decomposition `{0, 1}, {1, 2}` on `Fin 3`. -/
@[expose] def boxCliques23 : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]

theorem boxCliques23_def : boxCliques23 = ![{0, 1}, {1, 2}] := rfl

/-- Coordinate unit-interval constraints `1 - X_v^2` on `boxCliques23` cutting out `[-1, 1]^3`. -/
@[expose] noncomputable def boxCliqueConstraints23 (a : Fin 2) :
    boxCliques23 a → MvPolynomial (boxCliques23 a) ℝ := fun v ↦ 1 - X v ^ 2

theorem boxCliqueConstraints23_def (a : Fin 2) :
    boxCliqueConstraints23 a = fun v : boxCliques23 a ↦ 1 - X v ^ 2 := rfl

/-- Positive witness: `({0, 1}, {1, 2})` on `pathGraph 2` is a correlative sparsity decomp. -/
theorem isCorrelativeSparsityDecomp_fin2_fin3 :
    IsCorrelativeSparsityDecomp (SimpleGraph.pathGraph 2) boxCliques23 := by
  refine ⟨SimpleGraph.isTree_pathGraph_add_one 1, ?_, fun v ↦ ?_⟩
  · ext i
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨0, by simp [boxCliques23]⟩
    · exact ⟨0, by simp [boxCliques23]⟩
    · exact ⟨1, by simp [boxCliques23]⟩
  · rintro ⟨ax, hx⟩ ⟨ay, hy⟩
    fin_cases v
    · have hax : ax = 0 := by
        fin_cases ax
        · rfl
        · simp [boxCliques23] at hx
      have hay : ay = 0 := by
        fin_cases ay
        · rfl
        · simp [boxCliques23] at hy
      subst hax hay
      exact SimpleGraph.Reachable.refl _
    · by_cases hxy : ax = ay
      · subst hxy
        exact SimpleGraph.Reachable.refl _
      · have hadj : ((SimpleGraph.pathGraph 2).induce
            {a : Fin 2 | (1 : Fin 3) ∈ boxCliques23 a}).Adj ⟨ax, hx⟩ ⟨ay, hy⟩ := by
          fin_cases ax
          · fin_cases ay
            · exact absurd rfl hxy
            · simp [SimpleGraph.pathGraph_adj]
          · fin_cases ay
            · simp [SimpleGraph.pathGraph_adj]
            · exact absurd rfl hxy
        exact hadj.reachable
    · have hax : ax = 1 := by
        fin_cases ax
        · simp [boxCliques23] at hx
        · rfl
      have hay : ay = 1 := by
        fin_cases ay
        · simp [boxCliques23] at hy
        · rfl
      subst hax hay
      exact SimpleGraph.Reachable.refl _

/-- Positive witness: `1 - X_v^2` on `boxCliques23` satisfies `IsCliqueArchimedean`. -/
theorem isCliqueArchimedean_box_fin2_fin3 : IsCliqueArchimedean boxCliqueConstraints23 := by
  intro a
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  refine ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, fun v ↦ ⟨1, ?_⟩⟩
  simpa [boxCliqueConstraints23] using
    AddSubmonoid.subset_quadraticModuleClosure (Set.range (boxCliqueConstraints23 a)) ⟨v, rfl⟩

/-- Positive `sparse_putinar` witness: `3 - X_0 * X_1 - X_1 * X_2` on `[-1, 1]^3`. -/
example :
    let f : MvPolynomial (Fin 3) ℝ := (3 : MvPolynomial (Fin 3) ℝ) - X 0 * X 1 - X 1 * X 2
    ∃ q : ∀ a : Fin 2, MvPolynomial (boxCliques23 a) ℝ,
      (∀ a, q a ∈ AddSubmonoid.quadraticModuleClosure (Set.range (boxCliqueConstraints23 a))) ∧
      f = ∑ a, cliqueLift boxCliques23 a (q a) := by
  intro f
  let x0 : boxCliques23 0 := ⟨0, by simp [boxCliques23]⟩
  let x1 : boxCliques23 0 := ⟨1, by simp [boxCliques23]⟩
  let y1 : boxCliques23 1 := ⟨1, by simp [boxCliques23]⟩
  let y2 : boxCliques23 1 := ⟨2, by simp [boxCliques23]⟩
  let f_a : ∀ a : Fin 2, MvPolynomial (boxCliques23 a) ℝ :=
    fun a ↦ match a with
      | 0 => 3 - X x0 * X x1
      | 1 => -(X y1 * X y2)
  have hf_eq : f = ∑ a, cliqueLift boxCliques23 a (f_a a) := by
    rw [Fin.sum_univ_two]
    simp only [f, f_a, map_sub, map_ofNat, map_mul, map_neg, cliqueLift_X]
    ring
  have hf_pos : ∀ x ∈ sparseFeasible boxCliques23 boxCliqueConstraints23, 0 < eval x f := by
    intro x hx
    have hb : ∀ (a : Fin 2) (v : boxCliques23 a), x v.val ^ 2 ≤ 1 := fun a v ↦ by
      have h0 := hx a v
      simpa [boxCliqueConstraints23, sub_nonneg] using h0
    have h01 : x 0 * x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0 - x 1), hb 0 x0, hb 0 x1]
    have h12 : x 1 * x 2 ≤ 1 := by nlinarith [sq_nonneg (x 1 - x 2), hb 1 y1, hb 1 y2]
    simp only [f, map_sub, map_ofNat, map_mul, eval_X]
    linarith
  exact sparse_putinar isCorrelativeSparsityDecomp_fin2_fin3 boxCliqueConstraints23
    isCliqueArchimedean_box_fin2_fin3 f_a hf_eq hf_pos

/-- Negative witness: dropping box constraints yields `sumSq`, which fails `IsCliqueArchimedean`. -/
theorem not_isCliqueArchimedean_sumSq_fin2_fin3 :
    ¬ IsCliqueArchimedean
      (fun a : Fin 2 ↦ (Empty.elim : Empty → MvPolynomial (boxCliques23 a) ℝ)) := by
  intro hArch
  obtain ⟨N, hN⟩ := (hArch 0).2 (X ⟨0, by simp [boxCliques23]⟩)
  have hx : (fun _ : boxCliques23 0 ↦ (N : ℝ) + 1) ∈ basicClosedSet
      (AddSubmonoid.quadraticModuleClosure
        (Set.range (Empty.elim : Empty → MvPolynomial (boxCliques23 0) ℝ)) :
        Set (MvPolynomial (boxCliques23 0) ℝ)) := by
    rw [basicClosedSet_quadraticModuleClosure]
    rintro _ ⟨e, _⟩
    exact e.elim
  have hge := hx _ hN
  simp only [map_sub, map_natCast, eval_X] at hge
  nlinarith

/-- Negative witness: `I' = ![{0, 1}, {1, 2}, {0, 2}]` on `pathGraph 3` fails RIP at `0`. -/
theorem not_isCorrelativeSparsityDecomp_rip_failure :
    ¬ IsCorrelativeSparsityDecomp (SimpleGraph.pathGraph 3)
      (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) := by
  intro hDecomp
  obtain ⟨p⟩ := hDecomp.2.2 (0 : Fin 3) ⟨0, by decide⟩ ⟨2, by decide⟩
  cases p with
  | cons hadj _ =>
    rename_i y _
    rcases y with ⟨y, hy⟩
    fin_cases y
    · exact hadj.ne rfl
    · simp at hy
    · simp [SimpleGraph.pathGraph_adj] at hadj

end Witnesses

end Optimization.SumOfSquares
