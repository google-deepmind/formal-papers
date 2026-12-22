module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.UniformSkeleton
public import PaperLib.Probability.Permuton.BrownianSeparable
public import PaperLib.Probability.Combinatorics.Permuton.LawDeterminacy

import PaperLib.Probability.BrownianMotion.BrownianExcursion.PathRegularity
import PaperLib.Probability.BrownianMotion.ExcursionPath
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed Excursion Skeleton and Annealed Sampled Permutation Law

This module evaluates signed binary trees into separable permutations (`evalSignedTree`), proves
the deterministic skeleton bijection recovering the induced `k`-point pattern permutation from the
Cartesian binary tree of adjacent excursion minima and their excursion signs, and deduces from the
uniform Catalan skeleton law (`uniform_cartesianTree_stdBrownianExcursionMeasure`) that the
annealed `k`-point sampled permutation law of `biasedBrownianSeparablePermutonLaw p` equals
`catalanSignedTreePermLaw p k hk`, all under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private def finSplitEquiv (α : Type*) [MeasurableSpace α] (a b : ℕ) :
    (Fin (a + b) → α) ≃ᵐ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  invFun p k := if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv f := funext fun k ↦ by
    dsimp only; split_ifs with h; · rfl
    · exact congrArg f (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext
    (funext fun i ↦ by dsimp only; rw [dite_eq_left (by simp [i.isLt])]; rfl)
    (funext fun j ↦ by
      dsimp only; rw [dite_eq_right (by simp)]; exact congrArg p.2 (Fin.ext (by simp)))
  measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : (Fin a → α) × (Fin b → α) ↦
      if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
    split_ifs
    exacts [(measurable_pi_apply _).comp measurable_fst,
      (measurable_pi_apply _).comp measurable_snd]

private lemma measurePreserving_finSplitEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (a b : ℕ) :
    MeasurePreserving (finSplitEquiv α a b) (Measure.pi fun _ : Fin (a + b) ↦ μ)
      ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ)) := by
  refine (show MeasurePreserving (finSplitEquiv α a b).symm
      ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ))
      (Measure.pi fun _ : Fin (a + b) ↦ μ) from
    ⟨(finSplitEquiv α a b).symm.measurable, ?_⟩).symm
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (finSplitEquiv α a b).symm.measurable (MeasurableSet.univ_pi hs),
    show (finSplitEquiv α a b).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin a ↦ s (Fin.castAdd b i)) ×ˢ
      (Set.univ.pi fun j : Fin b ↦ s (Fin.natAdd a j)) from by
    ext ⟨f, g⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, finSplitEquiv,
      MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
    refine ⟨fun h ↦ ⟨fun i ↦ by
          have hi := h (Fin.castAdd b i); rwa [dite_eq_left (by simp [i.isLt])] at hi,
        fun j ↦ by
          have hj := h (Fin.natAdd a j); rw [dite_eq_right (by simp)] at hj
          convert hj using 2; ext; simp⟩,
      fun ⟨hf, hg⟩ k ↦ by
        split_ifs with hk; · exact hf ⟨k.val, hk⟩
        · convert hg ⟨k.val - a, by omega⟩ using 2; ext; dsimp; omega⟩,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private def finSplitMidEquiv (α : Type*) [MeasurableSpace α] (a b : ℕ) :
    (Fin (a + 1 + b) → α) ≃ᵐ α × ((Fin a → α) × (Fin b → α)) :=
  ((finSplitEquiv α (a + 1) b).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 1) ↦ α) (Fin.last a)).prodCongr
      (MeasurableEquiv.refl (Fin b → α)))).trans MeasurableEquiv.prodAssoc

private lemma finSplitMidEquiv_apply {α : Type*} [MeasurableSpace α] (a b : ℕ)
    (f : Fin (a + 1 + b) → α) :
    finSplitMidEquiv α a b f = (f ⟨a, by omega⟩,
      (fun i : Fin a ↦ f ⟨i.val, by omega⟩, fun j : Fin b ↦ f ⟨a + 1 + j.val, by omega⟩)) :=
  Prod.ext rfl (Prod.ext (funext fun i ↦ congrArg f (Fin.ext (by simp [Fin.succAbove_last]))) rfl)


private lemma measurePreserving_finSplitMidEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (a b : ℕ) :
    MeasurePreserving (finSplitMidEquiv α a b) (Measure.pi fun _ : Fin (a + 1 + b) ↦ μ)
      (μ.prod ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ))) :=
  (MeasureTheory.measurePreserving_prodAssoc μ _ _).comp
    (((measurePreserving_piFinSuccAbove (fun _ : Fin (a + 1) ↦ μ) (Fin.last a)).prod
      (MeasurePreserving.id _)).comp (measurePreserving_finSplitEquiv μ (a + 1) b))


private lemma measurableSet_not_injective (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ¬ Function.Injective x} := by
  rw [show {x : Fin n → ℝ | ¬ Function.Injective x} =
      ⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {x : Fin n → ℝ | x i = x j} else ∅ from by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.Injective, not_forall]
    exact ⟨fun ⟨i, j, hij, hne⟩ ↦ ⟨i, j, by simp [hne, hij]⟩,
      fun ⟨i, j, h⟩ ↦ by split_ifs at h with hne; exacts [⟨i, j, h, hne⟩, h.elim]⟩]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ by
    split_ifs; exacts [measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j),
      MeasurableSet.empty]

private lemma volume_not_injective_eq_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {x | ¬ Function.Injective x} = 0 := by
  refine measure_mono_null (show {x : Fin n → ℝ | ¬ Function.Injective x} ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {x : Fin n → ℝ | x i = x j} else ∅ from fun x hx ↦ by
    simp only [Function.Injective, not_forall] at hx; obtain ⟨i, j, hij, hne⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simp [hne, hij]⟩⟩)
    (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
  split_ifs with hne
  · cases n with
    | zero => exact i.elim0
    | succ m =>
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne.symm
      have hmS : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
      rw [show {x : Fin (m + 1) → ℝ | x i = x (i.succAbove j')} =
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i ⁻¹'
            {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} from rfl,
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).measure_preimage
          hmS.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hmS]
      exact (lintegral_congr fun _ ↦ Real.volume_singleton).trans lintegral_zero
  · exact measure_empty

private lemma volume_prod_not_injective_eq_zero (a b : ℕ) :
    (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ)))
      (Prod.snd ⁻¹' {r : Fin b → ℝ | ¬ Function.Injective r}) = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply ((measurableSet_not_injective b).preimage measurable_snd)]
  exact (lintegral_congr fun _ ↦ volume_not_injective_eq_zero b).trans lintegral_zero


private lemma pi_unitUniformMeasure_eq_restrict (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib]
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Set.univ.pi fun i ↦ s i ∩ Set.Ioo (0 : ℝ) 1) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply (hs i)]


/-! ### 1. Signed Binary Tree Evaluation and Deterministic Skeleton Bijection -/

/-- Evaluates a signed binary tree `(t, b)` into a separable permutation by recursively
combining left and right subtrees via `PatternPerm.directSum` (`false`) or
`PatternPerm.skewSum` (`true`). -/
def evalSignedTree : (t : BinaryTree Unit) → (Fin t.numNodes → Bool) → PatternPerm
  | .nil, _ => PatternPerm.perm1
  | .node () l r, b =>
    let σ := evalSignedTree l fun i ↦ b ⟨i.val, by simp [BinaryTree.numNodes]; omega⟩
    let τ := evalSignedTree r fun j ↦ b ⟨l.numNodes + 1 +
      j.val, by simp [BinaryTree.numNodes]; omega⟩
    if b ⟨l.numNodes, by simp [BinaryTree.numNodes]⟩ then σ.skewSum τ else σ.directSum τ

/-- Evaluating a signed binary tree `t` yields a permutation of size `t.numNodes + 1`. -/
@[simp, grind =] theorem size_evalSignedTree (t : BinaryTree Unit) (b : Fin t.numNodes → Bool) :
    (evalSignedTree t b).size = t.numNodes + 1 := by
  induction t with
  | nil => simp [evalSignedTree, PatternPerm.size_perm1, BinaryTree.numNodes]
  | node u l r ihl ihr =>
    cases u; simp only [evalSignedTree]
    split_ifs <;> simp [PatternPerm.size_skewSum, PatternPerm.size_directSum, ihl, ihr,
      BinaryTree.numNodes] <;> omega

/-- Pushing forward i.i.d. `bernoulliSignMeasure p` signs on the internal nodes of `t` through
`evalSignedTree t` yields `signedCatalanPermLaw p t`. -/
theorem map_evalSignedTree_bernoulliSignMeasure (p : unitInterval) (t : BinaryTree Unit) :
    (Measure.pi fun _ : Fin t.numNodes ↦ bernoulliSignMeasure p).map (evalSignedTree t) =
      signedCatalanPermLaw p t := by
  induction t with
  | nil =>
    rw [signedCatalanPermLaw_nil, show evalSignedTree .nil = fun _ ↦ PatternPerm.perm1 from rfl,
      Measure.map_const, measure_univ, one_smul]
  | node u l r ihl ihr =>
    cases u
    have hnum : (BinaryTree.node () l r).numNodes = l.numNodes + 1 + r.numNodes := by
      simp [BinaryTree.numNodes]; omega
    let e := (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (finCongr hnum)).trans
      (finSplitMidEquiv Bool l.numNodes r.numNodes)
    have hmp : MeasurePreserving e
        (Measure.pi fun _ : Fin (BinaryTree.node () l r).numNodes ↦ bernoulliSignMeasure p)
        ((bernoulliSignMeasure p).prod
          ((Measure.pi fun _ : Fin l.numNodes ↦ bernoulliSignMeasure p).prod
            (Measure.pi fun _ : Fin r.numNodes ↦ bernoulliSignMeasure p))) :=
      (measurePreserving_finSplitMidEquiv (bernoulliSignMeasure p) l.numNodes r.numNodes).comp
        (measurePreserving_piCongrLeft (fun _ ↦ bernoulliSignMeasure p) (finCongr hnum))
    let F : Bool × ((Fin l.numNodes → Bool) × (Fin r.numNodes → Bool)) → PatternPerm := fun q ↦
      if q.1 then (evalSignedTree l q.2.1).skewSum (evalSignedTree r q.2.2)
      else (evalSignedTree l q.2.1).directSum (evalSignedTree r q.2.2)
    have hfac : evalSignedTree (.node () l r) = F ∘ e := funext fun b ↦ by
      have hpc : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (f : Fin a₁ → Bool) (j : Fin a₂),
          MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (finCongr h) f j = f (j.cast h.symm) :=
        fun h _ _ ↦ by subst h; rfl
      simp only [Function.comp_apply, F, e, MeasurableEquiv.trans_apply, finSplitMidEquiv_apply,
        hpc, evalSignedTree]; rfl
    rw [hfac, ← Measure.map_map Measurable.of_discrete e.measurable, hmp.map_eq,
      signedCatalanPermLaw_node, ← ihl, ← ihr]
    ext S hS
    rw [Measure.map_apply Measurable.of_discrete hS,
      Measure.prod_apply (hS.preimage Measurable.of_discrete),
      Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun b0 ↦ ?_
    rw [Measure.prod_apply ((hS.preimage Measurable.of_discrete).preimage measurable_prodMk_left),
      Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      lintegral_map (f := fun a : PatternPerm ↦ ((Measure.map (evalSignedTree r)
        (Measure.pi fun _ : Fin r.numNodes ↦ bernoulliSignMeasure p)).map
        (fun τ ↦ if b0 then a.skewSum τ else a.directSum τ)) S)
        Measurable.of_discrete Measurable.of_discrete]
    exact lintegral_congr fun bL ↦ by
      rw [Measure.map_apply Measurable.of_discrete hS,
        Measure.map_apply Measurable.of_discrete (hS.preimage Measurable.of_discrete)]; rfl

private lemma excursionLeftArgmin_coe_eq_intervalArgmin (e : C(unitInterval, ℝ))
    {a b : unitInterval} (hab : a ≤ b) :
    excursionLeftArgmin e (a : ℝ) (b : ℝ) = (intervalArgmin e a b : ℝ) := by
  have hmem := excursionLeftArgmin_mem_Icc e a.property.1 hab b.property.2
  refine le_antisymm (excursionLeftArgmin_le_of_isMin_on_Icc e a.property.1 hab b.property.2
      (intervalArgmin_mem_Icc e hab) fun w hw ↦ ?_) ?_
  · rw [Set.projIcc_of_mem zero_le_one (intervalArgmin e a b).property,
      Set.projIcc_of_mem zero_le_one ⟨a.property.1.trans hw.1, hw.2.trans b.property.2⟩]
    exact apply_intervalArgmin_le e hab ⟨hw.1, hw.2⟩
  · exact intervalArgmin_le_of_eq_sInf e hab
      (t := ⟨excursionLeftArgmin e (a : ℝ) (b : ℝ), excursionLeftArgmin_mem_unitInterval e a b⟩)
      hmem (le_antisymm ((apply_intervalArgmin_eq_sInf e hab).symm ▸
        excursionLeftArgmin_le_on_Icc e a.property.1 hab b.property.2
            (intervalArgmin_mem_Icc e hab))
      ((apply_intervalArgmin_eq_sInf e hab).symm ▸ apply_intervalArgmin_le e hab hmem))

private lemma excursionLeftArgmin_eq_adjacent {m : ℕ} (e : C(unitInterval, ℝ))
    {v : Fin (m + 1) → unitInterval} (hv : StrictMono v)
    (hr : Function.Injective (intervalMins (Nat.succ_pos m) e v))
    {i j : Fin (m + 1)} (hij : i < j) {j₀ : Fin m} (hlo : i.val ≤ j₀.val) (hhi : j₀.val < j.val)
    (hmin : ∀ l : Fin m, i.val ≤ l.val → l.val < j.val →
      intervalMins (Nat.succ_pos m) e v j₀ ≤ intervalMins (Nat.succ_pos m) e v l) :
    excursionLeftArgmin e (v i : ℝ) (v j : ℝ) =
      excursionLeftArgmin e (v ⟨j₀.val, by omega⟩ : ℝ) (v ⟨j₀.val + 1, by omega⟩ : ℝ) := by
  have hex : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), b.val - a.val = d → a < b →
      ∃ l : Fin m, a.val ≤ l.val ∧ l.val < b.val ∧ excursionLeftArgmin e (v a : ℝ) (v b : ℝ) =
        excursionLeftArgmin e (v ⟨l.val, by omega⟩ : ℝ) (v ⟨l.val + 1, by omega⟩ : ℝ) := by
    intro d; induction d with
    | zero => intro a b hd hab; exact absurd hd (by omega)
    | succ d ih =>
      intro a b hd hab; by_cases hd0 : d = 0
      · exact ⟨⟨a.val, by omega⟩, le_rfl, by omega, congrArg₂ (excursionLeftArgmin e) rfl
          (congrArg (fun x : Fin (m + 1) ↦ (v x : ℝ)) (Fin.ext (by dsimp; omega)))⟩
      · rcases excursionLeftArgmin_trichotomy e (v a).property.1
            (hv.monotone (Fin.mk_le_mk.mpr (Nat.le_succ a.val) : a ≤ ⟨a.val + 1, by omega⟩))
            (hv.monotone (Fin.le_def.mpr (by dsimp; omega) : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) ≤
              b))
            (v b).property.2 with h1 | h2
        · exact ⟨⟨a.val, by omega⟩, le_rfl, by omega, h1⟩
        · obtain ⟨l, h1l, h2l, heql⟩ := ih ⟨a.val + 1, by omega⟩ b (by dsimp; omega)
            (Fin.mk_lt_mk.mpr (by omega))
          exact ⟨l, by dsimp at h1l; omega, h2l, h2.trans heql⟩
  obtain ⟨l, hl1, hl2, heql⟩ := hex (j.val - i.val) i j rfl hij
  have heval : ∀ (a : Fin m), e ⟨excursionLeftArgmin e (v ⟨a.val, by omega⟩ : ℝ)
      (v ⟨a.val + 1, by omega⟩ : ℝ), excursionLeftArgmin_mem_unitInterval _ _ _⟩ =
      intervalMins (Nat.succ_pos m) e v a := fun a ↦ by
    have hle := hv.monotone (Fin.mk_le_mk.mpr (Nat.le_succ a.val) :
      (⟨a.val, by omega⟩ : Fin (m + 1)) ≤ ⟨a.val + 1, by omega⟩)
    simp only [intervalMins_apply, min_eq_left hle, max_eq_right hle,
      ← apply_intervalArgmin_eq_sInf e hle]
    exact congrArg e (Subtype.ext (excursionLeftArgmin_coe_eq_intervalArgmin e hle))
  have hle_j0 : intervalMins (Nat.succ_pos m) e v l ≤ intervalMins (Nat.succ_pos m) e v j₀ := by
    have heq_e : e ⟨excursionLeftArgmin e (v ⟨l.val, by omega⟩ : ℝ) (v ⟨l.val + 1, by omega⟩ : ℝ),
        excursionLeftArgmin_mem_unitInterval _ _ _⟩ =
        e ⟨excursionLeftArgmin e (v i : ℝ) (v j : ℝ),
          excursionLeftArgmin_mem_unitInterval _ _ _⟩ := congrArg e (Subtype.ext heql.symm)
    rw [← heval l, ← heval j₀, heq_e]
    have hmem := excursionLeftArgmin_mem_Icc e (v ⟨j₀.val, by omega⟩).property.1
      (hv.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j₀.val))) (v ⟨j₀.val + 1, by omega⟩).property.2
    exact excursionLeftArgmin_le_on_Icc e (v i).property.1 (hv.monotone hij.le) (v j).property.2
      ⟨(show (v i : ℝ) ≤ (v ⟨j₀.val, by omega⟩ : ℝ) from
          hv.monotone (Fin.le_def.mpr hlo)).trans hmem.1,
       hmem.2.trans (show (v ⟨j₀.val + 1, by omega⟩ : ℝ) ≤ (v j : ℝ) from
          hv.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hhi)))⟩
  exact hr (le_antisymm hle_j0 (hmin l hl1 hl2)) ▸ heql

private lemma evalSignedTree_orderIso :
    ∀ {m : ℕ} (r : Fin m → ℝ) (_hr : Function.Injective r) (b : Fin m → Bool)
      (y : Fin (m + 1) → ℝ)
      (_hy : ∀ (i j : Fin (m + 1)), i < j → ∀ (j₀ : Fin m), i.val ≤ j₀.val → j₀.val < j.val →
        (∀ l : Fin m, i.val ≤ l.val → l.val < j.val → r j₀ ≤ r l) →
        (y i < y j ↔ b j₀ = false) ∧ (y j < y i ↔ b j₀ = true)),
      IsOrderIsomorphic (fun i : Fin (m + 1) ↦
        (evalSignedTree (cartesianTree r) fun j ↦ b (j.cast (cartesianTree_numNodes r))).perm
          (i.cast (by simp [size_evalSignedTree, cartesianTree_numNodes]))) y := by
  intro m; induction m using Nat.strongRecOn with
  | ind n ih =>
    intro r hr b y hy; cases n with
    | zero => rw [isOrderIsomorphic_def]; intro i j; fin_cases i; fin_cases j; simp
    | succ m =>
      let i₀ := leftArgminFin r
      let rL : Fin i₀.val → ℝ := fun j ↦ r ⟨j.val, by omega⟩
      let rR : Fin (m - i₀.val) → ℝ := fun j ↦ r ⟨i₀.val + 1 + j.val, by omega⟩
      let bL : Fin i₀.val → Bool := fun j ↦ b ⟨j.val, by omega⟩
      let bR : Fin (m - i₀.val) → Bool := fun j ↦ b ⟨i₀.val + 1 + j.val, by omega⟩
      have hL_iso := ih i₀.val i₀.isLt rL
        (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (hr h)))
        bL (fun j ↦ y ⟨j.val, by omega⟩) fun a c hac j₀ h1 h2 hm ↦ hy ⟨a.val, by omega⟩
          ⟨c.val, by omega⟩ hac ⟨j₀.val, by omega⟩ h1 h2 fun l hl1 hl2 ↦
            hm ⟨l.val, by dsimp at hl1 hl2; omega⟩ hl1 hl2
      have hR_iso := ih (m - i₀.val) (by omega) rR
        (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val (hr h); dsimp at hv; omega))
        bR (fun j ↦ y ⟨i₀.val + 1 + j.val, by omega⟩) fun a c hac j₀ h1 h2 hm ↦
          hy ⟨i₀.val + 1 + a.val, by omega⟩ ⟨i₀.val + 1 + c.val, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) ⟨i₀.val + 1 + j₀.val, by omega⟩ (by dsimp; omega)
            (by dsimp; omega) fun l hl1 hl2 ↦ by
              dsimp only at hl1 hl2
              have hml := hm ⟨l.val - (i₀.val + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
              dsimp only [rR] at hml
              rwa [show (⟨i₀.val + 1 + (l.val - (i₀.val + 1)), by omega⟩ : Fin (m + 1)) = l from
                Fin.ext (by dsimp; omega)] at hml
      let σ := evalSignedTree (cartesianTree rL) fun j ↦ bL (j.cast (cartesianTree_numNodes rL))
      let τ := evalSignedTree (cartesianTree rR) fun j ↦ bR (j.cast (cartesianTree_numNodes rR))
      have hσ : σ.size = i₀.val + 1 := by simp [σ]
      have hτ : τ.size = m - i₀.val + 1 := by simp [τ]
      have hπ : evalSignedTree (cartesianTree r) (fun j ↦ b (j.cast (cartesianTree_numNodes r))) =
          if b i₀ then σ.skewSum τ else σ.directSum τ := by
        have hcast : ∀ {t₁ t₂ : BinaryTree Unit} (ht : t₁ = t₂) (f : Fin t₁.numNodes → Bool)
            (g : Fin t₂.numNodes →
              Bool), (∀ j, f j = g (j.cast (congrArg BinaryTree.numNodes ht))) →
            evalSignedTree t₁ f = evalSignedTree t₂ g := by
          rintro t₁ _ rfl f g hfg; exact congrArg (evalSignedTree t₁) (funext hfg)
        have hnum_l : (cartesianTree rL).numNodes = i₀.val := cartesianTree_numNodes rL
        have hnum_r : (cartesianTree rR).numNodes = m - i₀.val := cartesianTree_numNodes rR
        have hnum_n : (BinaryTree.node () (cartesianTree rL) (cartesianTree rR)).numNodes =
          m + 1 := by
          simp only [BinaryTree.numNodes, hnum_l, hnum_r]; omega
        refine (hcast (cartesianTree_succ r) _ (fun j ↦ b (j.cast hnum_n)) fun _ ↦ rfl).trans ?_
        simp only [evalSignedTree]
        have hroot : b ((⟨(cartesianTree rL).numNodes, by simp [BinaryTree.numNodes]⟩ :
            Fin (BinaryTree.node () (cartesianTree rL) (cartesianTree rR)).numNodes).cast hnum_n) =
            b i₀ := congrArg b (Fin.ext (by simp only [Fin.val_cast, hnum_l]))
        have hEqL : evalSignedTree (cartesianTree rL) (fun i ↦ b (Fin.cast hnum_n
            ⟨i.val, by simp [BinaryTree.numNodes]; omega⟩)) = σ := rfl
        have hEqR : evalSignedTree (cartesianTree rR) (fun j ↦ b (Fin.cast hnum_n
            ⟨(cartesianTree rL).numNodes + 1 + j.val, by simp [BinaryTree.numNodes]; omega⟩)) = τ :=
          congrArg (evalSignedTree _) (funext fun j ↦ congrArg b
            (Fin.ext (by simp only [Fin.val_cast, hnum_l])))
        rw [hroot, hEqL, hEqR]
      rw [isOrderIsomorphic_def] at hL_iso hR_iso ⊢; intro i j
      have hval_lt : ∀ {π₁ π₂ : PatternPerm} (_ : π₁ = π₂) (a c : Fin (m + 2))
          (ha₁ : m + 2 = π₁.size) (ha₂ : m + 2 = π₂.size),
          (π₁.perm (a.cast ha₁) < π₁.perm (c.cast ha₁)) ↔
          (π₂.perm (a.cast ha₂) < π₂.perm (c.cast ha₂)) := by rintro π₁ _ rfl _ _ _ _; rfl
      have hL_lt : ∀ (hi : i.val < i₀.val + 1) (hj : j.val < i₀.val + 1),
          ((σ.perm ⟨i.val, by omega⟩).val < (σ.perm ⟨j.val, by omega⟩).val) ↔ y i < y j :=
        fun hi hj ↦ by
          have h := hL_iso ⟨i.val, hi⟩ ⟨j.val, hj⟩
          have h1 : (σ.perm ⟨i.val, by omega⟩).val =
              (σ.perm (Fin.cast hσ.symm ⟨i.val, hi⟩)).val := rfl
          have h2 : (σ.perm ⟨j.val, by omega⟩).val =
              (σ.perm (Fin.cast hσ.symm ⟨j.val, hj⟩)).val := rfl
          rw [h1, h2]; simpa only [Fin.lt_def, σ] using h
      have hR_lt : ∀ (hi : ¬ i.val < i₀.val + 1) (hj : ¬ j.val < i₀.val + 1),
          ((τ.perm ⟨i.val - σ.size, by omega⟩).val < (τ.perm ⟨j.val - σ.size, by omega⟩).val) ↔
            y i < y j := fun hi hj ↦ by
        have h := hR_iso ⟨i.val - (i₀.val + 1), by omega⟩ ⟨j.val - (i₀.val + 1), by omega⟩
        have h1 : ∀ (k : Fin (m + 2)) (hk : ¬ k.val < i₀.val + 1),
            (τ.perm ⟨k.val - σ.size, by omega⟩).val =
              (τ.perm (Fin.cast hτ.symm ⟨k.val - (i₀.val + 1), by omega⟩)).val := fun k _ ↦
          congrArg (fun x ↦ (τ.perm x).val) (Fin.ext (by simp [hσ]))
        have h2 : ∀ (k : Fin (m + 2)) (hk : ¬ k.val < i₀.val + 1),
            (⟨i₀.val + 1 + (k.val - (i₀.val + 1)), by omega⟩ : Fin (m + 2)) = k := fun k _ ↦
          Fin.ext (by dsimp; omega)
        rw [h1 i hi, h1 j hj]; simpa only [Fin.lt_def, τ, h2 i hi, h2 j hj] using h
      cases hb : b i₀
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hπ
        rw [hval_lt hπ i j _ (by simp [PatternPerm.size_directSum, hσ, hτ]; omega)]
        by_cases hi : i.val < i₀.val + 1 <;> by_cases hj : j.val < i₀.val + 1 <;>
          simp only [Fin.lt_def, PatternPerm.val_perm_directSum, Fin.val_cast,
            show i.val < σ.size ↔ i.val < i₀.val + 1 by omega,
            show j.val < σ.size ↔ j.val < i₀.val + 1 by omega, hi, hj, ↓reduceDIte,
            add_lt_add_iff_left]
        · exact hL_lt hi hj
        · exact ⟨fun _ ↦ (hy i j (Fin.mk_lt_mk.mpr (by omega)) i₀ (by omega) (by omega)
              fun l _ _ ↦ leftArgminFin_le r l).1.mpr hb,
            fun _ ↦ (σ.perm _).isLt.trans_le (Nat.le_add_right _ _)⟩
        · exact ⟨fun h ↦ absurd ((σ.perm _).isLt.le.trans (Nat.le_add_right _ _)) h.not_ge,
            fun h ↦ absurd h ((hy j i (Fin.mk_lt_mk.mpr (by omega)) i₀ (by omega) (by omega)
              fun l _ _ ↦ leftArgminFin_le r l).1.mpr hb).asymm⟩
        · exact hR_lt hi hj
      · simp only [hb, ↓reduceIte] at hπ
        rw [hval_lt hπ i j _ (by simp [PatternPerm.size_skewSum, hσ, hτ]; omega)]
        by_cases hi : i.val < i₀.val + 1 <;> by_cases hj : j.val < i₀.val + 1 <;>
          simp only [Fin.lt_def, PatternPerm.val_perm_skewSum, Fin.val_cast,
            show i.val < σ.size ↔ i.val < i₀.val + 1 by omega,
            show j.val < σ.size ↔ j.val < i₀.val + 1 by omega, hi, hj, ↓reduceDIte,
            add_lt_add_iff_right]
        · exact hL_lt hi hj
        · exact ⟨fun h ↦ absurd ((τ.perm _).isLt.le.trans (Nat.le_add_left _ _)) h.not_ge,
            fun h ↦ absurd h ((hy i j (Fin.mk_lt_mk.mpr (by omega)) i₀ (by omega) (by omega)
              fun l _ _ ↦ leftArgminFin_le r l).2.mpr hb).asymm⟩
        · exact ⟨fun _ ↦ (hy j i (Fin.mk_lt_mk.mpr (by omega)) i₀ (by omega) (by omega)
              fun l _ _ ↦ leftArgminFin_le r l).2.mpr hb,
            fun _ ↦ (τ.perm _).isLt.trans_le (Nat.le_add_left _ _)⟩
        · exact hR_lt hi hj

/-- **Deterministic evaluation of the induced pattern permutation**: on the distinct-coordinate,
distinct-adjacent-minima locus where `ψ` represents `excursionSignedRel e ω`, the pattern
permutation induced by `i ↦ (u i, ψ (u i))` equals `evalSignedTree (cartesianTree r) b`, where
`r = intervalMins hk e (sortedUnitTimes u)` and `b j` is the excursion sign at the `j`-th adjacent
interval minimum. -/
theorem inducedPatternPerm_eq_evalSignedTree_cartesianTree {k : ℕ} (hk : 0 < k)
    (e : C(unitInterval, ℝ)) (ω : ℕ → Bool) {u : Fin k → ℝ} (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hu_inj : Function.Injective u)
    (hr_inj : Function.Injective (intervalMins hk e (sortedUnitTimes u)))
    {ψ : ℝ → ℝ} (hdist : IsDistinctCoords fun i ↦ (u i, ψ (u i)))
    (hrel : ∀ i j : Fin k, i ≠ j → (excursionSignedRel e ω (u i) (u j) ↔ ψ (u i) < ψ (u j))) :
    inducedPatternPerm hk (fun i ↦ (u i, ψ (u i))) =
      evalSignedTree (cartesianTree (intervalMins hk e (sortedUnitTimes u)))
        (fun j ↦ excursionSign e ω (excursionLeftArgmin e
          (sortedUnitTimes u ⟨(j.cast (cartesianTree_numNodes _)).val, by omega⟩ : ℝ)
          (sortedUnitTimes u ⟨(j.cast (cartesianTree_numNodes _)).val + 1, by omega⟩ : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let v := sortedUnitTimes u
  have hv_coe : ∀ i : Fin (m + 1), (v i : ℝ) = u (Tuple.sort u i) := fun i ↦ by
    rw [show v i = Set.projIcc (0 : ℝ) 1 zero_le_one (u (Tuple.sort u i)) from
      sortedUnitTimes_apply u i]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hu_mem _))
  have hv_sm : StrictMono v := fun i j hij ↦ by
    change (v i : ℝ) < (v j : ℝ); rw [hv_coe, hv_coe]
    exact (Tuple.monotone_sort u).strictMono_of_injective
      (hu_inj.comp (Tuple.sort u).injective) hij
  rw [inducedPatternPerm_eq_iff_of_isDistinctCoords (Nat.succ_pos m) hdist
    (by simp [size_evalSignedTree, cartesianTree_numNodes])]
  refine ⟨Tuple.sort u, fun i j hij ↦ by
      change u (Tuple.sort u i) < u (Tuple.sort u j); rw [← hv_coe, ← hv_coe]; exact hv_sm hij,
    evalSignedTree_orderIso (intervalMins (Nat.succ_pos m) e v) hr_inj
      (fun j : Fin m ↦ excursionSign e ω (excursionLeftArgmin e
        (v ⟨j.val, by omega⟩ : ℝ) (v ⟨j.val + 1, by omega⟩ : ℝ)))
      (fun i ↦ ψ (u (Tuple.sort u i))) fun i j hij j₀ h1 h2 hmin ↦ ?_⟩
  have hlt : u (Tuple.sort u i) < u (Tuple.sort u j) := by rw [← hv_coe, ← hv_coe]; exact hv_sm hij
  have hne : Tuple.sort u i ≠ Tuple.sort u j := fun h ↦ hij.ne ((Tuple.sort u).injective h)
  have hmin_eq : excursionLeftArgmin e (u (Tuple.sort u i)) (u (Tuple.sort u j)) =
      excursionLeftArgmin e (v ⟨j₀.val, by omega⟩ : ℝ) (v ⟨j₀.val + 1, by omega⟩ : ℝ) := by
    rw [← hv_coe, ← hv_coe]; exact excursionLeftArgmin_eq_adjacent e hv_sm hr_inj hij h1 h2 hmin
  have hr1 := (hrel _ _ hne).symm; have hr2 := (hrel _ _ hne.symm).symm
  rw [excursionSignedRel_def] at hr1 hr2
  simp only [hu_mem, and_self, ↓reduceIte, hlt, hlt.asymm, hmin_eq] at hr1 hr2
  exact ⟨hr1, hr2⟩

/-! ### 2. Annealed Sampled Permutation Law of the Biased Brownian Separable Permuton -/

private lemma map_infinitePi_comp_injective {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} {c : Fin m → ℕ} (hc : Function.Injective c) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω j ↦ ω (c j)) = Measure.pi fun _ : Fin m ↦ μ := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (c j))
    (MeasurableSet.univ_pi hs)]
  let S : ℕ → Set α := fun n ↦
    if h : ∃ j : Fin m, c j = n then s (Classical.choose h) else Set.univ
  have hS_m : ∀ n ∈ Finset.univ.image c, MeasurableSet (S n) := fun n _ ↦ by
    dsimp only [S]; split_ifs; exacts [hs _, MeasurableSet.univ]
  have hS_c : ∀ j : Fin m, S (c j) = s j := fun j ↦ by
    dsimp only [S]
    rw [dite_eq_left ⟨j, rfl⟩, hc (Classical.choose_spec (⟨j, rfl⟩ : ∃ j', c j' = c j))]
  have hpre : (fun (ω : ℕ → α) (j : Fin m) ↦ ω (c j)) ⁻¹' Set.univ.pi s =
      ((Finset.univ.image c : Finset ℕ) : Set ℕ).pi S := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h n ⟨j, hj⟩ ↦ by rw [← hj, hS_c]; exact h j trivial,
      fun h j _ ↦ by simpa [hS_c] using h (c j) ⟨j, rfl⟩⟩
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) hS_m,
    Finset.prod_image fun a _ b _ h ↦ hc h]
  exact Finset.prod_congr rfl fun j _ ↦ congrArg μ (hS_c j)

private lemma pi_map_eq_map_comp_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ μ.map f) =
      (Measure.pi fun _ : Fin k ↦ μ).map (fun u i ↦ f (u i)) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable (fun (u : Fin k → α) (i : Fin k) ↦ f (u i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun (u : Fin k → α) (i : Fin k) ↦ f (u i)) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i ↦ f ⁻¹' s i) from by ext; simp, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hf (hs i)).symm

private lemma map_eval_pair_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin k ↦ μ).map (fun u : Fin k → α ↦ (u i, u j)) = μ.prod μ := by
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hA.prod hB)]
  let s : Fin k → Set α := fun l ↦ if l = i then A else if l = j then B else Set.univ
  have hpre : (fun u : Fin k → α ↦ (u i, u j)) ⁻¹' (A ×ˢ B) = Set.univ.pi s := by
    ext u; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, s]
    exact ⟨fun ⟨h1, h2⟩ l ↦ by split_ifs with hli hlj; exacts [hli ▸ h1, hlj ▸ h2, trivial],
      fun h ↦ ⟨by simpa using h i, by simpa [hij.symm] using h j⟩⟩
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin k)))
    fun l _ hl ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                    simp only [s, hl.1, hl.2, ↓reduceIte, measure_univ], Finset.prod_pair hij]
  simp [s, hij.symm]

private lemma ae_excursion_good_fiber {m : ℕ} {u : Fin (m + 1) → ℝ}
    (huI : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (huInj : Function.Injective u) :
    let v := sortedUnitTimes u
    ∀ᵐ e ∂stdBrownianExcursionMeasure.toMeasure,
      Function.Injective (intervalMins (Nat.succ_pos m) e v) ∧
      Function.Injective (fun j : Fin m ↦ excursionLeftArgmin e
        (v ⟨j.val, by omega⟩ : ℝ) (v ⟨j.val + 1, by omega⟩ : ℝ)) ∧
      ∀ j : Fin m, ∃ pq : RatUnitSubinterval,
        excursionLeftArgmin e (pq.val.1 : ℝ) (pq.val.2 : ℝ) =
          excursionLeftArgmin e (v ⟨j.val, by omega⟩ : ℝ) (v ⟨j.val + 1, by omega⟩ : ℝ) := by
  intro v
  have hv_coe : ∀ i, (v i : ℝ) = u (Tuple.sort u i) := fun i ↦ by
    rw [show v i = Set.projIcc (0 : ℝ) 1 zero_le_one (u (Tuple.sort u i)) from
      sortedUnitTimes_apply u i]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨(huI _).1.le, (huI _).2.le⟩)
  have hv_sm : StrictMono v := fun i j hij ↦ by
    change (v i : ℝ) < (v j : ℝ); rw [hv_coe, hv_coe]
    exact (Tuple.monotone_sort u).strictMono_of_injective (huInj.comp (Tuple.sort u).injective) hij
  have hv0 : 0 < v ⟨0, Nat.succ_pos m⟩ := by change (0 : ℝ) < v 0; rw [hv_coe]; exact (huI _).1
  have hv1 : v ⟨m.succ - 1, by omega⟩ < 1 := by change (v _ : ℝ) < 1; rw [hv_coe]; exact (huI _).2
  have h_inj : ∀ᵐ e ∂stdBrownianExcursionMeasure.toMeasure,
      Function.Injective (intervalMins (Nat.succ_pos m) e v) := by
    have hB : MeasurableSet (Prod.snd ⁻¹' {r : Fin (m.succ - 1) → ℝ | ¬ Function.Injective r} :
        Set ((Fin (m + 1) → ℝ) × (Fin (m.succ - 1) → ℝ))) :=
      (measurableSet_not_injective _).preimage measurable_snd
    have hmeas := congrArg (fun ν : Measure _ ↦ ν (Prod.snd ⁻¹' {r | ¬ Function.Injective r}))
      (map_eval_intervalMin_stdBrownianExcursionMeasure (Nat.succ_pos m) hv0 hv_sm hv1)
    rw [Measure.map_apply (measurable_eval_intervalMins hv_sm) hB, withDensity_apply _ hB,
      setLIntegral_measure_zero _ _ (volume_prod_not_injective_eq_zero _ _)] at hmeas
    rw [ae_iff]; convert hmeas using 2; ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine Iff.of_eq (congrArg (fun r ↦ ¬ Function.Injective r) (funext fun j ↦ ?_))
    have hle : v ⟨j.val, by omega⟩ ≤ v ⟨j.val + 1, by omega⟩ :=
      hv_sm.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j.val))
    simp only [intervalMins_apply, min_eq_left hle, max_eq_right hle]
  have h_uniq := ae_all_iff.mpr fun j : Fin m ↦ ae_unique_interior_min_stdBrownianExcursionMeasure
    (hv0.trans_le (hv_sm.monotone (Fin.zero_le (⟨j.val, by omega⟩ : Fin (m + 1)))))
    (hv_sm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val) :
      (⟨j.val, by omega⟩ : Fin (m + 1)) < ⟨j.val + 1, by omega⟩))
    ((hv_sm.monotone (Fin.mk_le_mk.mpr (by omega) :
      (⟨j.val + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m.succ - 1, by omega⟩)).trans_lt hv1)
  filter_upwards [h_inj, h_uniq] with e heInj heU
  have ht_eq : ∀ j : Fin m, excursionLeftArgmin e (v ⟨j.val, by omega⟩ : ℝ)
      (v ⟨j.val + 1, by omega⟩ : ℝ) =
      (intervalArgmin e (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩) : ℝ) := fun j ↦
    excursionLeftArgmin_coe_eq_intervalArgmin e (hv_sm.monotone (Fin.mk_le_mk.mpr (Nat.le_succ _)))
  refine ⟨heInj, (show StrictMono (fun j : Fin m ↦ excursionLeftArgmin e
      (v ⟨j.val, by omega⟩ : ℝ) (v ⟨j.val + 1, by omega⟩ : ℝ)) from fun a b hab ↦ by
    dsimp only; rw [ht_eq a, ht_eq b]
    exact ((heU a).1.2.trans_le
      (hv_sm.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hab)))).trans (heU b).1.1).injective,
    fun j ↦ ?_⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (v ⟨j.val, by omega⟩ : ℝ) <
    (intervalArgmin e (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩) : ℝ) from (heU j).1.1)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (intervalArgmin e (v ⟨j.val, by omega⟩)
    (v ⟨j.val + 1, by omega⟩) : ℝ) < (v ⟨j.val + 1, by omega⟩ : ℝ) from (heU j).1.2)
  have hp0 : (0 : ℚ) ≤ p := by exact_mod_cast ((v ⟨j.val, by omega⟩).property.1.trans hp1.le)
  have hpq : p < q := by exact_mod_cast (hp2.trans hq1)
  have hq1' : q ≤ 1 := by exact_mod_cast (hq2.le.trans (v ⟨j.val + 1, by omega⟩).property.2)
  let a' : unitInterval := ⟨(p : ℝ), ⟨by exact_mod_cast hp0, by exact_mod_cast (hpq.le.trans hq1')⟩⟩
  let b' : unitInterval := ⟨(q : ℝ), ⟨by exact_mod_cast (hp0.trans hpq.le), by exact_mod_cast hq1'⟩⟩
  have hab' : a' ≤ b' := Subtype.mk_le_mk.mpr (by exact_mod_cast hpq.le)
  have hle_j : v ⟨j.val, by omega⟩ ≤ v ⟨j.val + 1, by omega⟩ :=
    hv_sm.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j.val))
  refine ⟨⟨(p, q), hp0, hpq, hq1'⟩, ?_⟩
  rw [excursionLeftArgmin_coe_eq_intervalArgmin e hab', ht_eq j]
  have hsub : Set.Icc a' b' ⊆ Set.Icc (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩) :=
    fun x hx ↦ ⟨hp1.le.trans hx.1, hx.2.trans hq2.le⟩
  exact congrArg Subtype.val ((heU j).2 _ (hsub (intervalArgmin_mem_Icc e hab'))
    ((apply_intervalArgmin_eq_sInf e hab').trans (le_antisymm
      ((apply_intervalArgmin_eq_sInf e hab').symm.trans_le
        ((apply_intervalArgmin_le e hab' ⟨hp2.le, hq1.le⟩).trans_eq
          (apply_intervalArgmin_eq_sInf e hle_j)))
      ((apply_intervalArgmin_eq_sInf e hle_j).symm.trans_le
        ((apply_intervalArgmin_le e hle_j (hsub (intervalArgmin_mem_Icc e hab'))).trans_eq
          (apply_intervalArgmin_eq_sInf e hab'))))))

private lemma ae_good_sample_excursion {k : ℕ} (hk : 0 < k) :
    let P : (Fin k → ℝ) × C(unitInterval, ℝ) → Prop := fun ue ↦
      (∀ i, ue.1 i ∈ Set.Ioo (0 : ℝ) 1) ∧ Function.Injective ue.1 ∧
      Function.Injective (intervalMins hk ue.2 (sortedUnitTimes ue.1)) ∧
      (∃ c : Fin (k - 1) → ℕ, Function.Injective c ∧ ∀ (ω : ℕ → Bool) (j : Fin (k - 1)),
        excursionSign ue.2 ω (excursionLeftArgmin ue.2
          (sortedUnitTimes ue.1 ⟨j.val, by omega⟩ : ℝ)
          (sortedUnitTimes ue.1 ⟨j.val + 1, by omega⟩ : ℝ)) = ω (c j))
    (∀ᵐ ue ∂((Measure.pi fun _ : Fin k ↦ unitUniformMeasure).prod
        stdBrownianExcursionMeasure.toMeasure), P ue) ∧
    (∀ᵐ e ∂stdBrownianExcursionMeasure.toMeasure,
      ∀ᵐ u ∂(Measure.pi fun _ : Fin k ↦ unitUniformMeasure), P (u, e)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro P
  let μU : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure
  let μE : Measure C(unitInterval, ℝ) := stdBrownianExcursionMeasure.toMeasure
  have hU_good : ∀ᵐ u ∂μU, (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) ∧ Function.Injective u :=
    (ae_iff.mpr (by
      dsimp only [μU]; rw [pi_unitUniformMeasure_eq_restrict, show {u : Fin (m + 1) → ℝ |
          ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} = (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1)ᶜ from by
          ext; simp, Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).compl,
        Set.compl_inter_self, measure_empty])).and
    (ae_iff.mpr (by
      dsimp only [μU]; rw [pi_unitUniformMeasure_eq_restrict,
        Measure.restrict_apply (measurableSet_not_injective _)]
      exact measure_mono_null Set.inter_subset_left (volume_not_injective_eq_zero _)))
  let im : (Fin (m + 1) → ℝ) × C(unitInterval, ℝ) → Fin m → ℝ :=
    fun ue ↦ intervalMins (Nat.succ_pos m) ue.2 (sortedUnitTimes ue.1)
  have hm_im : Measurable im := (measurable_intervalMins (Nat.succ_pos m)).comp
    (((measurable_sortedUnitTimes (m + 1)).comp measurable_fst).prodMk measurable_snd)
  let tArg : (Fin (m + 1) → ℝ) × C(unitInterval, ℝ) → Fin m → ℝ := fun ue j ↦
    excursionLeftArgmin ue.2 (sortedUnitTimes ue.1 ⟨j.val, by omega⟩ : ℝ)
      (sortedUnitTimes ue.1 ⟨j.val + 1, by omega⟩ : ℝ)
  have hm_tArg : Measurable tArg := measurable_pi_iff.mpr fun j ↦
    measurable_excursionLeftArgmin.comp (measurable_snd.prodMk
      ((measurable_subtypeVal.comp ((measurable_pi_apply (⟨j.val, by omega⟩ : Fin (m + 1))).comp
          ((measurable_sortedUnitTimes (m + 1)).comp measurable_fst))).prodMk
        (measurable_subtypeVal.comp ((measurable_pi_apply (⟨j.val + 1, by omega⟩ : Fin (m +
          1))).comp
          ((measurable_sortedUnitTimes (m + 1)).comp measurable_fst)))))
  let Good : Set ((Fin (m + 1) → ℝ) × C(unitInterval, ℝ)) :=
    (Prod.fst ⁻¹' Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) ∩
    (Prod.fst ⁻¹' {u | ¬ Function.Injective u})ᶜ ∩ (im ⁻¹' {r | ¬ Function.Injective r})ᶜ ∩
    (tArg ⁻¹' {r | ¬ Function.Injective r})ᶜ ∩ ⋂ j : Fin m, ⋃ pq : RatUnitSubinterval,
      {ue | excursionLeftArgmin ue.2 (pq.val.1 : ℝ) (pq.val.2 : ℝ) = tArg ue j}
  have hGood_m : MeasurableSet Good :=
    ((((((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage measurable_fst).inter
      ((measurableSet_not_injective (m + 1)).preimage measurable_fst).compl).inter
      ((measurableSet_not_injective m).preimage hm_im).compl).inter
      ((measurableSet_not_injective m).preimage hm_tArg).compl).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun pq ↦ measurableSet_eq_fun
        (measurable_excursionLeftArgmin.comp
          (measurable_snd.prodMk (measurable_const (a := ((pq.val.1 : ℝ), (pq.val.2 : ℝ))))))
        ((measurable_pi_apply j).comp hm_tArg)))
  have hGood_zero : (μU.prod μE) Goodᶜ = 0 := by
    rw [Measure.prod_apply hGood_m.compl]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hU_good] with u ⟨huI, huInj⟩
    change μE {e | ¬ (u, e) ∈ Good} = 0; rw [← ae_iff]
    filter_upwards [ae_excursion_good_fiber huI huInj] with e ⟨heInj, htInj, htRat⟩
    exact ⟨⟨⟨⟨fun i _ ↦ huI i, not_not.mpr huInj⟩, not_not.mpr heInj⟩, not_not.mpr htInj⟩,
      Set.mem_iInter.mpr fun j ↦ Set.mem_iUnion.mpr (htRat j)⟩
  have hmem : ∀ ue, ue ∈ Good → P ue := fun ue ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦
    ⟨fun i ↦ h1 i trivial, not_not.mp h2, not_not.mp h3,
      exists_injective_excursionSign_eq ue.2 (tArg ue) (not_not.mp h4)
        fun j ↦ Set.mem_iUnion.mp (Set.mem_iInter.mp h5 j)⟩
  refine ⟨(ae_iff.mpr hGood_zero).mono hmem, ?_⟩
  rw [Measure.prod_apply_symm hGood_m.compl] at hGood_zero
  filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hGood_m.compl)).mp
    hGood_zero] with e he
  exact (ae_iff.mpr (by simpa [Set.preimage] using he : μU {u | (u, e) ∉ Good} = 0)).mono
    fun u hu ↦ hmem (u, e) hu

/-- **Annealed `k`-point sampled permutation law of the biased Brownian separable permuton**:
for every bias `p ∈ [0, 1]` and sample size `k ≥ 1`, sampling `k` i.i.d. points from a random
realization of `biasedBrownianSeparablePermutonLaw p` induces the Catalan signed-tree permutation
law `catalanSignedTreePermLaw p k hk`, proved completely under standard Lean axioms. -/
theorem annealedSampledPermLaw_biasedBrownianSeparablePermutonLaw
    (p : unitInterval) (k : ℕ) (hk : 0 < k) :
    Permuton.annealedSampledPermLaw (biasedBrownianSeparablePermutonLaw p) _root_.id k hk =
      catalanSignedTreePermLaw p k hk := by
  let μU : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ unitUniformMeasure
  let μE : Measure C(unitInterval, ℝ) := stdBrownianExcursionMeasure.toMeasure
  let μB : Measure (ℕ → Bool) := bernoulliSeqMeasure p
  let im : (Fin k → ℝ) × C(unitInterval, ℝ) → Fin (k - 1) → ℝ :=
    fun ue ↦ intervalMins hk ue.2 (sortedUnitTimes ue.1)
  have hm_im : Measurable im := (measurable_intervalMins hk).comp
    (((measurable_sortedUnitTimes k).comp measurable_fst).prodMk measurable_snd)
  let sgn : (Fin k → ℝ) × C(unitInterval, ℝ) × (ℕ → Bool) → Fin (k - 1) → Bool := fun q j ↦
    excursionSign q.2.1 q.2.2 (excursionLeftArgmin q.2.1
      (sortedUnitTimes q.1 ⟨j.val, by omega⟩ : ℝ) (sortedUnitTimes q.1 ⟨j.val + 1, by omega⟩ : ℝ))
  have hm_sgn : Measurable sgn := measurable_pi_iff.mpr fun j ↦
    measurable_excursionSign.comp (measurable_snd.prodMk (measurable_excursionLeftArgmin.comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_subtypeVal.comp ((measurable_pi_apply (⟨j.val, by omega⟩ : Fin k)).comp
            ((measurable_sortedUnitTimes k).comp measurable_fst))).prodMk
          (measurable_subtypeVal.comp ((measurable_pi_apply (⟨j.val + 1, by omega⟩ : Fin k)).comp
            ((measurable_sortedUnitTimes k).comp measurable_fst)))))))
  let Ψ : (Fin k → ℝ) × C(unitInterval, ℝ) × (ℕ → Bool) → PatternPerm := fun q ↦
    evalSignedTree (cartesianTree (im (q.1, q.2.1)))
      fun j ↦ sgn q (j.cast (cartesianTree_numNodes _))
  ext S hS
  have hm_SΨ : Measurable (fun q : (Fin k → ℝ) × C(unitInterval, ℝ) × (ℕ → Bool) ↦
      S.indicator (1 : PatternPerm → ℝ≥0∞) (Ψ q)) := by
    classical
    let term : BinaryTree Unit → (Fin k → ℝ) × C(unitInterval, ℝ) × (ℕ → Bool) → ℝ≥0∞ := fun t ↦
      {q | cartesianTree (im (q.1, q.2.1)) = t}.indicator fun q ↦
        if h : t.numNodes = k - 1 then
          S.indicator 1 (evalSignedTree t fun j ↦ sgn q (j.cast h)) else 0
    have hEq : (fun q ↦ S.indicator (1 : PatternPerm → ℝ≥0∞) (Ψ q)) =
        fun q ↦ ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), term t q := funext fun q ↦ by
      rw [Finset.sum_eq_single (cartesianTree (im (q.1, q.2.1)))]
      · dsimp only [term]
        rw [Set.indicator_of_mem
            (s := {p : (Fin k → ℝ) × C(unitInterval, ℝ) × (ℕ → Bool) |
              cartesianTree (im (p.1, p.2.1)) = cartesianTree (im (q.1, q.2.1))}) rfl,
          dite_eq_left (cartesianTree_numNodes _)]
      · intro t _ hne; exact Set.indicator_of_notMem (fun h : _ = t ↦ hne h.symm) _
      · intro hn; exact absurd (BinaryTree.mem_treesOfNumNodesEq.mpr (cartesianTree_numNodes _)) hn
    rw [hEq]; refine Finset.measurable_sum _ fun t _ ↦ Measurable.indicator ?_
      ((measurableSet_cartesianTree_eq t).preimage
        (hm_im.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    split_ifs with h
    · exact (measurable_const.indicator hS).comp (Measurable.of_discrete.comp
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (j.cast h)).comp hm_sgn))
    · exact measurable_const
  rw [Permuton.annealedSampledPermLaw_def, biasedBrownianSeparablePermutonLaw_def]
  dsimp only [id_eq]
  rw [Measure.bind_apply hS (Permuton.measurable_sampledPermLaw k hk).aemeasurable,
    lintegral_map (f := fun μ : Permuton ↦ μ.sampledPermLaw k hk S)
      ((Measure.measurable_coe hS).comp (Permuton.measurable_sampledPermLaw k hk))
      measurable_biasedBrownianSeparableSample]
  obtain ⟨hUE_good, hE_good⟩ := ae_good_sample_excursion hk
  have hstep1 : ∀ᵐ ew ∂(μE.prod μB),
      (biasedBrownianSeparableSample ew.1 ew.2).sampledPermLaw k hk S =
        ∫⁻ u, S.indicator 1 (Ψ (u, ew)) ∂μU := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE_good] with ⟨e, ω⟩ hU_g
    have hm_g : Measurable (fun x : ℝ ↦ (x, orderLevelFun (excursionSignedRel e ω) x)) :=
      measurable_id.prodMk (measurable_orderLevelFun (measurableSet_excursionSignedRel e ω))
    have hm_pg : Measurable (fun (u : Fin k → ℝ) (i : Fin k) ↦
        (u i, orderLevelFun (excursionSignedRel e ω) (u i))) :=
      measurable_pi_iff.mpr fun i ↦ hm_g.comp (measurable_pi_apply i)
    rw [Permuton.sampledPermLaw_def, toMeasure_biasedBrownianSeparableSample, graphMeasure_def,
      pi_map_eq_map_comp_pi unitUniformMeasure hm_g k,
      Measure.map_map (measurable_inducedPatternPerm hk) hm_pg,
      Measure.map_apply ((measurable_inducedPatternPerm hk).comp hm_pg) hS,
      ← lintegral_indicator_one (hS.preimage ((measurable_inducedPatternPerm hk).comp hm_pg))]
    have hd : ∀ᵐ u ∂μU, IsDistinctCoords fun i ↦
        (u i, orderLevelFun (excursionSignedRel e ω) (u i)) := by
      have h := ae_isDistinctCoords (biasedBrownianSeparableSample e ω) k
      rw [toMeasure_biasedBrownianSeparableSample, graphMeasure_def,
        pi_map_eq_map_comp_pi unitUniformMeasure hm_g k] at h
      exact ae_of_ae_map hm_pg.aemeasurable h
    have hr : ∀ᵐ u ∂μU, ∀ i j : Fin k, i ≠ j → (excursionSignedRel e ω (u i) (u j) ↔
        orderLevelFun (excursionSignedRel e ω) (u i) <
          orderLevelFun (excursionSignedRel e ω) (u j)) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
        by_cases hij : i = j; · exact Eventually.of_forall fun _ h ↦ absurd hij h
        · have hpair := ae_rel_iff_orderLevelFun_lt (isAEContinuumTotalOrder_excursionSignedRel e ω)
          rw [← map_eval_pair_pi unitUniformMeasure hij] at hpair
          filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk
            (measurable_pi_apply j)).aemeasurable hpair] with u hu _; exact hu
    refine lintegral_congr_ae ?_
    filter_upwards [hU_g, hd, hr] with u ⟨huI, huInj, hrInj, _⟩ hdu hru
    have heq : inducedPatternPerm hk (fun i ↦ (u i, orderLevelFun (excursionSignedRel e ω) (u i))) =
        Ψ (u, e, ω) := inducedPatternPerm_eq_evalSignedTree_cartesianTree hk e ω
      (fun i ↦ ⟨(huI i).1.le, (huI i).2.le⟩) huInj hrInj hdu hru
    change (((fun u : Fin k → ℝ ↦ inducedPatternPerm hk
      (fun i ↦ (u i, orderLevelFun (excursionSignedRel e ω) (u i)))) ⁻¹' S).indicator 1 u) =
      S.indicator 1 (Ψ (u, e, ω))
    by_cases h : Ψ (u, e, ω) ∈ S
    · rw [Set.indicator_of_mem (show u ∈ _ ⁻¹' S from by simpa [heq] using h),
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show u ∉ _ ⁻¹' S from by simpa [heq] using h),
        Set.indicator_of_notMem h]
  rw [lintegral_congr_ae hstep1,
    lintegral_lintegral_swap (f := fun ew u ↦ S.indicator (1 : PatternPerm → ℝ≥0∞) (Ψ (u, ew)))
      (hm_SΨ.comp (measurable_snd.prodMk measurable_fst)).aemeasurable]
  have hF_m : Measurable (fun q : ((Fin k → ℝ) × C(unitInterval, ℝ)) × (ℕ → Bool) ↦
      S.indicator (1 : PatternPerm → ℝ≥0∞) (Ψ (q.1.1, q.1.2, q.2))) :=
    hm_SΨ.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  simp_rw [lintegral_prod (fun ew ↦ S.indicator 1 (Ψ (_, ew)))
    (hF_m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable]
  rw [← lintegral_prod (fun ue ↦ ∫⁻ ω, S.indicator 1 (Ψ (ue.1, ue.2, ω)) ∂μB)
    (Measurable.lintegral_prod_right' hF_m).aemeasurable]
  have hinner_eq : ∀ᵐ ue ∂(μU.prod μE),
      (∫⁻ ω, S.indicator 1 (Ψ (ue.1, ue.2, ω)) ∂μB) =
        signedCatalanPermLaw p (cartesianTree (im ue)) S := by
    filter_upwards [hUE_good] with ⟨u, e⟩ ⟨_, _, _, c, hcInj, hcEq⟩
    let t := cartesianTree (im (u, e))
    let g : (ℕ → Bool) → Fin t.numNodes → Bool :=
      fun ω j ↦ ω (c (j.cast (cartesianTree_numNodes _)))
    have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hlaw : μB.map (evalSignedTree t ∘ g) = signedCatalanPermLaw p t := by
      rw [← Measure.map_map Measurable.of_discrete hg,
        show μB = Measure.infinitePi (fun _ : ℕ ↦ bernoulliSignMeasure p) from
          bernoulliSeqMeasure_def p,
        show g = fun ω j ↦ ω ((c ∘ Fin.cast (cartesianTree_numNodes _)) j) from rfl,
        map_infinitePi_comp_injective (bernoulliSignMeasure p) (hcInj.comp (Fin.cast_injective _)),
        map_evalSignedTree_bernoulliSignMeasure]
    rw [show (fun ω : ℕ → Bool ↦ S.indicator (1 : PatternPerm → ℝ≥0∞) (Ψ (u, e, ω))) =
        ((evalSignedTree t ∘ g) ⁻¹' S).indicator 1 from funext fun ω ↦ by
      have hψ : Ψ (u, e, ω) = evalSignedTree t (g ω) :=
        congrArg (evalSignedTree t) (funext fun j ↦ hcEq ω _)
      by_cases h : evalSignedTree t (g ω) ∈ S <;> simp [hψ, h],
      lintegral_indicator_one (hS.preimage (Measurable.of_discrete.comp hg)),
      ← Measure.map_apply (Measurable.of_discrete.comp hg) hS, hlaw]
  rw [lintegral_congr_ae hinner_eq, catalanSignedTreePermLaw_apply p k hk S]
  let indT : BinaryTree Unit → (Fin k → ℝ) × C(unitInterval, ℝ) → ℝ≥0∞ := fun t ↦
    {q | cartesianTree (im q) = t}.indicator (fun _ ↦ signedCatalanPermLaw p t S)
  have hsum : ∀ s : Finset (BinaryTree Unit),
      (∫⁻ ue, ∑ t ∈ s, indT t ue ∂(μU.prod μE)) = ∑ t ∈ s, ∫⁻ ue, indT t ue ∂(μU.prod μE) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (measurable_const.indicator
        ((measurableSet_cartesianTree_eq a).preimage hm_im) : Measurable (indT a)), ih]
  rw [show (fun ue ↦ signedCatalanPermLaw p (cartesianTree (im ue)) S) =
      fun ue ↦ ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), indT t ue from funext fun ue ↦ by
    rw [Finset.sum_eq_single (cartesianTree (im ue))]
    · simp [indT]
    · intro t _ hne; exact Set.indicator_of_notMem (fun h : _ = t ↦ hne h.symm) _
    · intro hn; exact absurd (BinaryTree.mem_treesOfNumNodesEq.mpr (cartesianTree_numNodes _)) hn,
    hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hm_t : MeasurableSet {q : (Fin k → ℝ) × C(unitInterval, ℝ) | cartesianTree (im q) = t} :=
    (measurableSet_cartesianTree_eq t).preimage hm_im
  dsimp only [indT]
  rw [lintegral_indicator_const hm_t,
    uniform_cartesianTree_stdBrownianExcursionMeasure hk t (BinaryTree.mem_treesOfNumNodesEq.mp ht),
    mul_comm]

end PaperLib.ProbabilityTheory
