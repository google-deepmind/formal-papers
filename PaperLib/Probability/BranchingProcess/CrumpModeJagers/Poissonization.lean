module

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Chronological

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Pittel Poissonization Equivalence and Iyer Structural Characterization

Establishes Pittel's exact poissonization equivalence identifying the chronological parent
trajectory under `cmjLaw (pureBirthLaw f)` with the preferential attachment law
`preferentialAttachmentLaw f`, and Iyer's structural theorem showing that explosive
preferential attachment trees with `∑ k, (f k)⁻¹ = ∞` are almost surely locally finite (contain
no infinite stars), possess a unique rooted ray, and are one-ended.

## Main declarations

- `PaperLib.ProbabilityTheory.map_cmjChronParent_pureBirthLaw`
- `PaperLib.ProbabilityTheory.iyer_preferential_attachment_no_infinite_stars_unique_ray`

## References

* Oleksii Galganov, Andrii Ilienko, *Explosion and non-explosion in pure birth
  Crump--Mode--Jagers branching processes*, arXiv:2601.06850 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 3. Pittel Poissonization Equivalence -/

private def anchorStep {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (n : Fin N) : Fin (N + 1) :=
  let r := recursivePrefixOutDegree m n.val (m n).val
  if r = 0 then ⟨(m n).val, by have := (m n).isLt; omega⟩
  else
    let idxSet := Finset.univ.filter fun k : Fin N ↦ (m k).val = (m n).val
    have hr_lt : r - 1 < idxSet.card :=
      Nat.lt_of_le_of_lt (Nat.sub_le r 1) (recursivePrefixOutDegree_lt_card_filter m n)
    (idxSet.orderEmbOfFin rfl ⟨r - 1, hr_lt⟩).succ

private lemma anchorStep_le {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (n : Fin N) :
    (anchorStep m n).val ≤ n.val := by
  dsimp only [anchorStep]; split_ifs with hr
  · dsimp only; have := (m n).isLt; omega
  · let idxSet := Finset.univ.filter fun k : Fin N ↦ (m k).val = (m n).val
    have hr_lt : recursivePrefixOutDegree m n.val (m n).val - 1 < idxSet.card :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (recursivePrefixOutDegree_lt_card_filter m n)
    let k := idxSet.orderEmbOfFin rfl ⟨recursivePrefixOutDegree m n.val (m n).val - 1, hr_lt⟩
    suffices hkn : k < n by change k.val + 1 ≤ n.val; omega
    by_contra hnk
    have hle : recursivePrefixOutDegree m n.val (m n).val ≤
        (idxSet.filter fun s : Fin N ↦ s < k).card := by
      simp only [recursivePrefixOutDegree_def]
      refine Finset.card_le_card fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet, Fin.lt_def] at hs ⊢
      exact ⟨hs.2, lt_of_lt_of_le hs.1 (not_lt.mp hnk)⟩
    rw [card_filter_lt_orderEmbOfFin] at hle; dsimp only at hle; omega

private lemma IsRegularCMJConfig.clusterBirthTime_recursivePrefixWord_succ
    {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) (n : Fin N) :
    clusterBirthTime ω (recursivePrefixWord m n.succ) =
      clusterBirthTime ω (recursivePrefixWord m (anchorStep m n)) +
        ((pureBirthInterarrival
          (ω (recursivePrefixWord m ⟨(m n).val, by have := (m n).isLt; omega⟩))
          (recursivePrefixOutDegree m n.val (m n).val) : ℝ≥0) : ℝ≥0∞) := by
  have hreg1 := ((isRegularCMJConfig_def ω).mp hreg).1
  dsimp only [anchorStep]; split_ifs with hr
  · rw [recursivePrefixWord_succ, hr, clusterBirthTime_cons, (hreg1 _ _).2]; simp
  · let idxSet := Finset.univ.filter fun k : Fin N ↦ (m k).val = (m n).val
    let r := recursivePrefixOutDegree m n.val (m n).val
    have hr_lt : r - 1 < idxSet.card :=
      Nat.lt_of_le_of_lt (Nat.sub_le r 1) (recursivePrefixOutDegree_lt_card_filter m n)
    let k := idxSet.orderEmbOfFin rfl ⟨r - 1, hr_lt⟩
    have hkm : (m k).val = (m n).val :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem idxSet rfl ⟨r - 1, hr_lt⟩)).2
    have hr_succ : recursivePrefixOutDegree m n.val (m n).val = (r - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)).symm
    rw [recursivePrefixWord_succ m n, recursivePrefixWord_succ m k,
      show recursivePrefixWord m ⟨(m k).val, by have := (m k).isLt; omega⟩ =
        recursivePrefixWord m ⟨(m n).val, by have := (m n).isLt; omega⟩ from
          congrArg (recursivePrefixWord m) (Fin.ext hkm),
      hkm, recursivePrefixOutDegree_orderEmbOfFin m (m n).val ⟨r - 1, hr_lt⟩, hr_succ]
    simp only [clusterBirthTime_cons, (hreg1 _ _).2]
    rw [Finset.sum_range_succ (n := (r - 1) + 1), ENNReal.coe_add, add_assoc]

private def boundaryAnchor {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (j : Fin (N + 1)) :
    Fin (N + 1) :=
  let idxSet := Finset.univ.filter fun k : Fin N ↦ (m k).val = j.val
  if hq : idxSet.card = 0 then j
  else (idxSet.orderEmbOfFin rfl ⟨idxSet.card - 1, by omega⟩).succ

private lemma IsRegularCMJConfig.clusterBirthTime_boundary_child
    {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) (j : Fin (N + 1)) :
    clusterBirthTime ω (recursivePrefixOutDegree m N j.val :: recursivePrefixWord m j) =
      clusterBirthTime ω (recursivePrefixWord m (boundaryAnchor m j)) +
        ((pureBirthInterarrival (ω (recursivePrefixWord m j))
          (recursivePrefixOutDegree m N j.val) : ℝ≥0) : ℝ≥0∞) := by
  let idxSet := Finset.univ.filter fun k : Fin N ↦ (m k).val = j.val
  have hcard : idxSet.card = recursivePrefixOutDegree m N j.val := by
    simp [idxSet, recursivePrefixOutDegree_def]
  have hreg1 := ((isRegularCMJConfig_def ω).mp hreg).1
  dsimp only [boundaryAnchor]; split_ifs with hq
  · rw [show recursivePrefixOutDegree m N j.val = 0 from hcard ▸ hq,
      clusterBirthTime_cons, (hreg1 _ _).2]; simp
  · have hq_lt : idxSet.card - 1 < idxSet.card := Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one
    let k := idxSet.orderEmbOfFin rfl ⟨idxSet.card - 1, hq_lt⟩
    have hkm : (m k).val = j.val :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem idxSet rfl ⟨idxSet.card - 1, hq_lt⟩)).2
    have hq_succ : recursivePrefixOutDegree m N j.val = (idxSet.card - 1) + 1 := by
      rw [← hcard]; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)).symm
    rw [recursivePrefixWord_succ m k,
      show recursivePrefixWord m ⟨(m k).val, by have := (m k).isLt; omega⟩ =
        recursivePrefixWord m j from congrArg (recursivePrefixWord m) (Fin.ext hkm),
      hkm, recursivePrefixOutDegree_orderEmbOfFin m j.val ⟨idxSet.card - 1, hq_lt⟩, hq_succ]
    dsimp only [idxSet]; simp only [clusterBirthTime_cons, (hreg1 _ _).2]
    rw [Finset.sum_range_succ (n := (idxSet.card - 1) + 1), ENNReal.coe_add, add_assoc]

private lemma map_pureBirthInterarrival_cmjLaw {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    (cmjLaw (pureBirthLaw f)).map
        (fun ω (p : List ℕ × ℕ) ↦ pureBirthInterarrival (ω p.1) p.2) =
      Measure.infinitePi fun p : List ℕ × ℕ ↦ nnrealExpMeasure (f p.2) := by
  have _ : ∀ k : ℕ, IsProbabilityMeasure (nnrealExpMeasure (f k)) :=
    fun k ↦ isProbabilityMeasure_nnrealExpMeasure (hf k)
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  have hm1 : Measurable fun (ν : Measure ℝ≥0) (k : ℕ) ↦ pureBirthInterarrival ν k := by fun_prop
  have h1 : iIndepFun (fun (u : List ℕ) (ω : List ℕ → Measure ℝ≥0) (k : ℕ) ↦
      pureBirthInterarrival (ω u) k) (cmjLaw (pureBirthLaw f)) := by
    rw [cmjLaw_def]; exact iIndepFun_infinitePi (P := fun _ : List ℕ ↦ pureBirthLaw f)
      (X := fun _ ν k ↦ pureBirthInterarrival ν k) (fun _ ↦ hm1)
  have h2 : ∀ u : List ℕ, iIndepFun (fun (k : ℕ) (ω : List ℕ → Measure ℝ≥0) ↦
      pureBirthInterarrival (ω u) k) (cmjLaw (pureBirthLaw f)) := fun u ↦ by
    change iIndepFun
      (fun k : ℕ ↦ (fun ν ↦ pureBirthInterarrival ν k) ∘ (fun ω : List ℕ → Measure ℝ≥0 ↦ ω u)) _
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun k ↦ (measurable_pureBirthInterarrival k).comp (measurable_pi_apply u))]
    change (cmjLaw (pureBirthLaw f)).map
        ((fun (ν : Measure ℝ≥0) (k : ℕ) ↦ pureBirthInterarrival ν k) ∘
          (fun ω : List ℕ → Measure ℝ≥0 ↦ ω u)) = _
    rw [← Measure.map_map hm1 (measurable_pi_apply u), cmjLaw_def, Measure.infinitePi_map_eval]
    refine ((iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pureBirthInterarrival).mp
      (iIndepFun_interarrival_pureBirthLaw hf)).trans
      (congrArg Measure.infinitePi (funext fun k ↦ ?_))
    rw [← Measure.map_map (measurable_pureBirthInterarrival k) (measurable_pi_apply u),
      Measure.infinitePi_map_eval]
  have hunc : iIndepFun (fun (p : List ℕ × ℕ) (ω : List ℕ → Measure ℝ≥0) ↦
      pureBirthInterarrival (ω p.1) p.2) (cmjLaw (pureBirthLaw f)) :=
    iIndepFun_uncurry'
      (fun u k ↦ (measurable_pureBirthInterarrival k).comp (measurable_pi_apply u)) h1 h2
  have hunc_map := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun p : List ℕ × ℕ ↦
        (measurable_pureBirthInterarrival p.2).comp (measurable_pi_apply p.1))).mp
    (show iIndepFun (fun p : List ℕ × ℕ ↦
      (fun ν ↦ pureBirthInterarrival ν p.2) ∘ (fun ω : List ℕ → Measure ℝ≥0 ↦ ω p.1)) _
      from hunc)
  rw [show (cmjLaw (pureBirthLaw f)).map
        (fun ω (p : List ℕ × ℕ) ↦ pureBirthInterarrival (ω p.1) p.2) =
      Measure.map (fun ω (p : List ℕ × ℕ) ↦
        ((fun ν ↦ pureBirthInterarrival ν p.2) ∘
          (fun ω : List ℕ → Measure ℝ≥0 ↦ ω p.1)) ω) (cmjLaw (pureBirthLaw f)) from rfl,
    hunc_map]
  refine congrArg Measure.infinitePi (funext fun p ↦ ?_)
  rw [← Measure.map_map (measurable_pureBirthInterarrival p.2) (measurable_pi_apply p.1),
    cmjLaw_def, Measure.infinitePi_map_eval]
  exact (hasLaw_interarrival_pureBirthLaw hf p.2).map_eq

private lemma map_coe_infinitePi_nnrealExpMeasure {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    {κ : Type*} [Fintype κ] (h : κ → List ℕ × ℕ) :
    (Measure.infinitePi fun a : κ ↦ nnrealExpMeasure (f (h a).2)).map
      (fun (x : κ → ℝ≥0) (a : κ) ↦ (x a : ℝ)) =
    Measure.pi fun a : κ ↦ expMeasure (f (h a).2) := by
  have _ : ∀ k : ℕ, IsProbabilityMeasure (nnrealExpMeasure (f k)) :=
    fun k ↦ isProbabilityMeasure_nnrealExpMeasure (hf k)
  have _ : ∀ k : ℕ, IsProbabilityMeasure (expMeasure (f k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hf k)
  rw [Measure.infinitePi_eq_pi]
  have hind : iIndepFun (fun (a : κ) (x : κ → ℝ≥0) ↦ (x a : ℝ))
      (Measure.pi fun a : κ ↦ nnrealExpMeasure (f (h a).2)) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ (r : ℝ≥0) ↦ (r : ℝ)) (fun _ ↦ NNReal.continuous_coe.measurable)
  refine ((iIndepFun_iff_map_fun_eq_pi_map
    (fun a ↦ (NNReal.continuous_coe.measurable.comp (measurable_pi_apply a)).aemeasurable)).mp
    hind).trans (congrArg Measure.pi (funext fun a ↦ ?_))
  rw [← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply a),
    (measurePreserving_eval (fun a : κ ↦ nnrealExpMeasure (f (h a).2)) a).map_eq,
    nnrealExpMeasure_def, Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : (fun r : ℝ ↦ ((Real.toNNReal r : ℝ≥0) : ℝ)) =ᵐ[expMeasure (f (h a).2)] id :=
    (ae_pos_expMeasure _).mono fun r hr ↦ by simp [Real.coe_toNNReal r hr.le]
  change (expMeasure _).map (fun r : ℝ ↦ ((Real.toNNReal r : ℝ≥0) : ℝ)) = _
  rw [Measure.map_congr hae, Measure.map_id]

private lemma map_pair_real_interarrival_cmjLaw {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {e : κ₁ → List ℕ × ℕ} {g : κ₂ → List ℕ × ℕ}
    (he : Function.Injective e) (hg : Function.Injective g)
    (heg : Disjoint (Set.range e) (Set.range g)) :
    (cmjLaw (pureBirthLaw f)).map (fun ω ↦
        (fun a : κ₁ ↦ (pureBirthInterarrival (ω (e a).1) (e a).2 : ℝ),
         fun b : κ₂ ↦ (pureBirthInterarrival (ω (g b).1) (g b).2 : ℝ))) =
      (Measure.pi fun a : κ₁ ↦ expMeasure (f (e a).2)).prod
        (Measure.pi fun b : κ₂ ↦ expMeasure (f (g b).2)) := by
  have _ : ∀ k : ℕ, IsProbabilityMeasure (nnrealExpMeasure (f k)) :=
    fun k ↦ isProbabilityMeasure_nnrealExpMeasure (hf k)
  have _ : ∀ k : ℕ, IsProbabilityMeasure (expMeasure (f k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hf k)
  let Φ : (List ℕ → Measure ℝ≥0) → List ℕ × ℕ → ℝ≥0 :=
    fun ω p ↦ pureBirthInterarrival (ω p.1) p.2
  have hpair_nn : (cmjLaw (pureBirthLaw f)).map
      (fun ω ↦ (fun a : κ₁ ↦ Φ ω (e a), fun b : κ₂ ↦ Φ ω (g b))) =
      (Measure.infinitePi fun a : κ₁ ↦ nnrealExpMeasure (f (e a).2)).prod
        (Measure.infinitePi fun b : κ₂ ↦ nnrealExpMeasure (f (g b).2)) := by
    rw [show (fun ω ↦ (fun a : κ₁ ↦ Φ ω (e a), fun b : κ₂ ↦ Φ ω (g b))) =
        (fun z : List ℕ × ℕ → ℝ≥0 ↦ (fun a ↦ z (e a), fun b ↦ z (g b))) ∘ Φ from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_pureBirthInterarrival_cmjLaw hf,
      infinitePi_map_pair_comp _ hg heg, Measure.map_infinitePi_infinitePi_of_inj he]
  let pm := Prod.map (fun (x : κ₁ → ℝ≥0) (a : κ₁) ↦ (x a : ℝ))
    (fun (y : κ₂ → ℝ≥0) (b : κ₂) ↦ (y b : ℝ))
  have hm_pm : Measurable pm := by fun_prop
  rw [show (fun ω ↦ (fun a : κ₁ ↦ (Φ ω (e a) : ℝ), fun b : κ₂ ↦ (Φ ω (g b) : ℝ))) =
      pm ∘ (fun ω ↦ (fun a : κ₁ ↦ Φ ω (e a), fun b : κ₂ ↦ Φ ω (g b))) from rfl,
    ← Measure.map_map hm_pm (by fun_prop), hpair_nn]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hm_pm (hs.prod ht),
    ← map_coe_infinitePi_nnrealExpMeasure hf e, ← map_coe_infinitePi_nnrealExpMeasure hf g,
    Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) ht,
    show pm ⁻¹' (s ×ˢ t) = ((fun (x : κ₁ → ℝ≥0) (a : κ₁) ↦ (x a : ℝ)) ⁻¹' s) ×ˢ
      ((fun (y : κ₂ → ℝ≥0) (b : κ₂) ↦ (y b : ℝ)) ⁻¹' t) by ext ⟨x, y⟩; simp [pm],
    Measure.prod_prod]

private def simplexBirthTimeAux {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) :
    ℕ → (Fin N → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x =>
    if hn : n < N then simplexBirthTimeAux m (anchorStep m ⟨n, hn⟩).val x + x ⟨n, hn⟩ else 0
termination_by i => i
decreasing_by have hle := anchorStep_le m ⟨n, hn⟩; dsimp only at hle; omega

private def simplexBirthTime {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (x : Fin N → ℝ)
    (i : Fin (N + 1)) : ℝ := simplexBirthTimeAux m i.val x

private lemma simplexBirthTime_zero {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (x : Fin N → ℝ) :
    simplexBirthTime m x 0 = 0 := by simp [simplexBirthTime, simplexBirthTimeAux.eq_1]

private lemma simplexBirthTime_succ {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) (x : Fin N → ℝ)
    (n : Fin N) :
    simplexBirthTime m x n.succ = simplexBirthTime m x (anchorStep m n) + x n := by
  simp [simplexBirthTime, simplexBirthTimeAux.eq_2, n.isLt]

private lemma volume_measurePreserving_update_add {M : ℕ} (n : Fin (M + 1))
    (g : (Fin (M + 1) → ℝ) → ℝ) (hg : Measurable g)
    (hg_indep : ∀ x z, g (Function.update x n z) = g x) :
    MeasurePreserving (fun x : Fin (M + 1) → ℝ ↦ Function.update x n (x n + g x))
      volume volume := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) n
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) n
  let ψ : ℝ × (Fin M → ℝ) → ℝ × (Fin M → ℝ) := fun p ↦ (p.1 + g (e.symm (0, p.2)), p.2)
  have hψ : MeasurePreserving ψ (volume.prod volume) (volume.prod volume) := by
    refine ⟨by fun_prop, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply (by fun_prop) (hs.prod ht),
      Measure.prod_apply_symm ((by fun_prop : Measurable ψ) (hs.prod ht))]
    refine (lintegral_congr fun x' ↦ ?_).trans
      ((Measure.prod_apply_symm (hs.prod ht)).symm.trans (Measure.prod_prod s t))
    have hslice : (fun y : ℝ ↦ (y, x')) ⁻¹' (ψ ⁻¹' (s ×ˢ t)) =
        if x' ∈ t then (· + g (e.symm (0, x'))) ⁻¹' s else ∅ := by
      ext y; simp only [ψ, mem_preimage, mem_prod]; split_ifs with hxt <;> simp [hxt]
    have hslice₂ : (fun y : ℝ ↦ (y, x')) ⁻¹' (s ×ˢ t) = if x' ∈ t then s else ∅ := by
      ext y; simp only [mem_preimage, mem_prod]; split_ifs with hxt <;> simp [hxt]
    rw [hslice, hslice₂]; split_ifs with hxt
    · rw [← Measure.map_apply (measurable_add_const _) hs,
        (measurePreserving_add_right volume _).map_eq]
    · rfl
  have hconj : (fun x : Fin (M + 1) → ℝ ↦ Function.update x n (x n + g x)) = e.symm ∘ ψ ∘ e := by
    ext x i; simp only [Function.comp_apply, ψ, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      MeasurableEquiv.piFinSuccAbove_apply]
    by_cases hin : i = n
    · subst hin; simp only [Function.update_self]
      have hupd : (Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ ℝ) i)
          (0, ((Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ ℝ) i).symm x).2) =
          Function.update x i 0 := by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · simp [Fin.insertNthEquiv, Fin.insertNth, hki]
      rw [hupd, hg_indep]; simp [Fin.insertNthEquiv, Fin.insertNth]
    · simp [Fin.insertNthEquiv, Fin.insertNth, hin]
  rw [hconj]; exact he.symm.comp (hψ.comp he)

private lemma volume_measurePreserving_triangular {M : ℕ}
    (f : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ))
    (g : Fin (M + 1) → (Fin (M + 1) → ℝ) → ℝ)
    (hg_meas : ∀ k, Measurable (g k))
    (hg_indep : ∀ k x z, g k (Function.update x k z) = g k x)
    (hf_step : ∀ (k : Fin (M + 1)) (x y : Fin (M + 1) → ℝ),
      (∀ i : Fin (M + 1), i.val < k.val → y i = f x i) → y k = x k → y k + g k y = f x k) :
    MeasurePreserving f volume volume := by
  suffices hrec : ∀ (k : ℕ), k ≤ M + 1 →
      ∃ φ : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ),
        MeasurePreserving φ volume volume ∧
        ∀ x (i : Fin (M + 1)), φ x i = if i.val < k then f x i else x i by
    obtain ⟨φ, hφ_mp, hφ_eq⟩ := hrec (M + 1) le_rfl
    have hφ_f : φ = f := funext fun x ↦ funext fun i ↦ by rw [hφ_eq x i]; exact ite_eq_left i.isLt
    exact hφ_f ▸ hφ_mp
  intro k hk; induction k with
  | zero => exact ⟨id, MeasurePreserving.id volume, fun x i ↦ by simp⟩
  | succ k ih =>
    obtain ⟨φ, hφ_mp, hφ_eq⟩ := ih (Nat.le_of_succ_le hk)
    let kf : Fin (M + 1) := ⟨k, hk⟩
    refine ⟨(fun y ↦ Function.update y kf (y kf + g kf y)) ∘ φ,
      (volume_measurePreserving_update_add kf (g kf) (hg_meas kf) (hg_indep kf)).comp hφ_mp,
      fun x i ↦ ?_⟩
    simp only [Function.comp_apply, Function.update_apply]
    rcases eq_or_ne i kf with rfl | hik
    · simp only [↓reduceIte]; rw [ite_eq_left (Nat.lt_succ_self k)]
      exact hf_step kf x (φ x) (fun j hj ↦ by rw [hφ_eq x j, ite_eq_left hj])
        (by rw [hφ_eq x kf, ite_eq_right (lt_irrefl _)])
    · have hne : i.val ≠ k := Fin.val_ne_of_ne hik
      rw [ite_eq_right hik, hφ_eq x i]
      by_cases hilt : i.val < k
      · rw [ite_eq_left (Nat.lt_succ_of_lt hilt), ite_eq_left hilt]
      · rw [ite_eq_right hilt, ite_eq_right (by omega)]

@[fun_prop] private lemma measurable_simplexBirthTime {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) (i : Fin (N + 1)) :
    Measurable fun x : Fin N → ℝ ↦ simplexBirthTime m x i := by
  suffices h : ∀ k : ℕ, Measurable fun x : Fin N → ℝ ↦ simplexBirthTimeAux m k x from h i.val
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp only [simplexBirthTimeAux.eq_1]; exact measurable_const
    | succ n =>
      simp only [simplexBirthTimeAux.eq_2]; split_ifs with hn
      · exact (ih _ (Nat.lt_succ_of_le (anchorStep_le m ⟨n, hn⟩))).add (measurable_pi_apply _)
      · exact measurable_const

private lemma IsRegularCMJConfig.clusterBirthTime_recursivePrefixWord_eq_ofReal
    {ω : List ℕ → Measure ℝ≥0} (hreg : IsRegularCMJConfig ω) {N : ℕ}
    (m : ∀ n : Fin N, Fin (n.val + 1)) (i : Fin (N + 1)) :
    let x : Fin N → ℝ := fun n ↦
      (pureBirthInterarrival (ω (recursivePrefixWord m ⟨(m n).val, by have := (m n).isLt; omega⟩))
        (recursivePrefixOutDegree m n.val (m n).val) : ℝ)
    0 ≤ simplexBirthTime m x i ∧
      clusterBirthTime ω (recursivePrefixWord m i) = ENNReal.ofReal (simplexBirthTime m x i) := by
  intro x; rcases i with ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [simplexBirthTime_zero m x]
    | succ n =>
      let nf : Fin N := ⟨n, by omega⟩
      have hanc := ih (anchorStep m nf).val (Nat.lt_succ_of_le (anchorStep_le m nf))
        (anchorStep m nf).isLt
      have hs : simplexBirthTime m x ⟨n + 1, hi⟩ =
          simplexBirthTime m x (anchorStep m nf) + x nf := simplexBirthTime_succ m x nf
      refine ⟨hs ▸ add_nonneg hanc.1 (NNReal.coe_nonneg _), ?_⟩
      rw [hs, ENNReal.ofReal_add hanc.1 (NNReal.coe_nonneg _), ← hanc.2,
        show (⟨n + 1, hi⟩ : Fin (N + 1)) = nf.succ from rfl,
        hreg.clusterBirthTime_recursivePrefixWord_succ m nf]
      simp [nf, ENNReal.ofReal_coe_nnreal]

private def simplexBirthTimeMap {M : ℕ} (m : ∀ n : Fin (M + 1), Fin (n.val + 1))
    (x : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ := fun n ↦ simplexBirthTime m x n.succ

private def simplexBirthTimeInv {M : ℕ} (m : ∀ n : Fin (M + 1), Fin (n.val + 1))
    (t : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun n ↦ t n - if h0 : (anchorStep m n).val = 0 then 0
    else t ⟨(anchorStep m n).val - 1, by have := anchorStep_le m n; omega⟩

private lemma simplexBirthTimeMap_left_inv {M : ℕ} (m : ∀ n : Fin (M + 1), Fin (n.val + 1))
    (x : Fin (M + 1) → ℝ) : simplexBirthTimeInv m (simplexBirthTimeMap m x) = x := by
  ext n; simp only [simplexBirthTimeInv, simplexBirthTimeMap, simplexBirthTime_succ]
  split_ifs with h0
  · rw [show anchorStep m n = 0 from Fin.ext h0, simplexBirthTime_zero]; ring
  · let k₀ : Fin (M + 1) := ⟨(anchorStep m n).val - 1, by have := anchorStep_le m n; omega⟩
    rw [show simplexBirthTime m x (anchorStep m n) = simplexBirthTime m x k₀.succ from
      congrArg _ (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm), simplexBirthTime_succ]
    dsimp only [k₀]; ring

private lemma simplexBirthTimeMap_right_inv {M : ℕ} (m : ∀ n : Fin (M + 1), Fin (n.val + 1))
    (t : Fin (M + 1) → ℝ) : simplexBirthTimeMap m (simplexBirthTimeInv m t) = t := by
  ext ⟨n, hn⟩; induction n using Nat.strong_induction_on with
  | ind n ih =>
    let nf : Fin (M + 1) := ⟨n, hn⟩
    change simplexBirthTime m (simplexBirthTimeInv m t) nf.succ = t nf
    rw [simplexBirthTime_succ]; simp only [simplexBirthTimeInv]; split_ifs with h0
    · rw [show anchorStep m nf = 0 from Fin.ext h0, simplexBirthTime_zero]; ring
    · have hle : (anchorStep m nf).val ≤ n := anchorStep_le m ⟨n, hn⟩
      let k₀ : Fin (M + 1) :=
        ⟨(anchorStep m nf).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.lt_of_le_of_lt hle hn)⟩
      have hih : simplexBirthTimeMap m (simplexBirthTimeInv m t) k₀ = t k₀ :=
        ih k₀.val (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one) hle) k₀.isLt
      rw [show simplexBirthTime m (simplexBirthTimeInv m t) (anchorStep m nf) =
          simplexBirthTimeMap m (simplexBirthTimeInv m t) k₀ from
            congrArg _ (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm), hih]
      dsimp only [k₀]; ring

private lemma volume_measurePreserving_simplexBirthTimeMap {M : ℕ}
    (m : ∀ n : Fin (M + 1), Fin (n.val + 1)) :
    MeasurePreserving (simplexBirthTimeMap m) volume volume := by
  refine volume_measurePreserving_triangular (simplexBirthTimeMap m)
    (fun k y ↦ if (anchorStep m k).val = 0 then 0
      else y ⟨(anchorStep m k).val - 1, by have := anchorStep_le m k; omega⟩)
    (fun k ↦ by split_ifs; exacts [measurable_const, measurable_pi_apply _])
    (fun k x z ↦ by
      split_ifs with h0
      · exact rfl
      · refine Function.update_of_ne (Fin.ne_of_val_ne ?_) z x
        have := anchorStep_le m k; dsimp only; omega)
    (fun k x y hy_lt hy_eq ↦ ?_)
  rw [hy_eq]; simp only [simplexBirthTimeMap, simplexBirthTime_succ]; split_ifs with h0
  · rw [show anchorStep m k = 0 from Fin.ext h0, simplexBirthTime_zero]; ring
  · let k₀ : Fin (M + 1) := ⟨(anchorStep m k).val - 1, by have := anchorStep_le m k; omega⟩
    have hsub : y k₀ = simplexBirthTimeMap m x k₀ :=
      hy_lt k₀ (by have := anchorStep_le m k; dsimp only [k₀]; omega)
    rw [show simplexBirthTime m x (anchorStep m k) = simplexBirthTimeMap m x k₀ from
      congrArg _ (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm), hsub]; ring

private lemma fin_Iic_zero {M : ℕ} : Finset.Iic (0 : Fin (M + 1)) = {0} := by
  ext i; rw [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; exact Nat.le_zero

private lemma fin_Iic_succ {M : ℕ} (n : ℕ) (hn : n + 1 < M + 1) :
    Finset.Iic (⟨n + 1, hn⟩ : Fin (M + 1)) =
      insert ⟨n + 1, hn⟩ (Finset.Iic ⟨n, Nat.lt_of_succ_lt hn⟩) ∧
    (⟨n + 1, hn⟩ : Fin (M + 1)) ∉ Finset.Iic (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin (M + 1)) :=
  ⟨by ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
   by simp only [Finset.mem_Iic, Fin.le_def]; omega⟩

private def gapSumMap {M : ℕ} (s : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun n ↦ ∑ i ∈ Finset.Iic n, s i

private def gapSumInv {M : ℕ} (t : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun n ↦ if n.val = 0 then t n else t n - t ⟨n.val - 1, by omega⟩

private lemma gapSumMap_left_inv {M : ℕ} (s : Fin (M + 1) → ℝ) :
    gapSumInv (gapSumMap s) = s := by
  ext ⟨n, hn⟩; simp only [gapSumInv, gapSumMap]; split_ifs with h0
  · subst h0; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨hIic, hnot⟩ := fin_Iic_succ m hn; rw [hIic, Finset.sum_insert hnot]; simp

private lemma gapSumMap_right_inv {M : ℕ} (t : Fin (M + 1) → ℝ) :
    gapSumMap (gapSumInv t) = t := by
  ext ⟨n, hn⟩; induction n with
  | zero => simp [gapSumMap, gapSumInv]
  | succ n ih =>
    obtain ⟨hIic, hnot⟩ := fin_Iic_succ n hn; simp only [gapSumMap] at ih ⊢
    rw [hIic, Finset.sum_insert hnot, ih (Nat.lt_of_succ_lt hn)]; simp [gapSumInv]

private lemma volume_measurePreserving_gapSumMap (M : ℕ) :
    MeasurePreserving (gapSumMap (M := M)) volume volume := by
  refine volume_measurePreserving_triangular gapSumMap
    (fun k y ↦ if k.val = 0 then 0 else y ⟨k.val - 1, by omega⟩)
    (fun k ↦ by split_ifs; exacts [measurable_const, measurable_pi_apply _])
    (fun k x z ↦ by
      split_ifs with h0
      · exact rfl
      · refine Function.update_of_ne (Fin.ne_of_val_ne ?_) z x; dsimp only; omega)
    (fun k x y hy_lt hy_eq ↦ ?_)
  rw [hy_eq]; simp only [gapSumMap]; split_ifs with h0
  · rw [show k = 0 from Fin.ext h0, fin_Iic_zero]; simp
  · rcases k with ⟨k, hk⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hsub := hy_lt ⟨m, Nat.lt_of_succ_lt hk⟩ (by dsimp only; omega)
    obtain ⟨hIic, hnot⟩ := fin_Iic_succ m hk
    rw [show y ⟨(⟨m + 1, hk⟩ : Fin (M + 1)).val - 1, by omega⟩ =
      y ⟨m, Nat.lt_of_succ_lt hk⟩ from rfl, hIic, Finset.sum_insert hnot, hsub]; rfl

private lemma orderEmbOfFin_val_eq_of_castSucc {K : ℕ}
    (s₁ : Finset (Fin (K + 1))) (s₂ : Finset (Fin K))
    (hs : ∀ k : Fin K, k.castSucc ∈ s₁ ↔ k ∈ s₂)
    {r : ℕ} (hr₁ : r < s₁.card) (hr₂ : r < s₂.card) :
    (s₁.orderEmbOfFin rfl ⟨r, hr₁⟩).val = (s₂.orderEmbOfFin rfl ⟨r, hr₂⟩).val := by
  let k₁ := s₁.orderEmbOfFin rfl ⟨r, hr₁⟩
  let k₂ := s₂.orderEmbOfFin rfl ⟨r, hr₂⟩
  have hltK : k₁.val < K := by
    by_contra hge
    have hk₁_last : k₁ = Fin.last K := Fin.ext (by dsimp only [k₁] at hge; simp; omega)
    have hle : s₂.card ≤ (s₁.filter fun x : Fin (K + 1) ↦ x < k₁).card :=
      Finset.card_le_card_of_injOn (fun x ↦ x.castSucc)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨(hs x).mpr hx, hk₁_last.symm ▸ Fin.castSucc_lt_last x⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
    rw [card_filter_lt_orderEmbOfFin] at hle; dsimp only at hle; omega
  let k₁' : Fin K := ⟨k₁.val, hltK⟩
  have hk₁'_mem : k₁' ∈ s₂ := (hs k₁').mp (Finset.orderEmbOfFin_mem s₁ rfl ⟨r, hr₁⟩)
  have hcard_lt : (s₂.filter fun x : Fin K ↦ x < k₁').card =
      (s₂.filter fun x : Fin K ↦ x < k₂).card := by
    rw [card_filter_lt_orderEmbOfFin s₂ ⟨r, hr₂⟩, ← card_filter_lt_orderEmbOfFin s₁ ⟨r, hr₁⟩]
    refine Finset.card_bij (fun x _ ↦ x.castSucc)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨(hs x).mpr (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) fun x hx ↦ ?_
    obtain ⟨hxs, hxk⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x.val, lt_trans hxk hltK⟩,
      Finset.mem_filter.mpr ⟨(hs ⟨x.val, lt_trans hxk hltK⟩).mp hxs, hxk⟩, Fin.ext rfl⟩
  have hk_eq : k₁' = k₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : insert k₁' (s₂.filter fun x : Fin K ↦ x < k₁') ⊆
          s₂.filter fun x : Fin K ↦ x < k₂ := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨hk₁'_mem, hlt⟩
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), hcard_lt] at this; omega
    · have hsub : insert k₂ (s₂.filter fun x : Fin K ↦ x < k₂) ⊆
          s₂.filter fun x : Fin K ↦ x < k₁' := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s₂ rfl ⟨r, hr₂⟩, hgt⟩
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hgt⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), hcard_lt] at this; omega
  exact congrArg Fin.val hk_eq

private lemma telescoping_simplex_exponent (f : ℕ → ℝ) (N : ℕ)
    (m : ∀ n : Fin N, Fin (n.val + 1)) (tBar : Fin (N + 1) → ℝ) :
    ∑ n : Fin N, f (recursivePrefixOutDegree m n.val (m n).val) *
        (tBar n.succ - tBar (anchorStep m n)) +
      ∑ j : Fin (N + 1), f (recursivePrefixOutDegree m N j.val) *
        (tBar (Fin.last N) - tBar (boundaryAnchor m j)) =
      ∑ k : Fin N, (∑ j ∈ Finset.range (k.val + 1), f (recursivePrefixOutDegree m k.val j)) *
        (tBar k.succ - tBar k.castSucc) := by
  induction N with
  | zero => simp [show boundaryAnchor m 0 = 0 from Fin.ext (by simp [boundaryAnchor])]
  | succ K ih =>
    let m' : ∀ n : Fin K, Fin (n.val + 1) := fun n ↦ m n.castSucc
    let tBar' : Fin (K + 1) → ℝ := fun i ↦ tBar i.castSucc
    have hanc_cast : ∀ n : Fin K, (anchorStep m n.castSucc).val = (anchorStep m' n).val := by
      intro n
      have hdeg : recursivePrefixOutDegree m n.val (m n.castSucc).val =
          recursivePrefixOutDegree m' n.val (m' n).val :=
        (recursivePrefixOutDegree_castSucc' m (Nat.le_of_lt n.isLt) _).symm
      dsimp only [anchorStep]; simp only [Fin.val_castSucc, hdeg]; split_ifs with hr
      · rfl
      · simp only [Fin.val_succ, Nat.add_right_cancel_iff]
        exact orderEmbOfFin_val_eq_of_castSucc _ _ (fun _ ↦ by simp [m']) _ _
    let j₀ : Fin (K + 1) := ⟨(m (Fin.last K)).val, (m (Fin.last K)).isLt⟩
    have hb_last : boundaryAnchor m (Fin.last (K + 1)) = Fin.last (K + 1) := by
      have hemp : (Finset.univ.filter fun k : Fin (K + 1) ↦ (m k).val = (K + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; have := (m k).isLt; omega
      simp [boundaryAnchor, hemp]
    have hb_j₀ : boundaryAnchor m j₀.castSucc = Fin.last (K + 1) := by
      let idxSet := Finset.univ.filter fun k : Fin (K + 1) ↦ (m k).val = j₀.castSucc.val
      have hlast_mem : Fin.last K ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hne : idxSet.card ≠ 0 := Finset.card_ne_zero.mpr ⟨Fin.last K, hlast_mem⟩
      dsimp only [boundaryAnchor]; split_ifs with hq
      · exact absurd hq hne
      · obtain ⟨idx₀, hidx₀⟩ := (Finset.orderIsoOfFin idxSet rfl).surjective
          ⟨Fin.last K, hlast_mem⟩
        set lastEl := idxSet.orderEmbOfFin rfl
          ⟨idxSet.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one⟩
        have hlast_eq : idxSet.orderEmbOfFin rfl idx₀ = Fin.last K := congrArg Subtype.val hidx₀
        have h1 : (Fin.last K).val ≤ lastEl.val := by
          rw [← hlast_eq]
          exact (idxSet.orderEmbOfFin rfl).monotone (Nat.le_sub_one_of_lt idx₀.isLt)
        have hval_eq : lastEl.val = K :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp lastEl.isLt) (by simpa using h1)
        exact Fin.ext (by change lastEl.val + 1 = K + 1; omega)
    have hanc_last : (anchorStep m (Fin.last K)).val = (boundaryAnchor m' j₀).val := by
      have hdeg_eq : recursivePrefixOutDegree m K j₀.val =
          (Finset.univ.filter fun k : Fin K ↦ (m' k).val = j₀.val).card := by
        rw [← recursivePrefixOutDegree_castSucc' m le_rfl _]
        simp [recursivePrefixOutDegree_def, m']
      have hcard_le : (Finset.univ.filter fun k : Fin K ↦ (m' k).val = (m (Fin.last K)).val).card ≤
          (Finset.univ.filter fun k : Fin (K + 1) ↦ (m k).val = (m (Fin.last K)).val).card :=
        Finset.card_le_card_of_injOn (fun k ↦ k.castSucc)
          (fun k hk ↦ by simpa [m'] using hk) (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
      dsimp only [anchorStep, boundaryAnchor]
      change ((if hr : recursivePrefixOutDegree m K j₀.val = 0 then
        (⟨j₀.val, by omega⟩ : Fin (K + 2)) else _).val) = _
      simp only [hdeg_eq, j₀, Fin.val_last]; split_ifs with hq
      · rfl
      · simp only [Fin.val_succ, Nat.add_right_cancel_iff]
        exact orderEmbOfFin_val_eq_of_castSucc _ _ (fun _ ↦ by simp [m'])
          (r := (Finset.univ.filter fun k : Fin K ↦ (m' k).val = (m (Fin.last K)).val).card - 1)
          (by omega) (by omega)
    have hb_other : ∀ j : Fin (K + 1), j ≠ j₀ →
        recursivePrefixOutDegree m (K + 1) j.val = recursivePrefixOutDegree m' K j.val ∧
        (boundaryAnchor m j.castSucc).val = (boundaryAnchor m' j).val := by
      intro j hj
      have hjne : j.val ≠ (m (Fin.last K)).val := fun h ↦ hj (Fin.ext h)
      have hcard : (Finset.univ.filter fun k : Fin (K + 1) ↦ (m k).val = j.val).card =
          (Finset.univ.filter fun k : Fin K ↦ (m' k).val = j.val).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨k.val, ?_⟩)
          (fun k hk ↦ by simpa [m'] using (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k hk ↦ ⟨k.castSucc, by simpa [m'] using hk, Fin.ext rfl⟩)
        rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
        · exact r.isLt
        · exact absurd (Finset.mem_filter.mp hk).2 hjne.symm
      refine ⟨?_, ?_⟩
      · simpa [recursivePrefixOutDegree_def, m', fun k : Fin (K + 1) ↦ k.isLt] using hcard
      · dsimp only [boundaryAnchor]; simp only [Fin.val_castSucc, hcard]; split_ifs with hq
        · rfl
        · simp only [Fin.val_succ, Nat.add_right_cancel_iff]
          exact orderEmbOfFin_val_eq_of_castSucc _ _ (fun _ ↦ by simp [m']) _ _
    have hdeg_last : recursivePrefixOutDegree m (Fin.last K).val (m (Fin.last K)).val =
        recursivePrefixOutDegree m' K j₀.val := by
      simpa [recursivePrefixOutDegree_def, m', j₀] using
        (recursivePrefixOutDegree_castSucc' m le_rfl j₀.val).symm
    have h_step_last : f (recursivePrefixOutDegree m (Fin.last K).val (m (Fin.last K)).val) *
        (tBar (Fin.last K).succ - tBar (anchorStep m (Fin.last K))) =
        f (recursivePrefixOutDegree m' K j₀.val) *
          (tBar (Fin.last K).succ - tBar (Fin.last K).castSucc) +
        f (recursivePrefixOutDegree m' K j₀.val) *
          (tBar' (Fin.last K) - tBar' (boundaryAnchor m' j₀)) := by
      rw [hdeg_last, show tBar (anchorStep m (Fin.last K)) = tBar' (boundaryAnchor m' j₀) from
        congrArg tBar (Fin.ext hanc_last)]; simp only [tBar']; ring
    have h_bdry_sum : ∑ j : Fin (K + 1), f (recursivePrefixOutDegree m (K + 1) j.val) *
        (tBar (Fin.last (K + 1)) - tBar (boundaryAnchor m j.castSucc)) =
        (∑ j : Fin (K + 1), f (recursivePrefixOutDegree m' K j.val)) *
          (tBar (Fin.last K).succ - tBar (Fin.last K).castSucc) -
        f (recursivePrefixOutDegree m' K j₀.val) *
          (tBar (Fin.last K).succ - tBar (Fin.last K).castSucc) +
        ∑ j : Fin (K + 1), f (recursivePrefixOutDegree m' K j.val) *
          (tBar' (Fin.last K) - tBar' (boundaryAnchor m' j)) -
        f (recursivePrefixOutDegree m' K j₀.val) *
          (tBar' (Fin.last K) - tBar' (boundaryAnchor m' j₀)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ
          (fun j : Fin (K + 1) ↦ f (recursivePrefixOutDegree m' K j.val)) (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ
          (fun j : Fin (K + 1) ↦ f (recursivePrefixOutDegree m' K j.val) *
            (tBar' (Fin.last K) - tBar' (boundaryAnchor m' j))) (Finset.mem_univ j₀)]
      simp only [hb_j₀, sub_self, mul_zero, zero_add]
      have h_er : ∑ j ∈ Finset.univ.erase j₀, f (recursivePrefixOutDegree m (K + 1) j.val) *
          (tBar (Fin.last (K + 1)) - tBar (boundaryAnchor m j.castSucc)) =
          (∑ j ∈ Finset.univ.erase j₀, f (recursivePrefixOutDegree m' K j.val)) *
            (tBar (Fin.last K).succ - tBar (Fin.last K).castSucc) +
          ∑ j ∈ Finset.univ.erase j₀, f (recursivePrefixOutDegree m' K j.val) *
            (tBar' (Fin.last K) - tBar' (boundaryAnchor m' j)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hdj, hbj⟩ := hb_other j (Finset.ne_of_mem_erase hj)
        rw [hdj, show tBar (boundaryAnchor m j.castSucc) = tBar' (boundaryAnchor m' j) from
          congrArg tBar (Fin.ext hbj), Fin.succ_last]; simp only [tBar']; ring
      rw [h_er]; ring
    have h_prefix : ∑ n : Fin K, f (recursivePrefixOutDegree m n.castSucc.val (m n.castSucc).val) *
        (tBar n.castSucc.succ - tBar (anchorStep m n.castSucc)) =
        ∑ n : Fin K, f (recursivePrefixOutDegree m' n.val (m' n).val) *
          (tBar' n.succ - tBar' (anchorStep m' n)) :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [show recursivePrefixOutDegree m n.castSucc.val (m n.castSucc).val =
              recursivePrefixOutDegree m' n.val (m' n).val from
            (recursivePrefixOutDegree_castSucc' m (Nat.le_of_lt n.isLt) _).symm,
          show tBar (anchorStep m n.castSucc) = tBar' (anchorStep m' n) from
            congrArg tBar (Fin.ext (hanc_cast n))]; rfl
    have h_rhs_prefix : ∑ k : Fin K,
        (∑ j ∈ Finset.range (k.castSucc.val + 1), f (recursivePrefixOutDegree m k.castSucc.val j)) *
          (tBar k.castSucc.succ - tBar k.castSucc.castSucc) =
        ∑ k : Fin K, (∑ j ∈ Finset.range (k.val + 1), f (recursivePrefixOutDegree m' k.val j)) *
          (tBar' k.succ - tBar' k.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [Fin.val_castSucc]
        rw [Finset.sum_congr rfl fun j _ ↦
          congrArg f (recursivePrefixOutDegree_castSucc' m (Nat.le_of_lt k.isLt) j).symm]; rfl
    conv_lhs => arg 1; rw [Fin.sum_univ_castSucc]
    conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [hb_last, sub_self, mul_zero, add_zero]
    rw [h_prefix, h_step_last, h_rhs_prefix, ← ih m' tBar']
    have h_sum_eq : ∑ j : Fin (K + 1), f (recursivePrefixOutDegree m' K j.val) =
        ∑ x ∈ Finset.range (1 + K), f (recursivePrefixOutDegree m K x) := by
      rw [show Finset.range (1 + K) = Finset.range (K + 1) by rw [Nat.add_comm],
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦
        congrArg f (recursivePrefixOutDegree_castSucc' m le_rfl j.val)
    change _ + _ + ∑ j : Fin (K + 1), f (recursivePrefixOutDegree m (K + 1) j.val) *
      (tBar (Fin.last (K + 1)) - tBar (boundaryAnchor m j.castSucc)) = _
    rw [h_bdry_sum, h_sum_eq]; simp only [Fin.val_last, Nat.add_comm 1 K]; ring

private lemma setLIntegral_univ_pi_prod_volume {N : ℕ} (u : Fin N → Set ℝ)
    (hu : ∀ n, MeasurableSet (u n)) (g : Fin N → ℝ → ℝ≥0∞) (hg : ∀ n, Measurable (g n)) :
    ∫⁻ x in Set.pi Set.univ u, ∏ n : Fin N, g n (x n) ∂volume =
      ∏ n : Fin N, ∫⁻ y in u n, g n y ∂volume := by
  induction N with
  | zero =>
    have huniv : (Set.pi Set.univ u : Set (Fin 0 → ℝ)) = Set.univ := by ext; simp
    have huniv' : (Set.pi Set.univ fun _ : Fin 0 ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
    rw [huniv, Measure.restrict_univ]
    simp only [Fin.prod_univ_zero, lintegral_const, one_mul, ← huniv', volume_pi_pi]
  | succ N ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm
    have hpre : e.symm ⁻¹' Set.pi Set.univ u =
        u 0 ×ˢ Set.pi Set.univ (fun n : Fin N ↦ u n.succ) := by
      ext ⟨y, z⟩; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        mem_preimage, Set.mem_pi, mem_prod]
      exact ⟨fun h ↦ ⟨by simpa using h 0 (mem_univ 0),
          fun n _ ↦ by simpa using h n.succ (mem_univ _)⟩,
        fun ⟨h0, hs⟩ i _ ↦ Fin.cases (by simpa using h0)
          (fun n ↦ by simpa using hs n (mem_univ n)) i⟩
    rw [← show e.symm '' (u 0 ×ˢ Set.pi Set.univ (fun n : Fin N ↦ u n.succ)) = Set.pi Set.univ u by
        rw [← hpre, e.symm.surjective.image_preimage],
      ← hmp.setLIntegral_comp_emb e.symm.measurableEmbedding, Fin.prod_univ_succ,
      ← ih (fun n ↦ u n.succ) (fun n ↦ hu n.succ) (fun n ↦ g n.succ) (fun n ↦ hg n.succ)]
    simp_rw [show ∀ p : ℝ × (Fin N → ℝ), (∏ n : Fin (N + 1), g n (e.symm p n)) =
      g 0 p.1 * ∏ n : Fin N, g n.succ (p.2 n) from fun ⟨y, z⟩ ↦ by simp [e, Fin.prod_univ_succ]]
    rw [← Measure.prod_restrict]
    exact lintegral_prod_mul (f := g 0) (g := fun z : Fin N → ℝ ↦ ∏ n : Fin N, g n.succ (z n))
      (hg 0).aemeasurable
      (Finset.measurable_prod Finset.univ fun n : Fin N ↦
        fun _ ↦ (hg n.succ).comp (measurable_pi_apply n)).aemeasurable

/-- **Pittel's poissonization equivalence**: under the pure-birth CMJ law `cmjLaw (pureBirthLaw f)`,
the chronological parent sequence `cmjChronParent` has exact law `preferentialAttachmentLaw f`. -/
theorem map_cmjChronParent_pureBirthLaw {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    (cmjLaw (pureBirthLaw f)).map cmjChronParent = preferentialAttachmentLaw f := by
  rw [eq_preferentialAttachmentLaw_of_cylinder_prod hf]; intro N m
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  have _ : ∀ k : ℕ, IsProbabilityMeasure (expMeasure (f k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hf k)
  rw [Measure.map_apply measurable_cmjChronParent (measurableSet_recursiveCylinder m)]
  cases N with
  | zero =>
    rw [show cmjChronParent ⁻¹' {ρ : RecursiveParentSeq | ∀ n : Fin 0, ρ n.val = m n} = Set.univ by
      ext; simp, measure_univ]; simp
  | succ M =>
    let N := M + 1
    let e : Fin N → List ℕ × ℕ := fun n ↦
      (recursivePrefixWord m ⟨(m n).val, by have := (m n).isLt; omega⟩,
       recursivePrefixOutDegree m n.val (m n).val)
    let g : Fin (N + 1) → List ℕ × ℕ := fun j ↦
      (recursivePrefixWord m j, recursivePrefixOutDegree m N j.val)
    have he_inj : Function.Injective e := by
      intro a b hab; obtain ⟨hw, hd⟩ := Prod.mk.inj hab
      have hm_eq : (m a).val = (m b).val := congrArg Fin.val (recursivePrefixWord_injective m hw)
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact absurd (hm_eq ▸ hd) (recursivePrefixOutDegree_lt_of_eq m hlt hm_eq).ne
      · exact Fin.ext heq
      · exact absurd (hm_eq ▸ hd.symm) (recursivePrefixOutDegree_lt_of_eq m hgt hm_eq.symm).ne
    have hg_inj : Function.Injective g := fun a b hab ↦
      recursivePrefixWord_injective m (Prod.mk.inj hab).1
    have heg_disj : Disjoint (Set.range e) (Set.range g) := by
      rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ ⟨j, hgj⟩; obtain ⟨hw, hd⟩ := Prod.mk.inj hgj
      have hm_eq : j.val = (m n).val := congrArg Fin.val (recursivePrefixWord_injective m hw)
      exact absurd (hm_eq ▸ hd.symm) (recursivePrefixOutDegree_lt_of_eq m n.isLt hm_eq.symm).ne
    let Ψ : (List ℕ → Measure ℝ≥0) → (Fin N → ℝ) × (Fin (N + 1) → ℝ) := fun ω ↦
      (fun n : Fin N ↦ (pureBirthInterarrival (ω (e n).1) (e n).2 : ℝ),
       fun j : Fin (N + 1) ↦ (pureBirthInterarrival (ω (g j).1) (g j).2 : ℝ))
    let A : Set ((Fin N → ℝ) × (Fin (N + 1) → ℝ)) :=
      {p | (∀ n : Fin N, 0 < p.1 n) ∧
        (∀ n : Fin N, simplexBirthTime m p.1 n.castSucc < simplexBirthTime m p.1 n.succ) ∧
        (∀ j : Fin (N + 1), simplexBirthTime m p.1 (Fin.last N) -
          simplexBirthTime m p.1 (boundaryAnchor m j) < p.2 j)}
    have hA_meas : MeasurableSet A := by
      rw [show A = ((⋂ n : Fin N, {p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) | 0 < p.1 n}) ∩
          (⋂ n : Fin N, {p | simplexBirthTime m p.1 n.castSucc < simplexBirthTime m p.1 n.succ})) ∩
          (⋂ j : Fin (N + 1), {p | simplexBirthTime m p.1 (Fin.last N) -
            simplexBirthTime m p.1 (boundaryAnchor m j) < p.2 j}) by
        ext p; simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq]; tauto]
      exact ((MeasurableSet.iInter fun n : Fin N ↦
        measurableSet_lt measurable_const ((measurable_pi_apply n).comp measurable_fst)).inter
        (MeasurableSet.iInter fun n : Fin N ↦ measurableSet_lt
          ((measurable_simplexBirthTime m n.castSucc).comp measurable_fst)
          ((measurable_simplexBirthTime m n.succ).comp measurable_fst))).inter
        (MeasurableSet.iInter fun j : Fin (N + 1) ↦ measurableSet_lt
          (((measurable_simplexBirthTime m (Fin.last N)).comp measurable_fst).sub
            ((measurable_simplexBirthTime m (boundaryAnchor m j)).comp measurable_fst))
          ((measurable_pi_apply (X := fun _ : Fin (N + 1) ↦ ℝ) j).comp measurable_snd))
    have hcyl_ae : cmjChronParent ⁻¹' {ρ : RecursiveParentSeq | ∀ n : Fin N, ρ n.val = m n} =ᵐ[
        cmjLaw (pureBirthLaw f)] Ψ ⁻¹' A := by
      filter_upwards [ae_isRegularCMJConfig_pureBirthLaw hf] with ω hreg
      rw [mem_preimage, mem_ofPred_eq, cmjChronParent_prefix_eq_iff hreg N m]
      simp only [mem_preimage, mem_ofPred_eq, A, Ψ]
      have hbt_i : ∀ i : Fin (N + 1),
          clusterBirthTime ω (recursivePrefixWord m i) =
            ENNReal.ofReal (simplexBirthTime m (Ψ ω).1 i) := fun i ↦
        (hreg.clusterBirthTime_recursivePrefixWord_eq_ofReal m i).2
      have hbt_b : ∀ j : Fin (N + 1),
          clusterBirthTime ω (recursivePrefixOutDegree m N j.val :: recursivePrefixWord m j) =
            ENNReal.ofReal (simplexBirthTime m (Ψ ω).1 (boundaryAnchor m j) + (Ψ ω).2 j) := by
        intro j; rw [hreg.clusterBirthTime_boundary_child m j, hbt_i (boundaryAnchor m j),
          ENNReal.ofReal_add (hreg.clusterBirthTime_recursivePrefixWord_eq_ofReal m _).1
            (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      refine ⟨fun ⟨hchain, hbound⟩ ↦
          ⟨fun n ↦ NNReal.coe_pos.mpr (((isRegularCMJConfig_def ω).mp hreg).1 _ _).1,
          fun n ↦ ?_, fun j ↦ ?_⟩, fun ⟨_, hchain, hbound⟩ ↦ ⟨fun n ↦ ?_, fun j ↦ ?_⟩⟩
      · have hlt := hchain n; rw [hbt_i n.castSucc, hbt_i n.succ] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (hreg.clusterBirthTime_recursivePrefixWord_eq_ofReal m n.castSucc).1).mp hlt
      · have hlt := hbound j; rw [hbt_i (Fin.last N), hbt_b j] at hlt
        linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (hreg.clusterBirthTime_recursivePrefixWord_eq_ofReal m (Fin.last N)).1).mp hlt]
      · rw [hbt_i n.castSucc, hbt_i n.succ]
        exact (ENNReal.ofReal_lt_ofReal_iff (by
          have := (hreg.clusterBirthTime_recursivePrefixWord_eq_ofReal m n.castSucc).1
          linarith [hchain n])).mpr (hchain n)
      · rw [hbt_i (Fin.last N), hbt_b j]
        exact (ENNReal.ofReal_lt_ofReal_iff (by
          have := (hreg.clusterBirthTime_recursivePrefixWord_eq_ofReal m (Fin.last N)).1
          linarith [hbound j])).mpr (by linarith [hbound j])
    rw [measure_congr hcyl_ae, ← Measure.map_apply (by fun_prop) hA_meas,
      map_pair_real_interarrival_cmjLaw hf he_inj hg_inj heg_disj, Measure.prod_apply hA_meas]
    let μX := Measure.pi fun n : Fin N ↦ expMeasure (f (e n).2)
    let Sx : Set (Fin N → ℝ) := {x | (∀ n : Fin N, 0 < x n) ∧
      (∀ n : Fin N, simplexBirthTime m x n.castSucc < simplexBirthTime m x n.succ)}
    have hSx_meas : MeasurableSet Sx := by
      rw [show Sx = (⋂ n : Fin N, {x : Fin N → ℝ | 0 < x n}) ∩
          (⋂ n : Fin N, {x | simplexBirthTime m x n.castSucc < simplexBirthTime m x n.succ}) by
        ext; simp [Sx]]
      exact (MeasurableSet.iInter fun n ↦
        measurableSet_lt measurable_const (measurable_pi_apply n)).inter
        (MeasurableSet.iInter fun n ↦ measurableSet_lt
          (measurable_simplexBirthTime m n.castSucc) (measurable_simplexBirthTime m n.succ))
    have hslice : ∀ x : Fin N → ℝ,
        (Measure.pi fun j : Fin (N + 1) ↦ expMeasure (f (g j).2)) (Prod.mk x ⁻¹' A) =
        Sx.indicator (fun x ↦ ∏ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-f (g j).2 *
          (simplexBirthTime m x (Fin.last N) - simplexBirthTime m x (boundaryAnchor m j))))) x := by
      intro x; by_cases hx : x ∈ Sx
      · rw [Set.indicator_of_mem hx,
          show Prod.mk x ⁻¹' A = Set.pi Set.univ fun j : Fin (N + 1) ↦
            Set.Ioi (simplexBirthTime m x (Fin.last N) - simplexBirthTime m x (boundaryAnchor m j))
            by ext y; simp [A, Sx] at hx ⊢; tauto, Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hnonneg : 0 ≤ simplexBirthTime m x (Fin.last N) -
            simplexBirthTime m x (boundaryAnchor m j) :=
          sub_nonneg.mpr ((Fin.strictMono_iff_lt_succ.mpr hx.2).monotone (Fin.le_last _))
        rw [measure_Ioi_expMeasure (hf _) _, ite_eq_left hnonneg]; congr 2; ring
      · rw [Set.indicator_of_notMem hx,
          show Prod.mk x ⁻¹' A = ∅ by ext y; simp only [mem_preimage, A, mem_ofPred_eq,
            mem_empty_iff_false, iff_false]; intro ⟨h1, h2, _⟩; exact hx ⟨h1, h2⟩, measure_empty]
    simp_rw [hslice]; rw [lintegral_indicator hSx_meas]
    let W : (Fin N → ℝ) → ℝ≥0∞ :=
      fun x ↦ ∏ n : Fin N, ENNReal.ofReal (f (e n).2 * Real.exp (-f (e n).2 * x n))
    have hμX_eq : μX =
        (volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi 0)).withDensity W := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
        Measure.restrict_restrict (MeasurableSet.univ_pi hs),
        show Set.pi Set.univ s ∩ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)) =
          Set.pi Set.univ fun n : Fin N ↦ s n ∩ Set.Ioi 0 by ext x; simp [forall_and],
        setLIntegral_univ_pi_prod_volume (fun n ↦ s n ∩ Set.Ioi 0)
          (fun n ↦ (hs n).inter measurableSet_Ioi)
          (fun n y ↦ ENNReal.ofReal (f (e n).2 * Real.exp (-f (e n).2 * y))) (fun _ ↦ by fun_prop)]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [expMeasure_eq_withDensity_restrict_Ioi (f (e n).2), withDensity_apply _ (hs n),
        Measure.restrict_restrict (hs n), Set.inter_comm]
      refine setLIntegral_congr_fun (measurableSet_Ioi.inter (hs n)) fun y hy ↦ ?_
      rw [exponentialPDF_eq, ite_eq_left hy.1.le]; congr 2; ring_nf
    change ∫⁻ x in Sx, _ ∂μX = _
    have hSx_sub : Sx ⊆ Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi 0 := fun x hx n _ ↦ hx.1 n
    rw [hμX_eq, restrict_withDensity hSx_meas,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      Measure.restrict_restrict hSx_meas, Set.inter_eq_left.mpr hSx_sub]
    let St : Set (Fin N → ℝ) := {t | 0 < t 0 ∧ ∀ n : Fin M, t n.castSucc < t n.succ}
    let S_wt : Fin N → ℝ :=
      fun k ↦ ∑ j ∈ Finset.range (k.val + 1), f (recursivePrefixOutDegree m k.val j)
    have hS_pos : ∀ k : Fin N, 0 < S_wt k := fun k ↦
      Finset.sum_pos (fun _ _ ↦ hf _) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k.val))
    let Φ_t : (Fin N → ℝ) → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (∏ n : Fin N, f (e n).2) *
        ∏ k : Fin N, ENNReal.ofReal (Real.exp (-S_wt k * gapSumInv t k))
    have hintegrand_eq : ∀ x ∈ Sx,
        W x * (∏ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-f (g j).2 *
          (simplexBirthTime m x (Fin.last N) - simplexBirthTime m x (boundaryAnchor m j))))) =
        Φ_t (simplexBirthTimeMap m x) := by
      intro x _
      let tBar : Fin (N + 1) → ℝ := Fin.cons 0 (simplexBirthTimeMap m x)
      have htBar_eq : ∀ i : Fin (N + 1), tBar i = simplexBirthTime m x i := fun i ↦
        Fin.cases (simplexBirthTime_zero m x).symm (fun _ ↦ rfl) i
      have hW_split : W x = ENNReal.ofReal (∏ n : Fin N, f (e n).2) *
          ∏ n : Fin N, ENNReal.ofReal (Real.exp (-f (e n).2 * x n)) := by
        rw [show W x = ∏ n : Fin N, (ENNReal.ofReal (f (e n).2) *
              ENNReal.ofReal (Real.exp (-f (e n).2 * x n))) from
            Finset.prod_congr rfl fun n _ ↦ ENNReal.ofReal_mul (hf _).le,
          Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun n _ ↦ (hf _).le]
      have hexp_lhs : (∏ n : Fin N, ENNReal.ofReal (Real.exp (-f (e n).2 * x n))) *
          (∏ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-f (g j).2 *
            (simplexBirthTime m x (Fin.last N) - simplexBirthTime m x (boundaryAnchor m j))))) =
          ENNReal.ofReal (Real.exp (-(∑ n : Fin N, f (e n).2 * x n +
            ∑ j : Fin (N + 1), f (g j).2 *
              (simplexBirthTime m x (Fin.last N) -
                simplexBirthTime m x (boundaryAnchor m j))))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
          ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
          ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
        congr 2; simp_rw [neg_mul]; rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring
      have hexp_rhs :
          ∏ k : Fin N,
            ENNReal.ofReal (Real.exp (-S_wt k * gapSumInv (simplexBirthTimeMap m x) k)) =
          ENNReal.ofReal (Real.exp (-(∑ k : Fin N, S_wt k * (tBar k.succ - tBar k.castSucc)))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
        congr 2; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hgap : gapSumInv (simplexBirthTimeMap m x) k = tBar k.succ - tBar k.castSucc := by
          rcases k with ⟨_ | r, hk⟩
          · simp [gapSumInv, tBar, simplexBirthTimeMap]
          · simp only [gapSumInv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            rw [htBar_eq (⟨r + 1, hk⟩ : Fin N).succ, htBar_eq (⟨r + 1, hk⟩ : Fin N).castSucc]; rfl
        rw [hgap]; ring
      have htel' : ∑ n : Fin N, f (e n).2 * x n +
          ∑ j : Fin (N + 1), f (g j).2 *
            (simplexBirthTime m x (Fin.last N) - simplexBirthTime m x (boundaryAnchor m j)) =
          ∑ k : Fin N, S_wt k * (tBar k.succ - tBar k.castSucc) :=
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by
            rw [htBar_eq n.succ, htBar_eq (anchorStep m n), simplexBirthTime_succ]; dsimp [e]; ring)
          (Finset.sum_congr rfl fun j _ ↦ by
            rw [htBar_eq (Fin.last N), htBar_eq (boundaryAnchor m j)])).trans
          (telescoping_simplex_exponent f N m tBar)
      dsimp only [Φ_t]; rw [hW_split, mul_assoc, hexp_lhs, hexp_rhs, htel']
    simp only [Pi.mul_apply]; rw [setLIntegral_congr_fun hSx_meas hintegrand_eq]
    let eSimplex : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
      { toFun := simplexBirthTimeMap m, invFun := simplexBirthTimeInv m
        left_inv := simplexBirthTimeMap_left_inv m, right_inv := simplexBirthTimeMap_right_inv m
        measurable_toFun := measurable_pi_iff.mpr fun n ↦ measurable_simplexBirthTime m n.succ
        measurable_invFun := measurable_pi_iff.mpr fun n ↦ by
          change Measurable fun t ↦ simplexBirthTimeInv m t n
          dsimp only [simplexBirthTimeInv]; split_ifs
          · exact (measurable_pi_apply n).sub measurable_const
          · exact (measurable_pi_apply n).sub (measurable_pi_apply _) }
    have hpre_Sx : eSimplex ⁻¹' St = Sx := by
      ext x
      have hchain_iff : (0 < simplexBirthTimeMap m x 0 ∧
          ∀ n : Fin M, simplexBirthTimeMap m x n.castSucc < simplexBirthTimeMap m x n.succ) ↔
          ∀ n : Fin N, simplexBirthTime m x n.castSucc < simplexBirthTime m x n.succ := by
        refine ⟨fun ⟨h0, hsucc⟩ n ↦ ?_, fun hall ↦ ⟨?_, fun n ↦ hall n.succ⟩⟩
        · rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨k, rfl⟩
          · simpa [simplexBirthTime_zero, simplexBirthTimeMap] using h0
          · exact hsucc k
        · simpa [simplexBirthTime_zero, simplexBirthTimeMap] using hall 0
      simp only [mem_preimage, St, Sx, mem_ofPred_eq, eSimplex, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, hchain_iff]
      refine ⟨fun hall ↦ ⟨fun n ↦ ?_, hall⟩, fun ⟨_, hall⟩ ↦ hall⟩
      have hmono : StrictMono (simplexBirthTime m x) := Fin.strictMono_iff_lt_succ.mpr hall
      have hs := simplexBirthTime_succ m x n
      have hlt_anc : anchorStep m n < n.succ :=
        Fin.lt_def.mpr (Nat.lt_succ_of_le (anchorStep_le m n))
      linarith [hmono hlt_anc]
    have hmpSimplex : MeasurePreserving eSimplex volume volume :=
      volume_measurePreserving_simplexBirthTimeMap m
    simp_rw [show ∀ x : Fin N → ℝ, Φ_t (simplexBirthTimeMap m x) = Φ_t (eSimplex x) from
      fun _ ↦ rfl]
    rw [← hpre_Sx, hmpSimplex.setLIntegral_comp_emb eSimplex.measurableEmbedding,
      eSimplex.surjective.image_preimage]
    let eGap : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
      { toFun := gapSumMap, invFun := gapSumInv
        left_inv := gapSumMap_left_inv, right_inv := gapSumMap_right_inv
        measurable_toFun := measurable_pi_iff.mpr fun n ↦ by
          change Measurable fun s ↦ gapSumMap s n
          exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
        measurable_invFun := measurable_pi_iff.mpr fun n ↦ by
          change Measurable fun t ↦ gapSumInv t n
          dsimp only [gapSumInv]; split_ifs
          · exact measurable_pi_apply n
          · exact (measurable_pi_apply n).sub (measurable_pi_apply _) }
    have hpre_St : eGap ⁻¹' St = Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi 0 := by
      ext s; simp only [mem_preimage, St, mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Ioi,
        forall_true_left, eGap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, gapSumMap]
      refine ⟨fun ⟨h0, hsucc⟩ k ↦ ?_, fun hpos ↦ ⟨?_, fun n ↦ ?_⟩⟩
      · rcases k with ⟨_ | r, hk⟩
        · simpa using h0
        · obtain ⟨hIic, hnot⟩ := fin_Iic_succ r hk
          have hlt := hsucc ⟨r, Nat.lt_of_succ_lt_succ hk⟩
          change ∑ i ≤ ⟨r, Nat.lt_of_succ_lt hk⟩, s i < ∑ i ≤ ⟨r + 1, hk⟩, s i at hlt
          rw [hIic, Finset.sum_insert hnot] at hlt; linarith
      · simpa using hpos 0
      · obtain ⟨hIic, hnot⟩ := fin_Iic_succ n.val (Nat.succ_lt_succ n.isLt)
        have hpos' : 0 < s ⟨n.val + 1, Nat.succ_lt_succ n.isLt⟩ := hpos n.succ
        change ∑ i ≤ ⟨n.val, Nat.lt_trans n.isLt (Nat.lt_succ_self M)⟩, s i <
          ∑ i ≤ ⟨n.val + 1, Nat.succ_lt_succ n.isLt⟩, s i
        rw [hIic, Finset.sum_insert hnot]; linarith
    have hmpGap : MeasurePreserving eGap volume volume := volume_measurePreserving_gapSumMap M
    rw [← eGap.surjective.image_preimage (s := St),
      ← hmpGap.setLIntegral_comp_emb eGap.measurableEmbedding, hpre_St]
    simp_rw [show ∀ s : Fin N → ℝ, Φ_t (eGap s) = ENNReal.ofReal (∏ n : Fin N, f (e n).2) *
      ∏ k : Fin N, ENNReal.ofReal (Real.exp (-S_wt k * s k)) from fun s ↦ by
        simp only [Φ_t, eGap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, gapSumMap_left_inv]]
    rw [lintegral_const_mul _ (Finset.measurable_prod _ fun k _ ↦ by fun_prop),
      setLIntegral_univ_pi_prod_volume (fun _ : Fin N ↦ Set.Ioi (0 : ℝ))
        (fun _ ↦ measurableSet_Ioi) (fun k u ↦ ENNReal.ofReal (Real.exp (-S_wt k * u)))
        (fun _ ↦ by fun_prop)]
    have h1d : ∀ k : Fin N,
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-S_wt k * u)) ∂volume =
          ENNReal.ofReal (S_wt k)⁻¹ := by
      intro k
      have _ : IsProbabilityMeasure (expMeasure (S_wt k)) :=
        isProbabilityMeasure_expMeasure (hS_pos k)
      have hprob1 : (expMeasure (S_wt k)) Set.univ = 1 := measure_univ
      rw [expMeasure_eq_withDensity_restrict_Ioi (S_wt k), withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hprob1
      have hcongr : ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (S_wt k) * ENNReal.ofReal (Real.exp (-S_wt k * u)) ∂volume =
          ∫⁻ u in Set.Ioi (0 : ℝ), exponentialPDF (S_wt k) u ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          rw [exponentialPDF_eq, ite_eq_left hu.le, ENNReal.ofReal_mul (hS_pos k).le, neg_mul]
      rw [← hcongr, lintegral_const_mul _ (by fun_prop)] at hprob1
      have hne0 : ENNReal.ofReal (S_wt k) ≠ 0 := (ENNReal.ofReal_pos.mpr (hS_pos k)).ne'
      rw [ENNReal.ofReal_inv_of_pos (hS_pos k), ← one_mul (∫⁻ u in Set.Ioi (0 : ℝ), _),
        ← ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, mul_assoc, hprob1, mul_one]
    simp_rw [h1d]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ inv_nonneg.mpr (hS_pos k).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (hf _).le),
      ← Finset.prod_mul_distrib]
    congr 1

/-! ### 4. Iyer's Structural Characterization Without Infinite Stars -/

private def paParentStep (ρ : RecursiveParentSeq) (u : ℕ) : ℕ :=
  if u = 0 then 0 else (ρ (u - 1)).val

private lemma paParentStep_lt {ρ : RecursiveParentSeq} {u : ℕ} (hu : 0 < u) :
    paParentStep ρ u < u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'; exact (ρ n).isLt

private lemma measurable_paParentStep (u : ℕ) :
    Measurable fun ρ : RecursiveParentSeq ↦ paParentStep ρ u := by
  dsimp only [paParentStep]; split_ifs
  · exact measurable_const
  · exact Measurable.of_discrete.comp (measurable_pi_apply (u - 1))

private lemma measurable_paParentStep_iterate (d u : ℕ) :
    Measurable fun ρ : RecursiveParentSeq ↦ (paParentStep ρ)^[d] u := by
  induction d generalizing u with
  | zero => exact measurable_const
  | succ d ih =>
    refine measurable_to_countable fun ρ₀ ↦ ?_
    convert MeasurableSet.iUnion fun w : ℕ ↦ ((ih u) (measurableSet_singleton w)).inter
      ((measurable_paParentStep w) (measurableSet_singleton ((paParentStep ρ₀)^[d + 1] u)))
    ext ρ; simp [Function.iterate_succ_apply']

private def HasNoInfiniteStarUniqueRootRay (ρ : RecursiveParentSeq) : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ρ n : ℕ) ≠ m) ∧
  ¬ ∃ u v : ℕ, u ≠ v ∧ 0 < u ∧ 0 < v ∧ paParentStep ρ u = paParentStep ρ v ∧
    (∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = u) ∧
    (∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = v)

private lemma measurableSet_hasNoInfiniteStarUniqueRootRay :
    MeasurableSet {ρ : RecursiveParentSeq | HasNoInfiniteStarUniqueRootRay ρ} := by
  rw [show {ρ : RecursiveParentSeq | HasNoInfiniteStarUniqueRootRay ρ} =
      (⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {ρ : RecursiveParentSeq | (ρ n : ℕ) ≠ m}) ∩
      (⋃ u : ℕ, ⋃ v : ℕ, ⋃ (_ : u ≠ v), ⋃ (_ : 0 < u), ⋃ (_ : 0 < v),
        {ρ : RecursiveParentSeq | paParentStep ρ u = paParentStep ρ v} ∩
        (⋂ d : ℕ, ⋃ w : ℕ, {ρ : RecursiveParentSeq | (paParentStep ρ)^[d] w = u}) ∩
        (⋂ d : ℕ, ⋃ w : ℕ, {ρ : RecursiveParentSeq | (paParentStep ρ)^[d] w = v}))ᶜ by
    ext ρ; simp only [HasNoInfiniteStarUniqueRootRay, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_iUnion, mem_compl_iff]; push Not
    exact and_congr_right fun _ ↦ forall₅_congr fun u v _ _ _ ↦ by tauto]
  refine (MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun (Measurable.of_discrete.comp
      (measurable_pi_apply n)) measurable_const).compl).inter (MeasurableSet.compl ?_)
  exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    ((measurableSet_eq_fun (measurable_paParentStep u) (measurable_paParentStep v)).inter
      (MeasurableSet.iInter fun d ↦ MeasurableSet.iUnion fun w ↦
        measurableSet_eq_fun (measurable_paParentStep_iterate d w) measurable_const)).inter
      (MeasurableSet.iInter fun d ↦ MeasurableSet.iUnion fun w ↦
        measurableSet_eq_fun (measurable_paParentStep_iterate d w) measurable_const)

private lemma paParentStep_ray_succ {ρ : RecursiveParentSeq} {r : ℕ → ℕ}
    (hr : (recursiveTreeGraph ρ).IsRay r) (hr0 : r 0 = 0) (k : ℕ) :
    0 < r (k + 1) ∧ paParentStep ρ (r (k + 1)) = r k := by
  induction k with
  | zero =>
    rcases (recursiveTreeGraph_adj ρ (r 0) (r 1)).mp (hr.2 0) with ⟨j, h0, h1⟩ | ⟨j, _, h0⟩
    · rw [hr0] at h0; rw [h1]; exact ⟨Nat.succ_pos j, by simp [paParentStep, ← h0, hr0]⟩
    · rw [hr0] at h0; omega
  | succ k ih =>
    rcases (recursiveTreeGraph_adj ρ (r (k + 1)) (r (k + 2))).mp (hr.2 (k + 1)) with
      ⟨j, h1, h2⟩ | ⟨j, h2, h1⟩
    · rw [h2]; exact ⟨Nat.succ_pos j, h1.symm⟩
    · have hpar' : paParentStep ρ (r (k + 1)) = r (k + 2) := by rw [h1]; exact h2.symm
      have heq := hr.1 (hpar'.symm.trans ih.2); omega

private lemma paParentStep_iterate_ray {ρ : RecursiveParentSeq} {r : ℕ → ℕ}
    (hr : (recursiveTreeGraph ρ).IsRay r) (hr0 : r 0 = 0) (k d : ℕ) :
    (paParentStep ρ)^[d] (r (k + d)) = r k := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, Nat.add_succ, Nat.succ_eq_add_one,
      (paParentStep_ray_succ hr hr0 (k + d)).2, ih]

private lemma paParentStep_iterate_eq_zero (ρ : RecursiveParentSeq) (x : ℕ) :
    ∃ L : ℕ, (paParentStep ρ)^[L] x = 0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact ⟨0, rfl⟩
    · obtain ⟨L, hL⟩ := ih (paParentStep ρ x) (paParentStep_lt hx)
      exact ⟨L + 1, by rw [Function.iterate_succ_apply, hL]⟩

private lemma paParentStep_ray_upward {ρ : RecursiveParentSeq}
    (hlf : ∀ m : ℕ, {n : ℕ | (ρ n : ℕ) = m}.Finite) {u : ℕ} (hu : 0 < u)
    (hdeep : ∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = u) :
    ∃ s : ℕ → ℕ, s 0 = u ∧ ∀ d : ℕ, 0 < s (d + 1) ∧ paParentStep ρ (s (d + 1)) = s d := by
  have hstep : ∀ x : ℕ, 0 < x → (∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = x) →
      ∃ y : ℕ, 0 < y ∧ paParentStep ρ y = x ∧ ∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = y := by
    intro x hx hxd; by_contra hno; push Not at hno
    let C : Set ℕ := {y : ℕ | 0 < y ∧ paParentStep ρ y = x}
    have hC_fin : C.Finite := ((hlf x).image Nat.succ).subset fun y hy ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.1.ne'; exact ⟨n, hy.2, rfl⟩
    let bad : hC_fin.toFinset → ℕ := fun y ↦
      Classical.choose (hno y.val (hC_fin.mem_toFinset.mp y.property).1
          (hC_fin.mem_toFinset.mp y.property).2)
    let D := 1 + hC_fin.toFinset.attach.sup bad
    obtain ⟨w, hw⟩ := hxd (D + 1)
    let y := (paParentStep ρ)^[D] w
    have hy_par : paParentStep ρ y = x :=
      (Function.iterate_succ_apply' (paParentStep ρ) D w).symm.trans hw
    have hy_pos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with hy0 | hpos
      · have : paParentStep ρ 0 = 0 := rfl; rw [hy0, this] at hy_par; omega
      · exact hpos
    have hyC : y ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr ⟨hy_pos, hy_par⟩
    have hle : bad ⟨y, hyC⟩ ≤ D :=
      (Finset.le_sup (f := bad) (Finset.mem_attach _ ⟨y, hyC⟩)).trans (Nat.le_add_left _ 1)
    exact Classical.choose_spec
      (hno y (hC_fin.mem_toFinset.mp hyC).1 (hC_fin.mem_toFinset.mp hyC).2)
      ((paParentStep ρ)^[D - bad ⟨y, hyC⟩] w)
      (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle])
  choose next hnext_pos hnext_par hnext_deep using fun p : {x : ℕ // 0 < x ∧
    ∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = x} ↦ hstep p.val p.property.1 p.property.2
  let upSeq : ℕ → {x : ℕ // 0 < x ∧ ∀ d : ℕ, ∃ w : ℕ, (paParentStep ρ)^[d] w = x} :=
    Nat.rec ⟨u, hu, hdeep⟩ fun _ prev ↦ ⟨next prev, hnext_pos prev, hnext_deep prev⟩
  exact ⟨fun d ↦ (upSeq d).val, rfl, fun d ↦ ⟨hnext_pos (upSeq d), hnext_par (upSeq d)⟩⟩

private lemma hasNoInfiniteStarUniqueRootRay_iff_tree_props (ρ : RecursiveParentSeq) :
    HasNoInfiniteStarUniqueRootRay ρ ↔
      Nonempty (recursiveTreeGraph ρ).LocallyFinite ∧
        (¬ ∃ S : (recursiveTreeGraph ρ).Subgraph, S.IsStar ∧ S.verts.Infinite) ∧
        (∃! r : ℕ → ℕ, (recursiveTreeGraph ρ).IsRay r ∧ r 0 = 0) ∧
        (recursiveTreeGraph ρ).IsOneEnded := by
  have hlf_iff : (∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ρ n : ℕ) ≠ m) ↔
      Nonempty (recursiveTreeGraph ρ).LocallyFinite := by
    rw [nonempty_locallyFinite_recursiveTreeGraph_iff]; refine forall_congr' fun m ↦ ?_
    rw [recursiveOutDegreeInf_lt_top_iff]
    refine ⟨fun ⟨N, hN⟩ ↦ (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ by
        by_contra hlt; exact hN n (by simp at hlt; omega) hn,
      fun hfin ↦ ⟨hfin.toFinset.sup id + 1, fun n hn heq ↦ by
        have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr heq)
        omega⟩⟩
  refine ⟨fun ⟨hfin_b, hno_branch⟩ ↦ ?_, fun ⟨hlf, _, huniq, _⟩ ↦ ?_⟩
  · have hlf := hlf_iff.mp hfin_b
    have hstar :=
      (nonempty_locallyFinite_recursiveTreeGraph_iff_not_exists_isStar_infinite ρ).mp hlf
    obtain ⟨r₀, hr₀⟩ :=
      PaperLib.SimpleGraph.IsTree.exists_isRay_root (isTree_recursiveTreeGraph ρ) hlf 0
    have huniq : ∃! r : ℕ → ℕ, (recursiveTreeGraph ρ).IsRay r ∧ r 0 = 0 := by
      refine ⟨r₀, hr₀, fun r hr ↦ by_contra fun hne ↦ ?_⟩
      have hex : ∃ k : ℕ, r k ≠ r₀ k := Function.ne_iff.mp hne
      have hk := Nat.find_spec hex
      have hk0 : Nat.find hex ≠ 0 := fun h0 ↦ hk (by rw [h0, hr.2, hr₀.2])
      generalize hk_def : Nat.find hex = k at hk hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hm_eq : r m = r₀ m := by_contra fun hne_m ↦
        Nat.find_min hex (hk_def ▸ Nat.lt_succ_self m) hne_m
      refine hno_branch ⟨r (m + 1), r₀ (m + 1), hk, (paParentStep_ray_succ hr.1 hr.2 m).1,
        (paParentStep_ray_succ hr₀.1 hr₀.2 m).1, ?_,
        fun d ↦ ⟨r (m + 1 + d), paParentStep_iterate_ray hr.1 hr.2 (m + 1) d⟩,
        fun d ↦ ⟨r₀ (m + 1 + d), paParentStep_iterate_ray hr₀.1 hr₀.2 (m + 1) d⟩⟩
      rw [(paParentStep_ray_succ hr.1 hr.2 m).2, (paParentStep_ray_succ hr₀.1 hr₀.2 m).2, hm_eq]
    exact ⟨hlf, hstar, huniq,
      PaperLib.SimpleGraph.IsTree.isOneEnded_of_existsUnique_isRay
        (isTree_recursiveTreeGraph ρ) huniq⟩
  · refine ⟨hlf_iff.mpr hlf, ?_⟩; rintro ⟨u, v, huv, hu, hv, hpar, hdu, hdv⟩
    have hfin_m : ∀ m : ℕ, {n : ℕ | (ρ n : ℕ) = m}.Finite := fun m ↦
      (recursiveOutDegreeInf_lt_top_iff ρ m).mp
        ((nonempty_locallyFinite_recursiveTreeGraph_iff ρ).mp hlf m)
    obtain ⟨su, hsu0, hsu_step⟩ := paParentStep_ray_upward hfin_m hu hdu
    obtain ⟨sv, hsv0, hsv_step⟩ := paParentStep_ray_upward hfin_m hv hdv
    let p := paParentStep ρ u
    let L := Nat.find (paParentStep_iterate_eq_zero ρ p)
    have hL0 : (paParentStep ρ)^[L] p = 0 := Nat.find_spec (paParentStep_iterate_eq_zero ρ p)
    have hL_pos : ∀ i < L, 0 < (paParentStep ρ)^[i] p := fun i hi ↦
      Nat.pos_of_ne_zero fun h0 ↦ Nat.find_min (paParentStep_iterate_eq_zero ρ p) hi h0
    let mkRay : (ℕ → ℕ) → ℕ → ℕ := fun s k ↦
      if h : k ≤ L then (paParentStep ρ)^[L - k] p else s (k - (L + 1))
    have hray_props : ∀ (s : ℕ → ℕ), s 0 = u ∨ s 0 = v →
        (∀ d : ℕ, 0 < s (d + 1) ∧ paParentStep ρ (s (d + 1)) = s d) →
        (recursiveTreeGraph ρ).IsRay (mkRay s) ∧ mkRay s 0 = 0 := by
      intro s hs0 hs_step
      have hstep_all : ∀ k : ℕ, 0 < mkRay s (k + 1) ∧
          paParentStep ρ (mkRay s (k + 1)) = mkRay s k := by
        intro k; by_cases hkL : k + 1 ≤ L
        · have hkL' : k ≤ L := Nat.le_of_succ_le hkL
          simp only [mkRay, hkL, hkL', ↓reduceDIte]
          refine ⟨hL_pos (L - (k + 1)) (by omega), ?_⟩
          rw [show L - k = (L - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
        · by_cases hk_eq : k = L
          · subst hk_eq; simp only [mkRay, le_rfl, Nat.not_succ_le_self L, ↓reduceDIte,
              Nat.sub_self, Function.iterate_zero_apply]
            rcases hs0 with hsu | hsv
            · exact ⟨hsu ▸ hu, hsu ▸ rfl⟩
            · exact ⟨hsv ▸ hv, hsv ▸ hpar.symm⟩
          · simp only [mkRay, hkL, show ¬ k ≤ L by omega, ↓reduceDIte,
              show k + 1 - (L + 1) = (k - (L + 1)) + 1 by omega]; exact hs_step (k - (L + 1))
      have hiter : ∀ a b : ℕ, (paParentStep ρ)^[a] (mkRay s (b + a)) = mkRay s b := by
        intro a; induction a with
        | zero => intro _; rfl
        | succ a iha => intro b; rw [Function.iterate_succ_apply, Nat.add_succ,
            Nat.succ_eq_add_one, (hstep_all (b + a)).2, iha b]
      refine ⟨⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩, by simp [mkRay, hL0]⟩
      · wlog hlt : a < b generalizing a b
        · rcases lt_or_eq_of_le (not_lt.mp hlt) with hba | rfl
          · exact (this b a hab.symm hba).symm
          · rfl
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt; cases d with
        | zero =>
          have hlt' := paParentStep_lt (ρ := ρ) (hstep_all a).1
          rw [(hstep_all a).2] at hlt'; simp only [Nat.add_zero] at hab; omega
        | succ d =>
          have hiter_le : ∀ m x : ℕ, (paParentStep ρ)^[m] x ≤ x := fun m ↦ Nat.rec (fun _ ↦ le_rfl)
            (fun m ihm x ↦ by
              rw [Function.iterate_succ_apply']
              rcases Nat.eq_zero_or_pos ((paParentStep ρ)^[m] x) with h0 | hp
              · simp [paParentStep, h0]
              · exact (paParentStep_lt hp).le.trans (ihm x)) m
          have h1 := hiter (d + 1) (a + 1)
          rw [show a + 1 + (d + 1) = a + (d + 1) + 1 by omega] at h1
          have h2 := (hstep_all a).2; have hlt' := paParentStep_lt (ρ := ρ) (hstep_all a).1
          have hle1 := h1 ▸ hiter_le (d + 1) (mkRay s (a + (d + 1) + 1))
          have heq_ab : mkRay s (a + (d + 1) + 1) = mkRay s a :=
            (congrArg (mkRay s) (by omega : a + (d + 1) + 1 = a.succ + (d + 1))).trans hab.symm
          omega
      · obtain ⟨hpos, hpar_k⟩ := hstep_all k
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hn] at hpar_k; exact Or.inl ⟨n, hpar_k.symm, hn⟩
    obtain ⟨r₁, ⟨_, _⟩, huniq₁⟩ := huniq
    have h12 := congrFun ((huniq₁ (mkRay su) (hray_props su (Or.inl hsu0) hsu_step)).trans
      (huniq₁ (mkRay sv) (hray_props sv (Or.inr hsv0) hsv_step)).symm) (L + 1)
    simp only [mkRay, Nat.not_succ_le_self L, ↓reduceDIte, Nat.sub_self, hsu0, hsv0] at h12
    exact huv h12

private lemma measure_cmjSubtree_explosion_eq_null {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    {v w : List ℕ} (hvw : ¬ v <:+ w) (hwv : ¬ w <:+ v) :
    cmjLaw (pureBirthLaw f)
      {ω | clusterBirthTime ω v + cmjExplosionTime (cmjSubtree v ω) =
        clusterBirthTime ω w + cmjExplosionTime (cmjSubtree w ω) ∧
        clusterBirthTime ω w + cmjExplosionTime (cmjSubtree w ω) < ∞} = 0 := by
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  let X : (List ℕ → Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦ cmjExplosionTime (cmjSubtree v ω)
  let ψ : ℝ≥0∞ × ℝ≥0∞ × (List ℕ → Measure ℝ≥0) → ℝ≥0∞ × ℝ≥0∞ :=
    fun q ↦ (q.1, q.2.1 + cmjExplosionTime q.2.2)
  let Z : (List ℕ → Measure ℝ≥0) → ℝ≥0∞ × ℝ≥0∞ :=
    fun ω ↦ ψ (clusterBirthTime ω v, clusterBirthTime ω w, cmjSubtree w ω)
  have hX : Measurable X := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hZ : Measurable Z := by fun_prop
  have hind : IndepFun X Z (cmjLaw (pureBirthLaw f)) :=
    (indepFun_cmjSubtree_of_not_suffix (pureBirthLaw f) hvw hwv).comp
      measurable_cmjExplosionTime hψ
  let B : Set (ℝ≥0∞ × (ℝ≥0∞ × ℝ≥0∞)) := {p | p.2.1 + p.1 = p.2.2 ∧ p.2.2 < ∞}
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd |>.add measurable_fst)
      (measurable_snd.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
  have hpre : {ω | clusterBirthTime ω v + cmjExplosionTime (cmjSubtree v ω) =
        clusterBirthTime ω w + cmjExplosionTime (cmjSubtree w ω) ∧
        clusterBirthTime ω w + cmjExplosionTime (cmjSubtree w ω) < ∞} =
      (fun ω ↦ (X ω, Z ω)) ⁻¹' B := rfl
  rw [hpre, ← Measure.map_apply (hX.prodMk hZ) hB,
    hind.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable, ← lintegral_indicator_one hB,
    lintegral_prod_symm _ (measurable_one.indicator hB).aemeasurable,
    lintegral_eq_zero_iff (Measurable.lintegral_prod_left' (measurable_one.indicator hB))]
  refine ae_of_all _ fun ⟨z, y⟩ ↦ ?_
  change ∫⁻ x : ℝ≥0∞, ((fun x : ℝ≥0∞ ↦ (x, (z, y))) ⁻¹' B).indicator 1 x
    ∂((cmjLaw (pureBirthLaw f)).map X) = 0
  rw [lintegral_indicator_one ((by fun_prop : Measurable fun x : ℝ≥0∞ ↦ (x, (z, y))) hB)]
  by_cases hzy : z ≤ y ∧ y < ∞
  · let c : ℝ≥0 := (y - z).toNNReal
    have hc_coe : (c : ℝ≥0∞) = y - z :=
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top hzy.2.ne tsub_le_self)
    refine measure_mono_null (t := {(c : ℝ≥0∞)}) (fun x (hx : (x, (z, y)) ∈ B) ↦ by
      simp only [B, mem_ofPred_eq] at hx
      change x = (c : ℝ≥0∞)
      rw [hc_coe, ← hx.1, ENNReal.add_sub_cancel_left
        (ne_top_of_le_ne_top hzy.2.ne (hx.1 ▸ le_self_add))]) ?_
    rw [show (cmjLaw (pureBirthLaw f)).map X = (cmjLaw (pureBirthLaw f)).map cmjExplosionTime by
        rw [show X = cmjExplosionTime ∘ cmjSubtree v from rfl,
          ← Measure.map_map (by fun_prop) (measurable_cmjSubtree v),
          (measurePreserving_cmjSubtree (pureBirthLaw f) v).map_eq],
      Measure.map_apply measurable_cmjExplosionTime (measurableSet_singleton (c : ℝ≥0∞))]
    exact cmjLaw_pureBirthLaw_cmjExplosionTime_eq_coe_zero hf c
  · rw [show ((fun x : ℝ≥0∞ ↦ (x, (z, y))) ⁻¹' B) = ∅ by
      ext x; simp only [B, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hsum, hlt⟩; exact hzy ⟨hsum ▸ le_self_add, hlt⟩, measure_empty]

/-- **Iyer's structural characterization without infinite stars**: if `f : ℕ → ℝ` is positive with
`∑' k, (f k)⁻¹ = ∞` (`¬ Summable fun k : ℕ ↦ (f k)⁻¹`) and explosive
(`IsExplosiveCMJ (pureBirthLaw f)`), then for `preferentialAttachmentLaw f`-almost every parent
sequence `ρ`, the infinite recursive tree `recursiveTreeGraph ρ` is locally finite, contains no
infinite star, possesses a unique rooted ray, and is one-ended. -/
theorem iyer_preferential_attachment_no_infinite_stars_unique_ray {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    (hdiv : ¬ Summable fun k : ℕ ↦ (f k)⁻¹) (hexp : IsExplosiveCMJ (pureBirthLaw f)) :
    ∀ᵐ ρ ∂preferentialAttachmentLaw f,
      Nonempty (recursiveTreeGraph ρ).LocallyFinite ∧
        (¬ ∃ S : (recursiveTreeGraph ρ).Subgraph, S.IsStar ∧ S.verts.Infinite) ∧
        (∃! r : ℕ → ℕ, (recursiveTreeGraph ρ).IsRay r ∧ r 0 = 0) ∧
        (recursiveTreeGraph ρ).IsOneEnded := by
  have _ : Countable (List ℕ) := Encodable.countable
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  have heq_tree : {ρ : RecursiveParentSeq |
      Nonempty (recursiveTreeGraph ρ).LocallyFinite ∧
        (¬ ∃ S : (recursiveTreeGraph ρ).Subgraph, S.IsStar ∧ S.verts.Infinite) ∧
        (∃! r : ℕ → ℕ, (recursiveTreeGraph ρ).IsRay r ∧ r 0 = 0) ∧
        (recursiveTreeGraph ρ).IsOneEnded} =
      {ρ : RecursiveParentSeq | HasNoInfiniteStarUniqueRootRay ρ} := by
    ext ρ; exact (hasNoInfiniteStarUniqueRootRay_iff_tree_props ρ).symm
  have hmeas_tree : MeasurableSet {ρ : RecursiveParentSeq |
      Nonempty (recursiveTreeGraph ρ).LocallyFinite ∧
        (¬ ∃ S : (recursiveTreeGraph ρ).Subgraph, S.IsStar ∧ S.verts.Infinite) ∧
        (∃! r : ℕ → ℕ, (recursiveTreeGraph ρ).IsRay r ∧ r 0 = 0) ∧
        (recursiveTreeGraph ρ).IsOneEnded} := by
    rw [heq_tree]; exact measurableSet_hasNoInfiniteStarUniqueRootRay
  rw [← map_cmjChronParent_pureBirthLaw hf,
    ae_map_iff measurable_cmjChronParent.aemeasurable hmeas_tree]
  have hae_exp : ∀ᵐ ω ∂cmjLaw (pureBirthLaw f), cmjExplosionTime ω < ∞ := by
    rw [ae_iff, show {ω : List ℕ → Measure ℝ≥0 | ¬ cmjExplosionTime ω < ∞} = cmjExplosionEventᶜ by
      ext ω; simp [cmjExplosionEvent_def]]
    exact (prob_compl_eq_zero_iff measurableSet_cmjExplosionEvent).mpr
      ((isExplosiveCMJ_def _).mp hexp)
  have hae_lf_u : ∀ u : List ℕ, ∀ᵐ ω ∂cmjLaw (pureBirthLaw f), IsLocallyFiniteMeasure (ω u) :=
    fun u ↦
      (⟨measurable_pi_apply u, by rw [cmjLaw_def, Measure.infinitePi_map_eval]⟩ :
        MeasurePreserving (fun ω : List ℕ → Measure ℝ≥0 ↦ ω u)
          (cmjLaw (pureBirthLaw f)) (pureBirthLaw f)).quasiMeasurePreserving.ae
        (ae_isLocallyFiniteMeasure_pureBirthLaw_of_not_summable_inv hf hdiv)
  have hae_incomp : ∀ᵐ ω ∂cmjLaw (pureBirthLaw f), ∀ v w : List ℕ,
      ¬ v <:+ w → ¬ w <:+ v →
        ¬ (clusterBirthTime ω v + cmjExplosionTime (cmjSubtree v ω) =
          clusterBirthTime ω w + cmjExplosionTime (cmjSubtree w ω) ∧
          clusterBirthTime ω w + cmjExplosionTime (cmjSubtree w ω) < ∞) :=
    ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun w ↦ by
      by_cases hcomp : ¬ v <:+ w ∧ ¬ w <:+ v
      · rw [ae_iff]; exact measure_mono_null (fun ω hω ↦ by push Not at hω; exact hω.2.2)
          (measure_cmjSubtree_explosion_eq_null hf hcomp.1 hcomp.2)
      · exact ae_of_all _ fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hcomp
  filter_upwards [ae_isRegularCMJConfig_pureBirthLaw hf, hae_exp,
    ae_all_iff.mpr hae_lf_u, hae_incomp] with ω hreg hexp_ω hlf_ω hincomp_ω
  let V : Set (List ℕ) := {u : List ℕ | clusterBirthTime ω u < cmjExplosionTime ω}
  have hroot : [] ∈ V := by
    have h0 := (bijOn_cmjChronVertex hreg).1 (Set.mem_univ 0); rwa [cmjChronVertex_zero ω] at h0
  have hlfV : ∀ u ∈ V, {j : ℕ | j :: u ∈ V}.Finite := by
    intro u _; have _ : IsLocallyFiniteMeasure (ω u) := hlf_ω u
    let T : ℝ≥0 := (cmjExplosionTime ω).toNNReal
    have hT : (T : ℝ≥0∞) = cmjExplosionTime ω := ENNReal.coe_toNNReal hexp_ω.ne
    let K := ⌊(ω u (Iic T)).toNNReal⌋₊ + 1
    refine (Finset.finite_toSet (Finset.range K)).subset fun j hj ↦ ?_
    simp only [Finset.coe_range, mem_Iio]; by_contra hge
    have hocc_le : (ω u).occurrenceTime j ≤ (T : ℝ≥0∞) :=
      (by rw [clusterBirthTime_cons]; exact le_add_self :
        (ω u).occurrenceTime j ≤ clusterBirthTime ω (j :: u)).trans (hT ▸ hj.le)
    rw [(ω u).occurrenceTime_le_iff_of_measure_Iic_ne_top j T
      ⟨T + 1, lt_add_one T, measure_Iic_lt_top.ne⟩] at hocc_le
    have hK_le : ((K + 1 : ℕ) : ℝ≥0∞) ≤ ω u (Iic T) :=
      (by exact_mod_cast Nat.add_le_add_right (not_lt.mp hge) 1 :
        ((K + 1 : ℕ) : ℝ≥0∞) ≤ (j + 1 : ℕ)).trans (by exact_mod_cast hocc_le)
    rw [← ENNReal.coe_toNNReal (measure_Iic_lt_top (μ := ω u)).ne] at hK_le
    have hK_fl :=
      Nat.le_floor (by exact_mod_cast hK_le : ((K + 1 : ℕ) : ℝ≥0) ≤ (ω u (Iic T)).toNNReal)
    omega
  have hlf_G : Nonempty (cmjGenealogicalGraph V).LocallyFinite :=
    (nonempty_locallyFinite_cmjGenealogicalGraph_iff V).mpr hlfV
  obtain ⟨r₀, hr₀⟩ := exists_isRay_cmjGenealogicalGraph hroot
    (fun u w hw hsu ↦ (clusterBirthTime_le_of_suffix ω hsu).trans_lt hw)
    (Set.infinite_univ.image (bijOn_cmjChronVertex hreg).injOn |>.mono
      (Set.image_subset_iff.mpr fun n _ ↦ (bijOn_cmjChronVertex hreg).1 (Set.mem_univ n))) hlfV
  have huniq_G : ∃! r : ℕ → V, (cmjGenealogicalGraph V).IsRay r ∧ r 0 = ⟨[], hroot⟩ := by
    refine ⟨r₀, hr₀, fun r hr ↦ by_contra fun hne ↦ ?_⟩
    have hex : ∃ k : ℕ, r k ≠ r₀ k := Function.ne_iff.mp hne
    have hk := Nat.find_spec hex
    have hk0 : Nat.find hex ≠ 0 := fun h0 ↦ hk (by rw [h0, hr.2, hr₀.2])
    generalize hk_def : Nat.find hex = k at hk hk0
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hd_eq : r d = r₀ d := by_contra fun hne_d ↦
      Nat.find_min hex (hk_def ▸ Nat.lt_succ_self d) hne_d
    obtain ⟨i, hi⟩ := cmjGenealogicalGraph_isRay_exists_cons hr.1 (congrArg Subtype.val hr.2) d
    obtain ⟨j, hj⟩ := cmjGenealogicalGraph_isRay_exists_cons hr₀.1 (congrArg Subtype.val hr₀.2) d
    have hij : i ≠ j := fun h ↦ hk (Subtype.ext (by rw [hi, hj, hd_eq, h]))
    let v := (r (d + 1)).val; let w := (r₀ (d + 1)).val
    have hvw : ¬ v <:+ w := by
      rintro ⟨q, hq⟩; have hlen := congrArg List.length hq
      simp only [v, w, hi, hj, hd_eq, List.length_append, List.length_cons] at hlen
      have hq0 : q = [] := List.length_eq_zero_iff.mp (by omega)
      subst hq0; simp only [v, w, hi, hj, hd_eq, List.nil_append, List.cons.injEq] at hq
      exact hij hq.1
    have hwv : ¬ w <:+ v := by
      rintro ⟨q, hq⟩; have hlen := congrArg List.length hq
      simp only [v, w, hi, hj, hd_eq, List.length_append, List.length_cons] at hlen
      have hq0 : q = [] := List.length_eq_zero_iff.mp (by omega)
      subst hq0; simp only [v, w, hi, hj, hd_eq, List.nil_append, List.cons.injEq] at hq
      exact hij hq.1.symm
    have hexp_branch : ∀ (r' : ℕ → V), (cmjGenealogicalGraph V).IsRay r' → r' 0 = ⟨[], hroot⟩ →
        clusterBirthTime ω (r' (d + 1)).val + cmjExplosionTime (cmjSubtree (r' (d + 1)).val ω) =
          cmjExplosionTime ω := by
      intro r' hr' hr'0; refine le_antisymm ?_ (cmjExplosionTime_le_add_cmjSubtree ω _)
      let x := (r' (d + 1)).val
      have hx_lt : clusterBirthTime ω x < cmjExplosionTime ω := (r' (d + 1)).property
      let T' : ℝ≥0 := (cmjExplosionTime ω - clusterBirthTime ω x).toNNReal
      have hT' : (T' : ℝ≥0∞) = cmjExplosionTime ω - clusterBirthTime ω x :=
        ENNReal.coe_toNNReal (ne_top_of_le_ne_top hexp_ω.ne tsub_le_self)
      choose u hulen hu_eq using fun m : ℕ ↦
        cmjGenealogicalGraph_isRay_exists_append hr' (congrArg Subtype.val hr'0) (d + 1) m
      have htop_sub : cmjPointMeasure (cmjSubtree x ω) (Iic T') = ∞ :=
        (cmjPointMeasure_Iic_eq_top_iff_infinite (cmjSubtree x ω) T').mpr
          ((Set.infinite_univ.image (f := u) fun a _ b _ hab ↦ by
            rw [← hulen a, ← hulen b, hab]).mono (by
            rintro _ ⟨m, -, rfl⟩
            have hmemV : clusterBirthTime ω (u m ++ x) ≤ cmjExplosionTime ω :=
              (hu_eq m ▸ (r' (d + 1 + m)).property).le
            rw [clusterBirthTime_append] at hmemV; rw [hT']
            exact ENNReal.le_sub_of_add_le_left (hx_lt.trans hexp_ω).ne hmemV))
      have hexp_le : cmjExplosionTime (cmjSubtree x ω) ≤ (T' : ℝ≥0∞) := by
        rw [cmjExplosionTime_def]; exact iSup_le fun n ↦ by
          rw [cmjBirthTimeOrd_def]
          exact (cmjPointMeasure (cmjSubtree x ω)).occurrenceTime_le_of_le (htop_sub ▸ le_top)
      calc clusterBirthTime ω x + cmjExplosionTime (cmjSubtree x ω)
          ≤ clusterBirthTime ω x + (cmjExplosionTime ω - clusterBirthTime ω x) :=
            add_le_add le_rfl (hT' ▸ hexp_le)
        _ = cmjExplosionTime ω := add_tsub_cancel_of_le hx_lt.le
    exact hincomp_ω v w hvw hwv
      ⟨(hexp_branch r hr.1 hr.2).trans (hexp_branch r₀ hr₀.1 hr₀.2).symm,
        (hexp_branch r₀ hr₀.1 hr₀.2).symm ▸ hexp_ω⟩
  have hlf_pa : Nonempty (recursiveTreeGraph (cmjChronParent ω)).LocallyFinite :=
    (PaperLib.SimpleGraph.Iso.nonempty_locallyFinite_iff (cmjChronGraphIso hreg)).mpr hlf_G
  have huniq_pa : ∃! r : ℕ → ℕ, (recursiveTreeGraph (cmjChronParent ω)).IsRay r ∧ r 0 = 0 :=
    (PaperLib.SimpleGraph.Iso.existsUnique_isRay_iff (cmjChronGraphIso hreg)
      (Subtype.ext (cmjChronGraphIso_zero hreg))).mpr huniq_G
  exact ⟨hlf_pa, (nonempty_locallyFinite_recursiveTreeGraph_iff_not_exists_isStar_infinite
    (cmjChronParent ω)).mp hlf_pa, huniq_pa,
    PaperLib.SimpleGraph.IsTree.isOneEnded_of_existsUnique_isRay
      (isTree_recursiveTreeGraph (cmjChronParent ω)) huniq_pa⟩

end PaperLib.ProbabilityTheory

