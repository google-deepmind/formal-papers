/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.AlgebraicTopology.Singular.CompactSupport.Semialgebraic
public import TauCeti.Topology.Sym.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.Singular.CompactSupport.SymmetricPower
import TauCeti.Topology.Sym.Family

/-!
# First-coordinate stratification of symmetric powers `Sym (ℝ × Y) j`

This module constructs the stratification of `Sym (ℝ × Y) j` by the number `k` of distinct
first coordinates (`PaperLib.TopCat.fstCardFilter Y j k`) and proves that each stratum difference
`fstCardFilter Y j (r + 1) \ fstCardFilter Y j r` decomposes as the disjoint union over
compositions `m : PaperLib.TopCat.SymComp j (r + 1)` of products
`{t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i))`,
yielding the stratum compactly supported Euler characteristic formula.

## Main definitions

* `PaperLib.TopCat.SymComp`: positive compositions of `j` into `k` parts.
* `PaperLib.TopCat.strictMonoFinHomeomorph`: homeomorphism from strictly increasing `(r + 1)`-tuples
  of real numbers to `Fin (r + 1) → ℝ` via consecutive logarithmic differences.
* `PaperLib.TopCat.fstCardFilter`: closed filtration of `Sym (ℝ × Y) j` by distinct
  first-coordinate count.

## Main results

* `PaperLib.TopCat.strictMonoFinHomeomorph_apply`: evaluation formula for
  `PaperLib.TopCat.strictMonoFinHomeomorph`.
* `PaperLib.TopCat.isClosed_fstCardFilter`, `PaperLib.TopCat.fstCardFilter_zero`,
  `PaperLib.TopCat.fstCardFilter_self`, `PaperLib.TopCat.fstCardFilter_mono`: closedness and
  endpoint properties of the first-coordinate filtration.
* `PaperLib.TopCat.isLocallyClosedSemialgebraic_pi_sym`,
  `PaperLib.TopCat.compactSupportEulerChar_pi_sym`: semialgebraicity and Euler characteristic of
  finite products of symmetric powers.
* `PaperLib.TopCat.compactSupportEulerChar_sdiff_fstCardFilter`:
  `χ_c(fstCardFilter Y j (r + 1) \ fstCardFilter Y j r)` as a signed sum over `SymComp j (r + 1)`.

## References

* I. G. Macdonald, *The Poincaré polynomial of a symmetric product*, Math. Proc. Cambridge Philos.
  Soc. **58** (1962), 563–568, DOI `10.1017/s0305004100040573`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* L. van den Dries, *Tame Topology and o-Minimal Structures*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511525919`.
* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

open Set TopologicalSpace Topology TauCeti

namespace TopCat

/-- Positive compositions of `j` into `k` parts (`m i ≥ 1` and `∑ i, m i = j`). -/
@[ext]
structure SymComp (j k : ℕ) : Type where
  /-- The `k` positive parts of the composition. -/
  val : Fin k → ℕ
  /-- Every part is at least `1`. -/
  pos : ∀ i : Fin k, 1 ≤ val i
  /-- The parts sum to `j`. -/
  sum_eq : ∑ i : Fin k, val i = j

instance instFintypeSymComp (j k : ℕ) : Fintype (SymComp j k) := by
  let emb : SymComp j k ↪ (Fin k → Fin (j + 1)) :=
    ⟨fun m i ↦ ⟨m.val i, Nat.lt_succ_of_le (by
      calc m.val i ≤ ∑ l : Fin k, m.val l :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = j := m.sum_eq)⟩,
     fun m₁ m₂ h ↦ SymComp.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))⟩
  exact Fintype.ofInjective emb emb.injective

/-- Homeomorphism `{t : Fin (r + 1) → ℝ // StrictMono t} ≃ₜ (Fin (r + 1) → ℝ)` via consecutive
logarithmic differences `t 0, log (t 1 - t 0), ..., log (t r - t (r - 1))`. -/
def strictMonoFinHomeomorph (r : ℕ) :
    {t : Fin (r + 1) → ℝ // StrictMono t} ≃ₜ (Fin (r + 1) → ℝ) := by
  let recStep : (Fin (r + 1) → ℝ) → Fin (r + 1) → ℝ := fun z l ↦
    z 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < l.val), Real.exp (z i.succ)
  have hrec_zero : ∀ z : Fin (r + 1) → ℝ, recStep z 0 = z 0 := fun z ↦ by
    simp [recStep]
  have hrec_succ : ∀ (z : Fin (r + 1) → ℝ) (i : Fin r),
      recStep z i.succ = recStep z i.castSucc + Real.exp (z i.succ) := by
    intro z i
    dsimp only [recStep]
    have hfilt : (Finset.univ.filter fun j : Fin r ↦ j.val < (i.succ : ℕ)) =
        insert i (Finset.univ.filter fun j : Fin r ↦ j.val < (i.castSucc : ℕ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun j : Fin r ↦ j.val < (i.castSucc : ℕ)) := by
      simp
    rw [hfilt, Finset.sum_insert hnot]
    ring
  have hrec_mono : ∀ z : Fin (r + 1) → ℝ, StrictMono (recStep z) := by
    intro z
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [hrec_succ]
    linarith [Real.exp_pos (z i.succ)]
  exact
    { toFun t := Fin.cons (t.val 0) (fun i : Fin r ↦ Real.log (t.val i.succ - t.val i.castSucc))
      invFun z := ⟨recStep z, hrec_mono z⟩
      left_inv t := by
        apply Subtype.ext
        ext l
        induction l using Fin.induction with
        | zero => simp [hrec_zero]
        | succ i ih =>
          change recStep _ i.castSucc = t.val i.castSucc at ih
          change recStep _ i.succ = t.val i.succ
          rw [hrec_succ, ih, Fin.cons_succ,
            Real.exp_log (sub_pos.mpr (t.property i.castSucc_lt_succ))]
          ring
      right_inv z := by
        ext l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · simp [hrec_zero]
        · simp [hrec_succ, Real.log_exp]
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro t
        rw [continuousAt_pi]
        intro l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · exact ((continuous_apply 0).comp continuous_subtypeVal).continuousAt
        · have hf : Continuous fun s : {t : Fin (r + 1) → ℝ // StrictMono t} ↦
              s.val i.succ - s.val i.castSucc :=
            ((continuous_apply i.succ).comp continuous_subtypeVal).sub
              ((continuous_apply i.castSucc).comp continuous_subtypeVal)
          exact (Real.continuousAt_log (sub_pos.mpr (t.property i.castSucc_lt_succ)).ne').comp
            (f := fun s : {t : Fin (r + 1) → ℝ // StrictMono t} ↦ s.val i.succ - s.val i.castSucc)
            hf.continuousAt
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun l ↦ by dsimp only [recStep]; fun_prop) _ }

/-- Evaluation of `strictMonoFinHomeomorph` as consecutive logarithmic differences. -/
theorem strictMonoFinHomeomorph_apply (r : ℕ) (t : {t : Fin (r + 1) → ℝ // StrictMono t}) :
    strictMonoFinHomeomorph r t =
      Fin.cons (t.val 0) (fun i : Fin r ↦ Real.log (t.val i.succ - t.val i.castSucc)) := by
  rfl

/-- Subset of `Sym (ℝ × Y) j` consisting of multisets having at most `k` distinct first
coordinates. -/
def fstCardFilter (Y : Type*) (j k : ℕ) : Set (Sym (ℝ × Y) j) :=
  {w | ((w : Multiset (ℝ × Y)).map Prod.fst).toFinset.card ≤ k}

@[simp]
theorem mem_fstCardFilter_iff {Y : Type*} {j k : ℕ} {w : Sym (ℝ × Y) j} :
    w ∈ fstCardFilter Y j k ↔ ((w : Multiset (ℝ × Y)).map Prod.fst).toFinset.card ≤ k :=
  Iff.rfl

lemma mem_fstCardFilter_ofFn {Y : Type*} {j k : ℕ} (f : Fin j → ℝ × Y) :
    Sym.ofFn f ∈ fstCardFilter Y j k ↔
      ∃ α : Fin j → Fin k, ∀ i₁ i₂ : Fin j, α i₁ = α i₂ → (f i₁).1 = (f i₂).1 := by
  classical
  have hset : (((Sym.ofFn f : Sym (ℝ × Y) j) : Multiset (ℝ × Y)).map Prod.fst).toFinset =
      Finset.univ.image fun i : Fin j ↦ (f i).1 := by
    ext x
    simp
  change (((Sym.ofFn f : Sym (ℝ × Y) j) : Multiset (ℝ × Y)).map Prod.fst).toFinset.card ≤ k ↔ _
  rw [hset]
  refine ⟨fun hcard ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · let s := Finset.univ.image fun i : Fin j ↦ (f i).1
    have hscard : Fintype.card s ≤ k := by simpa [s] using hcard
    let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
    refine ⟨fun i ↦ Fin.castLE hscard
      (e ⟨(f i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), fun i₁ i₂ hEq ↦ ?_⟩
    have heq' := e.injective (Fin.castLE_injective hscard hEq)
    exact congrArg Subtype.val heq'
  · have hsub : (Finset.univ.image fun i : Fin j ↦ (f i).1) ⊆
        (Finset.univ.image α).image fun c : Fin k ↦
          if hc : ∃ i : Fin j, α i = c then (f hc.choose).1 else 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨α i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      have hex : ∃ i' : Fin j, α i' = α i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact hα hex.choose i hex.choose_spec
    calc (Finset.univ.image fun i : Fin j ↦ (f i).1).card
        ≤ ((Finset.univ.image α).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image α).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := Finset.card_fin k

/-- `fstCardFilter Y j k` is closed in `Sym (ℝ × Y) j`. -/
lemma isClosed_fstCardFilter (Y : Type*) [TopologicalSpace Y] (j k : ℕ) :
    IsClosed (fstCardFilter Y j k) := by
  rw [← Sym.isQuotientMap_ofFn.isClosed_preimage]
  have hpre : Sym.ofFn ⁻¹' fstCardFilter Y j k =
      ⋃ α : Fin j → Fin k, ⋂ i₁ : Fin j, ⋂ i₂ : Fin j, ⋂ (_ : α i₁ = α i₂),
        {f : Fin j → ℝ × Y | (f i₁).1 = (f i₂).1} := by
    ext f
    simp only [mem_preimage, mem_fstCardFilter_ofFn, mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [hpre]
  exact isClosed_iUnion_of_finite fun α ↦
    isClosed_iInter fun i₁ ↦ isClosed_iInter fun i₂ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_fst.comp (continuous_apply i₁))
        (continuous_fst.comp (continuous_apply i₂))

/-- For `1 ≤ j`, `fstCardFilter Y j 0` is empty. -/
lemma fstCardFilter_zero (Y : Type*) {j : ℕ} (hj : 1 ≤ j) :
    fstCardFilter Y j 0 = ∅ := by
  ext w
  simp only [fstCardFilter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le,
    Finset.card_pos, Multiset.toFinset_nonempty]
  intro hemp
  have hc := congrArg Multiset.card hemp
  rw [Multiset.card_map, Multiset.card_zero] at hc
  have hw2 : (w : Multiset (ℝ × Y)).card = j := w.property
  omega

/-- Every `w : Sym (ℝ × Y) j` has at most `j` distinct first coordinates. -/
lemma fstCardFilter_self (Y : Type*) (j : ℕ) :
    fstCardFilter Y j j = Set.univ := by
  ext w
  simp only [fstCardFilter, mem_ofPred_eq, mem_univ, iff_true]
  calc ((w : Multiset (ℝ × Y)).map Prod.fst).toFinset.card
      ≤ ((w : Multiset (ℝ × Y)).map Prod.fst).card := Multiset.toFinset_card_le _
    _ = j := by rw [Multiset.card_map]; exact w.property

/-- `fstCardFilter Y j k` is monotone in `k`. -/
lemma fstCardFilter_mono (Y : Type*) (j : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    fstCardFilter Y j k₁ ⊆ fstCardFilter Y j k₂ :=
  fun _ hw ↦ hw.trans hk

private def symCompStratumMap (Y : Type*) {j r : ℕ} (m : SymComp j (r + 1)) :
    {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i)) →
      Sym (ℝ × Y) j :=
  fun p ↦ Sym.sumSubtype (fun _ : Fin (r + 1) ↦ (Set.univ : Set (ℝ × Y))) m.val m.sum_eq
    fun i ↦ Sym.map (fun y : Y ↦ (⟨(p.1.val i, y), True.intro⟩ : (Set.univ : Set (ℝ × Y))))
      (p.2 i)

private lemma multiset_map_finset_sum {α β γ : Type*}
    (f : α → β) (s : Finset γ) (g : γ → Multiset α) :
    Multiset.map f (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.map f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private lemma multiset_filter_finset_sum {α γ : Type*}
    (p : α → Prop) [DecidablePred p] (s : Finset γ) (g : γ → Multiset α) :
    Multiset.filter p (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.filter p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]

private lemma coe_map_fst_symCompStratumMap (Y : Type*) {j r : ℕ} (m : SymComp j (r + 1))
    (p : {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i))) :
    ((symCompStratumMap Y m p : Sym (ℝ × Y) j) : Multiset (ℝ × Y)).map Prod.fst =
      ∑ i : Fin (r + 1), Multiset.replicate (m.val i) (p.1.val i) := by
  simp only [symCompStratumMap, Sym.coe_sumSubtype, Sym.coe_map, multiset_map_finset_sum,
    Multiset.map_map, Function.comp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.map_const', Sym.card_coe]

private lemma toFinset_map_fst_symCompStratumMap (Y : Type*) {j r : ℕ} (m : SymComp j (r + 1))
    (p : {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i))) :
    (((symCompStratumMap Y m p : Sym (ℝ × Y) j) : Multiset (ℝ × Y)).map Prod.fst).toFinset =
      Finset.univ.image p.1.val := by
  rw [coe_map_fst_symCompStratumMap]
  ext x
  simp only [Multiset.mem_toFinset, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_replicate, ne_eq, Finset.mem_image]
  refine ⟨fun ⟨i, _, hEq⟩ ↦ ⟨i, hEq.symm⟩,
    fun ⟨i, hEq⟩ ↦ ⟨i, Nat.pos_iff_ne_zero.mp (m.pos i), hEq.symm⟩⟩

private lemma symCompStratumMap_mem_sdiff (Y : Type*) {j r : ℕ} (m : SymComp j (r + 1))
    (p : {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i))) :
    symCompStratumMap Y m p ∈ fstCardFilter Y j (r + 1) \ fstCardFilter Y j r := by
  have hcard :
      (((symCompStratumMap Y m p : Sym (ℝ × Y) j) : Multiset (ℝ × Y)).map Prod.fst).toFinset.card =
        r + 1 := by
    rw [toFinset_map_fst_symCompStratumMap, Finset.card_image_of_injective _ p.1.property.injective,
      Finset.card_fin]
  simp only [fstCardFilter, Set.mem_sdiff, mem_ofPred_eq, hcard, not_le]
  exact ⟨le_rfl, Nat.lt_succ_self r⟩

private lemma symCompStratumMap_injective (Y : Type*) {j r : ℕ} (m : SymComp j (r + 1)) :
    Function.Injective (symCompStratumMap Y m) := by
  classical
  intro p₁ p₂ hEq
  have hfst := congrArg (fun w : Sym (ℝ × Y) j ↦ ((w : Multiset (ℝ × Y)).map Prod.fst).toFinset) hEq
  rw [toFinset_map_fst_symCompStratumMap, toFinset_map_fst_symCompStratumMap] at hfst
  have ht : p₁.1 = p₂.1 := by
    apply Subtype.ext
    ext i
    have h1 := Finset.orderEmbOfFin_unique' (s := Finset.univ.image p₁.1.val)
      (by rw [Finset.card_image_of_injective _ p₁.1.property.injective, Finset.card_fin])
      (f := OrderEmbedding.ofStrictMono p₁.1.val p₁.1.property)
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have h2 := Finset.orderEmbOfFin_unique' (s := Finset.univ.image p₂.1.val)
      (by rw [Finset.card_image_of_injective _ p₂.1.property.injective, Finset.card_fin])
      (f := OrderEmbedding.ofStrictMono p₂.1.val p₂.1.property)
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have h1' := congrFun (congrArg DFunLike.coe h1) i
    have h2' := congrFun (congrArg DFunLike.coe h2) i
    change (OrderEmbedding.ofStrictMono p₁.1.val p₁.1.property) i =
      (OrderEmbedding.ofStrictMono p₂.1.val p₂.1.property) i
    rw [h1', h2']
    congr 2
  refine Prod.ext ht (funext fun i ↦ ?_)
  have hfilt := congrArg (fun w : Sym (ℝ × Y) j ↦
    (Multiset.filter (fun q : ℝ × Y ↦ q.1 = p₁.1.val i) (w : Multiset (ℝ × Y))).map Prod.snd) hEq
  have hf_side : ∀ q : {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i)),
      (Multiset.filter (fun z : ℝ × Y ↦ z.1 = q.1.val i)
        ((symCompStratumMap Y m q : Sym (ℝ × Y) j) : Multiset (ℝ × Y))).map Prod.snd =
        (q.2 i : Multiset Y) := by
    intro q
    rw [symCompStratumMap, Sym.coe_sumSubtype, multiset_filter_finset_sum]
    rw [Finset.sum_eq_single i]
    · simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
      rw [Multiset.filter_eq_self.mpr fun z hz ↦ by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz; rfl, Multiset.map_map]
      simp
    · intro k _ hki
      simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
      rw [Multiset.filter_eq_nil.mpr fun z hz ↦ by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz; exact q.1.property.injective.ne hki]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [hf_side p₁] at hfilt
  have hfilt2 : (Multiset.filter (fun q : ℝ × Y ↦ q.1 = p₂.1.val i)
      ((symCompStratumMap Y m p₂ : Sym (ℝ × Y) j) : Multiset (ℝ × Y))).map Prod.snd =
      (p₂.2 i : Multiset Y) := hf_side p₂
  rw [← ht] at hfilt2
  rw [hfilt2] at hfilt
  exact Sym.coe_injective hfilt

private lemma exists_unique_symCompStratumMap (Y : Type*) {j r : ℕ}
    {w : Sym (ℝ × Y) j} (hw : w ∈ fstCardFilter Y j (r + 1) \ fstCardFilter Y j r) :
    ∃! (m : SymComp j (r + 1)), w ∈ Set.range (symCompStratumMap Y m) := by
  classical
  let s : Finset ℝ := ((w : Multiset (ℝ × Y)).map Prod.fst).toFinset
  have hscard : s.card = r + 1 := by
    have hle : s.card ≤ r + 1 := hw.1
    have hgt : ¬ s.card ≤ r := hw.2
    omega
  let t : {t : Fin (r + 1) → ℝ // StrictMono t} :=
    ⟨fun i ↦ (s.orderIsoOfFin hscard i).val, fun a b hab ↦ (s.orderIsoOfFin hscard).strictMono hab⟩
  let m_fn : Fin (r + 1) → ℕ := fun i ↦
    Multiset.card (Multiset.filter (fun q : ℝ × Y ↦ q.1 = t.val i) (w : Multiset (ℝ × Y)))
  have hm_pos : ∀ i : Fin (r + 1), 1 ≤ m_fn i := by
    intro i
    have hmem : t.val i ∈ s := (s.orderIsoOfFin hscard i).property
    rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
    obtain ⟨q, hqw, hqt⟩ := hmem
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.card_pos_iff_exists_mem]
    exact ⟨q, Multiset.mem_filter.mpr ⟨hqw, hqt⟩⟩
  have hm_sum : ∑ i : Fin (r + 1), m_fn i = j := by
    have hpart : (∑ i : Fin (r + 1), Multiset.filter (fun q : ℝ × Y ↦ q.1 = t.val i)
        (w : Multiset (ℝ × Y))) = (w : Multiset (ℝ × Y)) := by
      refine Multiset.ext.mpr fun q ↦ ?_
      rw [Multiset.count_sum']
      by_cases hqw : q ∈ (w : Multiset (ℝ × Y))
      · have hqs : q.1 ∈ s := Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨q, hqw, rfl⟩)
        let i₀ := (s.orderIsoOfFin hscard).symm ⟨q.1, hqs⟩
        have hi₀ : t.val i₀ = q.1 :=
          congrArg Subtype.val ((s.orderIsoOfFin hscard).apply_symm_apply _)
        rw [Finset.sum_eq_single i₀]
        · exact Multiset.count_filter_of_pos (p := fun z : ℝ × Y ↦ z.1 = t.val i₀) hi₀.symm
        · intro i _ hij
          refine Multiset.count_filter_of_neg (p := fun z : ℝ × Y ↦ z.1 = t.val i) ?_
          intro h
          exact hij (t.property.injective (h.symm.trans hi₀.symm))
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      · rw [Multiset.count_eq_zero.mpr hqw]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hq1 : q.1 = t.val i
        · rw [Multiset.count_filter_of_pos (p := fun z : ℝ × Y ↦ z.1 = t.val i) hq1,
            Multiset.count_eq_zero.mpr hqw]
        · exact Multiset.count_filter_of_neg (p := fun z : ℝ × Y ↦ z.1 = t.val i) hq1
    have hc := congrArg Multiset.card hpart
    rw [Multiset.card_sum] at hc
    exact hc.trans w.property
  let m : SymComp j (r + 1) := ⟨m_fn, hm_pos, hm_sum⟩
  let q_fn : ∀ i : Fin (r + 1), Sym Y (m.val i) := fun i ↦
    ⟨(Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map Prod.snd, by
      rw [Multiset.card_map]⟩
  refine ⟨m, ⟨(t, q_fn), Sym.coe_injective ?_⟩, ?_⟩
  · simp only [symCompStratumMap, Sym.coe_sumSubtype, Sym.coe_map, Multiset.map_map,
      Function.comp_def]
    have hq_lhs : ∀ i : Fin (r + 1),
        (q_fn i : Multiset Y).map (fun x ↦ (t.val i, x)) =
        (Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map
          (fun z ↦ (t.val i, z.2)) := fun i ↦ by
      change ((Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map
        Prod.snd).map (fun x ↦ (t.val i, x)) = _
      rw [Multiset.map_map]
      rfl
    simp_rw [hq_lhs]
    have hterm : ∀ i : Fin (r + 1),
        (Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map
          (fun z ↦ (t.val i, z.2)) =
        Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y)) := fun i ↦ by
      have hcongr : (Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map
          (fun z ↦ (t.val i, z.2)) =
          (Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map id :=
        Multiset.map_congr rfl fun z hz ↦ Prod.ext (Multiset.mem_filter.mp hz).2.symm rfl
      rwa [Multiset.map_id] at hcongr
    have hsum_eq : (∑ i : Fin (r + 1),
        (Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y))).map
          (fun z ↦ (t.val i, z.2))) =
        ∑ i : Fin (r + 1),
          Multiset.filter (fun z : ℝ × Y ↦ z.1 = t.val i) (w : Multiset (ℝ × Y)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_eq]
    refine Multiset.ext.mpr fun z ↦ ?_
    rw [Multiset.count_sum']
    by_cases hzw : z ∈ (w : Multiset (ℝ × Y))
    · have hzs : z.1 ∈ s := Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z, hzw, rfl⟩)
      let i₀ := (s.orderIsoOfFin hscard).symm ⟨z.1, hzs⟩
      have hi₀ : t.val i₀ = z.1 :=
        congrArg Subtype.val ((s.orderIsoOfFin hscard).apply_symm_apply _)
      rw [Finset.sum_eq_single i₀]
      · exact Multiset.count_filter_of_pos (p := fun q : ℝ × Y ↦ q.1 = t.val i₀) hi₀.symm
      · intro i _ hij
        refine Multiset.count_filter_of_neg (p := fun q : ℝ × Y ↦ q.1 = t.val i) ?_
        intro h
        exact hij (t.property.injective (h.symm.trans hi₀.symm))
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · rw [Multiset.count_eq_zero.mpr hzw]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hz1 : z.1 = t.val i
      · rw [Multiset.count_filter_of_pos (p := fun q : ℝ × Y ↦ q.1 = t.val i) hz1,
          Multiset.count_eq_zero.mpr hzw]
      · exact Multiset.count_filter_of_neg (p := fun q : ℝ × Y ↦ q.1 = t.val i) hz1
  · rintro m' ⟨p', rfl⟩
    apply SymComp.ext
    ext i
    have hfst := toFinset_map_fst_symCompStratumMap Y m' p'
    have h1 := Finset.orderEmbOfFin_unique' (s := s) hscard
      (f := (s.orderIsoOfFin hscard).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s)))
      (fun k ↦ (s.orderIsoOfFin hscard k).property)
    have h2 := Finset.orderEmbOfFin_unique' (s := s) hscard
      (f := OrderEmbedding.ofStrictMono p'.1.val p'.1.property)
      (fun k ↦ by
        change p'.1.val k ∈
          (((symCompStratumMap Y m' p' : Sym (ℝ × Y) j) : Multiset (ℝ × Y)).map Prod.fst).toFinset
        rw [hfst]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hti : t.val i = p'.1.val i := by
      have h1' := congrFun (congrArg DFunLike.coe h1) i
      have h2' := congrFun (congrArg DFunLike.coe h2) i
      change ((s.orderIsoOfFin hscard).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s))) i =
        (OrderEmbedding.ofStrictMono p'.1.val p'.1.property) i
      rw [h1', h2']
    dsimp only [m, m_fn]
    rw [hti]
    have hfilt : Multiset.filter (fun z : ℝ × Y ↦ z.1 = p'.1.val i)
        ((symCompStratumMap Y m' p' : Sym (ℝ × Y) j) : Multiset (ℝ × Y)) =
        (p'.2 i : Multiset Y).map fun y : Y ↦ (p'.1.val i, y) := by
      rw [symCompStratumMap, Sym.coe_sumSubtype, multiset_filter_finset_sum]
      rw [Finset.sum_eq_single i]
      · simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        exact Multiset.filter_eq_self.mpr fun z hz ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz; rfl
      · intro k _ hki
        simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        exact Multiset.filter_eq_nil.mpr fun z hz ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz; exact p'.1.property.injective.ne hki
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hfilt, Multiset.card_map, Sym.card_coe]

private def orderedIntervals {r : ℕ} (t : {t : Fin (r + 1) → ℝ // StrictMono t})
    (i : Fin (r + 1)) : Set ℝ :=
  {x : ℝ |
    (∀ _ : 0 < i.val, (t.val ⟨i.val - 1, by omega⟩ + t.val i) / 2 < x) ∧
    (∀ _ : i.val < r, x < (t.val i + t.val ⟨i.val + 1, by omega⟩) / 2)}

private lemma isOpen_orderedIntervals {r : ℕ} (t : {t : Fin (r + 1) → ℝ // StrictMono t})
    (i : Fin (r + 1)) : IsOpen (orderedIntervals t i) := by
  have h1 : IsOpen {x : ℝ | ∀ _ : 0 < i.val, (t.val ⟨i.val - 1, by omega⟩ + t.val i) / 2 < x} := by
    by_cases hi : 0 < i.val
    · have heq : {x : ℝ | ∀ _ : 0 < i.val, (t.val ⟨i.val - 1, by omega⟩ + t.val i) / 2 < x} =
          {x : ℝ | (t.val ⟨i.val - 1, by omega⟩ + t.val i) / 2 < x} := by
        ext x; simp [hi]
      rw [heq]; exact isOpen_lt continuous_const continuous_id
    · have heq : {x : ℝ | ∀ _ : 0 < i.val, (t.val ⟨i.val - 1, by omega⟩ + t.val i) / 2 < x} =
        Set.univ := by
        ext x; simp [hi]
      rw [heq]; exact isOpen_univ
  have h2 : IsOpen {x : ℝ | ∀ _ : i.val < r, x < (t.val i + t.val ⟨i.val + 1, by omega⟩) / 2} := by
    by_cases hi : i.val < r
    · have heq : {x : ℝ | ∀ _ : i.val < r, x < (t.val i + t.val ⟨i.val + 1, by omega⟩) / 2} =
          {x : ℝ | x < (t.val i + t.val ⟨i.val + 1, by omega⟩) / 2} := by
        ext x; simp [hi]
      rw [heq]; exact isOpen_lt continuous_id continuous_const
    · have heq : {x : ℝ | ∀ _ : i.val < r, x < (t.val i + t.val ⟨i.val + 1, by omega⟩) / 2} =
        Set.univ := by
        ext x; simp [hi]
      rw [heq]; exact isOpen_univ
  exact h1.inter h2

private lemma mem_orderedIntervals {r : ℕ} (t : {t : Fin (r + 1) → ℝ // StrictMono t})
    (i : Fin (r + 1)) : t.val i ∈ orderedIntervals t i := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : t.val ⟨i.val - 1, by omega⟩ < t.val i := t.property (Fin.mk_lt_mk.mpr (by omega))
    linarith
  · have hlt : t.val i < t.val ⟨i.val + 1, by omega⟩ := t.property (Fin.mk_lt_mk.mpr (by omega))
    linarith

private lemma orderedIntervals_lt_of_lt {r : ℕ} (t : {t : Fin (r + 1) → ℝ // StrictMono t})
    {i₁ i₂ : Fin (r + 1)} (hi : i₁ < i₂) {x y : ℝ}
    (hx : x ∈ orderedIntervals t i₁) (hy : y ∈ orderedIntervals t i₂) : x < y := by
  have hi1 : i₁.val < r := by omega
  have hi2 : 0 < i₂.val := by omega
  have hx' := hx.2 hi1
  have hy' := hy.1 hi2
  have hle1 : t.val i₁ ≤ t.val ⟨i₂.val - 1, by omega⟩ :=
    t.property.monotone (Fin.mk_le_mk.mpr (by omega))
  have hle2 : t.val ⟨i₁.val + 1, by omega⟩ ≤ t.val i₂ :=
    t.property.monotone (Fin.mk_le_mk.mpr (by omega))
  linarith

private lemma orderedIntervals_pairwise_disjoint {r : ℕ}
    (t : {t : Fin (r + 1) → ℝ // StrictMono t}) :
    Pairwise (Function.onFun Disjoint (orderedIntervals t)) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl x (orderedIntervals_lt_of_lt t hlt hx₁ hx₂)
  · exact lt_irrefl x (orderedIntervals_lt_of_lt t hgt hx₂ hx₁)

private def symCompStratumHomeomorph (Y : Type*) [TopologicalSpace Y] {j r : ℕ}
    (m : SymComp j (r + 1)) :
    {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Sym Y (m.val i)) ≃ₜ
      ↥(Set.range (symCompStratumMap Y m)) := by
  classical
  have hcont : Continuous (symCompStratumMap Y m) := by
    let e : (Σ i : Fin (r + 1), Fin (m.val i)) ≃ Fin j :=
      Fintype.equivFinOfCardEq (by simp [m.sum_eq])
    let qMap : (∀ i : Fin (r + 1), Fin (m.val i) → Y) → ∀ i : Fin (r + 1), Sym Y (m.val i) :=
      Pi.map fun i ↦ Sym.ofFn
    have hqOpen : IsOpenQuotientMap qMap :=
      IsOpenQuotientMap.piMap fun _ ↦ Sym.isOpenQuotientMap_ofFn
    have hidOpen : IsOpenQuotientMap (id : {t : Fin (r + 1) → ℝ // StrictMono t} → _) :=
      (Homeomorph.refl _).isOpenQuotientMap
    have hcomp : symCompStratumMap Y m ∘
        Prod.map (id : {t : Fin (r + 1) → ℝ // StrictMono t} → _) qMap =
        fun p : {t : Fin (r + 1) → ℝ // StrictMono t} × (∀ i : Fin (r + 1), Fin (m.val i) → Y) ↦
          Sym.ofFn fun l : Fin j ↦ (p.1.val (e.symm l).1, p.2 (e.symm l).1 (e.symm l).2) := by
      ext ⟨t, f⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq, symCompStratumMap, qMap, Pi.map_apply,
        Sym.map_ofFn]
      rw [Sym.sumSubtype_ofFn m.sum_eq e]
      rfl
    have hcont' : Continuous (symCompStratumMap Y m ∘
        Prod.map (id : {t : Fin (r + 1) → ℝ // StrictMono t} → _) qMap) := by
      rw [hcomp]
      refine Sym.continuous_ofFn.comp (continuous_pi fun l ↦ Continuous.prodMk ?_ ?_)
      · exact ((continuous_apply (e.symm l).1).comp continuous_subtypeVal).comp continuous_fst
      · exact ((continuous_apply (e.symm l).2).comp
          (continuous_apply (e.symm l).1 :
            Continuous fun f : ∀ i : Fin (r + 1), Fin (m.val i) → Y ↦ f (e.symm l).1)).comp
          continuous_snd
    have hidOpen' : IsOpenQuotientMap
        (id : {t : Fin (r + 1) → ℝ // StrictMono t} → {t : Fin (r + 1) → ℝ // StrictMono t}) :=
      hidOpen
    exact ((hidOpen'.prodMap hqOpen).isQuotientMap.continuous_iff
      (g := symCompStratumMap Y m)).mpr hcont'
  have hind : Topology.IsInducing (symCompStratumMap Y m) := by
    refine ⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨fun hW ↦ ?_, fun ⟨V, hVo, hVeq⟩ ↦ hVeq ▸ hVo.preimage hcont⟩
    have hrect : ∀ p : W, ∃ (Wt : Set {t : Fin (r + 1) → ℝ // StrictMono t})
        (Wq : Set (∀ i : Fin (r + 1), Sym Y (m.val i))),
        IsOpen Wt ∧ IsOpen Wq ∧ p.val ∈ Wt ×ˢ Wq ∧ Wt ×ˢ Wq ⊆ W := by
      intro p
      obtain ⟨U, V, hUo, hVo, hpU, hpV, hsub⟩ := isOpen_prod_iff.mp hW p.val.1 p.val.2 p.property
      exact ⟨U, V, hUo, hVo, ⟨hpU, hpV⟩, hsub⟩
    choose Wt Wq hWto hWqo hpW hsubW using hrect
    have hintervals : ∀ p : W, ∃ I : Fin (r + 1) → Set ℝ,
        (∀ i, IsOpen (I i)) ∧ (∀ i, p.val.1.val i ∈ I i) ∧
        (∀ i, I i ⊆ orderedIntervals p.val.1 i) ∧
        {t : {t : Fin (r + 1) → ℝ // StrictMono t} | ∀ i, t.val i ∈ I i} ⊆ Wt p := by
      intro p
      obtain ⟨U₀, hU₀o, hU₀eq⟩ := isOpen_induced_iff.mp (hWto p)
      have hpU₀ : p.val.1.val ∈ U₀ := by
        change p.val.1 ∈ Subtype.val ⁻¹' U₀
        rw [hU₀eq]
        exact (hpW p).1
      rcases isOpen_pi_iff.mp hU₀o p.val.1.val hpU₀ with ⟨J, u, hJou, hJsub⟩
      let I : Fin (r + 1) → Set ℝ := fun i ↦
        orderedIntervals p.val.1 i ∩ (if _hi : i ∈ J then u i else Set.univ)
      refine ⟨I, fun i ↦ (isOpen_orderedIntervals p.val.1 i).inter
          (by split_ifs with hi
              · exact (hJou i hi).1
              · exact isOpen_univ),
        fun i ↦ ⟨mem_orderedIntervals p.val.1 i,
          by split_ifs with hi
             · exact (hJou i hi).2
             · exact True.intro⟩,
        fun i ↦ Set.inter_subset_left, fun t ht ↦ ?_⟩
      rw [← hU₀eq]
      refine hJsub fun i hi ↦ ?_
      have hti : t.val i ∈ (if _hi : i ∈ J then u i else Set.univ) := (ht i).2
      split_ifs at hti with hmem
      · exact hti
      · exact absurd (Finset.mem_coe.mp hi) hmem
    choose I hIo hpI hIord hIsub using hintervals
    let U : W → Fin (r + 1) → Set (ℝ × Y) := fun p i ↦ I p i ×ˢ Set.univ
    have hUo : ∀ p i, IsOpen (U p i) := fun p i ↦ (hIo p i).prod isOpen_univ
    have hUdisj : ∀ p, Pairwise (Function.onFun Disjoint (U p)) := fun p i₁ i₂ hne ↦
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.val.1 hne)
          (hIord p i₁ hz₁.1) (hIord p i₂ hz₂.1)
    let projY : ∀ p : W, (∀ i : Fin (r + 1), Sym (U p i) (m.val i)) →
        (∀ i : Fin (r + 1), Sym Y (m.val i)) :=
      fun p u i ↦ Sym.map (fun z : U p i ↦ z.val.2) (u i)
    have hprojY_cont : ∀ p : W, Continuous (projY p) := fun p ↦
      continuous_pi fun i ↦ (Sym.continuous_map (by fun_prop)).comp (continuous_apply i)
    let V : W → Set (Sym (ℝ × Y) j) := fun p ↦
      Sym.sumSubtype (U p) m.val m.sum_eq '' (projY p ⁻¹' Wq p)
    have hVo : ∀ p : W, IsOpen (V p) := fun p ↦
      (Sym.isOpenEmbedding_sumSubtype (hUo p) (hUdisj p) m.sum_eq).isOpenMap _
        ((hWqo p).preimage (hprojY_cont p))
    refine ⟨⋃ p : W, V p, isOpen_iUnion hVo, ?_⟩
    ext q
    simp only [mem_preimage, mem_iUnion, V]
    refine ⟨?_, fun hqW ↦ ?_⟩
    · rintro ⟨p, u, huWq, hEq⟩
      have hq_mem_U : ∀ i : Fin (r + 1), q.1.val i ∈ I p i := by
        have hmem_range :
            symCompStratumMap Y m q ∈ Set.range (Sym.sumSubtype (U p) m.val m.sum_eq) :=
          ⟨u, hEq⟩
        rw [Sym.mem_range_sumSubtype (hUdisj p)] at hmem_range
        have hsub_union : ∀ i : Fin (r + 1), ∃ k : Fin (r + 1), q.1.val i ∈ I p k := by
          intro i
          have hpos_i : 0 < (q.2 i : Multiset Y).card := by
            change 0 < (q.2 i).val.card
            rw [(q.2 i).property]
            exact m.pos i
          obtain ⟨y₀, hy₀⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_i
          have hmem_w : (q.1.val i, y₀) ∈ (symCompStratumMap Y m q : Sym (ℝ × Y) j) := by
            rw [← Sym.mem_coe, symCompStratumMap, Sym.coe_sumSubtype, Multiset.mem_sum]
            refine ⟨i, Finset.mem_univ i, ?_⟩
            simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
            rw [Multiset.mem_map]
            exact ⟨y₀, hy₀, rfl⟩
          obtain ⟨k, hk⟩ := hmem_range.1 (q.1.val i, y₀) hmem_w
          exact ⟨k, hk.1⟩
        choose idx hidx using hsub_union
        have hidx_surj : Function.Surjective idx := by
          intro l
          have hcnt_pos : 0 < Multiset.card (Multiset.filter (· ∈ U p l)
              ((symCompStratumMap Y m q : Sym (ℝ × Y) j) : Multiset (ℝ × Y))) := by
            rw [hmem_range.2 l]
            exact m.pos l
          obtain ⟨z, hz_filt⟩ := Multiset.card_pos_iff_exists_mem.mp hcnt_pos
          obtain ⟨hzw, hzUl⟩ := Multiset.mem_filter.mp hz_filt
          rw [symCompStratumMap, Sym.coe_sumSubtype, Multiset.mem_sum] at hzw
          obtain ⟨k, _, hzk⟩ := hzw
          simp only [Sym.coe_map, Multiset.map_map, Function.comp_def] at hzk
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hzk
          have hzIl : q.1.val k ∈ I p l := hzUl.1
          refine ⟨k, ?_⟩
          by_contra hne
          exact Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.val.1 hne)
            (hIord p (idx k) (hidx k)) (hIord p l hzIl)
        have hidx_inj : Function.Injective idx := Finite.injective_iff_surjective.mpr hidx_surj
        have hidx_mono : StrictMono idx := by
          intro a b hab
          by_contra hnot
          have hle : idx b ≤ idx a := Nat.le_of_not_lt hnot
          have hlt : idx b < idx a := lt_of_le_of_ne hle (hidx_inj.ne hab.ne')
          have hlt_q' := orderedIntervals_lt_of_lt p.val.1 hlt
            (hIord p (idx b) (hidx b)) (hIord p (idx a) (hidx a))
          have hlt_q := q.1.property hab
          linarith
        have hidx_id : ∀ i : Fin (r + 1), idx i = i := fun i ↦
          le_antisymm (not_lt.mp fun hlt ↦ by
            have _hi_le : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
            have hstep : ∀ k : ℕ, (hk : i.val + k ≤ r) →
                i.val + k + 1 ≤ (idx ⟨i.val + k, Nat.lt_succ_of_le hk⟩).val := by
              intro k hk
              induction k with
              | zero => exact hlt
              | succ k ih =>
                have ih' := ih (Nat.le_of_succ_le hk)
                have hlt' := @hidx_mono
                  ⟨i.val + k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
                  ⟨i.val + (k + 1), Nat.lt_succ_of_le hk⟩
                  (Fin.mk_lt_mk.mpr (by omega))
                change (idx ⟨i.val + k, _⟩).val < (idx ⟨i.val + (k + 1), _⟩).val at hlt'
                omega
            have htop := hstep (r - i.val) (by omega)
            have _hlast := (idx ⟨i.val + (r - i.val), Nat.lt_succ_of_le (by omega)⟩).isLt
            omega) (hidx_mono.id_le i)
        intro i
        have hxi := hidx i
        rwa [hidx_id i] at hxi
      have hq2_eq : q.2 = projY p u := by
        funext i
        have hfilt_eq := congrArg (fun w : Sym (ℝ × Y) j ↦
          (Multiset.filter (· ∈ U p i) (w : Multiset (ℝ × Y))).map Prod.snd) hEq
        have hlhs : (Multiset.filter (· ∈ U p i)
            ((symCompStratumMap Y m q : Sym (ℝ × Y) j) : Multiset (ℝ × Y))).map Prod.snd =
            (q.2 i : Multiset Y) := by
          rw [symCompStratumMap, Sym.coe_sumSubtype, multiset_filter_finset_sum]
          rw [Finset.sum_eq_single i]
          · simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
            rw [Multiset.filter_eq_self.mpr fun z hz ↦ by
              obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hq_mem_U i, True.intro⟩,
              Multiset.map_map]
            simp
          · intro k _ hki
            simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
            rw [Multiset.filter_eq_nil.mpr fun z hz ↦ by
              obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz
              intro hmem
              exact Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.val.1 hki)
                (hIord p k (hq_mem_U k)) (hIord p i hmem.1)]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        have hrhs : (Multiset.filter (· ∈ U p i)
            ((Sym.sumSubtype (U p) m.val m.sum_eq u : Sym (ℝ × Y) j) : Multiset (ℝ × Y))).map
              Prod.snd = (projY p u i : Multiset Y) := by
          simp only [Sym.coe_sumSubtype, multiset_filter_finset_sum]
          rw [Finset.sum_eq_single i]
          · rw [Multiset.filter_eq_self.mpr fun z hz ↦ by
              obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz; exact x.property]
            simp [projY, Sym.coe_map, Multiset.map_map]
          · intro k _ hki
            rw [Multiset.filter_eq_nil.mpr fun z hz ↦ by
              obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz
              intro hmem
              exact Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.val.1 hki)
                (hIord p k x.property.1) (hIord p i hmem.1)]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [hlhs, hrhs] at hfilt_eq
        exact (Sym.coe_injective hfilt_eq).symm
      exact hsubW p ⟨hIsub p hq_mem_U, hq2_eq ▸ huWq⟩
    · let p : W := ⟨q, hqW⟩
      let u₀ : ∀ i : Fin (r + 1), Sym (U p i) (m.val i) := fun i ↦
        Sym.map (fun y : Y ↦ (⟨(q.1.val i, y), hpI p i, True.intro⟩ : U p i)) (q.2 i)
      refine ⟨p, u₀, ?_, ?_⟩
      · have hproj : projY p u₀ = q.2 := by
          ext i
          simp [projY, u₀, Sym.map_map]
        rw [mem_preimage, hproj]
        exact (hpW p).2
      · ext1
        simp [symCompStratumMap, u₀]
  exact ((Topology.IsEmbedding.mk hind (symCompStratumMap_injective Y m)).toHomeomorph)

private lemma isOpen_range_symCompStratumMap_sdiff (Y : Type*) [TopologicalSpace Y] {j r : ℕ}
    (m : SymComp j (r + 1)) :
    IsOpen {w : ↥(fstCardFilter Y j (r + 1) \ fstCardFilter Y j r) |
      w.val ∈ Set.range (symCompStratumMap Y m)} := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro ⟨w, hw_sdiff⟩ ⟨p, rfl⟩
  let I : Fin (r + 1) → Set ℝ := orderedIntervals p.1
  let U : Fin (r + 1) → Set (ℝ × Y) := fun i ↦ I i ×ˢ Set.univ
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ (isOpen_orderedIntervals p.1 i).prod isOpen_univ
  have hUdisj : Pairwise (Function.onFun Disjoint U) := fun i₁ i₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.1 hne) hz₁.1 hz₂.1
  let O : Set (Sym (ℝ × Y) j) := Set.range (Sym.sumSubtype U m.val m.sum_eq)
  have hOo : IsOpen O := (Sym.isOpenEmbedding_sumSubtype hUo hUdisj m.sum_eq).isOpen_range
  have hwO : symCompStratumMap Y m p ∈ O := by
    rw [Sym.mem_range_sumSubtype hUdisj]
    refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
    · rw [← Sym.mem_coe, symCompStratumMap, Sym.coe_sumSubtype, Multiset.mem_sum] at hz
      obtain ⟨i, _, hzi⟩ := hz
      simp only [Sym.coe_map, Multiset.map_map, Function.comp_def] at hzi
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hzi
      exact ⟨i, ⟨mem_orderedIntervals p.1 i, Set.mem_univ y⟩⟩
    · rw [symCompStratumMap, Sym.coe_sumSubtype, multiset_filter_finset_sum]
      rw [Finset.sum_eq_single i]
      · simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        rw [Multiset.filter_eq_self.mpr fun z hz ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz
          exact ⟨mem_orderedIntervals p.1 i, Set.mem_univ y⟩,
          Multiset.card_map, Sym.card_coe]
      · intro k _ hki
        simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        rw [Multiset.filter_eq_nil.mpr fun z hz ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz
          intro hmem
          exact Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.1 hki)
            (mem_orderedIntervals p.1 k) hmem.1]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
  refine Filter.mem_of_superset (isOpen_induced hOo |>.mem_nhds hwO) ?_
  rintro ⟨w', hw'_sdiff⟩ hw'O
  obtain ⟨m', hw'm', _⟩ := exists_unique_symCompStratumMap Y hw'_sdiff
  have hm'_eq : m' = m := by
    obtain ⟨p', rfl⟩ := hw'm'
    change symCompStratumMap Y m' p' ∈ O at hw'O
    rw [Sym.mem_range_sumSubtype hUdisj] at hw'O
    apply SymComp.ext
    ext i
    have hmem_pi : ∀ k : Fin (r + 1), ∃ l : Fin (r + 1), p'.1.val k ∈ I l := by
      intro k
      have hpos_k : 0 < (p'.2 k : Multiset Y).card := by
        change 0 < (p'.2 k).val.card
        rw [(p'.2 k).property]
        exact m'.pos k
      obtain ⟨y₀, hy₀⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_k
      have hmem_w' : (p'.1.val k, y₀) ∈ (symCompStratumMap Y m' p' : Sym (ℝ × Y) j) := by
        rw [← Sym.mem_coe, symCompStratumMap, Sym.coe_sumSubtype, Multiset.mem_sum]
        refine ⟨k, Finset.mem_univ k, ?_⟩
        simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        rw [Multiset.mem_map]
        exact ⟨y₀, hy₀, rfl⟩
      obtain ⟨l, hl⟩ := hw'O.1 (p'.1.val k, y₀) hmem_w'
      exact ⟨l, hl.1⟩
    choose idx hidx using hmem_pi
    have hidx_surj : Function.Surjective idx := by
      intro l
      have hcnt_pos : 0 < Multiset.card (Multiset.filter (· ∈ U l)
          ((symCompStratumMap Y m' p' : Sym (ℝ × Y) j) : Multiset (ℝ × Y))) := by
        rw [hw'O.2 l]
        exact m.pos l
      obtain ⟨z, hz_filt⟩ := Multiset.card_pos_iff_exists_mem.mp hcnt_pos
      obtain ⟨hzw', hzUl⟩ := Multiset.mem_filter.mp hz_filt
      rw [symCompStratumMap, Sym.coe_sumSubtype, Multiset.mem_sum] at hzw'
      obtain ⟨k, _, hzk⟩ := hzw'
      simp only [Sym.coe_map, Multiset.map_map, Function.comp_def] at hzk
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hzk
      have hzIl : p'.1.val k ∈ I l := hzUl.1
      refine ⟨k, ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.1 hne) (hidx k) hzIl
    have hidx_inj : Function.Injective idx := Finite.injective_iff_surjective.mpr hidx_surj
    have hidx_mono : StrictMono idx := by
      intro a b hab
      by_contra hnot
      have hle : idx b ≤ idx a := Nat.le_of_not_lt hnot
      have hlt : idx b < idx a := lt_of_le_of_ne hle (hidx_inj.ne hab.ne')
      have hlt_x := orderedIntervals_lt_of_lt p.1 hlt (hidx b) (hidx a)
      have hlt_p := p'.1.property hab
      linarith
    have hidx_id : ∀ k : Fin (r + 1), idx k = k := fun k ↦
      le_antisymm (not_lt.mp fun hlt ↦ by
        have _hk_le : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
        have hstep : ∀ s : ℕ, (hs : k.val + s ≤ r) →
            k.val + s + 1 ≤ (idx ⟨k.val + s, Nat.lt_succ_of_le hs⟩).val := by
          intro s hs
          induction s with
          | zero => exact hlt
          | succ s ih =>
            have ih' := ih (Nat.le_of_succ_le hs)
            have hlt' := @hidx_mono
              ⟨k.val + s, Nat.lt_succ_of_le (Nat.le_of_succ_le hs)⟩
              ⟨k.val + (s + 1), Nat.lt_succ_of_le hs⟩
              (Fin.mk_lt_mk.mpr (by omega))
            change (idx ⟨k.val + s, _⟩).val < (idx ⟨k.val + (s + 1), _⟩).val at hlt'
            omega
        have htop := hstep (r - k.val) (by omega)
        have _hlast := (idx ⟨k.val + (r - k.val), Nat.lt_succ_of_le (by omega)⟩).isLt
        omega) (hidx_mono.id_le k)
    have hfilt_eq : Multiset.filter (· ∈ U i)
        ((symCompStratumMap Y m' p' : Sym (ℝ × Y) j) : Multiset (ℝ × Y)) =
        (p'.2 i : Multiset Y).map fun y : Y ↦ (p'.1.val i, y) := by
      rw [symCompStratumMap, Sym.coe_sumSubtype, multiset_filter_finset_sum]
      rw [Finset.sum_eq_single i]
      · simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        have hxi := hidx i
        rw [hidx_id i] at hxi
        refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz
        exact ⟨hxi, Set.mem_univ y⟩
      · intro k _ hki
        simp only [Sym.coe_map, Multiset.map_map, Function.comp_def]
        have hxk := hidx k
        rw [hidx_id k] at hxk
        refine Multiset.filter_eq_nil.mpr fun z hz ↦ ?_
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hz
        intro hmem
        exact Set.disjoint_left.mp (orderedIntervals_pairwise_disjoint p.1 hki) hxk hmem.1
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hcard_i := hw'O.2 i
    rw [hfilt_eq, Multiset.card_map, Sym.card_coe] at hcard_i
    exact hcard_i
  exact hm'_eq ▸ hw'm'

private def sigmaFinsetInsertHomeomorph {ι : Type*} [DecidableEq ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (Σ i : (insert a s : Finset ι), X i.val) ≃ₜ X a ⊕ (Σ i : s, X i.val) where
  toFun p := if hpa : p.1.val = a then Sum.inl (hpa ▸ p.2)
    else Sum.inr ⟨⟨p.1.val, (Finset.mem_insert.mp p.1.property).resolve_left hpa⟩, p.2⟩
  invFun q := Sum.elim (fun x ↦ ⟨⟨a, Finset.mem_insert_self a s⟩, x⟩)
    (fun p ↦ ⟨⟨p.1.val, Finset.mem_insert_of_mem p.1.property⟩, p.2⟩) q
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, x⟩
    dsimp only
    split_ifs with hia
    · subst hia; rfl
    · rfl
  right_inv q := by
    rcases q with x | ⟨⟨i, hi⟩, x⟩
    · simp
    · have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      dsimp only
      split_ifs with hia'
      · exact absurd hia' hia
      · rfl
  continuous_toFun := by
    refine continuous_sigma_iff.mpr fun ⟨i, hi⟩ ↦ ?_
    by_cases hia : i = a
    · subst hia
      have hfun : (fun x : X i ↦
          if hpa : i = i then Sum.inl (hpa ▸ x)
          else Sum.inr (⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hpa⟩, x⟩ :
            Σ j : s, X j.val)) = Sum.inl := funext fun x ↦ by simp
      rw [hfun]; exact continuous_inl
    · have hfun : (fun x : X i ↦
          if hpa : i = a then Sum.inl (hpa ▸ x)
          else Sum.inr (⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hpa⟩, x⟩ :
            Σ j : s, X j.val)) =
          fun x ↦ Sum.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩, x⟩ :=
        funext fun x ↦ by split_ifs; rfl
      rw [hfun]
      exact continuous_inr.comp
        (continuous_sigmaMk (i := (⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩ : s)))
  continuous_invFun := by
    refine Continuous.sumElim ?_ ?_
    · exact @continuous_sigmaMk _ (fun j : (insert a s : Finset ι) ↦ X j.val) _
        ⟨a, Finset.mem_insert_self a s⟩
    · refine continuous_sigma_iff.mpr fun (i : s) ↦ ?_
      exact @continuous_sigmaMk _ (fun j : (insert a s : Finset ι) ↦ X j.val) _
        ⟨i.val, Finset.mem_insert_of_mem i.property⟩

private theorem compactSupportEulerChar_sigma {ι : Type} [Fintype ι]
    (X : ι → Type) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    (hX : ∀ i, IsCohomologicallyTame (X i)) :
    compactSupportEulerChar (Σ i : ι, X i) = ∑ i : ι, compactSupportEulerChar (X i) := by
  classical
  have htame : ∀ s : Finset ι, IsCohomologicallyTame (Σ i : s, X i.val) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : IsEmpty (Σ i : (∅ : Finset ι), X i.val) :=
          ⟨fun p ↦ Finset.notMem_empty p.1.val p.1.property⟩
      exact isCohomologicallyTame_of_isEmpty _
    | insert a s ha ih =>
      exact (Homeomorph.isCohomologicallyTame_iff (sigmaFinsetInsertHomeomorph X ha)).mpr
        ((hX a).sum ih)
  suffices h : ∀ (s : Finset ι),
      compactSupportEulerChar (Σ i : s, X i.val) = ∑ i ∈ s, compactSupportEulerChar (X i) by
    let e : (Σ i : ι, X i) ≃ₜ (Σ i : (Finset.univ : Finset ι), X i.val) :=
      { toFun p := ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩
        invFun p := ⟨p.1.val, p.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by
          refine continuous_sigma_iff.mpr fun (i : ι) ↦ ?_
          exact @continuous_sigmaMk _ (fun j : (Finset.univ : Finset ι) ↦ X j.val) _
            ⟨i, Finset.mem_univ i⟩
        continuous_invFun := continuous_sigma_iff.mpr fun i ↦ continuous_sigmaMk }
    rw [Homeomorph.compactSupportEulerChar_eq e, h Finset.univ]
  intro s
  induction s using Finset.induction with
  | empty =>
    have : IsEmpty (Σ i : (∅ : Finset ι), X i.val) :=
        ⟨fun p ↦ Finset.notMem_empty p.1.val p.1.property⟩
    rw [compactSupportEulerChar_of_isEmpty, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Homeomorph.compactSupportEulerChar_eq (sigmaFinsetInsertHomeomorph X ha),
      compactSupportEulerChar_sum (hX a) (htame s), Finset.sum_insert ha, ih]

private def piFinsetInsertHomeomorph {ι : Type*} [DecidableEq ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : (insert a s : Finset ι), X i.val) ≃ₜ X a × (∀ i : s, X i.val) where
  toFun f := ⟨f ⟨a, Finset.mem_insert_self a s⟩, fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem
      i.property⟩⟩
  invFun p i := if hia : i.val = a then cast (congrArg X hia.symm) p.1
    else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hia⟩
  left_inv f := funext fun ⟨i, hi⟩ ↦ by
    dsimp only; split_ifs with hia
    · subst hia; rfl
    · rfl
  right_inv p := Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    dsimp only
    split_ifs with hia'
    · exact absurd hia' hia
    · rfl)
  continuous_toFun := (continuous_apply _).prodMk (continuous_pi fun i ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun ⟨i, hi⟩ ↦ by
    by_cases hia : i = a
    · subst hia
      have hfun : (fun p : X i × (∀ j : s, X j.val) ↦
          if hia : i = i then cast (congrArg X hia.symm) p.1
          else p.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩) = Prod.fst :=
        funext fun p ↦ by simp
      rw [hfun]; exact continuous_fst
    · have hfun : (fun p : X a × (∀ j : s, X j.val) ↦
          if hia : i = a then cast (congrArg X hia.symm) p.1
          else p.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩) =
          fun p ↦ p.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩ :=
        funext fun p ↦ by split_ifs; rfl
      rw [hfun]; exact (continuous_apply _).comp continuous_snd

private def emptyFinsetPiHomeomorph {α : Type*} (X : α → Type*) [∀ i, TopologicalSpace (X i)] :
    (Fin 0 → ℝ) ≃ₜ (∀ i : (∅ : Finset α), X i.val) where
  toFun _ i := False.elim (Finset.notMem_empty i.val i.property)
  invFun _ := Fin.elim0
  left_inv _ := funext fun j ↦ Fin.elim0 j
  right_inv _ := funext fun i ↦ False.elim (Finset.notMem_empty i.val i.property)
  continuous_toFun := continuous_pi fun i ↦ False.elim (Finset.notMem_empty i.val i.property)
  continuous_invFun := continuous_pi fun j ↦ Fin.elim0 j

/-- Finite products of symmetric powers of a locally closed semialgebraic space are locally
closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_pi_sym
    {Y : Type} [TopologicalSpace Y] (hY : IsLocallyClosedSemialgebraic Y)
    {k : ℕ} (m : Fin k → ℕ) :
    IsLocallyClosedSemialgebraic (∀ i : Fin k, Sym Y (m i)) := by
  classical
  have hfin : ∀ s : Finset (Fin k), IsLocallyClosedSemialgebraic (∀ i : s, Sym Y (m i.val)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact (isLocallyClosedSemialgebraic_pi_real 0).of_homeomorph
        (emptyFinsetPiHomeomorph fun i ↦ Sym Y (m i))
    | insert a s ha ih =>
      exact ((hY.sym (m a)).prod ih).of_homeomorph
        (piFinsetInsertHomeomorph (fun i ↦ Sym Y (m i)) ha).symm
  exact (hfin Finset.univ).of_homeomorph
    (Homeomorph.piCongrLeft (Y := fun i : Fin k ↦ Sym Y (m i))
      (Equiv.subtypeUnivEquiv Finset.mem_univ))

/-- Compactly supported Euler characteristic of a finite product of symmetric powers. -/
theorem compactSupportEulerChar_pi_sym
    {Y : Type} [TopologicalSpace Y] (hY : IsLocallyClosedSemialgebraic Y)
    {k : ℕ} (m : Fin k → ℕ) :
    compactSupportEulerChar (∀ i : Fin k, Sym Y (m i)) =
      ∏ i : Fin k, compactSupportEulerChar (Sym Y (m i)) := by
  classical
  have hfin_loc : ∀ s : Finset (Fin k), IsLocallyClosedSemialgebraic (∀ i : s, Sym Y
      (m i.val)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact (isLocallyClosedSemialgebraic_pi_real 0).of_homeomorph
        (emptyFinsetPiHomeomorph fun i ↦ Sym Y (m i))
    | insert a s ha ih =>
      exact ((hY.sym (m a)).prod ih).of_homeomorph
        (piFinsetInsertHomeomorph (fun i ↦ Sym Y (m i)) ha).symm
  have hfin : ∀ s : Finset (Fin k),
      compactSupportEulerChar (∀ i : s, Sym Y (m i.val)) =
        ∏ i ∈ s, compactSupportEulerChar (Sym Y (m i)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Homeomorph.compactSupportEulerChar_eq (emptyFinsetPiHomeomorph fun i ↦ Sym Y (m i)).symm,
        compactSupportEulerChar_pi_real, pow_zero, Finset.prod_empty]
    | insert a s ha ih =>
      rw [Homeomorph.compactSupportEulerChar_eq (piFinsetInsertHomeomorph (fun i ↦ Sym Y (m i)) ha),
        (hY.sym (m a)).compactSupportEulerChar_prod (hfin_loc s), Finset.prod_insert ha, ih]
  rw [Homeomorph.compactSupportEulerChar_eq
    (Homeomorph.piCongrLeft (Y := fun i : Fin k ↦ Sym Y (m i))
      (Equiv.subtypeUnivEquiv Finset.mem_univ)).symm]
  change compactSupportEulerChar (∀ i : (Finset.univ : Finset (Fin k)), Sym Y (m i.val)) = _
  exact hfin Finset.univ

/-- Compactly supported Euler characteristic of the stratum
`fstCardFilter Y j (r + 1) \ fstCardFilter Y j r` in `Sym (ℝ × Y) j`. -/
theorem compactSupportEulerChar_sdiff_fstCardFilter
    {Y : Type} [TopologicalSpace Y] (hY : IsLocallyClosedSemialgebraic Y) (j r : ℕ) :
    compactSupportEulerChar ↥(fstCardFilter Y j (r + 1) \ fstCardFilter Y j r) =
      (-1 : ℤ) ^ (r + 1) *
        ∑ m : SymComp j (r + 1), ∏ i : Fin (r + 1), compactSupportEulerChar (Sym Y (m.val i)) := by
  classical
  let D := ↥(fstCardFilter Y j (r + 1) \ fstCardFilter Y j r)
  let chooseM : D → SymComp j (r + 1) :=
    fun w ↦ (exists_unique_symCompStratumMap Y w.property).choose
  let chooseMem : ∀ w : D, w.val ∈ Set.range (symCompStratumMap Y (chooseM w)) :=
    fun w ↦ (exists_unique_symCompStratumMap Y w.property).choose_spec.1
  let chooseUniq : ∀ (w : D) (m : SymComp j (r + 1)),
      w.val ∈ Set.range (symCompStratumMap Y m) → m = chooseM w :=
    fun w m hm ↦ (exists_unique_symCompStratumMap Y w.property).choose_spec.2 m hm
  have hval_eq : ∀ (k₁ k₂ : SymComp j (r + 1)), k₁ = k₂ →
      ∀ (x₁ : ↥(Set.range (symCompStratumMap Y k₁)))
        (x₂ : ↥(Set.range (symCompStratumMap Y k₂))),
        x₁.val = x₂.val → (⟨k₁, x₁⟩ : Σ k, ↥(Set.range (symCompStratumMap Y k))) = ⟨k₂, x₂⟩ := by
    rintro k₁ _ rfl x₁ x₂ hx
    exact congrArg (Sigma.mk k₁) (Subtype.ext hx)
  let eSigma : D ≃ₜ Σ m : SymComp j (r + 1), ↥(Set.range (symCompStratumMap Y m)) :=
    { toFun w := ⟨chooseM w, ⟨w.val, chooseMem w⟩⟩
      invFun p := ⟨p.2.val, by
        obtain ⟨q, hq⟩ := p.2.property
        rw [← hq]
        exact symCompStratumMap_mem_sdiff Y p.1 q⟩
      left_inv w := Subtype.ext rfl
      right_inv p := by
        rcases p with ⟨m, ⟨w, hw⟩⟩
        let wD : D := ⟨w, by obtain ⟨q, rfl⟩ := hw; exact symCompStratumMap_mem_sdiff Y m q⟩
        exact hval_eq _ _ (chooseUniq wD m hw).symm _ _ rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro w
        let m := chooseM w
        let O_m : Set D := {x : D | x.val ∈ Set.range (symCompStratumMap Y m)}
        have hOo : IsOpen O_m := isOpen_range_symCompStratumMap_sdiff Y m
        have hwO : w ∈ O_m := chooseMem w
        let g : O_m → Σ k : SymComp j (r + 1), ↥(Set.range (symCompStratumMap Y k)) :=
          fun x ↦ ⟨m, ⟨x.val.val, x.property⟩⟩
        have hg_cont : Continuous g :=
          continuous_sigmaMk.comp
            ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
        have hagree : ∀ (x : D) (hx : x ∈ O_m),
            (⟨chooseM x, ⟨x.val, chooseMem x⟩⟩ :
              Σ k : SymComp j (r + 1), ↥(Set.range (symCompStratumMap Y k))) =
              ⟨m, ⟨x.val, hx⟩⟩ := fun x hx ↦ hval_eq _ _ (chooseUniq x m hx).symm _ _ rfl
        have hopen_emb : Topology.IsOpenEmbedding (Subtype.val : O_m → D) :=
          hOo.isOpenEmbedding_subtypeVal
        have hcat : ContinuousAt
            ((fun z : D ↦ (⟨chooseM z, ⟨z.val, chooseMem z⟩⟩ :
              Σ k : SymComp j (r + 1), ↥(Set.range (symCompStratumMap Y k)))) ∘
              (Subtype.val : O_m → D)) ⟨w, hwO⟩ :=
          hg_cont.continuousAt.congr (Filter.Eventually.of_forall fun x ↦
              (hagree x.val x.property).symm)
        exact hopen_emb.continuousAt_iff.mp hcat
      continuous_invFun := continuous_sigma_iff.mpr fun m ↦
        Continuous.subtype_mk continuous_subtypeVal _ }
  have heStratum : ∀ m : SymComp j (r + 1),
      ↥(Set.range (symCompStratumMap Y m)) ≃ₜ
        (Fin (r + 1) → ℝ) × (∀ i : Fin (r + 1), Sym Y (m.val i)) := fun m ↦
    (symCompStratumHomeomorph Y m).symm.trans
      ((strictMonoFinHomeomorph r).prodCongr (Homeomorph.refl _))
  have hstratum_loc : ∀ m : SymComp j (r + 1),
      IsLocallyClosedSemialgebraic ↥(Set.range (symCompStratumMap Y m)) := fun m ↦
    ((isLocallyClosedSemialgebraic_pi_real (r + 1)).prod
      (isLocallyClosedSemialgebraic_pi_sym hY m.val)).of_homeomorph (heStratum m).symm
  have : ∀ m : SymComp j (r + 1), T2Space ↥(Set.range (symCompStratumMap Y m)) :=
    fun m ↦ (hstratum_loc m).t2Space
  rw [Homeomorph.compactSupportEulerChar_eq eSigma,
    compactSupportEulerChar_sigma _ fun m ↦ (hstratum_loc m).isCohomologicallyTame,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Homeomorph.compactSupportEulerChar_eq (heStratum m),
    (isLocallyClosedSemialgebraic_pi_real (r + 1)).compactSupportEulerChar_prod
      (isLocallyClosedSemialgebraic_pi_sym hY m.val),
    compactSupportEulerChar_pi_real, compactSupportEulerChar_pi_sym hY m.val]

end TopCat

end PaperLib
