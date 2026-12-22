module

public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Hausdorff
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.OpenDeterminacy
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.List

import PaperLib.SetTheory.Descriptive.SuslinBaire
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.SetTheory.Descriptive.EZero
import TauCeti.SetTheory.Descriptive.GSGraph

/-!
# Banach–Mazur Star Games, the Property of Baire, and Coordinate-Flip Obstructions
Infinite concatenation of nonempty words, the Banach–Mazur star game `G**(A, B)` as a Gale–Stewart
game over `NonemptyWord A`, the Banach–Mazur characterizations of meagerness and comeager cylinders,
the Mycielski–Świerczkowski criterion deducing the property of Baire from localized Banach–Mazur
determinacy, and Miller's `G₀` coordinate-flip obstruction on Cantor space `ℕ → Bool`.

## Main declarations
- `Descriptive.NonemptyWord`, `Descriptive.concatOffset`, `Descriptive.concatBlockIndex`,
  `Descriptive.concatPlay`, `Descriptive.continuous_concatPlay`,
  `Descriptive.concatPlay_surjective`, `Descriptive.banachMazurPayoff`, `Descriptive.shiftSet`.
- `Descriptive.exists_isWinningTwo_banachMazurPayoff_iff_isMeagre`,
  `Descriptive.exists_isWinningOne_banachMazurPayoff_iff`.
- `Descriptive.baireMeasurableSet_of_forall_isDetermined_banachMazur`,
  `IsOpen.isDetermined_banachMazurPayoff_shiftSet`,
  `IsClosed.isDetermined_banachMazurPayoff_shiftSet`,
  `Descriptive.not_baireMeasurableSet_of_forall_mem_flipAt_iff_not`,
  `Descriptive.exists_not_isDetermined_banachMazurPayoff_of_forall_mem_flipAt_iff_not`,
  `Descriptive.exists_forall_mem_flipAt_iff_not`.
-/

@[expose] public section

open Filter Function PiNat Set TopologicalSpace Topology

namespace Descriptive

section WordConcatenation

variable {A : Type*}

/-- The alphabet `A⁺` of nonempty finite words over `A`. -/
abbrev NonemptyWord (A : Type*) : Type _ := {w : List A // w ≠ []}

/-- Over a nonempty alphabet `A`, `NonemptyWord A` is nonempty. -/
instance instNonemptyNonemptyWord [Nonempty A] : Nonempty (NonemptyWord A) :=
  let ⟨a⟩ := ‹Nonempty A›; ⟨⟨[a], by simp⟩⟩

lemma length_pos_nonemptyWord (w : NonemptyWord A) : 0 < w.val.length :=
  List.length_pos_iff.mpr w.property

/-- Cumulative word-length offsets `L_m(ws)` of an infinite sequence of nonempty words `ws`. -/
def concatOffset (ws : ℕ → NonemptyWord A) : ℕ → ℕ
  | 0 => 0
  | m + 1 => concatOffset ws m + (ws m).val.length

@[simp, grind =] lemma concatOffset_zero (ws : ℕ → NonemptyWord A) : concatOffset ws 0 = 0 := rfl

@[simp, grind =] lemma concatOffset_succ (ws : ℕ → NonemptyWord A) (m : ℕ) :
    concatOffset ws (m + 1) = concatOffset ws m + (ws m).val.length := rfl

/-- `m ↦ concatOffset ws m` is strictly increasing because every word in `ws` is nonempty. -/
theorem strictMono_concatOffset (ws : ℕ → NonemptyWord A) : StrictMono (concatOffset ws) :=
  strictMono_nat_of_lt_succ fun m ↦ Nat.lt_add_of_pos_right (length_pos_nonemptyWord (ws m))

/-- Lower bound `m ≤ concatOffset ws m` for every `m : ℕ`. -/
theorem self_le_concatOffset (ws : ℕ → NonemptyWord A) (m : ℕ) : m ≤ concatOffset ws m :=
  (strictMono_concatOffset ws).id_le m

lemma exists_concatOffset_gt (ws : ℕ → NonemptyWord A) (k : ℕ) :
    ∃ n : ℕ, k < concatOffset ws n :=
  ⟨k + 1, (Nat.lt_succ_self k).trans_le (self_le_concatOffset ws (k + 1))⟩

/-- The unique block index `m` satisfying `concatOffset ws m ≤ k < concatOffset ws (m + 1)`. -/
def concatBlockIndex (ws : ℕ → NonemptyWord A) (k : ℕ) : ℕ :=
  Nat.find (exists_concatOffset_gt ws k) - 1

private lemma find_exists_concatOffset_gt_pos (ws : ℕ → NonemptyWord A) (k : ℕ) :
    0 < Nat.find (exists_concatOffset_gt ws k) := by
  by_contra h0
  have hk := Nat.find_spec (exists_concatOffset_gt ws k)
  rw [Nat.eq_zero_of_not_pos h0, concatOffset_zero] at hk
  exact Nat.not_lt_zero k hk

lemma concatOffset_concatBlockIndex_le (ws : ℕ → NonemptyWord A) (k : ℕ) :
    concatOffset ws (concatBlockIndex ws k) ≤ k :=
  not_lt.mp (Nat.find_min (exists_concatOffset_gt ws k)
    (Nat.sub_lt (find_exists_concatOffset_gt_pos ws k) Nat.one_pos))

lemma lt_concatOffset_concatBlockIndex_succ (ws : ℕ → NonemptyWord A) (k : ℕ) :
    k < concatOffset ws (concatBlockIndex ws k + 1) := by
  change k < concatOffset ws (Nat.find (exists_concatOffset_gt ws k) - 1 + 1)
  rw [Nat.sub_add_cancel (find_exists_concatOffset_gt_pos ws k)]
  exact Nat.find_spec (exists_concatOffset_gt ws k)

/-- Each coordinate `k : ℕ` belongs to a unique cumulative-length interval
`[concatOffset ws m, concatOffset ws (m + 1))`. -/
theorem existsUnique_mem_concatOffset_interval (ws : ℕ → NonemptyWord A) (k : ℕ) :
    ∃! m : ℕ, concatOffset ws m ≤ k ∧ k < concatOffset ws (m + 1) := by
  refine ⟨concatBlockIndex ws k,
    ⟨concatOffset_concatBlockIndex_le ws k, lt_concatOffset_concatBlockIndex_succ ws k⟩, ?_⟩
  rintro m ⟨h1, h2⟩
  rcases lt_trichotomy m (concatBlockIndex ws k) with hlt | rfl | hgt
  · exact False.elim (not_le_of_gt h2 (((strictMono_concatOffset ws).monotone
      (Nat.succ_le_of_lt hlt)).trans (concatOffset_concatBlockIndex_le ws k)))
  · rfl
  · exact False.elim (not_le_of_gt (lt_concatOffset_concatBlockIndex_succ ws k)
      (((strictMono_concatOffset ws).monotone (Nat.succ_le_of_lt hgt)).trans h1))

lemma concatBlockIndex_eq_iff {ws : ℕ → NonemptyWord A} {k m : ℕ} :
    concatBlockIndex ws k = m ↔ concatOffset ws m ≤ k ∧ k < concatOffset ws (m + 1) :=
  ⟨fun h ↦ h ▸ ⟨concatOffset_concatBlockIndex_le ws k, lt_concatOffset_concatBlockIndex_succ ws k⟩,
    fun hm ↦ ((existsUnique_mem_concatOffset_interval ws k).unique hm
      ⟨concatOffset_concatBlockIndex_le ws k, lt_concatOffset_concatBlockIndex_succ ws k⟩).symm⟩

lemma sub_concatOffset_lt_length (ws : ℕ → NonemptyWord A) (k : ℕ) :
    k - concatOffset ws (concatBlockIndex ws k) < (ws (concatBlockIndex ws k)).val.length := by
  have h1 := concatOffset_concatBlockIndex_le ws k
  have h2 := lt_concatOffset_concatBlockIndex_succ ws k
  rw [concatOffset_succ] at h2; omega

/-- Infinite concatenation `concatPlay ws : ℕ → A` of a sequence of nonempty words `ws`. -/
def concatPlay (ws : ℕ → NonemptyWord A) (k : ℕ) : A :=
  (ws (concatBlockIndex ws k)).val[k - concatOffset ws (concatBlockIndex ws k)]'(
    sub_concatOffset_lt_length ws k)

lemma concatPlay_def (ws : ℕ → NonemptyWord A) (k : ℕ) :
    concatPlay ws k =
        (ws (concatBlockIndex ws k)).val[k - concatOffset ws (concatBlockIndex ws k)]'(
      sub_concatOffset_lt_length ws k) := rfl

lemma concatPlay_apply_of_mem_interval (ws : ℕ → NonemptyWord A) {m k : ℕ}
    (h1 : concatOffset ws m ≤ k) (h2 : k < concatOffset ws (m + 1)) :
    concatPlay ws k =
        (ws m).val[k - concatOffset ws m]'(by rw [concatOffset_succ] at h2; omega) := by
  obtain rfl := (concatBlockIndex_eq_iff.mpr ⟨h1, h2⟩).symm; rfl

private lemma concatOffset_eq_length_flatten (ws : ℕ → NonemptyWord A) (m : ℕ) :
    concatOffset ws m = ((seqPrefix ws m).map Subtype.val).flatten.length := by
  induction m with
  | zero => simp
  | succ m ih => rw [seqPrefix_succ, List.map_append, List.flatten_append]; simp [ih]

/-- The prefix of `concatPlay ws` of length `concatOffset ws m` is the flattening of the first `m`
words `(List.ofFn fun i : Fin m ↦ (ws i).1).flatten`. -/
@[simp, grind =]
theorem seqPrefix_concatPlay_concatOffset (ws : ℕ → NonemptyWord A) (m : ℕ) :
    seqPrefix (concatPlay ws) (concatOffset ws m) =
      (List.ofFn fun i : Fin m ↦ (ws i).val).flatten := by
  have haux (n : ℕ) : seqPrefix (concatPlay ws) (concatOffset ws n) =
      ((seqPrefix ws n).map Subtype.val).flatten := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [seqPrefix_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, ← ih]
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      rw [getElem_seqPrefix]
      have hk : k < concatOffset ws (n + 1) := by simpa using hk₁
      rcases lt_or_ge k (concatOffset ws n) with hlt | hge
      · have hlen : k < (seqPrefix (concatPlay ws) (concatOffset ws n)).length := by
          simpa using hlt
        rw [List.getElem_append_left hlen, getElem_seqPrefix]
      · have hlen : (seqPrefix (concatPlay ws) (concatOffset ws n)).length ≤ k := by
          simpa using hge
        rw [List.getElem_append_right hlen, concatPlay_apply_of_mem_interval ws hge hk]
        congr 1; simp
  rw [haux m, seqPrefix_def, List.map_ofFn]; rfl

/-- `concatPlay ws` belongs to the cylinder of the flattened first `m` words for every `m : ℕ`. -/
theorem concatPlay_mem_wordCylinder (ws : ℕ → NonemptyWord A) (m : ℕ) :
    concatPlay ws ∈ wordCylinder ((List.ofFn fun i : Fin m ↦ (ws i).val).flatten) := by
  have hlen : ((List.ofFn fun i : Fin m ↦ (ws i).val).flatten).length = concatOffset ws m := by
    rw [← seqPrefix_concatPlay_concatOffset, length_seqPrefix]
  rw [mem_wordCylinder_iff_seqPrefix_eq, hlen]
  exact seqPrefix_concatPlay_concatOffset ws m

lemma concatPlay_mem_wordCylinder_seqPrefix (ws : ℕ → NonemptyWord A) (m : ℕ) :
    concatPlay ws ∈ wordCylinder ((seqPrefix ws m).map Subtype.val).flatten := by
  have heq : ((seqPrefix ws m).map Subtype.val) = List.ofFn fun i : Fin m ↦ (ws i).val := by
    rw [seqPrefix_def, List.map_ofFn]; rfl
  rw [heq]; exact concatPlay_mem_wordCylinder ws m

/-- Prepending a single nonempty word `w` via `prependWord [w]` prepends `w.1` to `concatPlay`. -/
@[grind =]
theorem concatPlay_prependWord_singleton (w : NonemptyWord A) (ws : ℕ → NonemptyWord A) :
    concatPlay (prependWord [w] ws) = prependWord w.val (concatPlay ws) := by
  have hshift (m : ℕ) : prependWord [w] ws (m + 1) = ws m := by
    rw [Nat.add_comm]; exact prependWord_apply_length_add [w] ws m
  have hoff (m : ℕ) :
      concatOffset (prependWord [w] ws) (m + 1) = w.val.length + concatOffset ws m := by
    induction m with
    | zero => simp [prependWord_apply_of_lt]
    | succ m ih =>
      rw [concatOffset_succ (prependWord [w] ws) (m + 1), ih, hshift m, concatOffset_succ,
        Nat.add_assoc]
  ext k
  rcases lt_or_ge k w.val.length with hk | hk
  · rw [prependWord_apply_of_lt hk,
      concatPlay_apply_of_mem_interval (prependWord [w] ws) (m := 0) (by simp)
        (by simpa [prependWord_apply_of_lt] using hk)]
    simp [prependWord_apply_of_lt]
  · let j := k - w.val.length
    have hj_eq : k = w.val.length + j := (Nat.add_sub_of_le hk).symm
    let m := concatBlockIndex ws j
    have hm1 : concatOffset (prependWord [w] ws) (m + 1) ≤ w.val.length + j := by
      rw [hoff m]; exact Nat.add_le_add_left (concatOffset_concatBlockIndex_le ws j) _
    have hm2 : w.val.length + j < concatOffset (prependWord [w] ws) (m + 2) := by
      rw [hoff (m + 1)]; exact Nat.add_lt_add_left (lt_concatOffset_concatBlockIndex_succ ws j) _
    rw [hj_eq, prependWord_apply_length_add,
      concatPlay_apply_of_mem_interval (prependWord [w] ws) hm1 hm2,
      concatPlay_apply_of_mem_interval ws (concatOffset_concatBlockIndex_le ws j)
        (lt_concatOffset_concatBlockIndex_succ ws j)]
    simp only [hoff m, Nat.add_sub_add_left, hshift m, m]


/-- Prepending any finite list `us : List (NonemptyWord A)` prepends `(us.map Subtype.val).flatten`
to `concatPlay ws`. -/
@[simp, grind =]
theorem concatPlay_prependWord (us : List (NonemptyWord A)) (ws : ℕ → NonemptyWord A) :
    concatPlay (prependWord us ws) = prependWord (us.map Subtype.val).flatten (concatPlay ws) := by
  induction us with
  | nil => simp
  | cons w us ih =>
    have hcons : w :: us = [w] ++ us := rfl
    rw [hcons, prependWord_append, concatPlay_prependWord_singleton, ih, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton, prependWord_append]

private lemma concatOffset_congr {ws₁ ws₂ : ℕ → NonemptyWord A} {m : ℕ}
    (h : ∀ j < m, (ws₁ j).val.length = (ws₂ j).val.length) :
    concatOffset ws₁ m = concatOffset ws₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [concatOffset_succ, concatOffset_succ, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      h m (Nat.lt_succ_self m)]

private lemma tendsto_list_getD [TopologicalSpace A] :
    ∀ (l : List A) (i : ℕ) (d : A), Tendsto (fun l' : List A ↦ l'.getD i d) (𝓝 l) (𝓝 (l.getD i d))
  | [], _, _ => by rw [nhds_nil]; exact tendsto_pure_nhds _ _
  | _ :: _, 0, _ => by rw [List.tendsto_cons_iff]; exact tendsto_fst
  | _ :: l, i + 1, d => by
    rw [List.tendsto_cons_iff]; exact (tendsto_list_getD l i d).comp tendsto_snd

/-- Continuity of `concatPlay : (ℕ → NonemptyWord A) → (ℕ → A)`. -/
@[fun_prop]
theorem continuous_concatPlay [TopologicalSpace A] :
    Continuous (concatPlay : (ℕ → NonemptyWord A) → (ℕ → A)) := by
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun ws ↦ ?_
  let m := concatBlockIndex ws k
  let idx := k - concatOffset ws m
  have hidx : idx < (ws m).val.length := sub_concatOffset_lt_length ws k
  let d : A := (ws m).val[idx]
  have hd : concatPlay ws k = (ws m).val.getD idx d := by simp [concatPlay, m, idx, d, hidx]
  have hval_cont (n : ℕ) : Continuous (fun ws' : ℕ → NonemptyWord A ↦ (ws' n).val) :=
    continuous_subtypeVal.comp (continuous_apply n)
  have hlen_ev (n : ℕ) : ∀ᶠ ws' : ℕ → NonemptyWord A in 𝓝 ws,
      ∀ j < n, (ws' j).val.length = (ws j).val.length := by
    induction n with
    | zero => exact Eventually.of_forall fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      have hc : Tendsto (fun ws' : ℕ → NonemptyWord A ↦ (ws' n).val.length)
          (𝓝 ws) (𝓝 (ws n).val.length) :=
        Filter.Tendsto.comp (List.continuousAt_length (ws n).val) (hval_cont n).continuousAt
      have hs : ∀ᶠ ws' : ℕ → NonemptyWord A in 𝓝 ws, (ws' n).val.length = (ws n).val.length := by
        simpa [nhds_discrete] using hc
      filter_upwards [ih, hs] with ws' hlt heq j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hlt j hj'
      · exact heq
  have hget : Tendsto (fun ws' : ℕ → NonemptyWord A ↦ (ws' m).val.getD idx d)
      (𝓝 ws) (𝓝 ((ws m).val.getD idx d)) :=
    Filter.Tendsto.comp (tendsto_list_getD (ws m).val idx d) (hval_cont m).continuousAt
  rw [ContinuousAt, hd]
  refine hget.congr' ?_
  filter_upwards [hlen_ev (m + 1)] with ws' hws'
  have hoff_m : concatOffset ws' m = concatOffset ws m :=
    concatOffset_congr fun j hj ↦ hws' j (Nat.lt_succ_of_lt hj)
  have hoff_m1 : concatOffset ws' (m + 1) = concatOffset ws (m + 1) := concatOffset_congr hws'
  have h1' : concatOffset ws' m ≤ k := hoff_m ▸ concatOffset_concatBlockIndex_le ws k
  have h2' : k < concatOffset ws' (m + 1) := hoff_m1 ▸ lt_concatOffset_concatBlockIndex_succ ws k
  have hidx' : idx < (ws' m).val.length := by rw [hws' m (Nat.lt_succ_self m)]; exact hidx
  rw [concatPlay_apply_of_mem_interval ws' h1' h2']; simp [hoff_m, idx, hidx']

/-- Surjectivity of `concatPlay : (ℕ → NonemptyWord A) → (ℕ → A)`. -/
theorem concatPlay_surjective : Surjective (concatPlay : (ℕ → NonemptyWord A) → (ℕ → A)) := by
  intro x
  let ws : ℕ → NonemptyWord A := fun n ↦ ⟨[x n], by simp⟩
  have hoff (m : ℕ) : concatOffset ws m = m := by
    induction m with | zero => rfl | succ m ih => simp [ws, ih]
  refine ⟨ws, funext fun k ↦ ?_⟩
  rw [concatPlay_apply_of_mem_interval ws (m := k) (by rw [hoff])
    (by rw [hoff]; exact lt_add_one k)]
  simp [hoff, ws]

/-- Payoff `concatPlay ⁻¹' B` of the **Banach–Mazur star game** `G**(A, B)` on `NonemptyWord A`. -/
def banachMazurPayoff (B : Set (ℕ → A)) : Set (ℕ → NonemptyWord A) :=
  concatPlay ⁻¹' B

lemma banachMazurPayoff_def (B : Set (ℕ → A)) : banachMazurPayoff B = concatPlay ⁻¹' B := rfl

@[simp, grind =] lemma mem_banachMazurPayoff_iff {B : Set (ℕ → A)} {ws : ℕ → NonemptyWord A} :
    ws ∈ banachMazurPayoff B ↔ concatPlay ws ∈ B := Iff.rfl

@[simp, grind =] lemma banachMazurPayoff_compl (B : Set (ℕ → A)) :
    banachMazurPayoff Bᶜ = (banachMazurPayoff B)ᶜ := rfl

/-- Localized shift `shiftSet u B = prependWord u ⁻¹' B` of `B` at a finite word `u`. -/
def shiftSet (u : List A) (B : Set (ℕ → A)) : Set (ℕ → A) :=
  prependWord u ⁻¹' B

lemma shiftSet_def (u : List A) (B : Set (ℕ → A)) : shiftSet u B = prependWord u ⁻¹' B := rfl

@[simp, grind =] lemma mem_shiftSet_iff {u : List A} {B : Set (ℕ → A)} {x : ℕ → A} :
    x ∈ shiftSet u B ↔ prependWord u x ∈ B := Iff.rfl

@[simp, grind =] lemma shiftSet_nil (B : Set (ℕ → A)) : shiftSet [] B = B := by ext; simp

@[simp, grind =] lemma shiftSet_append (u v : List A) (B : Set (ℕ → A)) :
    shiftSet (u ++ v) B = shiftSet v (shiftSet u B) := by ext; simp

@[simp, grind =] lemma shiftSet_compl (u : List A) (B : Set (ℕ → A)) :
    shiftSet u Bᶜ = (shiftSet u B)ᶜ := rfl

end WordConcatenation

section BanachMazurCharacterizations

private lemma baireSpace_piNat {A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    BaireSpace (ℕ → A) := by
  let ms : MetricSpace (ℕ → A) := PiNat.metricSpace
  have hcomp : @CompleteSpace (ℕ → A) ms.toUniformSpace := PiNat.completeSpace
  have hcm : IsCompletelyPseudoMetrizableSpace (ℕ → A) :=
    ⟨ms.toPseudoMetricSpace, rfl, hcomp⟩
  infer_instance

private lemma isNowhereDense_image_prependWord {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (u : List A) {t : Set (ℕ → A)} (ht : IsNowhereDense t) :
    IsNowhereDense (prependWord u '' t) := by
  have hce := isClosedEmbedding_prependWord u
  have hoe := isOpenEmbedding_prependWord u
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro y hy
  have hcl : closure (prependWord u '' t) = prependWord u '' closure t := hce.closure_image_eq t
  obtain ⟨x, hxt, rfl⟩ : y ∈ prependWord u '' closure t := hcl ▸ interior_subset hy
  have hx_int : x ∈ interior (closure t) := by
    rw [mem_interior]
    refine ⟨prependWord u ⁻¹' interior (closure (prependWord u '' t)), ?_,
      isOpen_interior.preimage (continuous_prependWord u), hy⟩
    intro z hz
    have hmem : prependWord u z ∈ prependWord u '' closure t := hcl ▸ interior_subset hz
    exact (prependWord_injective u).mem_set_image.mp hmem
  rw [ht] at hx_int
  exact hx_int

private lemma isMeagre_wordCylinder_sdiff_iff_shiftSet_compl {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (u : List A) (B : Set (ℕ → A)) :
    IsMeagre (wordCylinder u \ B) ↔ IsMeagre (shiftSet u B)ᶜ := by
  have hoe := isOpenEmbedding_prependWord u
  have himg : prependWord u '' (shiftSet u B)ᶜ = wordCylinder u \ B := by
    ext y; simp only [mem_image, mem_compl_iff, mem_shiftSet_iff, Set.mem_sdiff]
    refine ⟨?_, fun ⟨hyu, hyB⟩ ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨prependWord_mem_wordCylinder u x, hx⟩
    · rw [← range_prependWord] at hyu; rcases hyu with ⟨x, rfl⟩; exact ⟨x, hyB, rfl⟩
  have hpre : prependWord u ⁻¹' (wordCylinder u \ B) = (shiftSet u B)ᶜ := by
    ext x; simp [prependWord_mem_wordCylinder]
  refine ⟨fun hm ↦ hpre ▸ hm.preimage_of_isOpenMap (continuous_prependWord u) hoe.isOpenMap,
    fun hm ↦ ?_⟩
  rw [← himg]
  rcases isMeagre_iff_countable_union_isNowhereDense.mp hm with ⟨S, hnd, hcnt, hsub⟩
  refine isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨(fun t ↦ prependWord u '' t) '' S, ?_, hcnt.image _, ?_⟩
  · rintro _ ⟨t, htS, rfl⟩; exact isNowhereDense_image_prependWord u (hnd t htS)
  · rintro _ ⟨x, hx, rfl⟩
    rcases mem_sUnion.mp (hsub hx) with ⟨t, htS, hxt⟩
    exact mem_sUnion.mpr ⟨prependWord u '' t, mem_image_of_mem _ htS, mem_image_of_mem _ hxt⟩

private lemma isMeagre_wordCylinder_inter_of_shiftSet {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (u : List A) {B : Set (ℕ → A)} (hm : IsMeagre (shiftSet u B)) :
    IsMeagre (wordCylinder u ∩ B) := by
  have heq : wordCylinder u ∩ B = wordCylinder u \ Bᶜ := by ext; simp
  rw [heq, isMeagre_wordCylinder_sdiff_iff_shiftSet_compl, shiftSet_compl, compl_compl]
  exact hm

private lemma exists_isWinningTwo_of_isMeagre {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] {B : Set (ℕ → A)} (hB : IsMeagre B) :
    ∃ τ : PlayerTwoStrategy (NonemptyWord A), IsWinningTwo (banachMazurPayoff B) τ := by
  classical
  have : BaireSpace (ℕ → A) := baireSpace_piNat
  rcases isMeagre_iff_countable_union_isNowhereDense.mp hB with ⟨S, hnd, hcnt, hsub⟩
  have hexF : ∃ F : ℕ → Set (ℕ → A),
      (∀ n, IsClosed (F n)) ∧ (∀ n, interior (F n) = ∅) ∧ B ⊆ ⋃ n, F n := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, fun _ ↦ interior_empty, ?_⟩
      simpa using hsub
    · obtain ⟨g, rfl⟩ := hcnt.exists_eq_range hne
      refine ⟨fun n ↦ closure (g n), fun _ ↦ isClosed_closure,
        fun n ↦ hnd (g n) (mem_range_self n), fun x hx ↦ ?_⟩
      rcases mem_sUnion.mp (hsub hx) with ⟨_, ⟨n, rfl⟩, hxg⟩
      exact mem_iUnion.mpr ⟨n, subset_closure hxg⟩
  obtain ⟨F, hF_closed, hF_int, hBF⟩ := hexF
  have hex_avoid (n : ℕ) (p : List A) :
      ∃ v : NonemptyWord A, Disjoint (wordCylinder (p ++ v.val)) (F n) := by
    have hne : (wordCylinder p \ F n).Nonempty := by
      by_contra hemp
      have hsub_p : wordCylinder p ⊆ interior (F n) :=
        interior_maximal (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp))
          (isOpen_wordCylinder p)
      rw [hF_int n, subset_empty_iff] at hsub_p
      exact (wordCylinder_nonempty p).ne_empty hsub_p
    rcases hne with ⟨x, hxp, hxF⟩
    obtain ⟨m, hm⟩ := exists_wordCylinder_seqPrefix_subset (hF_closed n).isOpen_compl hxF
    let k := max m (p.length + 1)
    have hk_sub : wordCylinder (seqPrefix x k) ⊆ (F n)ᶜ :=
      (seqPrefix_prefix_of_le x (le_max_left _ _)).wordCylinder_subset.trans hm
    have hp_lt : p.length < k := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    have hxp_eq : seqPrefix x p.length = p := mem_wordCylinder_iff_seqPrefix_eq.mp hxp
    let v_list := (seqPrefix x k).drop p.length
    have hv_ne : v_list ≠ [] := by rw [ne_eq, List.drop_eq_nil_iff]; simp; omega
    have htake : (seqPrefix x k).take p.length = p := by
      rw [← hxp_eq]; refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_take, getElem_seqPrefix, getElem_seqPrefix]
    have happ : p ++ v_list = seqPrefix x k := by
      simpa [v_list, htake] using (List.take_append_drop p.length (seqPrefix x k))
    refine ⟨⟨v_list, hv_ne⟩, Set.disjoint_left.mpr fun y hyp hyF ↦ ?_⟩
    rw [happ] at hyp
    exact hk_sub hyp hyF
  let τ : PlayerTwoStrategy (NonemptyWord A) := fun s ↦
    (hex_avoid (s.val.length / 2) (s.val.map Subtype.val).flatten).choose
  refine ⟨τ, isWinningTwo_iff.mpr fun ws hws hmem ↦ ?_⟩
  rcases mem_iUnion.mp (hBF hmem) with ⟨n, hxn⟩
  have hstep : ws (2 * n + 1) =
      (hex_avoid n ((seqPrefix ws (2 * n + 1)).map Subtype.val).flatten).choose := by
    rw [followsTwo_iff.mp hws n]
    dsimp only [τ]
    have hdiv : (seqPrefix ws (2 * n + 1)).length / 2 = n := by rw [length_seqPrefix]; omega
    simp only [hdiv]
  have hdisj := (hex_avoid n ((seqPrefix ws (2 * n + 1)).map Subtype.val).flatten).choose_spec
  have hcyl : concatPlay ws ∈
      wordCylinder
        (((seqPrefix ws (2 * n + 1)).map Subtype.val).flatten ++ (ws (2 * n + 1)).val) := by
    have heq : ((seqPrefix ws (2 * n + 2)).map Subtype.val).flatten =
        ((seqPrefix ws (2 * n + 1)).map Subtype.val).flatten ++ (ws (2 * n + 1)).val := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, seqPrefix_succ, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton]
    rw [← heq]; exact concatPlay_mem_wordCylinder_seqPrefix ws (2 * n + 2)
  rw [hstep] at hcyl
  exact Set.disjoint_left.mp hdisj hcyl hxn

private def stepTwoEven {A : Type*} (τ : PlayerTwoStrategy (NonemptyWord A))
    (h : EvenHistory (NonemptyWord A)) (u : NonemptyWord A) : EvenHistory (NonemptyWord A) :=
  let ho : Odd (h.val ++ [u]).length := by
    rcases h.property with ⟨k, hk⟩; exact ⟨k, by simp [hk]; omega⟩
  ⟨h.val ++ [u, τ ⟨h.val ++ [u], ho⟩], by
    rcases h.property with ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]; omega⟩⟩

private lemma val_stepTwoEven_exists {A : Type*} (τ : PlayerTwoStrategy (NonemptyWord A))
    (h : EvenHistory (NonemptyWord A)) (u : NonemptyWord A) :
    ∃ v : NonemptyWord A, (stepTwoEven τ h u).val = h.val ++ [u, v] :=
  ⟨_, rfl⟩

private def bmTreeLevel {A : Type*} (τ : PlayerTwoStrategy (NonemptyWord A))
    (M : EvenHistory (NonemptyWord A) → Set (NonemptyWord A)) :
    ℕ → Set (EvenHistory (NonemptyWord A))
  | 0 => {⟨[], by simp⟩}
  | n + 1 => {h' | ∃ h ∈ bmTreeLevel τ M n, ∃ u ∈ M h, h' = stepTwoEven τ h u}

private lemma isMeagre_of_isWinningTwo {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] {B : Set (ℕ → A)}
    {τ : PlayerTwoStrategy (NonemptyWord A)} (hτ : IsWinningTwo (banachMazurPayoff B) τ) :
    IsMeagre B := by
  classical
  let flat (h : EvenHistory (NonemptyWord A)) : List A := (h.val.map Subtype.val).flatten
  have hflat_ext (h : EvenHistory (NonemptyWord A)) (u : NonemptyWord A) :
      ∃ v : List A, flat (stepTwoEven τ h u) = (flat h ++ u.val) ++ v := by
    rcases val_stepTwoEven_exists τ h u with ⟨w, hw⟩
    refine ⟨w.val, ?_⟩
    dsimp only [flat]
    rw [hw, List.map_append, List.flatten_append, List.map_cons, List.map_singleton,
      List.flatten_cons, List.flatten_singleton, List.append_assoc]
  have hex_max (h : EvenHistory (NonemptyWord A)) :
      ∃ M : Set (NonemptyWord A),
        M.PairwiseDisjoint (fun u ↦ wordCylinder (flat (stepTwoEven τ h u))) ∧
        wordCylinder (flat h) ⊆ closure (⋃ u ∈ M, wordCylinder (flat (stepTwoEven τ h u))) := by
    let S : Set (Set (NonemptyWord A)) :=
      {M | M.PairwiseDisjoint (fun u ↦ wordCylinder (flat (stepTwoEven τ h u)))}
    obtain ⟨M, hM⟩ := zorn_subset S fun c hc hchain ↦
      ⟨⋃₀ c, fun u₁ ⟨m₁, hm₁, hu₁⟩ u₂ ⟨m₂, hm₂, hu₂⟩ hne ↦
        (hchain.total hm₁ hm₂).elim (fun hle ↦ hc hm₂ (hle hu₁) hu₂ hne)
          (fun hle ↦ hc hm₁ hu₁ (hle hu₂) hne),
        fun m hm ↦ subset_sUnion_of_mem hm⟩
    refine ⟨M, hM.prop, fun x hx ↦ mem_closure_iff.mpr fun U hU hxU ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset
      (hU.inter (isOpen_wordCylinder (flat h))) ⟨hxU, hx⟩
    let m := max n ((flat h).length + 1)
    have hm_sub : wordCylinder (seqPrefix x m) ⊆ U ∩ wordCylinder (flat h) :=
      (seqPrefix_prefix_of_le x (le_max_left _ _)).wordCylinder_subset.trans hn
    have hfh_lt : (flat h).length < m := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    have hx_fh : seqPrefix x (flat h).length = flat h := mem_wordCylinder_iff_seqPrefix_eq.mp hx
    let u_list : List A := (seqPrefix x m).drop (flat h).length
    have hu_ne : u_list ≠ [] := by rw [ne_eq, List.drop_eq_nil_iff]; simp; omega
    let u : NonemptyWord A := ⟨u_list, hu_ne⟩
    have htake : (seqPrefix x m).take (flat h).length = flat h := by
      rw [← hx_fh]; refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_take, getElem_seqPrefix, getElem_seqPrefix]
    have hseq_eq : flat h ++ u.val = seqPrefix x m := by
      simpa [u, u_list, htake] using (List.take_append_drop (flat h).length (seqPrefix x m))
    have hcyl_sub : wordCylinder (flat (stepTwoEven τ h u)) ⊆ U := by
      rcases hflat_ext h u with ⟨v, hfeq⟩
      rw [hfeq, hseq_eq]
      exact (List.prefix_append (seqPrefix x m) v).wordCylinder_subset.trans
        (hm_sub.trans inter_subset_left)
    by_cases huM : u ∈ M
    · rcases wordCylinder_nonempty (flat (stepTwoEven τ h u)) with ⟨y, hy⟩
      exact ⟨y, hcyl_sub hy, mem_biUnion huM hy⟩
    · by_contra hdisj_U
      have hdisj_all : ∀ v ∈ M,
          Disjoint (wordCylinder (flat (stepTwoEven τ h u)))
            (wordCylinder (flat (stepTwoEven τ h v))) :=
        fun v hv ↦ Set.disjoint_left.mpr fun y hyu hyv ↦
          hdisj_U ⟨y, hcyl_sub hyu, mem_biUnion hv hyv⟩
      have hins : insert u M ∈ S := fun v₁ hv₁ v₂ hv₂ hne ↦ by
        rcases mem_insert_iff.mp hv₁ with rfl | hv₁' <;>
          rcases mem_insert_iff.mp hv₂ with rfl | hv₂'
        · exact (hne rfl).elim
        · exact hdisj_all v₂ hv₂'
        · exact (hdisj_all v₁ hv₁').symm
        · exact hM.prop hv₁' hv₂' hne
      exact huM (hM.le_of_ge hins (subset_insert u M) (mem_insert u M))
  choose M hM_disj hM_dense using hex_max
  let level := bmTreeLevel τ M
  have hsub_ext (h : EvenHistory (NonemptyWord A)) (u : NonemptyWord A) :
      wordCylinder (flat (stepTwoEven τ h u)) ⊆ wordCylinder (flat h) := by
    rcases hflat_ext h u with ⟨v, hfeq⟩
    have hp : flat h <+: flat (stepTwoEven τ h u) := ⟨u.val ++ v, by rw [hfeq, List.append_assoc]⟩
    exact hp.wordCylinder_subset
  have hlevel_disj (n : ℕ) : (level n).PairwiseDisjoint (fun h ↦ wordCylinder (flat h)) := by
    induction n with
    | zero => exact pairwiseDisjoint_singleton _ _
    | succ n ih =>
      rintro h₁' ⟨h₁, hh₁, u₁, hu₁, rfl⟩ h₂' ⟨h₂, hh₂, u₂, hu₂, rfl⟩ hne
      by_cases hheq : h₁ = h₂
      · subst hheq
        exact hM_disj h₁ hu₁ hu₂ fun hu ↦ hne (congrArg (stepTwoEven τ h₁) hu)
      · exact (ih hh₁ hh₂ hheq).mono (hsub_ext h₁ u₁) (hsub_ext h₂ u₂)
  let D (n : ℕ) : Set (ℕ → A) := ⋃ h ∈ level n, wordCylinder (flat h)
  have hD_open (n : ℕ) : IsOpen (D n) := isOpen_biUnion fun h _ ↦ isOpen_wordCylinder (flat h)
  have hD_dense (n : ℕ) : Dense (D n) := by
    rw [dense_iff_closure_eq]
    refine Subset.antisymm (subset_univ _) ?_
    induction n with
    | zero =>
      have h0 : D 0 = Set.univ := by simp [D, level, bmTreeLevel, flat]
      rw [h0, closure_univ]
    | succ n ih =>
      refine ih.trans (closure_minimal (iUnion₂_subset fun h hh x hx ↦ ?_) isClosed_closure)
      refine closure_mono (iUnion₂_subset fun u hu y hy ↦ ?_) (hM_dense h hx)
      exact mem_biUnion ⟨h, hh, u, hu, rfl⟩ hy
  have hinter_avoid : (⋂ n : ℕ, D n) ⊆ Bᶜ := by
    intro x hx
    have hmem_n (n : ℕ) : ∃ h ∈ level n, x ∈ wordCylinder (flat h) := by
      simpa [D] using mem_iInter.mp hx n
    choose hn hhn_mem hxhn using hmem_n
    have hstep_eq (n : ℕ) : ∃ u ∈ M (hn n), hn (n + 1) = stepTwoEven τ (hn n) u := by
      rcases hhn_mem (n + 1) with ⟨hPrev, hhPrev, u, hu, heq⟩
      have hPrev_eq : hPrev = hn n := by
        by_contra hne
        exact Set.disjoint_left.mp (hlevel_disj n hhPrev (hhn_mem n) hne)
          (hsub_ext hPrev u (heq ▸ hxhn (n + 1))) (hxhn n)
      subst hPrev_eq; exact ⟨u, hu, heq⟩
    choose uSeq huSeq hhn_succ using hstep_eq
    let ws : ℕ → NonemptyWord A := playAgainstTwo τ uSeq
    have hhn_val (n : ℕ) : (hn n).val = seqPrefix ws (2 * n) := by
      induction n with
      | zero =>
        have h0 : hn 0 = ⟨[], by simp⟩ := hhn_mem 0
        simp [h0]
      | succ n ih =>
        have hlen_odd : Odd ((hn n).val ++ [uSeq n]).length := by
          rcases (hn n).property with ⟨k, hk⟩; exact ⟨k, by simp [hk]; omega⟩
        have h2n1 : (hn n).val ++ [uSeq n] = seqPrefix ws (2 * n + 1) := by
          rw [seqPrefix_succ, ih, show ws (2 * n) = uSeq n from playAgainstTwo_two_mul τ uSeq n]
        have hτ_eq : τ ⟨(hn n).val ++ [uSeq n], hlen_odd⟩ = ws (2 * n + 1) := by
          change _ = playAgainstTwo τ uSeq (2 * n + 1)
          rw [playAgainstTwo_two_mul_add_one]
          exact congrArg τ (Subtype.ext h2n1)
        rw [hhn_succ n]
        change (hn n).val ++ [uSeq n, τ ⟨(hn n).val ++ [uSeq n], hlen_odd⟩] = _
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, seqPrefix_succ, ← h2n1, hτ_eq,
          List.append_assoc]; rfl
    have hws_eq : concatPlay ws = x := by
      ext k
      have hk_len : k < (flat (hn (k + 1))).length := by
        dsimp only [flat]; rw [hhn_val (k + 1), ← concatOffset_eq_length_flatten]
        exact (Nat.lt_of_lt_of_le (by omega : k < 2 * (k + 1))
          (self_le_concatOffset ws (2 * (k + 1))))
      have hc1 : concatPlay ws ∈ wordCylinder (flat (hn (k + 1))) := by
        dsimp only [flat]; rw [hhn_val (k + 1)]
        exact concatPlay_mem_wordCylinder_seqPrefix ws (2 * (k + 1))
      exact (mem_wordCylinder_iff.mp hc1 k hk_len).trans
        (mem_wordCylinder_iff.mp (hxhn (k + 1)) k hk_len).symm
    have hnot : ws ∉ banachMazurPayoff B := hτ (followsTwo_playAgainstTwo τ uSeq)
    simpa [hws_eq] using hnot
  have hres : (⋂ n : ℕ, D n) ∈ residual (ℕ → A) :=
    countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hD_open n) (hD_dense n)
  exact Filter.mem_of_superset hres hinter_avoid

/-- **Banach–Mazur Meagerness Characterization**: over a nonempty discrete alphabet `A`, Player II
has a winning strategy in `G**(A, B)` if and only if `B` is meager in `ℕ → A`. -/
theorem exists_isWinningTwo_banachMazurPayoff_iff_isMeagre {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] {B : Set (ℕ → A)} :
    (∃ τ : PlayerTwoStrategy (NonemptyWord A), IsWinningTwo (banachMazurPayoff B) τ) ↔
      IsMeagre B :=
  ⟨fun ⟨_, hτ⟩ ↦ isMeagre_of_isWinningTwo hτ, exists_isWinningTwo_of_isMeagre⟩

/-- **Banach–Mazur Comeager-Cylinder Characterization**: over a nonempty discrete alphabet `A`,
Player I has a winning strategy in `G**(A, B)` if and only if there exists a nonempty word
`u : List A` (`u ≠ []`) such that `wordCylinder u \ B` is meager in `ℕ → A`. -/
theorem exists_isWinningOne_banachMazurPayoff_iff {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] {B : Set (ℕ → A)} :
    (∃ σ : PlayerOneStrategy (NonemptyWord A), IsWinningOne (banachMazurPayoff B) σ) ↔
      ∃ u : List A, u ≠ [] ∧ IsMeagre (wordCylinder u \ B) := by
  rw [isWinningOne_iff_exists_firstMove]
  refine ⟨?_, ?_⟩
  · rintro ⟨w₀, τ, hτ⟩
    have hset : {ws : ℕ → NonemptyWord A | prependWord [w₀] ws ∉ banachMazurPayoff B} =
        banachMazurPayoff (shiftSet w₀.val B)ᶜ := by
      ext ws; simp
    rw [hset] at hτ
    have hm : IsMeagre (shiftSet w₀.val B)ᶜ :=
      exists_isWinningTwo_banachMazurPayoff_iff_isMeagre.mp ⟨τ, hτ⟩
    exact ⟨w₀.val, w₀.property, (isMeagre_wordCylinder_sdiff_iff_shiftSet_compl w₀.val B).mpr hm⟩
  · rintro ⟨u, hu_ne, hmeagre⟩
    let w₀ : NonemptyWord A := ⟨u, hu_ne⟩
    have hm : IsMeagre (shiftSet w₀.val B)ᶜ :=
      (isMeagre_wordCylinder_sdiff_iff_shiftSet_compl u B).mp hmeagre
    obtain ⟨τ, hτ⟩ := exists_isWinningTwo_banachMazurPayoff_iff_isMeagre.mpr hm
    refine ⟨w₀, τ, ?_⟩
    have hset : {ws : ℕ → NonemptyWord A | prependWord [w₀] ws ∉ banachMazurPayoff B} =
        banachMazurPayoff (shiftSet w₀.val B)ᶜ := by
      ext ws; simp
    rwa [hset]

end BanachMazurCharacterizations

section BaireRegularityAndFlipObstruction

/-- **Mycielski–Świerczkowski Baire Property Criterion**: over a nonempty discrete alphabet `A`, if
the localized Banach–Mazur game `G**(A, shiftSet u B)` is determined for every finite word
`u : List A`, then `B` has the property of Baire (`BaireMeasurableSet B`). -/
theorem baireMeasurableSet_of_forall_isDetermined_banachMazur {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] {B : Set (ℕ → A)}
    (hdet : ∀ u : List A, IsDetermined (banachMazurPayoff (shiftSet u B))) :
    BaireMeasurableSet B := by
  let Uset : Set (List A) := {w : List A | IsMeagre (wordCylinder w \ B)}
  let G : Set (ℕ → A) := ⋃ w ∈ Uset, wordCylinder w
  have hG_open : IsOpen G := isOpen_biUnion fun w _ ↦ isOpen_wordCylinder w
  have hG_sdiff_B : IsMeagre (G \ B) := by
    have heq : Bᶜ ∩ ⋃₀ ((fun w ↦ wordCylinder w) '' Uset) = G \ B := by
      ext x; simp [G, Set.mem_sdiff, and_comm]
    rw [← heq]
    refine isMeagre_inter_sUnion_of_isOpen Bᶜ ?_ ?_
    · rintro _ ⟨w, _, rfl⟩; exact isOpen_wordCylinder w
    · rintro _ ⟨w, hw, rfl⟩
      have hcs : Bᶜ ∩ wordCylinder w = wordCylinder w \ B := by ext; simp [Set.mem_sdiff, and_comm]
      rw [hcs]; exact hw
  let Vset : Set (List A) := {u : List A | Disjoint (wordCylinder u) G}
  have hcompl_cl : (closure G)ᶜ ⊆ ⋃ u ∈ Vset, wordCylinder u := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset isClosed_closure.isOpen_compl hx
    refine mem_biUnion ?_ (self_mem_wordCylinder_seqPrefix x n)
    exact Set.disjoint_left.mpr fun y hyp hyG ↦ hn hyp (subset_closure hyG)
  have hV_meagre : ∀ u ∈ Vset, IsMeagre (wordCylinder u ∩ B) := by
    intro u hu
    rcases isDetermined_iff.mp (hdet u) with h1 | h2
    · obtain ⟨v, hv_ne, hv_m⟩ := exists_isWinningOne_banachMazurPayoff_iff.mp h1
      have huv_m : IsMeagre (wordCylinder (u ++ v) \ B) := by
        rw [isMeagre_wordCylinder_sdiff_iff_shiftSet_compl, shiftSet_append, ← shiftSet_compl]
        exact (isMeagre_wordCylinder_sdiff_iff_shiftSet_compl v (shiftSet u B)).mp hv_m
      have huv_in_G : wordCylinder (u ++ v) ⊆ G := fun y hy ↦ mem_biUnion huv_m hy
      have huv_in_u : wordCylinder (u ++ v) ⊆ wordCylinder u :=
        (List.prefix_append u v).wordCylinder_subset
      rcases wordCylinder_nonempty (u ++ v) with ⟨y, hy⟩
      exact False.elim (Set.disjoint_left.mp hu (huv_in_u hy) (huv_in_G hy))
    · have hm_u : IsMeagre (shiftSet u B) :=
        exists_isWinningTwo_banachMazurPayoff_iff_isMeagre.mp h2
      exact isMeagre_wordCylinder_inter_of_shiftSet u hm_u
  have hB_sdiff_clG : IsMeagre (B \ closure G) := by
    have hsub : B \ closure G ⊆ B ∩ ⋃₀ ((fun u ↦ wordCylinder u) '' Vset) := by
      rintro x ⟨hxB, hxcl⟩
      rcases mem_iUnion₂.mp (hcompl_cl hxcl) with ⟨u, hu, hxu⟩
      exact ⟨hxB, wordCylinder u, mem_image_of_mem _ hu, hxu⟩
    refine (isMeagre_inter_sUnion_of_isOpen B ?_ ?_).mono hsub
    · rintro _ ⟨u, _, rfl⟩; exact isOpen_wordCylinder u
    · rintro _ ⟨u, hu, rfl⟩; rw [inter_comm]; exact hV_meagre u hu
  have hcl_sdiff_G : IsMeagre (closure G \ G) := by
    have hclosed : IsClosed (closure G \ G) := isClosed_closure.sdiff hG_open
    refine IsNowhereDense.isMeagre ?_
    rw [IsNowhereDense, hclosed.closure_eq, eq_empty_iff_forall_notMem]
    intro x hx
    rcases mem_closure_iff.mp (interior_subset hx).1 (interior (closure G \ G))
      isOpen_interior hx with ⟨y, hyI, hyG⟩
    exact (interior_subset hyI).2 hyG
  refine baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mpr ⟨G, hG_open, ?_⟩
  refine ((hG_sdiff_B.union hcl_sdiff_G).union hB_sdiff_clG).mono ?_
  intro x hx
  rcases hx with ⟨hxB, hxG⟩ | ⟨hxG, hxB⟩
  · by_cases hxcl : x ∈ closure G
    · exact Or.inl (Or.inr ⟨hxcl, hxG⟩)
    · exact Or.inr ⟨hxB, hxcl⟩
  · exact Or.inl (Or.inl ⟨hxG, hxB⟩)

/-- Every open subset `U ⊆ (ℕ → A)` satisfies localized Banach–Mazur determinacy in ZFC. -/
theorem _root_.IsOpen.isDetermined_banachMazurPayoff_shiftSet {A : Type*} [TopologicalSpace A]
    {U : Set (ℕ → A)} (hU : IsOpen U) (u : List A) :
    IsDetermined (banachMazurPayoff (shiftSet u U)) :=
  ((hU.preimage (continuous_prependWord u)).preimage continuous_concatPlay).isDetermined

/-- Every closed subset `F ⊆ (ℕ → A)` satisfies localized Banach–Mazur determinacy in ZFC. -/
theorem _root_.IsClosed.isDetermined_banachMazurPayoff_shiftSet {A : Type*} [TopologicalSpace A]
    {F : Set (ℕ → A)} (hF : IsClosed F) (u : List A) :
    IsDetermined (banachMazurPayoff (shiftSet u F)) :=
  ((hF.preimage (continuous_prependWord u)).preimage continuous_concatPlay).isDetermined

/-- **Coordinate-Flip Baire Obstruction**: no subset `E ⊆ (ℕ → Bool)` satisfying
`∀ n z, flipAt n z ∈ E ↔ z ∉ E` can have the property of Baire in `ℕ → Bool`. -/
theorem not_baireMeasurableSet_of_forall_mem_flipAt_iff_not {E : Set (ℕ → Bool)}
    (hflip : ∀ (n : ℕ) (z : ℕ → Bool), flipAt n z ∈ E ↔ z ∉ E) :
    ¬ BaireMeasurableSet E := by
  intro hE
  have hindE : (TauCeti.gSGraph TauCeti.canonicalWords).IsIndepSet E := by
    intro a ha b hb _ hab
    rcases TauCeti.gSGraph_adj_iff.mp hab with h1 | h2
    · rcases TauCeti.mem_orientedGS_iff_exists_flipAt.mp h1 with ⟨s, _, _, rfl⟩
      exact ((hflip s.length a).mp hb) ha
    · rcases TauCeti.mem_orientedGS_iff_exists_flipAt.mp h2 with ⟨s, _, _, rfl⟩
      exact ((hflip s.length b).mp ha) hb
  have hindEc : (TauCeti.gSGraph TauCeti.canonicalWords).IsIndepSet Eᶜ := by
    intro a ha b hb _ hab
    rcases TauCeti.gSGraph_adj_iff.mp hab with h1 | h2
    · rcases TauCeti.mem_orientedGS_iff_exists_flipAt.mp h1 with ⟨s, _, _, rfl⟩
      exact hb ((hflip s.length a).mpr ha)
    · rcases TauCeti.mem_orientedGS_iff_exists_flipAt.mp h2 with ⟨s, _, _, rfl⟩
      exact ha ((hflip s.length b).mpr hb)
  have hmE : IsMeagre E :=
    TauCeti.isMeagre_of_isIndepSet_gSGraph TauCeti.denseWords_canonicalWords hE hindE
  have hmEc : IsMeagre Eᶜ :=
    TauCeti.isMeagre_of_isIndepSet_gSGraph TauCeti.denseWords_canonicalWords hE.compl hindEc
  have huniv : IsMeagre (Set.univ : Set (ℕ → Bool)) := by
    rw [← union_compl_self E]; exact hmE.union hmEc
  exact not_isMeagre_of_isOpen (X := ℕ → Bool) isOpen_univ univ_nonempty huniv

/-- If `E ⊆ (ℕ → Bool)` satisfies `∀ n z, flipAt n z ∈ E ↔ z ∉ E`, then at least one localized
Banach–Mazur game `G**(Bool, shiftSet u E)` is undetermined. -/
theorem exists_not_isDetermined_banachMazurPayoff_of_forall_mem_flipAt_iff_not
    {E : Set (ℕ → Bool)} (hflip : ∀ (n : ℕ) (z : ℕ → Bool), flipAt n z ∈ E ↔ z ∉ E) :
    ∃ u : List Bool, ¬ IsDetermined (banachMazurPayoff (shiftSet u E)) := by
  by_contra hall; push Not at hall
  exact not_baireMeasurableSet_of_forall_mem_flipAt_iff_not hflip
    (baireMeasurableSet_of_forall_isDetermined_banachMazur hall)

/-- In ZFC, there exists `E ⊆ (ℕ → Bool)` flipping membership under every single-coordinate flip
`flipAt n`, hence lacking the property of Baire and having an undetermined localized Banach–Mazur
game. -/
theorem exists_forall_mem_flipAt_iff_not :
    ∃ E : Set (ℕ → Bool), (∀ (n : ℕ) (z : ℕ → Bool), flipAt n z ∈ E ↔ z ∉ E) ∧
      ¬ BaireMeasurableSet E ∧
      ∃ u : List Bool, ¬ IsDetermined (banachMazurPayoff (shiftSet u E)) := by
  classical
  let rep : Quotient TauCeti.eZero → (ℕ → Bool) := Quotient.out
  let E : Set (ℕ → Bool) :=
    {z | Odd ({m : ℕ | z m ≠ rep (Quotient.mk TauCeti.eZero z) m}).ncard}
  have hflip (n : ℕ) (z : ℕ → Bool) : flipAt n z ∈ E ↔ z ∉ E := by
    have hq : Quotient.mk TauCeti.eZero (flipAt n z) = Quotient.mk TauCeti.eZero z :=
      Quotient.sound (TauCeti.eZero_flipAt n z)
    let r := rep (Quotient.mk TauCeti.eZero z)
    have hfin_symm : TauCeti.eZero.r r z := Quotient.exact (Quotient.out_eq _)
    have hfin : {m : ℕ | z m ≠ r m}.Finite :=
      TauCeti.eZero_iff_finite.mp (TauCeti.eZero.symm hfin_symm)
    let S := {m : ℕ | z m ≠ r m}
    let S' := {m : ℕ | flipAt n z m ≠ r m}
    change Odd ({m : ℕ | flipAt n z m ≠ rep (Quotient.mk TauCeti.eZero (flipAt n z)) m}).ncard ↔
      ¬ Odd S.ncard
    rw [hq]
    by_cases hn : n ∈ S
    · have hS' : S' = S \ {n} := by
        ext m; simp only [S', S, mem_ofPred_eq, Set.mem_sdiff]
        rcases eq_or_ne m n with rfl | hne
        · have hzr : z m ≠ r m := hn
          cases hzm : z m <;> cases hrm : r m <;> simp_all
        · simp [hne]
      have hcard : S'.ncard + 1 = S.ncard := hS' ▸ ncard_sdiff_singleton_add_one hn hfin
      change Odd S'.ncard ↔ ¬ Odd S.ncard
      rw [← hcard, Nat.odd_add_one, Decidable.not_not]
    · have hS' : S' = insert n S := by
        ext m; simp only [S', S, mem_ofPred_eq, mem_insert_iff]
        rcases eq_or_ne m n with rfl | hne
        · have hzr : ¬ z m ≠ r m := hn
          cases hzm : z m <;> cases hrm : r m <;> simp_all
        · simp [hne]
      have hcard : S'.ncard = S.ncard + 1 := hS' ▸ ncard_insert_of_notMem hn hfin
      change Odd S'.ncard ↔ ¬ Odd S.ncard
      rw [hcard, Nat.odd_add_one]
  exact ⟨E, hflip, not_baireMeasurableSet_of_forall_mem_flipAt_iff_not hflip,
    exists_not_isDetermined_banachMazurPayoff_of_forall_mem_flipAt_iff_not hflip⟩

end BaireRegularityAndFlipObstruction

section Witnesses

/-- Concrete Banach–Mazur game on `ℕ → Bool` (`wordCylinder [true]`) won by Player I. -/
theorem exists_isWinningOne_banachMazurPayoff_bool :
    ∃ B : Set (ℕ → Bool), B.Nonempty ∧ B ≠ Set.univ ∧
      ∃ σ : PlayerOneStrategy (NonemptyWord Bool), IsWinningOne (banachMazurPayoff B) σ := by
  refine ⟨wordCylinder [true],
    ⟨prependWord [true] (fun _ ↦ false), prependWord_mem_wordCylinder [true] _⟩, ?_,
    exists_isWinningOne_banachMazurPayoff_iff.mpr ⟨[true], by simp, by simpa using IsMeagre.empty⟩⟩
  intro huniv
  have h0 := mem_wordCylinder_iff.mp (huniv ▸ mem_univ (fun _ : ℕ ↦ false)) 0 (by simp)
  simp at h0

/-- Concrete Banach–Mazur game on `ℕ → Bool` (`{fun _ ↦ false}`) won by Player II. -/
theorem exists_isWinningTwo_banachMazurPayoff_bool :
    ∃ B : Set (ℕ → Bool), B.Nonempty ∧ B ≠ Set.univ ∧
      ∃ τ : PlayerTwoStrategy (NonemptyWord Bool), IsWinningTwo (banachMazurPayoff B) τ := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  have hnd : IsNowhereDense ({x₀} : Set (ℕ → Bool)) := by
    rw [IsNowhereDense, isClosed_singleton.closure_eq, eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset isOpen_interior hy
    have hsub := hn.trans interior_subset
    have hdiff :
        prependWord (seqPrefix y n ++ [true]) (fun _ ↦ true) ∈ wordCylinder (seqPrefix y n) :=
      (List.prefix_append (seqPrefix y n) [true]).wordCylinder_subset
        (prependWord_mem_wordCylinder _ _)
    have heq : prependWord (seqPrefix y n ++ [true]) (fun _ ↦ true) = x₀ := hsub hdiff
    have hbad := congrFun heq n
    have hlt : n < (seqPrefix y n ++ [true]).length := by simp
    rw [prependWord_apply_of_lt hlt] at hbad
    simp [x₀] at hbad
  refine ⟨{x₀}, singleton_nonempty x₀, ?_,
    exists_isWinningTwo_banachMazurPayoff_iff_isMeagre.mpr hnd.isMeagre⟩
  intro huniv
  have h1 : (fun _ : ℕ ↦ true) ∈ ({x₀} : Set (ℕ → Bool)) := huniv ▸ mem_univ _
  have hbad := congrFun (mem_singleton_iff.mp h1) 0
  simp [x₀] at hbad

end Witnesses

end Descriptive
