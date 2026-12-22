module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.SetTheory.Descriptive.UniversalProjective
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Baire Space as a $G_\delta$ Subspace of Cantor Space and Cantor-Fiber Projections of Analytic Sets

This module constructs the canonical run-length embedding of Baire space $\mathbb{N} \to \mathbb{N}$
onto the $G_\delta$ subspace of Cantor space $\mathbb{N} \to \mathrm{Bool}$ consisting of sequences
with infinitely many `true` entries, and uses it to characterize analytic subsets of Polish spaces
as first-coordinate projections of $G_\delta$ (equivalently, Borel) subsets of
$X \times (\mathbb{N} \to \mathrm{Bool})$. Combined with projective non-collapse on uncountable
Polish spaces, this yields Suslin's theorem in Cantor-fiber form and its specialization to
Cantor subspaces $D \simeq_{\mathrm{top}} (\mathbb{N} \to \mathrm{Bool})$ of arbitrary Hausdorff
Borel spaces.

## Main declarations

- `Descriptive.infinitelyManyTrue`, `Descriptive.isGδ_infinitelyManyTrue`,
  `Descriptive.measurableSet_infinitelyManyTrue`: the $G_\delta$ (and Borel) subspace of Cantor
  space consisting of sequences taking `true` infinitely often.
- `Descriptive.baireTruePos`, `Descriptive.baireToCantor`, `Descriptive.cantorToBaire`,
  `Descriptive.baireHomeomorphInfinitelyManyTrue`, `Descriptive.isEmbedding_baireToCantor`,
  `Descriptive.range_baireToCantor`: the run-length homeomorphism
  $(\mathbb{N} \to \mathbb{N}) \simeq_t \mathrm{infinitelyManyTrue}$ and topological embedding of
  Baire space into Cantor space.
- `Descriptive.analyticSet_iff_exists_isGδ_cantor`,
  `Descriptive.analyticSet_iff_exists_measurableSet_cantor`: characterization of analytic subsets of
  Polish spaces as projections of $G_\delta$ or Borel sets with Cantor-space fibers.
- `Descriptive.exists_not_measurableSet_and_isGδ_cantor_proj`,
  `Descriptive.exists_not_measurableSet_cantor_subtype_and_borel_proj`,
  `Descriptive.exists_not_measurableSet_subset_and_borel_cantor_proj`: Suslin's existence theorem
  for non-Borel analytic sets represented as Cantor-fiber projections on uncountable Polish spaces
  and on subspaces homeomorphic to Cantor space.
- `Descriptive.baireToCantor_const_zero`, `Descriptive.const_true_mem_infinitelyManyTrue`,
  `Descriptive.const_false_notMem_infinitelyManyTrue`,
  `Descriptive.exists_nontrivial_not_measurableSet_real_cantor_proj`: concrete non-vacuity and
  non-tautology witnesses on $\mathbb{N} \to \mathbb{N}$, $\mathbb{N} \to \mathrm{Bool}$, and
  $\mathbb{R}$.

## References

* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set TopologicalSpace Topology

namespace Descriptive

section BaireCantorRunLength

/-- The subspace of Cantor space `ℕ → Bool` consisting of binary sequences taking `true`
infinitely often. -/
def infinitelyManyTrue : Set (ℕ → Bool) :=
  {ω | ∀ m : ℕ, ∃ n ≥ m, ω n = true}

/-- Definitional unfolding of `Descriptive.infinitelyManyTrue`. -/
lemma infinitelyManyTrue_def :
    infinitelyManyTrue = {ω : ℕ → Bool | ∀ m : ℕ, ∃ n ≥ m, ω n = true} := rfl

/-- Membership characterization for `Descriptive.infinitelyManyTrue`. -/
@[simp, grind =]
lemma mem_infinitelyManyTrue_iff {ω : ℕ → Bool} :
    ω ∈ infinitelyManyTrue ↔ ∀ m : ℕ, ∃ n ≥ m, ω n = true := Iff.rfl

/-- A binary sequence belongs to `infinitelyManyTrue` if and only if its set of `true` indices is
infinite. -/
lemma mem_infinitelyManyTrue_iff_infinite {ω : ℕ → Bool} :
    ω ∈ infinitelyManyTrue ↔ {n : ℕ | ω n = true}.Infinite := by
  rw [mem_infinitelyManyTrue_iff, Set.infinite_iff_exists_gt]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨n, hn, hω⟩ := h (m + 1)
    exact ⟨n, hω, hn⟩
  · obtain ⟨n, hω, hn⟩ := h m
    exact ⟨n, hn.le, hω⟩

/-- The set `infinitelyManyTrue` is a $G_\delta$ subset of Cantor space `ℕ → Bool`. -/
theorem isGδ_infinitelyManyTrue : IsGδ infinitelyManyTrue := by
  have heq : infinitelyManyTrue =
      ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n}, {ω : ℕ → Bool | ω n.val = true} := by
    ext ω
    simp [mem_infinitelyManyTrue_iff]
  rw [heq]
  refine IsGδ.iInter fun m ↦ (isOpen_iUnion fun n ↦ ?_).isGδ
  exact (isOpen_discrete ({true} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ ↦ Bool) n.val)

/-- The set `infinitelyManyTrue` is Borel measurable in Cantor space `ℕ → Bool`. -/
theorem measurableSet_infinitelyManyTrue : MeasurableSet infinitelyManyTrue :=
  isGδ_infinitelyManyTrue.measurableSet

/-- Position of the $k$-th `true` entry in the run-length encoding of `α : ℕ → ℕ`, given by
$\sum_{i < k} (\alpha(i) + 1) + \alpha(k)$. -/
def baireTruePos (α : ℕ → ℕ) (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, (α i + 1)) + α k

/-- Definitional unfolding of `Descriptive.baireTruePos`. -/
lemma baireTruePos_def (α : ℕ → ℕ) (k : ℕ) :
    baireTruePos α k = (∑ i ∈ Finset.range k, (α i + 1)) + α k := rfl

@[simp, grind =]
lemma baireTruePos_zero (α : ℕ → ℕ) : baireTruePos α 0 = α 0 := by
  simp [baireTruePos_def]

@[simp, grind =]
lemma baireTruePos_succ (α : ℕ → ℕ) (k : ℕ) :
    baireTruePos α (k + 1) = baireTruePos α k + α (k + 1) + 1 := by
  simp only [baireTruePos_def, Finset.sum_range_succ]
  omega

/-- The position sequence `baireTruePos α` is strictly increasing in `k`. -/
theorem strictMono_baireTruePos (α : ℕ → ℕ) : StrictMono (baireTruePos α) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [baireTruePos_succ]
    omega

/-- The $k$-th `true` position of `α : ℕ → ℕ` satisfies `k ≤ baireTruePos α k`. -/
lemma le_baireTruePos (α : ℕ → ℕ) (k : ℕ) : k ≤ baireTruePos α k :=
  (strictMono_baireTruePos α).id_le k

/-- Run-length encoding of Baire space `ℕ → ℕ` into Cantor space `ℕ → Bool`, placing `true` at
the positions `baireTruePos α k` and `false` elsewhere. -/
def baireToCantor (α : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (∃ k ≤ n, baireTruePos α k = n)

/-- Definitional unfolding of `Descriptive.baireToCantor`. -/
lemma baireToCantor_def (α : ℕ → ℕ) (n : ℕ) :
    baireToCantor α n = decide (∃ k ≤ n, baireTruePos α k = n) := rfl

@[simp, grind =]
lemma baireToCantor_baireTruePos (α : ℕ → ℕ) (k : ℕ) :
    baireToCantor α (baireTruePos α k) = true := by
  rw [baireToCantor_def, decide_eq_true_iff]
  exact ⟨k, le_baireTruePos α k, rfl⟩

@[simp, grind =]
lemma baireToCantor_eq_true_iff (α : ℕ → ℕ) (n : ℕ) :
    baireToCantor α n = true ↔ ∃ k : ℕ, baireTruePos α k = n := by
  rw [baireToCantor_def, decide_eq_true_iff]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ le_baireTruePos α k, hk⟩⟩

/-- Every sequence in the image of `baireToCantor` takes `true` infinitely often. -/
theorem baireToCantor_mem_infinitelyManyTrue (α : ℕ → ℕ) :
    baireToCantor α ∈ infinitelyManyTrue := fun m ↦
  ⟨baireTruePos α m, le_baireTruePos α m, baireToCantor_baireTruePos α m⟩

private lemma baireTruePos_congr {α β : ℕ → ℕ} {k : ℕ} (h : ∀ i ≤ k, α i = β i) :
    baireTruePos α k = baireTruePos β k := by
  simp only [baireTruePos_def]
  have hsum : ∑ i ∈ Finset.range k, (α i + 1) = ∑ i ∈ Finset.range k, (β i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [h i (le_of_lt (Finset.mem_range.mp hi))]
  rw [hsum, h k le_rfl]

/-- The run-length encoding `baireToCantor : (ℕ → ℕ) → (ℕ → Bool)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_baireToCantor : Continuous baireToCantor := by
  refine continuous_pi fun n ↦ ?_
  let proj : (ℕ → ℕ) → (Fin (n + 1) → ℕ) := fun α i ↦ α i.val
  let eval : (Fin (n + 1) → ℕ) → Bool :=
    fun v ↦ baireToCantor (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n
  have hproj : Continuous proj := continuous_pi fun i ↦ continuous_apply i.val
  have heval : Continuous eval := continuous_of_discreteTopology
  have hcomp : (fun α : ℕ → ℕ ↦ baireToCantor α n) = eval ∘ proj := by
    funext α
    simp only [Function.comp_apply, eval, proj, baireToCantor_def]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_iff]
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    have hcongr : baireTruePos α k =
        baireTruePos (fun i ↦ if h : i ≤ n then α i else 0) k :=
      baireTruePos_congr fun i hi ↦ by simp [hi.trans hk]
    rw [hcongr]
  rw [hcomp]
  exact heval.comp hproj

/-- Run-length decoding from Cantor space `ℕ → Bool` to Baire space `ℕ → ℕ`, reading off gaps
between successive `true` entries via `Nat.nth`. -/
noncomputable def cantorToBaire (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => Nat.nth (fun n ↦ ω n = true) 0
  | k + 1 => Nat.nth (fun n ↦ ω n = true) (k + 1) - Nat.nth (fun n ↦ ω n = true) k - 1

@[simp, grind =]
lemma cantorToBaire_zero (ω : ℕ → Bool) :
    cantorToBaire ω 0 = Nat.nth (fun n ↦ ω n = true) 0 := rfl

@[simp, grind =]
lemma cantorToBaire_succ (ω : ℕ → Bool) (k : ℕ) :
    cantorToBaire ω (k + 1) =
      Nat.nth (fun n ↦ ω n = true) (k + 1) - Nat.nth (fun n ↦ ω n = true) k - 1 := rfl

/-- The $k$-th `true` index of `baireToCantor α` is `baireTruePos α k`. -/
lemma nth_baireToCantor (α : ℕ → ℕ) (k : ℕ) :
    Nat.nth (fun n ↦ baireToCantor α n = true) k = baireTruePos α k := by
  have hinf : (Set.ofPred (fun n ↦ baireToCantor α n = true)).Infinite :=
    mem_infinitelyManyTrue_iff_infinite.mp (baireToCantor_mem_infinitelyManyTrue α)
  have hdom : {n : ℕ | ∀ hf : (Set.ofPred (fun n ↦ baireToCantor α n = true)).Finite,
      n < hf.toFinset.card} = Set.univ :=
    Set.eq_univ_of_forall fun _ hf ↦ (hinf hf).elim
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
    (p := fun n ↦ baireToCantor α n = true) (baireTruePos α)
    (fun n hn ↦ by
      obtain ⟨j, hj⟩ := (baireToCantor_eq_true_iff α n).mp hn
      exact ⟨j, by rw [hdom]; trivial, hj⟩)
    (fun j _ ↦ baireToCantor_baireTruePos α j)
    ((strictMono_baireTruePos α).strictMonoOn _)
  exact (heq (by rw [hdom]; trivial)).symm

/-- `cantorToBaire` is a left inverse to `baireToCantor`. -/
@[simp, grind =]
theorem cantorToBaire_baireToCantor (α : ℕ → ℕ) :
    cantorToBaire (baireToCantor α) = α := by
  funext k
  cases k with
  | zero => simp only [cantorToBaire_zero, nth_baireToCantor, baireTruePos_zero]
  | succ k =>
    simp only [cantorToBaire_succ, nth_baireToCantor, baireTruePos_succ]
    omega

/-- For `ω ∈ infinitelyManyTrue`, the positions of `cantorToBaire ω` recover `Nat.nth`. -/
lemma baireTruePos_cantorToBaire {ω : ℕ → Bool} (hω : ω ∈ infinitelyManyTrue) (k : ℕ) :
    baireTruePos (cantorToBaire ω) k = Nat.nth (fun n ↦ ω n = true) k := by
  have hinf : (Set.ofPred (fun n ↦ ω n = true)).Infinite :=
    mem_infinitelyManyTrue_iff_infinite.mp hω
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : Nat.nth (fun n ↦ ω n = true) k < Nat.nth (fun n ↦ ω n = true) (k + 1) :=
      Nat.nth_strictMono hinf (Nat.lt_succ_self k)
    simp only [baireTruePos_succ, ih, cantorToBaire_succ]
    omega

/-- `baireToCantor` is a right inverse to `cantorToBaire` on `infinitelyManyTrue`. -/
theorem baireToCantor_cantorToBaire {ω : ℕ → Bool} (hω : ω ∈ infinitelyManyTrue) :
    baireToCantor (cantorToBaire ω) = ω := by
  have hinf : (Set.ofPred (fun n ↦ ω n = true)).Infinite :=
    mem_infinitelyManyTrue_iff_infinite.mp hω
  funext n
  refine Bool.eq_iff_iff.mpr ?_
  rw [baireToCantor_eq_true_iff]
  refine ⟨?_, fun htrue ↦ ?_⟩
  · rintro ⟨k, hk⟩
    rw [baireTruePos_cantorToBaire hω k] at hk
    exact hk ▸ Nat.nth_mem_of_infinite hinf k
  · refine ⟨Nat.count (fun i ↦ ω i = true) n, ?_⟩
    rw [baireTruePos_cantorToBaire hω]
    exact Nat.nth_count htrue

private lemma nth_eq_of_agree_le {ω η : ℕ → Bool} (hω : ω ∈ infinitelyManyTrue) (k : ℕ)
    (hagree : ∀ i ≤ Nat.nth (fun n ↦ ω n = true) k, η i = ω i) :
    Nat.nth (fun n ↦ η n = true) k = Nat.nth (fun n ↦ ω n = true) k := by
  set m := Nat.nth (fun n ↦ ω n = true) k
  have hinf : (Set.ofPred (fun n ↦ ω n = true)).Infinite :=
    mem_infinitelyManyTrue_iff_infinite.mp hω
  have hωm : ω m = true := Nat.nth_mem_of_infinite hinf k
  have hηm : η m = true := (hagree m le_rfl).trans hωm
  have hcount_eq : Nat.count (fun n ↦ η n = true) m = Nat.count (fun n ↦ ω n = true) m := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [hagree i (le_of_lt (Finset.mem_range.mp hi))]
  have hcount : Nat.count (fun n ↦ η n = true) m = k := by
    rw [hcount_eq]
    exact Nat.count_nth_of_infinite hinf k
  rw [← hcount]
  exact Nat.nth_count hηm

private lemma continuous_nth_infinitelyManyTrue (k : ℕ) :
    Continuous (fun ω : infinitelyManyTrue ↦ Nat.nth (fun n ↦ ω.val n = true) k) := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
  let N := Nat.nth (fun n ↦ ω.val n = true) k
  let U : Set infinitelyManyTrue := {η | ∀ i ≤ N, η.val i = ω.val i}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i ∈ Finset.Iic N, {η : infinitelyManyTrue | η.val i = ω.val i} := by
      ext η
      simp [U]
    rw [heq]
    refine isOpen_biInter_finset fun i _ ↦ ?_
    have hc : Continuous (fun η : infinitelyManyTrue ↦ η.val i) :=
      (continuous_apply (A := fun _ : ℕ ↦ Bool) i).comp continuous_subtypeVal
    exact (isOpen_discrete ({ω.val i} : Set Bool)).preimage hc
  have hωU : ω ∈ U := fun _ _ ↦ rfl
  refine (continuousAt_const (y := N)).congr ?_
  exact Filter.eventuallyEq_of_mem (hU_open.mem_nhds hωU) fun η hη ↦
    (nth_eq_of_agree_le ω.property k hη).symm

private lemma continuous_cantorToBaire_subtype :
    Continuous (fun ω : infinitelyManyTrue ↦ cantorToBaire ω.val) := by
  refine continuous_pi fun k ↦ ?_
  cases k with
  | zero => exact continuous_nth_infinitelyManyTrue 0
  | succ k =>
    have hsub : Continuous (fun p : ℕ × ℕ ↦ p.1 - p.2 - 1) := continuous_of_discreteTopology
    exact hsub.comp
      ((continuous_nth_infinitelyManyTrue (k + 1)).prodMk (continuous_nth_infinitelyManyTrue k))

/-- The decoding map `cantorToBaire` is continuous on `infinitelyManyTrue`. -/
theorem continuousOn_cantorToBaire : ContinuousOn cantorToBaire infinitelyManyTrue :=
  continuousOn_iff_continuous_domRestrict.mpr continuous_cantorToBaire_subtype

/-- The canonical run-length homeomorphism `(ℕ → ℕ) ≃ₜ infinitelyManyTrue` between Baire space
and the $G_\delta$ subspace of sequences in Cantor space taking `true` infinitely often. -/
noncomputable def baireHomeomorphInfinitelyManyTrue : (ℕ → ℕ) ≃ₜ infinitelyManyTrue where
  toFun α := ⟨baireToCantor α, baireToCantor_mem_infinitelyManyTrue α⟩
  invFun ω := cantorToBaire ω.val
  left_inv := cantorToBaire_baireToCantor
  right_inv ω := Subtype.ext (baireToCantor_cantorToBaire ω.property)
  continuous_toFun := continuous_baireToCantor.subtype_mk _
  continuous_invFun := continuousOn_iff_continuous_domRestrict.mp continuousOn_cantorToBaire

/-- Definitional unfolding of `Descriptive.baireHomeomorphInfinitelyManyTrue`. -/
lemma baireHomeomorphInfinitelyManyTrue_def (α : ℕ → ℕ) :
    baireHomeomorphInfinitelyManyTrue α =
      ⟨baireToCantor α, baireToCantor_mem_infinitelyManyTrue α⟩ := rfl

@[simp, grind =]
lemma baireHomeomorphInfinitelyManyTrue_apply (α : ℕ → ℕ) :
    (baireHomeomorphInfinitelyManyTrue α : ℕ → Bool) = baireToCantor α := rfl

@[simp, grind =]
lemma baireHomeomorphInfinitelyManyTrue_symm_apply (ω : infinitelyManyTrue) :
    baireHomeomorphInfinitelyManyTrue.symm ω = cantorToBaire ω.val := rfl

/-- The run-length map `baireToCantor` is a topological embedding of Baire space into Cantor
space. -/
theorem isEmbedding_baireToCantor : Topology.IsEmbedding baireToCantor :=
  Topology.IsEmbedding.subtypeVal.comp baireHomeomorphInfinitelyManyTrue.isEmbedding

/-- The range of `baireToCantor` is precisely `infinitelyManyTrue`. -/
@[simp, grind =]
theorem range_baireToCantor : Set.range baireToCantor = infinitelyManyTrue := by
  ext ω
  exact ⟨by rintro ⟨α, rfl⟩; exact baireToCantor_mem_infinitelyManyTrue α,
    fun hω ↦ ⟨cantorToBaire ω, baireToCantor_cantorToBaire hω⟩⟩

end BaireCantorRunLength

section AnalyticCantorProjection

universe u

/-- **Analytic sets as Cantor-fiber projections of $G_\delta$ sets**: in a Polish space `X`, a
subset `A ⊆ X` is analytic if and only if it is the first-coordinate projection of a $G_\delta$
subset `F ⊆ X × (ℕ → Bool)`. -/
theorem analyticSet_iff_exists_isGδ_cantor {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} :
    AnalyticSet A ↔ ∃ F : Set (X × (ℕ → Bool)), IsGδ F ∧ A = Prod.fst '' F := by
  constructor
  · intro hA
    obtain ⟨C, hC_closed, rfl⟩ := isProjectiveSigma_one_iff_analyticSet.mpr hA
    let e : X × (ℕ → ℕ) → X × (ℕ → Bool) := Prod.map id baireToCantor
    have he : Topology.IsEmbedding e := Topology.IsEmbedding.id.prodMap isEmbedding_baireToCantor
    obtain ⟨K, hK_closed, hKe⟩ := he.isInducing.isClosed_iff.mp hC_closed
    have himg : e '' C = (Prod.snd ⁻¹' infinitelyManyTrue) ∩ K := by
      ext ⟨x, ω⟩
      constructor
      · rintro ⟨⟨x', α⟩, hCmem, hEq⟩
        simp only [e, Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        refine ⟨baireToCantor_mem_infinitelyManyTrue α, ?_⟩
        rw [← hKe] at hCmem
        exact hCmem
      · rintro ⟨hω, hKmem⟩
        refine ⟨(x, cantorToBaire ω), ?_, ?_⟩
        · rw [← hKe]
          simpa [e, baireToCantor_cantorToBaire hω] using hKmem
        · simp [e, baireToCantor_cantorToBaire hω]
    refine ⟨e '' C, ?_, ?_⟩
    · rw [himg]
      exact (isGδ_infinitelyManyTrue.preimage continuous_snd).inter hK_closed.isGδ
    · rw [image_image]
      rfl
  · rintro ⟨F, hF_gδ, rfl⟩
    have : PolishSpace F := hF_gδ.polishSpace
    have heq : Prod.fst '' F = Set.range (fun p : F ↦ p.val.1) := by
      ext x
      simp [mem_image, mem_range]
    rw [heq]
    exact analyticSet_range_of_polishSpace (continuous_fst.comp continuous_subtypeVal)

/-- **Analytic sets as Cantor-fiber projections of Borel sets**: in a Polish space `X` equipped
with its Borel $\sigma$-algebra, a subset `A ⊆ X` is analytic if and only if it is the
first-coordinate projection of a Borel measurable subset `F ⊆ X × (ℕ → Bool)`. -/
theorem analyticSet_iff_exists_measurableSet_cantor {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    AnalyticSet A ↔ ∃ F : Set (X × (ℕ → Bool)), MeasurableSet F ∧ A = Prod.fst '' F := by
  constructor
  · intro hA
    obtain ⟨F, hFgδ, hAF⟩ := analyticSet_iff_exists_isGδ_cantor.mp hA
    exact ⟨F, hFgδ.measurableSet, hAF⟩
  · rintro ⟨F, hF_meas, rfl⟩
    exact hF_meas.analyticSet.image_of_continuous continuous_fst

end AnalyticCantorProjection

section SuslinCantorProjection

universe u

/-- **Suslin's theorem in Cantor-fiber form**: every uncountable Polish space `X` contains a
non-Borel analytic subset `A ⊆ X` that is the first-coordinate projection of a $G_\delta$ (hence
Borel) subset `F ⊆ X × (ℕ → Bool)`. -/
theorem exists_not_measurableSet_and_isGδ_cantor_proj {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (hunc : ¬ (Set.univ : Set X).Countable) :
    ∃ (A : Set X) (F : Set (X × (ℕ → Bool))),
      ¬ MeasurableSet A ∧ AnalyticSet A ∧ IsGδ F ∧ MeasurableSet F ∧
        A = Prod.fst '' F := by
  obtain ⟨A, hAsig, hAnotpi⟩ := exists_isProjectiveSigma_not_isProjectivePi_of_polish hunc 1
  have hA_not_meas : ¬ MeasurableSet A := fun hAm ↦
    hAnotpi hAm.isProjectiveDelta_one.isProjectivePi
  have hA_an : AnalyticSet A := isProjectiveSigma_one_iff_analyticSet.mp hAsig
  obtain ⟨F, hFgδ, hAF⟩ := analyticSet_iff_exists_isGδ_cantor.mp hA_an
  exact ⟨A, F, hA_not_meas, hA_an, hFgδ, hFgδ.measurableSet, hAF⟩

/-- Subtype Cantor-set specialization of Suslin's theorem: if a subset `D ⊆ X` of a Borel space
`X` is homeomorphic to Cantor space `ℕ → Bool`, then `D` contains a non-Borel subset `A' ⊆ D`
that is the first-coordinate projection of a Borel subset `F' ⊆ D × (ℕ → Bool)`. -/
theorem exists_not_measurableSet_cantor_subtype_and_borel_proj {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {D : Set X} (hD : Nonempty (D ≃ₜ (ℕ → Bool))) :
    ∃ (A' : Set D) (F' : Set (D × (ℕ → Bool))),
      ¬ MeasurableSet A' ∧ MeasurableSet F' ∧ A' = Prod.fst '' F' := by
  obtain ⟨e⟩ := hD
  have : PolishSpace D := e.isClosedEmbedding.polishSpace
  have hunc : ¬ (Set.univ : Set D).Countable := by
    intro hcnt
    have hcntD : Countable D := Set.countable_univ_iff.mp hcnt
    have hcntC : Countable (ℕ → Bool) := e.symm.injective.countable
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
    have hnn := congrFun hn n
    cases h : f n n <;> simp [h] at hnn
  obtain ⟨A', F', hA', -, -, hF', hproj⟩ :=
    exists_not_measurableSet_and_isGδ_cantor_proj (X := D) hunc
  exact ⟨A', F', hA', hF', hproj⟩

/-- Ambient Cantor-set specialization of Suslin's theorem: if `D ⊆ X` is a subspace of a Hausdorff
Borel space `X` homeomorphic to Cantor space `ℕ → Bool`, then there exist a non-Borel subset
`A ⊆ D` and a Borel subset `F ⊆ D ×ˢ Set.univ` in `X × (ℕ → Bool)` with `A = Prod.fst '' F`. -/
theorem exists_not_measurableSet_subset_and_borel_cantor_proj {X : Type u} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {D : Set X}
    (hD : Nonempty (D ≃ₜ (ℕ → Bool))) :
    ∃ (A : Set X) (F : Set (X × (ℕ → Bool))),
      A ⊆ D ∧ ¬ MeasurableSet A ∧ F ⊆ D ×ˢ Set.univ ∧ MeasurableSet F ∧
        A = Prod.fst '' F := by
  obtain ⟨e⟩ := hD
  have hD_compact : IsCompact D := by
    have : CompactSpace D := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hD_closed : IsClosed D := hD_compact.isClosed
  obtain ⟨A', F', hA'_not_meas, hF'_meas, hproj⟩ :=
    exists_not_measurableSet_cantor_subtype_and_borel_proj (D := D) ⟨e⟩
  let ι : D × (ℕ → Bool) → X × (ℕ → Bool) := Prod.map ((↑) : D → X) id
  have hι_closed : Topology.IsClosedEmbedding ι :=
    hD_closed.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id
  have hι_meas : MeasurableEmbedding ι := hι_closed.measurableEmbedding
  refine ⟨((↑) : D → X) '' A', ι '' F', Subtype.coe_image_subset D A', ?_, ?_,
    hι_meas.measurableSet_image.mpr hF'_meas, ?_⟩
  · intro hA_meas
    have hpre : MeasurableSet (((↑) : D → X) ⁻¹' (((↑) : D → X) '' A')) :=
      measurable_subtypeVal hA_meas
    rw [preimage_image_eq A' Subtype.val_injective] at hpre
    exact hA'_not_meas hpre
  · rintro _ ⟨⟨x, ω⟩, -, rfl⟩
    exact ⟨x.property, trivial⟩
  · rw [hproj, image_image, image_image]
    rfl

end SuslinCantorProjection

section BaireCantorWitnesses

/-- Concrete witness: the run-length encoding of the constant zero sequence `fun _ ↦ 0` in Baire
space is the constant `true` sequence in Cantor space. -/
theorem baireToCantor_const_zero :
    baireToCantor (fun _ ↦ 0) = fun _ ↦ true := by
  funext n
  have hpos : baireTruePos (fun _ ↦ 0) n = n := by
    simp [baireTruePos_def]
  rw [← hpos]
  exact baireToCantor_baireTruePos (fun _ ↦ 0) n

/-- Concrete satisfiability witness for `infinitelyManyTrue`: the constant `true` sequence belongs
to `infinitelyManyTrue`. -/
theorem const_true_mem_infinitelyManyTrue : (fun _ : ℕ ↦ true) ∈ infinitelyManyTrue := by
  rw [← baireToCantor_const_zero]
  exact baireToCantor_mem_infinitelyManyTrue (fun _ ↦ 0)

/-- Concrete non-tautology witness for `infinitelyManyTrue`: the constant `false` sequence does not
belong to `infinitelyManyTrue`. -/
theorem const_false_notMem_infinitelyManyTrue : (fun _ : ℕ ↦ false) ∉ infinitelyManyTrue := by
  rw [mem_infinitelyManyTrue_iff]
  push Not
  exact ⟨0, fun _ _ ↦ by decide⟩

/-- Concrete non-vacuity witness on `ℝ`: there exist a non-Borel analytic subset `A ⊆ ℝ` and a
$G_\delta$ (hence Borel) subset `F ⊆ ℝ × (ℕ → Bool)` with `A = Prod.fst '' F`. -/
theorem exists_nontrivial_not_measurableSet_real_cantor_proj :
    ∃ (A : Set ℝ) (F : Set (ℝ × (ℕ → Bool))),
      ¬ MeasurableSet A ∧ AnalyticSet A ∧ IsGδ F ∧ MeasurableSet F ∧ A = Prod.fst '' F :=
  exists_not_measurableSet_and_isGδ_cantor_proj Cardinal.not_countable_real

end BaireCantorWitnesses

end Descriptive
