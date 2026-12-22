module

public import Mathlib.Data.PFun
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Baire Space Encodings and Partial Representations

Points of abstract spaces in computable analysis are encoded as sequences in Baire space `ℕ → ℕ`
(product of discrete topologies) via partial surjective representations `ρ : ⊆ (ℕ → ℕ) ↠ X`
modeled directly on `PFun` without totalized junk values outside `ρ.dom`. This module develops
Cantor sequence pairing, binary interleaving, head/tail shifts, double-sequence transposition,
prefix cylinder bases, discrete coordinate dispatch, the Limited Principle of Omniscience test
`Weihrauch.lpoFun`, partial surjective representations (`Weihrauch.Representation`), coinduced
final topologies and continuity, standard/product/sequence/sigma/coproduct representations, and the
Weihrauch jump (`Weihrauch.Representation.jump`, `Weihrauch.Representation.iterJump`).

## Main declarations

- `Weihrauch.unpairSeq`, `Weihrauch.pairSeq`, `Weihrauch.seqPairHomeomorph`, `Weihrauch.evenSubseq`,
  `Weihrauch.oddSubseq`, `Weihrauch.interleaveSeq`, `Weihrauch.interleaveHomeomorph`,
  `Weihrauch.prependNat`, `Weihrauch.tailSeq`, `Weihrauch.transposeSeq`,
  `Weihrauch.transposeHomeomorph`: Baire-space encodings and homeomorphisms.
- `Weihrauch.exists_cylinder_subset_of_isOpen`, `Weihrauch.exists_prefix_cylinder_subset_of_isOpen`,
  `Weihrauch.continuousOn_dispatch_nat_gen`, `Weihrauch.continuousOn_dispatch_nat`,
  `Weihrauch.tendsto_update_prefix_const`,
  `Weihrauch.lpoFun`, `Weihrauch.not_continuous_lpoFun`: cylinders, dispatch, and `lpoFun`.
- `Weihrauch.Representation`, `Weihrauch.Representation.IsName`, `Weihrauch.Representation.dom`,
  `Weihrauch.Representation.eval`, `Weihrauch.Representation.someName`,
  `Weihrauch.Representation.restrictDom`, `Weihrauch.Representation.ofDom`,
  `Weihrauch.Representation.ofTotal`, `Weihrauch.Representation.empty`,
  `Weihrauch.Representation.finalTopology`, `Weihrauch.Representation.IsContinuous`: partial
  surjective representations `⊆ (ℕ → ℕ) ↠ X` on `PFun`, final topology, and continuity.
- `Weihrauch.Representation.idBaire`, `Weihrauch.Representation.natRep`,
  `Weihrauch.Representation.boolRep`, `Weihrauch.Representation.cantorRep`,
  `Weihrauch.Representation.prod`, `Weihrauch.Representation.sum`,
  `Weihrauch.Representation.piNat`, `Weihrauch.Representation.seqRep`,
  `Weihrauch.Representation.finTupleSigma`, `Weihrauch.Representation.subtype`,
  `Weihrauch.Representation.coprodLeft`, `Weihrauch.Representation.jump`,
  `Weihrauch.Representation.iterJump`, `Weihrauch.Representation.finalTopology_jump`,
  `Weihrauch.Representation.not_isContinuous_jump_natRep`,
  `Weihrauch.Representation.nontrivial_of_representation`,
  `Weihrauch.Representation.instNontrivialNat`: standard, composite, and jump representations
  together with nontriviality witnesses.
-/

@[expose] public section

namespace Weihrauch

section BaireOperations

/-- Decode a sequence `w : ℕ → ℕ` into a countable family of sequences via `Nat.pair`. -/
def unpairSeq (w : ℕ → ℕ) (n k : ℕ) : ℕ := w (Nat.pair n k)

/-- Definitional unfolding of `unpairSeq w`. -/
lemma unpairSeq_def (w : ℕ → ℕ) : unpairSeq w = fun n k ↦ w (Nat.pair n k) := rfl

/-- Evaluation of `unpairSeq w` at indices `n` and `k`. -/
@[simp, grind =] lemma unpairSeq_apply (w : ℕ → ℕ) (n k : ℕ) : unpairSeq w n k = w (Nat.pair n k) :=
  rfl

/-- Encode a countable family of sequences `f : ℕ → ℕ → ℕ` into one sequence via `Nat.unpair`. -/
def pairSeq (f : ℕ → ℕ → ℕ) (m : ℕ) : ℕ := f (Nat.unpair m).1 (Nat.unpair m).2

/-- Definitional unfolding of `pairSeq f`. -/
lemma pairSeq_def (f : ℕ → ℕ → ℕ) : pairSeq f = fun m ↦ f (Nat.unpair m).1 (Nat.unpair m).2 := rfl

/-- Evaluation of `pairSeq f` at index `m`. -/
@[simp, grind =] lemma pairSeq_apply (f : ℕ → ℕ → ℕ) (m : ℕ) :
    pairSeq f m = f (Nat.unpair m).1 (Nat.unpair m).2 := rfl

/-- `unpairSeq` is a left inverse to `pairSeq`. -/
@[simp, grind =] lemma unpairSeq_pairSeq (f : ℕ → ℕ → ℕ) : unpairSeq (pairSeq f) = f := by
  ext; simp

/-- `pairSeq` is a left inverse to `unpairSeq`. -/
@[simp, grind =] lemma pairSeq_unpairSeq (w : ℕ → ℕ) : pairSeq (unpairSeq w) = w := by ext; simp

/-- The sequence unpairing map `unpairSeq : (ℕ → ℕ) → (ℕ → ℕ → ℕ)` is continuous. -/
theorem continuous_unpairSeq : Continuous unpairSeq :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

/-- The sequence pairing map `pairSeq : (ℕ → ℕ → ℕ) → (ℕ → ℕ)` is continuous. -/
theorem continuous_pairSeq : Continuous pairSeq := continuous_pi fun m ↦
  (continuous_apply (Nat.unpair m).2).comp (continuous_apply (Nat.unpair m).1)

/-- Homeomorphism `(ℕ → ℕ → ℕ) ≃ₜ (ℕ → ℕ)` induced by Cantor pairing `pairSeq` and `unpairSeq`. -/
def seqPairHomeomorph : (ℕ → ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  ⟨⟨pairSeq, unpairSeq, unpairSeq_pairSeq, pairSeq_unpairSeq⟩, continuous_pairSeq,
    continuous_unpairSeq⟩

/-- Forward evaluation of `seqPairHomeomorph` equals `pairSeq`. -/
@[simp, grind =] lemma seqPairHomeomorph_apply (f : ℕ → ℕ → ℕ) : seqPairHomeomorph f = pairSeq f :=
  rfl

/-- Inverse evaluation of `seqPairHomeomorph` equals `unpairSeq`. -/
@[simp, grind =] lemma seqPairHomeomorph_symm_apply (w : ℕ → ℕ) :
    seqPairHomeomorph.symm w = unpairSeq w := rfl

/-- Even-index subsequence of a sequence in Baire space: `evenSubseq w n = w (2 * n)`. -/
def evenSubseq (w : ℕ → ℕ) (n : ℕ) : ℕ := w (2 * n)

/-- Definitional unfolding of `evenSubseq w`. -/
lemma evenSubseq_def (w : ℕ → ℕ) : evenSubseq w = fun n ↦ w (2 * n) := rfl

/-- Evaluation of `evenSubseq w` at index `n`. -/
@[simp, grind =] lemma evenSubseq_apply (w : ℕ → ℕ) (n : ℕ) : evenSubseq w n = w (2 * n) := rfl

/-- The even-subsequence projection `evenSubseq : (ℕ → ℕ) → (ℕ → ℕ)` is continuous. -/
theorem continuous_evenSubseq : Continuous evenSubseq := continuous_pi fun _ ↦ continuous_apply _

/-- Odd-index subsequence of a sequence in Baire space: `oddSubseq w n = w (2 * n + 1)`. -/
def oddSubseq (w : ℕ → ℕ) (n : ℕ) : ℕ := w (2 * n + 1)

/-- Definitional unfolding of `oddSubseq w`. -/
lemma oddSubseq_def (w : ℕ → ℕ) : oddSubseq w = fun n ↦ w (2 * n + 1) := rfl

/-- Evaluation of `oddSubseq w` at index `n`. -/
@[simp, grind =] lemma oddSubseq_apply (w : ℕ → ℕ) (n : ℕ) : oddSubseq w n = w (2 * n + 1) := rfl

/-- The odd-subsequence projection `oddSubseq : (ℕ → ℕ) → (ℕ → ℕ)` is continuous. -/
theorem continuous_oddSubseq : Continuous oddSubseq := continuous_pi fun _ ↦ continuous_apply _

/-- Binary interleaving of two sequences: `u n` at index `2 * n` and `v n` at `2 * n + 1`. -/
def interleaveSeq (u v : ℕ → ℕ) (m : ℕ) : ℕ := if m % 2 = 0 then u (m / 2) else v (m / 2)

/-- Definitional unfolding of `interleaveSeq u v`. -/
lemma interleaveSeq_def (u v : ℕ → ℕ) :
    interleaveSeq u v = fun m ↦ if m % 2 = 0 then u (m / 2) else v (m / 2) := rfl

/-- Value of `interleaveSeq u v` at even index `2 * n`. -/
@[simp, grind =] lemma interleaveSeq_even (u v : ℕ → ℕ) (n : ℕ) : interleaveSeq u v (2 * n) = u n :=
  by simp [interleaveSeq]

/-- Value of `interleaveSeq u v` at odd index `2 * n + 1`. -/
@[simp, grind =] lemma interleaveSeq_odd (u v : ℕ → ℕ) (n : ℕ) :
    interleaveSeq u v (2 * n + 1) = v n := by
  have hmod : (2 * n + 1) % 2 = 1 := (by omega); have hdiv : (2 * n + 1) / 2 = n := (by omega)
  simp [interleaveSeq, hmod, hdiv]

/-- Extracting the even subsequence from `interleaveSeq u v` recovers `u`. -/
@[simp, grind =] lemma evenSubseq_interleaveSeq (u v : ℕ → ℕ) :
    evenSubseq (interleaveSeq u v) = u := by ext; simp

/-- Extracting the odd subsequence from `interleaveSeq u v` recovers `v`. -/
@[simp, grind =] lemma oddSubseq_interleaveSeq (u v : ℕ → ℕ) : oddSubseq (interleaveSeq u v) = v :=
  by ext; simp

/-- Interleaving `evenSubseq w` and `oddSubseq w` reconstructs `w`. -/
@[simp, grind =] lemma interleaveSeq_evenSubseq_oddSubseq (w : ℕ → ℕ) :
    interleaveSeq (evenSubseq w) (oddSubseq w) = w := by
  ext m; by_cases h : m % 2 = 0
  · have hm : 2 * (m / 2) = m := (by omega); simp [interleaveSeq, h, hm]
  · have hm : 2 * (m / 2) + 1 = m := (by omega); simp [interleaveSeq, h, hm]

/-- Binary interleaving `(u, v) ↦ interleaveSeq u v` is continuous on `(ℕ → ℕ) × (ℕ → ℕ)`. -/
theorem continuous_interleaveSeq :
    Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ interleaveSeq p.1 p.2) := by
  refine continuous_pi fun m ↦ ?_; by_cases h : m % 2 = 0
  · simpa [interleaveSeq, h, Function.comp_def] using (continuous_apply (m / 2)).comp continuous_fst
  · simpa [interleaveSeq, h, Function.comp_def] using (continuous_apply (m / 2)).comp continuous_snd

/-- Homeomorphism `((ℕ → ℕ) × (ℕ → ℕ)) ≃ₜ (ℕ → ℕ)` induced by binary sequence interleaving. -/
def interleaveHomeomorph : ((ℕ → ℕ) × (ℕ → ℕ)) ≃ₜ (ℕ → ℕ) :=
  ⟨⟨fun p ↦ interleaveSeq p.1 p.2, fun w ↦ (evenSubseq w, oddSubseq w),
    fun p ↦ Prod.ext (evenSubseq_interleaveSeq p.1 p.2) (oddSubseq_interleaveSeq p.1 p.2),
    interleaveSeq_evenSubseq_oddSubseq⟩,
    continuous_interleaveSeq, continuous_evenSubseq.prodMk continuous_oddSubseq⟩

/-- Forward evaluation of `interleaveHomeomorph` equals `interleaveSeq p.1 p.2`. -/
@[simp, grind =] lemma interleaveHomeomorph_apply (p : (ℕ → ℕ) × (ℕ → ℕ)) :
    interleaveHomeomorph p = interleaveSeq p.1 p.2 := rfl

/-- Inverse evaluation of `interleaveHomeomorph` equals `(evenSubseq w, oddSubseq w)`. -/
@[simp, grind =] lemma interleaveHomeomorph_symm_apply (w : ℕ → ℕ) :
    interleaveHomeomorph.symm w = (evenSubseq w, oddSubseq w) := rfl

/-- Binary interleaving of two maps continuous on `D ⊆ Z` is continuous on `D`. -/
theorem continuousOn_interleaveSeq {Z : Type*} [TopologicalSpace Z] {D : Set Z}
    {f g : Z → (ℕ → ℕ)} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun z ↦ interleaveSeq (f z) (g z)) D :=
  continuous_interleaveSeq.comp_continuousOn (hf.prodMk hg)

/-- Prepend a natural number `k` at index `0` before a sequence `v : ℕ → ℕ`. -/
def prependNat (k : ℕ) (v : ℕ → ℕ) : ℕ → ℕ | 0 => k | n + 1 => v n

/-- Drop index `0` of a sequence `u : ℕ → ℕ`, returning `n ↦ u (n + 1)`. -/
def tailSeq (u : ℕ → ℕ) : ℕ → ℕ := fun n ↦ u (n + 1)

/-- Head value of `prependNat k v` at index `0`. -/
@[simp, grind =] lemma prependNat_zero (k : ℕ) (v : ℕ → ℕ) : prependNat k v 0 = k := rfl

/-- Shifted value of `prependNat k v` at index `n + 1`. -/
@[simp, grind =] lemma prependNat_succ (k : ℕ) (v : ℕ → ℕ) (n : ℕ) : prependNat k v (n + 1) = v n :=
  rfl

/-- Definitional unfolding of `tailSeq u`. -/
lemma tailSeq_def (u : ℕ → ℕ) : tailSeq u = fun n ↦ u (n + 1) := rfl

/-- Evaluation of `tailSeq u` at index `n`. -/
@[simp, grind =] lemma tailSeq_apply (u : ℕ → ℕ) (n : ℕ) : tailSeq u n = u (n + 1) := rfl

/-- Taking the tail after `prependNat k v` recovers `v`. -/
@[simp, grind =] lemma tailSeq_prependNat (k : ℕ) (v : ℕ → ℕ) : tailSeq (prependNat k v) = v := rfl

/-- Prepending `u 0` to `tailSeq u` reconstructs `u`. -/
@[simp, grind =] lemma prependNat_zero_tailSeq (u : ℕ → ℕ) :
    prependNat (u 0) (tailSeq u) = u := by ext (_ | n) <;> rfl

/-- For every `k : ℕ`, prepending `k` via `prependNat k` is continuous on Baire space. -/
theorem continuous_prependNat (k : ℕ) : Continuous (prependNat k) :=
  continuous_pi fun | 0 => continuous_const | m + 1 => continuous_apply m

/-- The tail shift `tailSeq` is continuous on Baire space. -/
theorem continuous_tailSeq : Continuous tailSeq := continuous_pi fun n ↦ continuous_apply (n + 1)

/-- Involutive sequence transposition swapping outer and inner `unpairSeq` indices. -/
def transposeSeq (w : ℕ → ℕ) : ℕ → ℕ := pairSeq fun i ↦ pairSeq fun j ↦ unpairSeq (unpairSeq w j) i

/-- Definitional unfolding of `transposeSeq w`. -/
lemma transposeSeq_def (w : ℕ → ℕ) :
    transposeSeq w = pairSeq fun i ↦ pairSeq fun j ↦ unpairSeq (unpairSeq w j) i := rfl

/-- Unpairing `transposeSeq w` at index `i` yields the paired `i`-th column of `w`. -/
@[simp] lemma unpairSeq_transposeSeq (w : ℕ → ℕ) (i : ℕ) : unpairSeq (transposeSeq w) i =
    pairSeq fun j ↦ unpairSeq (unpairSeq w j) i := by simp [transposeSeq]

/-- Double unpairing after `transposeSeq` swaps the two outer sequence indices. -/
lemma unpairSeq_unpairSeq_transposeSeq (w : ℕ → ℕ) (i j : ℕ) :
    unpairSeq (unpairSeq (transposeSeq w) i) j = unpairSeq (unpairSeq w j) i := by simp

/-- Sequence transposition `transposeSeq` is an involution. -/
@[simp, grind =] lemma transposeSeq_transposeSeq (w : ℕ → ℕ) : transposeSeq (transposeSeq w) = w :=
  by ext m; simp [transposeSeq]

/-- The sequence transposition `transposeSeq : (ℕ → ℕ) → (ℕ → ℕ)` is continuous. -/
theorem continuous_transposeSeq : Continuous transposeSeq :=
  continuous_pairSeq.comp (continuous_pi fun i ↦ continuous_pairSeq.comp (continuous_pi fun j ↦
    ((continuous_apply i).comp continuous_unpairSeq).comp
      ((continuous_apply j).comp continuous_unpairSeq)))

/-- Self-inverse homeomorphism `(ℕ → ℕ) ≃ₜ (ℕ → ℕ)` induced by `transposeSeq`. -/
def transposeHomeomorph : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  ⟨⟨transposeSeq, transposeSeq, transposeSeq_transposeSeq, transposeSeq_transposeSeq⟩,
    continuous_transposeSeq, continuous_transposeSeq⟩

/-- Forward evaluation of `transposeHomeomorph` equals `transposeSeq`. -/
@[simp, grind =] lemma transposeHomeomorph_apply (w : ℕ → ℕ) :
    transposeHomeomorph w = transposeSeq w := rfl

/-- Inverse evaluation of `transposeHomeomorph` equals `transposeSeq`. -/
@[simp, grind =] lemma transposeHomeomorph_symm_apply (w : ℕ → ℕ) :
    transposeHomeomorph.symm w = transposeSeq w := rfl

/-- Convergence of `unpairSeq w` to `q` in Baire space is equivalent to convergence of each
transposed column `unpairSeq (unpairSeq (transposeSeq w) n)` to `unpairSeq q n`. -/
theorem tendsto_unpairSeq_transposeSeq_iff {w q : ℕ → ℕ} :
    Filter.Tendsto (unpairSeq w) Filter.atTop (nhds q) ↔ ∀ n,
      Filter.Tendsto (unpairSeq (unpairSeq (transposeSeq w) n)) Filter.atTop
        (nhds (unpairSeq q n)) := by
  simp only [tendsto_pi_nhds, unpairSeq_unpairSeq_transposeSeq]
  exact ⟨fun h n m ↦ by simpa [unpairSeq] using h (Nat.pair n m),
    fun h k ↦ by simpa [unpairSeq, Nat.pair_unpair] using h (Nat.unpair k).1 (Nat.unpair k).2⟩

/-- Every point `u` in an open subset `W ⊆ (ℕ → ℕ)` admits a cylinder `PiNat.cylinder u n ⊆ W`. -/
theorem exists_cylinder_subset_of_isOpen {W : Set (ℕ → ℕ)} (hW : IsOpen W) {u : ℕ → ℕ}
    (hu : u ∈ W) : ∃ n : ℕ, PiNat.cylinder u n ⊆ W := by
  rw [isOpen_pi_iff] at hW; rcases hW u hu with ⟨I, t, ht_mem, h_sub⟩
  refine ⟨I.sup id + 1, fun v hv ↦ h_sub fun i hi ↦ ?_⟩
  exact (hv i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))).symm ▸ (ht_mem i hi).2

/-- Every `u` in an open `W ⊆ (ℕ → ℕ)` admits a prefix cylinder `{v | ∀ k < n, v k = u k} ⊆ W`. -/
theorem exists_prefix_cylinder_subset_of_isOpen {W : Set (ℕ → ℕ)} (hW : IsOpen W) {u : ℕ → ℕ}
    (hu : u ∈ W) : ∃ n : ℕ, {v : ℕ → ℕ | ∀ k < n, v k = u k} ⊆ W :=
  exists_cylinder_subset_of_isOpen hW hu

/-- Clopen coordinate-dispatch into a topological space `Z`: if `c : (ℕ → ℕ) → ℕ` is continuous on
`D`, each `f n` is continuous on `{u ∈ D | c u = n}`, and `F u = f (c u) u` on `D`, then `F` is
continuous on `D`. -/
theorem continuousOn_dispatch_nat_gen {Z : Type*} [TopologicalSpace Z] {D : Set (ℕ → ℕ)}
    {c : (ℕ → ℕ) → ℕ} (hc : ContinuousOn c D) {f : ℕ → (ℕ → ℕ) → Z}
    (hf : ∀ n, ContinuousOn (f n) {u : ℕ → ℕ | u ∈ D ∧ c u = n}) {F : (ℕ → ℕ) → Z}
    (hF : ∀ u ∈ D, F u = f (c u) u) : ContinuousOn F D := fun u₀ hu₀ ↦ by
  have h_mem : c ⁻¹' ({c u₀} : Set ℕ) ∈ nhdsWithin u₀ D :=
    hc u₀ hu₀ ((isOpen_discrete ({c u₀} : Set ℕ)).mem_nhds rfl)
  have h_eq : nhdsWithin u₀ {u : ℕ → ℕ | u ∈ D ∧ c u = c u₀} = nhdsWithin u₀ D :=
    le_antisymm (nhdsWithin_mono u₀ fun _ hu ↦ hu.1)
      (le_inf inf_le_left
        (Filter.le_principal_iff.mpr (Filter.inter_mem self_mem_nhdsWithin h_mem)))
  have h_fn : ContinuousWithinAt (f (c u₀)) D u₀ := by
    have h0 := hf (c u₀) u₀ ⟨hu₀, rfl⟩
    rwa [ContinuousWithinAt, h_eq] at h0
  refine h_fn.congr_of_eventuallyEq ?_ (hF u₀ hu₀)
  filter_upwards [self_mem_nhdsWithin, h_mem] with u huD (hcu : c u = c u₀)
  rw [hF u huD, hcu]

/-- Dispatching `f` along continuous `c : (ℕ → ℕ) → ℕ` preserves `ContinuousOn` on `D`. -/
theorem continuousOn_dispatch_nat {D : Set (ℕ → ℕ)} {c : (ℕ → ℕ) → ℕ} (hc : Continuous c)
    {f : ℕ → (ℕ → ℕ) → (ℕ → ℕ)} (hf : ∀ n, ContinuousOn (f n) {u : ℕ → ℕ | u ∈ D ∧ c u = n}) :
    ContinuousOn (fun u ↦ f (c u) u) D := fun u₀ hu₀ ↦ by
  have h_nhds : c ⁻¹' ({c u₀} : Set ℕ) ∈ nhds u₀ :=
    ((isOpen_discrete ({c u₀} : Set ℕ)).preimage hc).mem_nhds rfl
  refine ((continuousWithinAt_inter h_nhds).mp (hf (c u₀) u₀ ⟨hu₀, rfl⟩)).congr_of_eventuallyEq
    ?_ rfl
  filter_upwards [nhdsWithin_le_nhds h_nhds] with u (hu : c u = c u₀); rw [hu]

/-- Replacing `n < m` of `fun _ ↦ q` by `r` still converges to `q` along `Filter.atTop`. -/
theorem tendsto_update_prefix_const (q r : ℕ → ℕ) (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ if n < m then r else q) Filter.atTop (nhds q) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [Filter.eventually_ge_atTop m] with n hn
  simp [Nat.not_lt.mpr hn]

/-- Boolean indicator of the zero sequence in Baire space (Limited Principle of Omniscience). -/
noncomputable def lpoFun (u : ℕ → ℕ) : Bool := by classical exact decide (u = fun _ ↦ 0)

/-- `lpoFun` evaluates to `true` on the all-zero sequence. -/
@[simp, grind =] theorem lpoFun_zero : lpoFun (fun _ ↦ 0) = true := by simp [lpoFun]

/-- `lpoFun u = true` if and only if `u` is the all-zero sequence. -/
@[simp, grind =] theorem lpoFun_eq_true_iff (u : ℕ → ℕ) : lpoFun u = true ↔ u = fun _ ↦ 0 := by
  simp [lpoFun]

/-- `lpoFun u = false` if and only if `u` has at least one nonzero coordinate. -/
@[simp, grind =] theorem lpoFun_eq_false_iff (u : ℕ → ℕ) : lpoFun u = false ↔ ∃ n, u n ≠ 0 := by
  simp [lpoFun, funext_iff]

/-- The Limited Principle of Omniscience indicator `lpoFun : (ℕ → ℕ) → Bool` is not continuous. -/
theorem not_continuous_lpoFun : ¬ Continuous lpoFun := fun h_cont ↦ by
  have h_open : IsOpen (lpoFun ⁻¹' ({true} : Set Bool)) :=
    (isOpen_discrete ({true} : Set Bool)).preimage h_cont
  rcases exists_prefix_cylinder_subset_of_isOpen h_open (by simp : (fun _ ↦ 0) ∈ _) with ⟨n, hn⟩
  let v : ℕ → ℕ := Function.update (fun _ : ℕ ↦ 0) n 1
  have hv_mem : v ∈ lpoFun ⁻¹' ({true} : Set Bool) := hn fun k hk ↦ by simp [v, Nat.ne_of_lt hk]
  have h_one : v n = 0 := congrFun ((lpoFun_eq_true_iff v).mp hv_mem) n; simp [v] at h_one

end BaireOperations

/-- A partial surjective representation `ρ : ⊆ (ℕ → ℕ) ↠ X` of `X` over Baire space, modeled on
`PFun` so no totalized default values exist outside `ρ.toPFun.Dom`. -/
structure Representation (X : Type*) where
  /-- Underlying partial function from Baire space `ℕ → ℕ` to `X`. -/
  toPFun : (ℕ → ℕ) →. X
  /-- Every element of `X` admits at least one valid name in Baire space. -/
  surjective : ∀ x : X, ∃ u : ℕ → ℕ, x ∈ toPFun u

namespace Representation

section Basic

variable {X : Type*}

/-- Coercion of a representation to its underlying partial function `(ℕ → ℕ) →. X`. -/
instance instCoeFun : CoeFun (Representation X) (fun _ ↦ (ℕ → ℕ) →. X) :=
  ⟨Representation.toPFun⟩

/-- Evaluating a constructed representation `Representation.mk f hf` at `u` returns `f u`. -/
@[simp] lemma mk_apply (f : (ℕ → ℕ) →. X) (hf : ∀ x : X, ∃ u : ℕ → ℕ, x ∈ f u) (u : ℕ → ℕ) :
    (Representation.mk f hf) u = f u := rfl

/-- Every point of `X` belongs to `ρ u` for some `u : ℕ → ℕ`. -/
theorem exists_mem (ρ : Representation X) (x : X) : ∃ u : ℕ → ℕ, x ∈ ρ u := ρ.surjective x

/-- Predicate stating that `u : ℕ → ℕ` is a `ρ`-name of `x : X`. -/
def IsName (ρ : Representation X) (u : ℕ → ℕ) (x : X) : Prop := x ∈ ρ.toPFun u

/-- Definitional unfolding of `ρ.IsName u x`. -/
lemma isName_def (ρ : Representation X) (u : ℕ → ℕ) (x : X) : ρ.IsName u x = (x ∈ ρ.toPFun u) := rfl

/-- Characterization of `ρ.IsName u x` via coerced partial-function membership `x ∈ ρ u`. -/
lemma isName_iff_mem (ρ : Representation X) {u : ℕ → ℕ} {x : X} : ρ.IsName u x ↔ x ∈ ρ u := Iff.rfl

/-- Two representations of `X` are equal if and only if they have the same naming relation. -/
@[ext] theorem ext {ρ₁ ρ₂ : Representation X} (h : ∀ u x, ρ₁.IsName u x ↔ ρ₂.IsName u x) :
    ρ₁ = ρ₂ := by cases ρ₁; cases ρ₂; congr; ext u x; exact h u x

/-- Pointwise membership extensionality for representations. -/
theorem ext_mem_iff {ρ₁ ρ₂ : Representation X} : ρ₁ = ρ₂ ↔ ∀ u x, x ∈ ρ₁ u ↔ x ∈ ρ₂ u :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, fun h ↦ ext h⟩

/-- Domain `ρ.dom ⊆ (ℕ → ℕ)` of valid names for a representation `ρ`. -/
def dom (ρ : Representation X) : Set (ℕ → ℕ) := ρ.toPFun.Dom

/-- Definitional unfolding of `ρ.dom`. -/
lemma dom_def (ρ : Representation X) : ρ.dom = ρ.toPFun.Dom := rfl

/-- A sequence `u` belongs to `ρ.dom` if and only if it is a `ρ`-name of some `x : X`. -/
@[simp, grind =] theorem mem_dom_iff (ρ : Representation X) {u : ℕ → ℕ} :
    u ∈ ρ.dom ↔ ∃ x, ρ.IsName u x := PFun.mem_dom ρ.toPFun u

/-- Any `ρ`-name of a point `x : X` belongs to `ρ.dom`. -/
theorem IsName.mem_dom {ρ : Representation X} {u : ℕ → ℕ} {x : X} (h : ρ.IsName u x) :
    u ∈ ρ.dom := (ρ.mem_dom_iff).mpr ⟨x, h⟩

/-- Each name `u : ℕ → ℕ` encodes at most one point of `X` under `ρ`. -/
theorem IsName.unique {ρ : Representation X} {u : ℕ → ℕ} {x₁ x₂ : X}
    (h₁ : ρ.IsName u x₁) (h₂ : ρ.IsName u x₂) : x₁ = x₂ := Part.mem_unique h₁ h₂

/-- Evaluate a representation `ρ` on a sequence `u` given a proof `hu : u ∈ ρ.dom`. -/
def eval (ρ : Representation X) (u : ℕ → ℕ) (hu : u ∈ ρ.dom) : X := ρ.toPFun.fn u hu

/-- Definitional unfolding of `ρ.eval u hu`. -/
lemma eval_def (ρ : Representation X) (u : ℕ → ℕ) (hu : u ∈ ρ.dom) :
    ρ.eval u hu = ρ.toPFun.fn u hu := rfl

/-- Evaluating `ρ` at `u ∈ ρ.dom` produces the unique point named by `u`. -/
theorem isName_eval (ρ : Representation X) {u : ℕ → ℕ} (hu : u ∈ ρ.dom) :
    ρ.IsName u (ρ.eval u hu) := Part.get_mem hu

/-- If `u` is a `ρ`-name of `x`, then `ρ.eval u hu = x`. -/
theorem IsName.eval_eq {ρ : Representation X} {u : ℕ → ℕ} {x : X}
    (h : ρ.IsName u x) (hu : u ∈ ρ.dom) : ρ.eval u hu = x := Part.get_eq_of_mem h hu

/-- Characterization of `ρ.IsName u x` via domain membership and `ρ.eval`. -/
theorem isName_iff_eval (ρ : Representation X) {u : ℕ → ℕ} {x : X} :
    ρ.IsName u x ↔ ∃ hu : u ∈ ρ.dom, ρ.eval u hu = x := Iff.rfl

/-- Every point `x : X` admits at least one `ρ`-name in Baire space. -/
theorem exists_isName (ρ : Representation X) (x : X) : ∃ u, ρ.IsName u x := ρ.surjective x

/-- Classical choice of a `ρ`-name for `x : X`. -/
noncomputable def someName (ρ : Representation X) (x : X) : ℕ → ℕ := (ρ.exists_isName x).choose

/-- The chosen sequence `ρ.someName x` is a `ρ`-name of `x`. -/
@[simp] theorem isName_someName (ρ : Representation X) (x : X) :
    ρ.IsName (ρ.someName x) x := (ρ.exists_isName x).choose_spec

/-- The chosen name `ρ.someName x` belongs to `ρ.dom`. -/
theorem someName_mem_dom (ρ : Representation X) (x : X) : ρ.someName x ∈ ρ.dom :=
  (ρ.isName_someName x).mem_dom

/-- Total restriction `ρ.restrictDom : ρ.dom → X` of `ρ` to its domain subtype. -/
def restrictDom (ρ : Representation X) (u : ρ.dom) : X := ρ.eval u.val u.property

/-- Definitional unfolding of `ρ.restrictDom u`. -/
lemma restrictDom_def (ρ : Representation X) (u : ρ.dom) : ρ.restrictDom u =
    ρ.eval u.val u.property := rfl

/-- Evaluation of `ρ.restrictDom` at `u : ρ.dom`. -/
@[simp] theorem restrictDom_apply (ρ : Representation X) (u : ρ.dom) :
    ρ.restrictDom u = ρ.eval u.val u.property := rfl

/-- For every `u : ρ.dom`, `u.1` is a `ρ`-name of `ρ.restrictDom u`. -/
theorem isName_restrictDom (ρ : Representation X) (u : ρ.dom) :
    ρ.IsName u.val (ρ.restrictDom u) := ρ.isName_eval u.property

/-- The domain restriction `ρ.restrictDom : ρ.dom → X` is surjective. -/
theorem surjective_restrictDom (ρ : Representation X) : Function.Surjective ρ.restrictDom :=
  fun x ↦ ⟨⟨ρ.someName x, ρ.someName_mem_dom x⟩, (ρ.isName_someName x).eval_eq _⟩

/-- Construct a representation of `X` from `D : Set (ℕ → ℕ)` and a surjection `f : D → X`. -/
def ofDom (D : Set (ℕ → ℕ)) (f : D → X) (hf : Function.Surjective f) : Representation X where
  toPFun u := ⟨u ∈ D, fun hu ↦ f ⟨u, hu⟩⟩
  surjective x := by rcases hf x with ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩

/-- The domain of `ofDom D f hf` is `D`. -/
@[simp] theorem ofDom_dom (D : Set (ℕ → ℕ)) (f : D → X) (hf : Function.Surjective f) :
    (ofDom D f hf).dom = D := rfl

/-- Characterization of naming under `ofDom D f hf`. -/
@[simp] theorem isName_ofDom_iff (D : Set (ℕ → ℕ)) (f : D → X) (hf : Function.Surjective f)
    {u : ℕ → ℕ} {x : X} : (ofDom D f hf).IsName u x ↔ ∃ hu : u ∈ D, f ⟨u, hu⟩ = x := Iff.rfl

/-- The domain restriction of `ofDom D f hf` equals `f`. -/
@[simp] theorem restrictDom_ofDom (D : Set (ℕ → ℕ)) (f : D → X) (hf : Function.Surjective f) :
    (ofDom D f hf).restrictDom = f := rfl

/-- Construct a total representation of `X` from a surjective map `f : (ℕ → ℕ) → X`. -/
def ofTotal (f : (ℕ → ℕ) → X) (hf : Function.Surjective f) : Representation X where
  toPFun := PFun.lift f
  surjective x := by rcases hf x with ⟨u, rfl⟩; exact ⟨u, trivial, rfl⟩

/-- The domain of a total representation `ofTotal f hf` is `Set.univ`. -/
@[simp] theorem ofTotal_dom (f : (ℕ → ℕ) → X) (hf : Function.Surjective f) :
    (ofTotal f hf).dom = Set.univ := rfl

/-- Characterization of naming under `ofTotal f hf`. -/
@[simp] theorem isName_ofTotal_iff (f : (ℕ → ℕ) → X) (hf : Function.Surjective f) {u : ℕ → ℕ}
    {x : X} : (ofTotal f hf).IsName u x ↔ f u = x := by simp [ofTotal, IsName, PFun.lift, eq_comm]

/-- Canonical empty-domain representation of an empty type `X`. -/
def empty [IsEmpty X] : Representation X where
  toPFun _ := Part.none
  surjective x := IsEmpty.elim ‹IsEmpty X› x

/-- The domain of the empty representation on an empty type `X` is `∅`. -/
@[simp] theorem empty_dom [IsEmpty X] : (empty : Representation X).dom = ∅ := by
  ext; simp [empty, dom, PFun.Dom]

/-- On any nontrivial carrier `X`, no sequence names every element of `X`. -/
theorem exists_not_isName_of_nontrivial [Nontrivial X] (ρ : Representation X) :
    ∃ (u : ℕ → ℕ) (x : X), ¬ ρ.IsName u x := by
  rcases exists_pair_ne X with ⟨x₁, x₂, hne⟩
  exact ⟨ρ.someName x₁, x₂, fun h₂ ↦ hne ((ρ.isName_someName x₁).unique h₂)⟩

end Basic

section Topology

variable {X : Type*}

/-- Final topology on `X` coinduced from the subspace topology on `ρ.dom` via `ρ.restrictDom`. -/
@[instance_reducible] def finalTopology (ρ : Representation X) : TopologicalSpace X :=
  TopologicalSpace.coinduced ρ.restrictDom instTopologicalSpaceSubtype

/-- A set `U ⊆ X` is open in `ρ.finalTopology` iff `ρ.restrictDom ⁻¹' U` is open in `ρ.dom`. -/
theorem isOpen_finalTopology_iff (ρ : Representation X) (U : Set X) :
    @IsOpen X ρ.finalTopology U ↔ IsOpen (ρ.restrictDom ⁻¹' U) := Iff.rfl

/-- The domain restriction `ρ.restrictDom` is continuous with respect to `ρ.finalTopology`. -/
theorem continuous_restrictDom_finalTopology (ρ : Representation X) :
    @Continuous ρ.dom X instTopologicalSpaceSubtype ρ.finalTopology ρ.restrictDom :=
  continuous_coinduced_rng

/-- Continuity of a representation `ρ` into a topological space `X` (`Continuous ρ.restrictDom`). -/
def IsContinuous [TopologicalSpace X] (ρ : Representation X) : Prop := Continuous ρ.restrictDom

/-- Definitional unfolding of `ρ.IsContinuous`. -/
lemma isContinuous_def [TopologicalSpace X] (ρ : Representation X) :
    ρ.IsContinuous = Continuous ρ.restrictDom := rfl

/-- A representation `ρ` is continuous iff `ρ.restrictDom` is continuous. -/
@[simp] theorem isContinuous_iff [TopologicalSpace X] (ρ : Representation X) :
    ρ.IsContinuous ↔ Continuous ρ.restrictDom := Iff.rfl

/-- Universal property of `ρ.finalTopology`: a map `g : X → Z` into a topological space `Z` is
continuous with respect to `ρ.finalTopology` iff `g ∘ ρ.restrictDom : ρ.dom → Z` is continuous. -/
theorem continuous_finalTopology_iff {Z : Type*} [TopologicalSpace Z] (ρ : Representation X)
    (g : X → Z) : @Continuous X Z ρ.finalTopology _ g ↔ Continuous (g ∘ ρ.restrictDom) :=
  let _ : TopologicalSpace X := ρ.finalTopology
  continuous_coinduced_dom

/-- Every representation is continuous with respect to its own final topology. -/
theorem isContinuous_finalTopology (ρ : Representation X) :
    @IsContinuous X ρ.finalTopology ρ := ρ.continuous_restrictDom_finalTopology

/-- A total representation `ofTotal f hf` is continuous if and only if `f` is continuous. -/
theorem isContinuous_ofTotal_iff [TopologicalSpace X] {f : (ℕ → ℕ) → X}
    (hf : Function.Surjective f) : (ofTotal f hf).IsContinuous ↔ Continuous f :=
  ⟨fun h ↦ h.comp (continuous_id.subtype_mk fun _ ↦ trivial),
    fun h ↦ h.comp continuous_subtypeVal⟩

end Topology

section Standard

/-- Identity representation on Baire space `ℕ → ℕ`. -/
def idBaire : Representation (ℕ → ℕ) := ofTotal id Function.surjective_id

/-- Evaluating `idBaire` at `u` returns `Part.some u`. -/
lemma idBaire_apply (u : ℕ → ℕ) : idBaire u = Part.some u := rfl

/-- The domain of `idBaire` is `Set.univ`. -/
@[simp] theorem idBaire_dom : idBaire.dom = Set.univ := rfl

/-- Characterization of naming under `idBaire`. -/
@[simp] theorem isName_idBaire_iff {u v : ℕ → ℕ} : idBaire.IsName u v ↔ u = v :=
  isName_ofTotal_iff id Function.surjective_id

/-- Characterization of membership in `idBaire u`. -/
@[simp] theorem mem_idBaire_iff {u v : ℕ → ℕ} : v ∈ idBaire u ↔ v = u :=
  (isName_idBaire_iff (u := u) (v := v)).trans eq_comm

/-- The identity representation `idBaire` on Baire space is continuous. -/
theorem isContinuous_idBaire : idBaire.IsContinuous :=
  (isContinuous_ofTotal_iff Function.surjective_id).mpr continuous_id

/-- The final topology of `idBaire` coincides with the product topology on `ℕ → ℕ`. -/
theorem finalTopology_idBaire :
    idBaire.finalTopology = (inferInstance : TopologicalSpace (ℕ → ℕ)) := by
  ext U; exact ⟨fun hU ↦ hU.preimage (continuous_id.subtype_mk fun _ ↦ trivial),
    fun hU ↦ hU.preimage isContinuous_idBaire⟩

/-- Standard discrete representation of `ℕ` decoding `u : ℕ → ℕ` to `u 0`. -/
def natRep : Representation ℕ := ofTotal (fun u ↦ u 0) fun n ↦ ⟨fun _ ↦ n, rfl⟩

/-- Evaluating `natRep` at `u` returns `Part.some (u 0)`. -/
lemma natRep_apply (u : ℕ → ℕ) : natRep u = Part.some (u 0) := rfl

/-- The domain of `natRep` is `Set.univ`. -/
@[simp] theorem natRep_dom : natRep.dom = Set.univ := rfl

/-- Characterization of naming under `natRep`. -/
@[simp] theorem isName_natRep_iff {u : ℕ → ℕ} {n : ℕ} : natRep.IsName u n ↔ u 0 = n :=
  isName_ofTotal_iff _ _

/-- Characterization of membership in `natRep u`. -/
@[simp] theorem mem_natRep_iff {u : ℕ → ℕ} {n : ℕ} : n ∈ natRep u ↔ n = u 0 :=
  (isName_natRep_iff (u := u) (n := n)).trans eq_comm

/-- The standard representation `natRep` of discrete `ℕ` is continuous. -/
theorem isContinuous_natRep : natRep.IsContinuous :=
  (isContinuous_ofTotal_iff _).mpr (continuous_apply 0)

/-- The final topology of `natRep` coincides with the discrete topology on `ℕ`. -/
theorem finalTopology_natRep : natRep.finalTopology = (inferInstance : TopologicalSpace ℕ) := by
  ext U; exact ⟨fun _ ↦ isOpen_discrete U, fun hU ↦ hU.preimage isContinuous_natRep⟩

/-- Standard discrete representation of `Bool` decoding `u : ℕ → ℕ` to `decide (u 0 = 0)`. -/
def boolRep : Representation Bool :=
  ofTotal (fun u ↦ decide (u 0 = 0)) fun | false => ⟨fun _ ↦ 1, rfl⟩ | true => ⟨fun _ ↦ 0, rfl⟩

/-- The domain of `boolRep` is `Set.univ`. -/
@[simp] theorem boolRep_dom : boolRep.dom = Set.univ := rfl

/-- Characterization of naming under `boolRep`. -/
@[simp] theorem isName_boolRep_iff {u : ℕ → ℕ} {b : Bool} :
    boolRep.IsName u b ↔ decide (u 0 = 0) = b := isName_ofTotal_iff _ _

/-- The standard representation `boolRep` of discrete `Bool` is continuous. -/
theorem isContinuous_boolRep : boolRep.IsContinuous :=
  (isContinuous_ofTotal_iff _).mpr
    ((continuous_of_discreteTopology (f := fun n : ℕ ↦ decide (n = 0))).comp (continuous_apply 0))

/-- The final topology of `boolRep` coincides with the discrete topology on `Bool`. -/
theorem finalTopology_boolRep :
    boolRep.finalTopology = (inferInstance : TopologicalSpace Bool) := by
  ext U; exact ⟨fun _ ↦ isOpen_discrete U, fun hU ↦ hU.preimage isContinuous_boolRep⟩

/-- Standard representation of Cantor space `ℕ → Bool` via `n ↦ decide (u n ≠ 0)`. -/
def cantorRep : Representation (ℕ → Bool) :=
  ofTotal (fun u n ↦ decide (u n ≠ 0)) fun x ↦
    ⟨fun n ↦ if x n then 1 else 0, funext fun n ↦ by cases h : x n <;> simp [h]⟩

/-- The domain of `cantorRep` is `Set.univ`. -/
@[simp] theorem cantorRep_dom : cantorRep.dom = Set.univ := rfl

/-- Characterization of naming under `cantorRep`. -/
@[simp] theorem isName_cantorRep_iff {u : ℕ → ℕ} {x : ℕ → Bool} :
    cantorRep.IsName u x ↔ (fun n ↦ decide (u n ≠ 0)) = x := isName_ofTotal_iff _ _

/-- The standard representation `cantorRep` of Cantor space `ℕ → Bool` is continuous. -/
theorem isContinuous_cantorRep : cantorRep.IsContinuous :=
  (isContinuous_ofTotal_iff _).mpr (continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun k : ℕ ↦ decide (k ≠ 0))).comp (continuous_apply n))

/-- Non-vacuity witness exhibiting an explicit `natRep`-name on `ℕ`. -/
theorem exists_isName_natRep : ∃ (u : ℕ → ℕ) (n : ℕ), natRep.IsName u n := ⟨fun _ ↦ 0, 0, by simp⟩

/-- Non-tautology witness exhibiting a non-name pair for `natRep` on `ℕ`. -/
theorem exists_not_isName_natRep : ∃ (u : ℕ → ℕ) (n : ℕ), ¬ natRep.IsName u n :=
  ⟨fun _ ↦ 0, 1, by simp⟩

end Standard

section Constructions

/-- Product representation `ρ.prod τ` of `X × Y` via `evenSubseq` and `oddSubseq` interleaving. -/
def prod {X Y : Type*} (ρ : Representation X) (τ : Representation Y) : Representation (X × Y) where
  toPFun w := ⟨evenSubseq w ∈ ρ.dom ∧ oddSubseq w ∈ τ.dom,
    fun h ↦ (ρ.eval (evenSubseq w) h.1, τ.eval (oddSubseq w) h.2)⟩
  surjective := fun ⟨x, y⟩ ↦ by
    rcases ρ.exists_isName x with ⟨u, hu⟩; rcases τ.exists_isName y with ⟨v, hv⟩
    have h₁ : ρ.IsName (evenSubseq (interleaveSeq u v)) x := by simpa using hu
    have h₂ : τ.IsName (oddSubseq (interleaveSeq u v)) y := by simpa using hv
    exact ⟨interleaveSeq u v, ⟨h₁.mem_dom, h₂.mem_dom⟩, Prod.ext (h₁.eval_eq _) (h₂.eval_eq _)⟩

/-- The domain of the product representation `ρ.prod τ`. -/
@[simp] theorem prod_dom {X Y : Type*} (ρ : Representation X) (τ : Representation Y) :
    (ρ.prod τ).dom = {w | evenSubseq w ∈ ρ.dom ∧ oddSubseq w ∈ τ.dom} := rfl

/-- Characterization of naming under the product representation `ρ.prod τ`. -/
@[simp] theorem isName_prod_iff {X Y : Type*} (ρ : Representation X) (τ : Representation Y)
    {w : ℕ → ℕ} {p : X × Y} :
    (ρ.prod τ).IsName w p ↔ ρ.IsName (evenSubseq w) p.1 ∧ τ.IsName (oddSubseq w) p.2 := by
  refine ⟨fun ⟨h, hp⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [← hp]; exact ⟨ρ.isName_eval h.1, τ.isName_eval h.2⟩
  · exact ⟨⟨h₁.mem_dom, h₂.mem_dom⟩, Prod.ext (h₁.eval_eq _) (h₂.eval_eq _)⟩

/-- Characterization of membership in `(ρ.prod τ) w`. -/
@[simp] theorem mem_prod_iff {X Y : Type*} {ρ : Representation X} {τ : Representation Y}
    {w : ℕ → ℕ} {p : X × Y} :
    p ∈ (ρ.prod τ) w ↔ p.1 ∈ ρ (evenSubseq w) ∧ p.2 ∈ τ (oddSubseq w) :=
  isName_prod_iff ρ τ

/-- Binary coproduct representation `ρ.sum τ` of `X ⊕ Y`: tag `0` on `u 0` names `Sum.inl` via
`ρ` on `tailSeq u`, and tag `1` names `Sum.inr` via `τ` on `tailSeq u`. -/
def sum {X Y : Type*} (ρ : Representation X) (τ : Representation Y) :
    Representation (X ⊕ Y) where
  toPFun u :=
    match u 0 with
    | 0 => (ρ.toPFun (tailSeq u)).map Sum.inl
    | 1 => (τ.toPFun (tailSeq u)).map Sum.inr
    | _ + 2 => Part.none
  surjective
    | Sum.inl x => by
      rcases ρ.exists_isName x with ⟨u, hu⟩
      exact ⟨prependNat 0 u, Part.mem_map Sum.inl hu⟩
    | Sum.inr y => by
      rcases τ.exists_isName y with ⟨v, hv⟩
      exact ⟨prependNat 1 v, Part.mem_map Sum.inr hv⟩

/-- Definitional unfolding of `(ρ.sum τ) u`. -/
lemma sum_apply_def {X Y : Type*} (ρ : Representation X) (τ : Representation Y) (u : ℕ → ℕ) :
    (ρ.sum τ) u =
      match u 0 with
      | 0 => (ρ.toPFun (tailSeq u)).map Sum.inl
      | 1 => (τ.toPFun (tailSeq u)).map Sum.inr
      | _ + 2 => Part.none := rfl

/-- Characterization of naming under the binary coproduct representation `ρ.sum τ`. -/
@[simp] theorem isName_sum_iff {X Y : Type*} (ρ : Representation X) (τ : Representation Y)
    {u : ℕ → ℕ} {z : X ⊕ Y} :
    (ρ.sum τ).IsName u z ↔
      (u 0 = 0 ∧ ∃ x, ρ.IsName (tailSeq u) x ∧ z = Sum.inl x) ∨
        (u 0 = 1 ∧ ∃ y, τ.IsName (tailSeq u) y ∧ z = Sum.inr y) := by
  simp only [IsName, sum]
  cases h0 : u 0 with
  | zero =>
    simp only [Part.mem_map_iff, true_and, zero_ne_one, false_and, or_false]
    exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, hzx.symm⟩, fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, hzx.symm⟩⟩
  | succ k =>
    cases k with
    | zero =>
      simp only [Part.mem_map_iff, Nat.succ_ne_zero, false_and, true_and, false_or]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, hzy.symm⟩, fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, hzy.symm⟩⟩
    | succ m =>
      simp

/-- Characterization of membership in `(ρ.sum τ) u`. -/
@[simp] theorem mem_sum_iff {X Y : Type*} {ρ : Representation X} {τ : Representation Y}
    {u : ℕ → ℕ} {z : X ⊕ Y} :
    z ∈ (ρ.sum τ) u ↔
      (u 0 = 0 ∧ ∃ x, x ∈ ρ (tailSeq u) ∧ z = Sum.inl x) ∨
        (u 0 = 1 ∧ ∃ y, y ∈ τ (tailSeq u) ∧ z = Sum.inr y) :=
  isName_sum_iff ρ τ

/-- The domain of the binary coproduct representation `ρ.sum τ`. -/
@[simp] theorem sum_dom {X Y : Type*} (ρ : Representation X) (τ : Representation Y) :
    (ρ.sum τ).dom =
      {u | (u 0 = 0 ∧ tailSeq u ∈ ρ.dom) ∨ (u 0 = 1 ∧ tailSeq u ∈ τ.dom)} := by
  ext u
  simp only [mem_dom_iff, isName_sum_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨h0, x, hx, _⟩ | ⟨h1, y, hy, _⟩⟩
    · exact Or.inl ⟨h0, x, hx⟩
    · exact Or.inr ⟨h1, y, hy⟩
  · rintro (⟨h0, x, hx⟩ | ⟨h1, y, hy⟩)
    · exact ⟨Sum.inl x, Or.inl ⟨h0, x, hx, rfl⟩⟩
    · exact ⟨Sum.inr y, Or.inr ⟨h1, y, hy, rfl⟩⟩

/-- Countable product representation `piNat ρ` of `∀ n : ℕ, X n` via `unpairSeq`. -/
def piNat {X : ℕ → Type*} (ρ : ∀ n, Representation (X n)) : Representation (∀ n, X n) where
  toPFun w := ⟨∀ n, unpairSeq w n ∈ (ρ n).dom, fun h n ↦ (ρ n).eval (unpairSeq w n) (h n)⟩
  surjective x := by
    choose f hf using fun n ↦ (ρ n).exists_isName (x n)
    have hname : ∀ n, (ρ n).IsName (unpairSeq (pairSeq f) n) (x n) := fun n ↦ by simpa using hf n
    exact ⟨pairSeq f, fun n ↦ (hname n).mem_dom, funext fun n ↦ (hname n).eval_eq _⟩

/-- The domain of the countable product representation `piNat ρ`. -/
@[simp] theorem piNat_dom {X : ℕ → Type*} (ρ : ∀ n, Representation (X n)) :
    (piNat ρ).dom = {w | ∀ n, unpairSeq w n ∈ (ρ n).dom} := rfl

/-- Characterization of naming under the countable product representation `piNat ρ`. -/
@[simp] theorem isName_piNat_iff {X : ℕ → Type*} (ρ : ∀ n, Representation (X n))
    {w : ℕ → ℕ} {x : ∀ n, X n} :
    (piNat ρ).IsName w x ↔ ∀ n, (ρ n).IsName (unpairSeq w n) (x n) := by
  refine ⟨fun ⟨h, hx⟩ n ↦ hx ▸ (ρ n).isName_eval (h n), fun h ↦ ?_⟩
  exact ⟨fun n ↦ (h n).mem_dom, funext fun n ↦ (h n).eval_eq _⟩

/-- Characterization of membership in `piNat ρ w`. -/
@[simp] theorem mem_piNat_iff {X : ℕ → Type*} {ρ : ∀ n, Representation (X n)}
    {w : ℕ → ℕ} {x : ∀ n, X n} :
    x ∈ piNat ρ w ↔ ∀ n, x n ∈ ρ n (unpairSeq w n) :=
  isName_piNat_iff ρ

/-- Uniform countable sequence representation `ρ.seqRep` of `ℕ → X`. -/
def seqRep {X : Type*} (ρ : Representation X) : Representation (ℕ → X) := piNat fun _ ↦ ρ

/-- Definitional unfolding of `ρ.seqRep`. -/
lemma seqRep_def {X : Type*} (ρ : Representation X) : ρ.seqRep = piNat (fun _ ↦ ρ) := rfl

/-- The domain of the uniform countable sequence representation `ρ.seqRep`. -/
@[simp] theorem seqRep_dom {X : Type*} (ρ : Representation X) :
    ρ.seqRep.dom = {w | ∀ n, unpairSeq w n ∈ ρ.dom} := rfl

/-- Characterization of naming under the uniform sequence representation `ρ.seqRep`. -/
@[simp] theorem isName_seqRep_iff {X : Type*} (ρ : Representation X) {w : ℕ → ℕ} {x : ℕ → X} :
    ρ.seqRep.IsName w x ↔ ∀ n, ρ.IsName (unpairSeq w n) (x n) :=
  isName_piNat_iff fun _ ↦ ρ

/-- Characterization of membership in `ρ.seqRep w`. -/
@[simp] theorem mem_seqRep_iff {X : Type*} {ρ : Representation X} {w : ℕ → ℕ} {x : ℕ → X} :
    x ∈ ρ.seqRep w ↔ ∀ n, x n ∈ ρ (unpairSeq w n) :=
  mem_piNat_iff (ρ := fun _ ↦ ρ)

/-- Subspace representation `ρ.subtype P` of `{x : X // P x}` restricting `ρ` to names of points
satisfying `P`. -/
def subtype {X : Type*} (ρ : Representation X) (P : X → Prop) :
    Representation {x : X // P x} where
  toPFun u := ⟨∃ h : u ∈ ρ.dom, P (ρ.eval u h), fun h ↦ ⟨ρ.eval u h.1, h.2⟩⟩
  surjective := fun ⟨x, hx⟩ ↦ by
    rcases ρ.exists_isName x with ⟨u, hu⟩
    refine ⟨u, ⟨hu.mem_dom, ?_⟩, Subtype.ext (hu.eval_eq hu.mem_dom)⟩
    rwa [hu.eval_eq hu.mem_dom]

/-- Definitional unfolding of `(ρ.subtype P) u`. -/
lemma subtype_apply_def {X : Type*} (ρ : Representation X) (P : X → Prop) (u : ℕ → ℕ) :
    (ρ.subtype P) u = ⟨∃ h : u ∈ ρ.dom, P (ρ.eval u h), fun h ↦ ⟨ρ.eval u h.1, h.2⟩⟩ := rfl

/-- Characterization of naming under the subspace representation `ρ.subtype P`. -/
@[simp] theorem isName_subtype_iff {X : Type*} (ρ : Representation X) (P : X → Prop)
    {u : ℕ → ℕ} {x : {x : X // P x}} :
    (ρ.subtype P).IsName u x ↔ ρ.IsName u x.val := by
  refine ⟨fun ⟨h, hx⟩ ↦ hx ▸ ρ.isName_eval h.1, fun h ↦ ?_⟩
  refine ⟨⟨h.mem_dom, ?_⟩, Subtype.ext (h.eval_eq h.mem_dom)⟩
  rw [h.eval_eq h.mem_dom]
  exact x.property

/-- Characterization of membership in `(ρ.subtype P) u`. -/
@[simp] theorem mem_subtype_iff {X : Type*} {ρ : Representation X} {P : X → Prop}
    {u : ℕ → ℕ} {x : {x : X // P x}} :
    x ∈ (ρ.subtype P) u ↔ x.val ∈ ρ u :=
  isName_subtype_iff ρ P

/-- The domain of the subspace representation `ρ.subtype P`. -/
@[simp] theorem subtype_dom {X : Type*} (ρ : Representation X) (P : X → Prop) :
    (ρ.subtype P).dom = {u | ∃ x, P x ∧ ρ.IsName u x} := by
  ext u
  simp only [mem_dom_iff, isName_subtype_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨x, hx⟩, hname⟩ ↦ ⟨x, hx, hname⟩, fun ⟨x, hx, hname⟩ ↦ ⟨⟨x, hx⟩, hname⟩⟩

/-- Finite-tuple sigma representation `ρ.finTupleSigma` of `Σ n : ℕ, Fin n → X`. -/
def finTupleSigma {X : Type*} (ρ : Representation X) : Representation (Σ n : ℕ, Fin n → X) where
  toPFun w := ⟨∀ i : Fin (w 0), unpairSeq (tailSeq w) i.val ∈ ρ.dom,
    fun h ↦ ⟨w 0, fun i ↦ ρ.eval (unpairSeq (tailSeq w) i.val) (h i)⟩⟩
  surjective := fun ⟨n, x⟩ ↦ by
    choose u hu using fun i : Fin n ↦ ρ.exists_isName (x i)
    let w := prependNat n (pairSeq fun k ↦ if hk : k < n then u ⟨k, hk⟩ else fun _ ↦ 0)
    have hname : ∀ i : Fin n, ρ.IsName (unpairSeq (tailSeq w) i.val) (x i) := fun i ↦ by
      have hseq : unpairSeq (tailSeq w) i.val = u i := by simp [w, i.isLt]
      exact hseq ▸ hu i
    exact ⟨w, fun i ↦ (hname i).mem_dom,
      Sigma.ext rfl (heq_of_eq (funext fun i ↦ (hname i).eval_eq _))⟩

/-- The domain of the finite-tuple sigma representation `ρ.finTupleSigma`. -/
@[simp] theorem finTupleSigma_dom {X : Type*} (ρ : Representation X) :
    ρ.finTupleSigma.dom = {w | ∀ i : Fin (w 0), unpairSeq (tailSeq w) i.val ∈ ρ.dom} := rfl

/-- Characterization of naming under the finite-tuple sigma representation `ρ.finTupleSigma`. -/
@[simp] theorem isName_finTupleSigma_iff {X : Type*} (ρ : Representation X)
    {w : ℕ → ℕ} {p : Σ n : ℕ, Fin n → X} :
    ρ.finTupleSigma.IsName w p ↔
      p.1 = w 0 ∧ ∀ i : Fin p.1, ρ.IsName (unpairSeq (tailSeq w) i.val) (p.2 i) := by
  rcases p with ⟨n, x⟩; refine ⟨fun ⟨h, hp⟩ ↦ ?_, fun ⟨hn, hx⟩ ↦ ?_⟩
  · injection hp with hn hfun; subst hn; rw [heq_iff_eq] at hfun; subst hfun
    exact ⟨rfl, fun i ↦ ρ.isName_eval (h i)⟩
  · dsimp at hn hx; subst hn
    exact ⟨fun i ↦ (hx i).mem_dom, Sigma.ext rfl (heq_of_eq (funext fun i ↦ (hx i).eval_eq _))⟩

/-- Left-coproduct representation decoding `u` via `g : D → X` on `tailSeq u` when `u 0 = 0`, and
via `ρ` on `tailSeq u` when `u 0 ≠ 0`. -/
def coprodLeft {X : Type*} (D : Set (ℕ → ℕ)) (g : D → X) (ρ : Representation X) :
    Representation X where
  toPFun u :=
    if u 0 = 0 then ⟨tailSeq u ∈ D, fun hv ↦ g ⟨tailSeq u, hv⟩⟩ else ρ.toPFun (tailSeq u)
  surjective x := by
    rcases ρ.exists_isName x with ⟨v, hv⟩
    exact ⟨prependNat 1 v, by simpa [IsName] using hv⟩

/-- The domain of the left-coproduct representation `coprodLeft D g ρ`. -/
@[simp] theorem coprodLeft_dom {X : Type*} (D : Set (ℕ → ℕ)) (g : D → X) (ρ : Representation X) :
    (coprodLeft D g ρ).dom =
      {u | (u 0 = 0 ∧ tailSeq u ∈ D) ∨ (u 0 ≠ 0 ∧ tailSeq u ∈ ρ.dom)} := by
  ext u; by_cases hu : u 0 = 0 <;> simp [coprodLeft, dom, PFun.Dom, hu]

/-- Characterization of naming under `coprodLeft D g ρ`. -/
@[simp] theorem isName_coprodLeft_iff {X : Type*} (D : Set (ℕ → ℕ)) (g : D → X)
    (ρ : Representation X) {u : ℕ → ℕ} {x : X} :
    (coprodLeft D g ρ).IsName u x ↔
      (u 0 = 0 ∧ ∃ hv : tailSeq u ∈ D, g ⟨tailSeq u, hv⟩ = x) ∨
        (u 0 ≠ 0 ∧ ρ.IsName (tailSeq u) x) := by
  by_cases hu : u 0 = 0 <;> simp [coprodLeft, IsName, hu]

/-- Prepending `0` to `v ∈ D` yields a `coprodLeft D g ρ`-name of `g ⟨v, hv⟩`. -/
theorem isName_coprodLeft_prependNat_zero {X : Type*} (D : Set (ℕ → ℕ)) (g : D → X)
    (ρ : Representation X) {v : ℕ → ℕ} (hv : v ∈ D) :
    (coprodLeft D g ρ).IsName (prependNat 0 v) (g ⟨v, hv⟩) := by simp [hv]

/-- If `g : D → X` and `ρ` are continuous, then `coprodLeft D g ρ` is continuous. -/
theorem isContinuous_coprodLeft {X : Type*} [TopologicalSpace X] {D : Set (ℕ → ℕ)} {g : D → X}
    {ρ : Representation X} (hg : Continuous g) (hρ : ρ.IsContinuous) :
    (coprodLeft D g ρ).IsContinuous := by
  let σ := coprodLeft D g ρ
  rw [isContinuous_iff, continuous_iff_continuousAt]; intro u
  have hhead : Continuous (fun w : σ.dom ↦ w.val 0) :=
    (continuous_apply 0).comp continuous_subtypeVal
  have htail_sub : ∀ S : Set σ.dom, Continuous (fun w : S ↦ tailSeq w.val.val) := fun _ ↦
    continuous_tailSeq.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  by_cases hu0 : u.val 0 = 0
  · let U₀ : Set σ.dom := {w | w.val 0 = 0}
    have hmem : ∀ w : U₀, tailSeq w.val.val ∈ D := fun w ↦
      ((Set.ext_iff.mp (coprodLeft_dom D g ρ) w.val.val).mp w.val.property).elim And.right
        fun h ↦ False.elim (h.1 w.property)
    let φ₀ : U₀ → D := fun w ↦ ⟨tailSeq w.val.val, hmem w⟩
    have h_eq : U₀.domRestrict σ.restrictDom = g ∘ φ₀ := funext fun w ↦
      ((isName_coprodLeft_iff D g ρ).mpr (Or.inl ⟨w.property, hmem w, rfl⟩)).eval_eq w.val.property
    exact (continuousOn_iff_continuous_domRestrict.mpr
      (h_eq ▸ hg.comp ((htail_sub U₀).subtype_mk hmem))).continuousAt
      (((isOpen_discrete ({0} : Set ℕ)).preimage hhead).mem_nhds hu0)
  · let U₁ : Set σ.dom := {w | w.val 0 ≠ 0}
    have hmem : ∀ w : U₁, tailSeq w.val.val ∈ ρ.dom := fun w ↦
      ((Set.ext_iff.mp (coprodLeft_dom D g ρ) w.val.val).mp w.val.property).elim
        (fun h ↦ False.elim (w.property h.1)) And.right
    let φ₁ : U₁ → ρ.dom := fun w ↦ ⟨tailSeq w.val.val, hmem w⟩
    have h_eq : U₁.domRestrict σ.restrictDom = ρ.restrictDom ∘ φ₁ := funext fun w ↦
      ((isName_coprodLeft_iff D g ρ).mpr
        (Or.inr ⟨w.property, ρ.isName_restrictDom (φ₁ w)⟩)).eval_eq w.val.property
    exact (continuousOn_iff_continuous_domRestrict.mpr
      (h_eq ▸ hρ.comp ((htail_sub U₁).subtype_mk hmem))).continuousAt
      (((isOpen_discrete ({0}ᶜ : Set ℕ)).preimage hhead).mem_nhds hu0)

end Constructions

section Jump

variable {X : Type*}

/-- Weihrauch jump representation `δ.jump` (`δ'`), whose names `p : ℕ → ℕ` encode sequences
`unpairSeq p` converging along `Filter.atTop` to a `δ`-name in Baire space. -/
noncomputable def jump (δ : Representation X) : Representation X where
  toPFun p := ⟨∃ q ∈ δ.dom, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q),
    fun h ↦ δ.eval (Classical.choose h) (Classical.choose_spec h).1⟩
  surjective x := by
    rcases δ.exists_isName x with ⟨q, hq⟩
    have ht : Filter.Tendsto (unpairSeq (pairSeq (fun _ ↦ q))) Filter.atTop (nhds q) := by simp
    have hdom : ∃ q' ∈ δ.dom,
        Filter.Tendsto (unpairSeq (pairSeq (fun _ ↦ q))) Filter.atTop (nhds q') :=
      ⟨q, hq.mem_dom, ht⟩
    have hq_eq : Classical.choose hdom = q := tendsto_nhds_unique (Classical.choose_spec hdom).2 ht
    exact ⟨pairSeq (fun _ ↦ q), hdom, (hq_eq ▸ hq).eval_eq _⟩

/-- The domain of the Weihrauch jump representation `δ.jump`. -/
@[simp] theorem jump_dom (δ : Representation X) :
    δ.jump.dom = {p | ∃ q ∈ δ.dom, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q)} := rfl

/-- Characterization of naming under the Weihrauch jump representation `δ.jump`. -/
@[simp] theorem isName_jump_iff (δ : Representation X) {p : ℕ → ℕ} {x : X} :
    δ.jump.IsName p x ↔ ∃ q, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q) ∧ δ.IsName q x :=
  ⟨fun ⟨h, hx⟩ ↦ ⟨Classical.choose h, (Classical.choose_spec h).2,
    hx ▸ δ.isName_eval (Classical.choose_spec h).1⟩, fun ⟨q, ht, hqx⟩ ↦
    have hdom : ∃ q' ∈ δ.dom, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q') :=
      ⟨q, hqx.mem_dom, ht⟩
    ⟨hdom, (tendsto_nhds_unique (Classical.choose_spec hdom).2 ht ▸ hqx).eval_eq _⟩⟩

/-- Iterated Weihrauch jump `iterJump n δ` (`δ^{(n)}`) applying `jump` `n` times. -/
noncomputable def iterJump : ℕ → Representation X → Representation X
  | 0, δ => δ | n + 1, δ => (iterJump n δ).jump

/-- The zeroth iterated Weihrauch jump is the identity on representations. -/
@[simp, grind =] theorem iterJump_zero (δ : Representation X) : iterJump 0 δ = δ := rfl

/-- Successor step of the iterated Weihrauch jump. -/
@[simp, grind =] theorem iterJump_succ (n : ℕ) (δ : Representation X) :
    iterJump (n + 1) δ = (iterJump n δ).jump := rfl

/-- The final topology of any jump representation `δ.jump` is the indiscrete topology `⊤`. -/
theorem finalTopology_jump (δ : Representation X) : δ.jump.finalTopology = ⊤ := by
  ext U; rw [isOpen_finalTopology_iff, TopologicalSpace.isOpen_top_iff, isOpen_induced_iff]
  refine ⟨fun ⟨W, hW_open, hW_eq⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hU : U = ∅
    · exact Or.inl hU
    · right; rcases Set.ne_empty_iff_nonempty.mp hU with ⟨x, hxU⟩
      ext y; simp only [Set.mem_univ, iff_true]
      rcases δ.exists_isName x with ⟨q, hqx⟩; rcases δ.exists_isName y with ⟨r, hry⟩
      let pq : ℕ → ℕ := pairSeq (fun _ ↦ q)
      have hpq : δ.jump.IsName pq x := (δ.isName_jump_iff).mpr ⟨q, by simp [pq], hqx⟩
      have hpq_U : δ.jump.restrictDom ⟨pq, hpq.mem_dom⟩ ∈ U := by
        rw [restrictDom_apply, hpq.eval_eq hpq.mem_dom]; exact hxU
      have hpq_W : pq ∈ W := (Set.ext_iff.mp hW_eq ⟨pq, hpq.mem_dom⟩).mpr hpq_U
      rcases exists_prefix_cylinder_subset_of_isOpen hW_open hpq_W with ⟨M, hM⟩
      let p_qr : ℕ → ℕ := pairSeq (fun n ↦ if n < M then q else r)
      have hp_qr : δ.jump.IsName p_qr y :=
        (δ.isName_jump_iff).mpr ⟨r, by simpa [p_qr] using tendsto_update_prefix_const r q M, hry⟩
      have hp_qr_W : p_qr ∈ W := hM fun k hk ↦ by
        dsimp [p_qr, pq, pairSeq]; simp [Nat.lt_of_le_of_lt (Nat.unpair_left_le k) hk]
      have hp_qr_U : δ.jump.restrictDom ⟨p_qr, hp_qr.mem_dom⟩ ∈ U :=
        (Set.ext_iff.mp hW_eq ⟨p_qr, hp_qr.mem_dom⟩).mp hp_qr_W
      rwa [restrictDom_apply, hp_qr.eval_eq hp_qr.mem_dom] at hp_qr_U
  · rcases h with rfl | rfl
    · exact ⟨∅, isOpen_empty, rfl⟩
    · exact ⟨Set.univ, isOpen_univ, rfl⟩

/-- The jump `natRep.jump` of the discrete natural-number representation is not continuous. -/
theorem not_isContinuous_jump_natRep : ¬ natRep.jump.IsContinuous := fun h_cont ↦ by
  have h_top : @IsOpen ℕ ⊤ ({0} : Set ℕ) := by
    rw [← finalTopology_jump natRep, isOpen_finalTopology_iff]
    exact (isOpen_discrete ({0} : Set ℕ)).preimage h_cont
  rw [TopologicalSpace.isOpen_top_iff] at h_top; rcases h_top with h_empty | h_univ
  · exact (Set.singleton_nonempty 0).ne_empty h_empty
  · have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h_univ ▸ Set.mem_univ 1; simp at h1

/-- Any nonempty type `X` admitting a representation `ρ` admits at least two distinct
representations, witnessed by head-tagged domains with leading coordinate `0` versus `1`. -/
theorem nontrivial_of_representation [Nonempty X] (ρ : Representation X) :
    Nontrivial (Representation X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases ρ.exists_isName x₀ with ⟨u₀, hu₀⟩
  let D₀ : Set (ℕ → ℕ) := {u | u 0 = 0 ∧ tailSeq u ∈ ρ.dom}
  let D₁ : Set (ℕ → ℕ) := {u | u 0 = 1 ∧ tailSeq u ∈ ρ.dom}
  let ρ₀ : Representation X := ofDom D₀ (fun u ↦ ρ.eval (tailSeq u.val) u.property.2) fun x ↦ by
    rcases ρ.exists_isName x with ⟨u, hu⟩
    exact ⟨⟨prependNat 0 u, rfl, hu.mem_dom⟩, hu.eval_eq _⟩
  let ρ₁ : Representation X := ofDom D₁ (fun u ↦ ρ.eval (tailSeq u.val) u.property.2) fun x ↦ by
    rcases ρ.exists_isName x with ⟨u, hu⟩
    exact ⟨⟨prependNat 1 u, rfl, hu.mem_dom⟩, hu.eval_eq _⟩
  refine ⟨⟨ρ₀, ρ₁, fun h ↦ ?_⟩⟩
  have hmem : prependNat 0 u₀ ∈ ρ₀.dom := ⟨rfl, hu₀.mem_dom⟩
  rw [h] at hmem
  exact Nat.zero_ne_one hmem.1

/-- The type of representations of `ℕ` is nontrivial, separated by `natRep` and `natRep.jump`. -/
instance instNontrivialNat : Nontrivial (Representation ℕ) :=
  ⟨⟨natRep, natRep.jump, fun h ↦ not_isContinuous_jump_natRep (h ▸ isContinuous_natRep)⟩⟩

end Jump

end Representation

end Weihrauch
