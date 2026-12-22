module

public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Ellentuck

/-!
# Strict Finitization, Approximation Images, and General Fusion Sequences

This module extends `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace` with:

1. **Strict initial segments (`IsStrictInitSegAR`)** and **approximation images (`approxImage`)**,
   together with neighborhood characterizations in `ellentuckTopology R` and the
   **abstract Baire property (`HasAbstractBaire`)**.
2. **General fusion sequences (`IsGenFusionSeq`)** along arbitrary strictly increasing index
   sequences `n : ℕ → ℕ`, with existence and uniqueness of the fusion limit
   (`IsGenFusionSeq.limit`).
3. **Strict finitization (`HasStrictFinitization`)** (Todorčević's strict Axiom **A.2(3)**:
   `a ⊏ b → b ≤ c → ∃ d ⊏ c, a ≤ d`), yielding the fundamental length–depth bound
   `lengthAR_le_depth`, `depth_approx_self`, strict depth monotonicity along proper initial
   segments, finiteness of bounded-depth approximation sets, and the canonical instance
   `instHasStrictFinitizationInfSubNat` on `Descriptive.InfSubNat`.
4. **TFAE and partition corollaries**: three-way equivalences `isRamseyNull_tfae`,
   `isCompletelyRamsey_tfae`, and finite Baire-measurable partition homogeneity
   `abstractEllentuck_partition`.

## Main definitions

- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsStrictInitSegAR`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.approxImage`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.HasAbstractBaire`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsGenFusionSeq`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsGenFusionSeq.limit`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.HasStrictFinitization`

## Main results

- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsGenFusionSeq.existsUnique_limit`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.lengthAR_le_of_le_approx`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.lengthAR_le_depth`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.depth_approx_self`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.depth_lt_depth_of_isStrictInitSegAR`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.finite_depth_le`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instHasStrictFinitizationInfSubNat`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isRamseyNull_tfae`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isCompletelyRamsey_tfae`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.abstractEllentuck_partition`

## References

- Stevo Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies 174,
  Princeton University Press, 2010 (`doi:10.1515/9781400835409`).
- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995 (`doi:10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`).
* Julián C. Cano, Carlos A. Di Prisco, *Topological games in Ramsey spaces*, arXiv:2305.09611
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SetTheory.Ramsey.TopologicalRamseySpace

open Set TopologicalSpace

universe u v

/-! ### 1. Strict Initial Segments, Approximation Images, and Abstract Baire Property -/

section StrictInitAndAbstractBaire

/-- `IsStrictInitSegAR R a b` (`a ⊏ b`) holds when `a` is a proper initial segment of `b`. -/
def IsStrictInitSegAR (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v} [Preorder AR]
    [TopologicalRamseySpace R AR] (a b : AR) : Prop :=
  IsInitSegAR R a b ∧ a ≠ b

/-- Definitional unfolding of `IsStrictInitSegAR`. -/
lemma isStrictInitSegAR_def (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] (a b : AR) :
    IsStrictInitSegAR R a b = (IsInitSegAR R a b ∧ a ≠ b) := by rfl

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Characterization of `IsStrictInitSegAR`. -/
@[simp, grind =]
lemma isStrictInitSegAR_iff {a b : AR} :
    IsStrictInitSegAR R a b ↔ IsInitSegAR R a b ∧ a ≠ b := by rfl

/-- `IsStrictInitSegAR R a b` iff `a = approx n B` and `b = approx m B` for some `B` and `n < m`. -/
theorem isStrictInitSegAR_iff_exists_lt {a b : AR} :
    IsStrictInitSegAR R a b ↔
      ∃ (n m : ℕ) (B : R), n < m ∧ approx n B = a ∧ approx m B = b := by
  constructor
  · rintro ⟨hab, hne⟩
    obtain ⟨n, m, B, hnm, ha, hb⟩ := isInitSegAR_iff.mp hab
    refine ⟨n, m, B, lt_of_le_of_ne hnm ?_, ha, hb⟩
    rintro rfl
    exact hne (ha.symm.trans hb)
  · rintro ⟨n, m, B, hnm, ha, hb⟩
    refine ⟨isInitSegAR_iff.mpr ⟨n, m, B, hnm.le, ha, hb⟩, fun heq ↦ ?_⟩
    exact hnm.ne (approx_eq_imp (ha.trans (heq.trans hb.symm))).1

/-- Every proper initial segment is an initial segment. -/
lemma IsStrictInitSegAR.isInitSegAR {a b : AR} (h : IsStrictInitSegAR R a b) :
    IsInitSegAR R a b := h.1

/-- `IsStrictInitSegAR R a b` implies `lengthAR R a < lengthAR R b`. -/
theorem IsStrictInitSegAR.lengthAR_lt {a b : AR} (h : IsStrictInitSegAR R a b) :
    lengthAR R a < lengthAR R b := by
  obtain ⟨n, m, B, hnm, rfl, rfl⟩ := isStrictInitSegAR_iff_exists_lt.mp h
  simpa only [lengthAR_approx] using hnm

/-- `IsStrictInitSegAR` is irreflexive. -/
lemma isStrictInitSegAR_irrefl (a : AR) : ¬ IsStrictInitSegAR R a a :=
  fun h ↦ h.2 rfl

/-- Transitivity of `IsStrictInitSegAR` with `IsInitSegAR` on the right. -/
lemma IsStrictInitSegAR.trans_isInitSegAR {a b c : AR}
    (hab : IsStrictInitSegAR R a b) (hbc : IsInitSegAR R b c) :
    IsStrictInitSegAR R a c :=
  ⟨hab.1.trans hbc, fun heq ↦ by
    have hlt := hab.lengthAR_lt
    have hle := hbc.lengthAR_le
    rw [heq] at hlt
    omega⟩

/-- Transitivity of `IsInitSegAR` with `IsStrictInitSegAR` on the right. -/
lemma IsInitSegAR.trans_isStrictInitSegAR {a b c : AR}
    (hab : IsInitSegAR R a b) (hbc : IsStrictInitSegAR R b c) :
    IsStrictInitSegAR R a c :=
  ⟨hab.trans hbc.1, fun heq ↦ by
    have hle := hab.lengthAR_le
    have hlt := hbc.lengthAR_lt
    rw [heq] at hle
    omega⟩

/-- Transitivity of `IsStrictInitSegAR`. -/
lemma IsStrictInitSegAR.trans {a b c : AR}
    (hab : IsStrictInitSegAR R a b) (hbc : IsStrictInitSegAR R b c) :
    IsStrictInitSegAR R a c :=
  hab.trans_isInitSegAR hbc.1

/-- Characterization of `IsStrictInitSegAR` on explicit approximations. -/
@[grind =]
theorem isStrictInitSegAR_approx_iff {m n : ℕ} {A B : R} :
    IsStrictInitSegAR R (approx m A) (approx n B) ↔ m < n ∧ approx m B = approx m A := by
  rw [isStrictInitSegAR_iff, isInitSegAR_approx_iff]
  constructor
  · rintro ⟨⟨hmn, hEq⟩, hne⟩
    refine ⟨lt_of_le_of_ne hmn ?_, hEq⟩
    rintro rfl
    exact hne hEq.symm
  · rintro ⟨hmn, hEq⟩
    exact ⟨⟨hmn.le, hEq⟩, fun heq ↦ hmn.ne (approx_eq_imp heq).1⟩

/-- If `a ⊑ b` and `lengthAR R a = lengthAR R b`, then `a = b`. -/
lemma IsInitSegAR.eq_of_lengthAR_eq {a b : AR} (hab : IsInitSegAR R a b)
    (hlen : lengthAR R a = lengthAR R b) : a = b := by
  obtain ⟨n, m, B, -, rfl, rfl⟩ := isInitSegAR_iff.mp hab
  simp only [lengthAR_approx] at hlen
  rw [hlen]

/-- Direct image `r_n '' [a, A] = {approx n D | D ∈ matSet a A}`. -/
def approxImage (n : ℕ) (a : AR) (A : R) : Set AR :=
  {d : AR | ∃ D ∈ matSet a A, approx n D = d}

/-- Definitional unfolding of `approxImage`. -/
lemma approxImage_def (n : ℕ) (a : AR) (A : R) :
    approxImage n a A = {d : AR | ∃ D ∈ matSet a A, approx n D = d} := by rfl

/-- Membership characterization for `approxImage`. -/
@[grind =]
lemma mem_approxImage_iff {n : ℕ} {a d : AR} {A : R} :
    d ∈ approxImage n a A ↔ ∃ D ∈ matSet a A, approx n D = d := by rfl

/-- Monotonicity of `approxImage` in `A`. -/
lemma approxImage_mono_right {n : ℕ} {a : AR} {A B : R} (hAB : A ≤ B) :
    approxImage n a A ⊆ approxImage n a B :=
  fun _ ⟨D, hD, hd⟩ ↦ ⟨D, matSet_mono_right a hAB hD, hd⟩

/-- Neighborhood characterization in `ellentuckTopology R`. -/
theorem mem_nhds_ellentuckTopology_iff {U : Set R} {X : R} :
    U ∈ @nhds R (ellentuckTopology R) X ↔ ∃ (a : AR) (A : R), X ∈ matSet a A ∧ matSet a A ⊆ U := by
  have hbasis := isTopologicalBasis_ellentuckBasis (R := R)
  rw [@IsTopologicalBasis.mem_nhds_iff R (ellentuckTopology R) X U (ellentuckBasis R) hbasis]
  constructor
  · rintro ⟨V, hV, hXV, hVU⟩
    obtain ⟨a, A, -, rfl⟩ := mem_ellentuckBasis_iff.mp hV
    exact ⟨a, A, hXV, hVU⟩
  · rintro ⟨a, A, hXA, hAU⟩
    exact ⟨matSet a A, mem_ellentuckBasis_iff.mpr ⟨a, A, ⟨X, hXA⟩, rfl⟩, hXA, hAU⟩

/-- A subset `X ⊆ R` has the **abstract Baire property** if every nonempty `[a, A]` contains a
nonempty `[c, C]` that is either contained in `X` or disjoint from `X`. -/
def HasAbstractBaire (X : Set R) : Prop :=
  ∀ (a : AR) (A : R), (matSet a A).Nonempty →
    ∃ (c : AR) (C : R), (matSet c C).Nonempty ∧ matSet c C ⊆ matSet a A ∧
      (matSet c C ⊆ X ∨ Disjoint (matSet c C) X)

/-- Definitional unfolding of `HasAbstractBaire`. -/
lemma hasAbstractBaire_def (X : Set R) :
    HasAbstractBaire X =
      (∀ (a : AR) (A : R), (matSet a A).Nonempty →
        ∃ (c : AR) (C : R), (matSet c C).Nonempty ∧ matSet c C ⊆ matSet a A ∧
          (matSet c C ⊆ X ∨ Disjoint (matSet c C) X)) := by rfl

/-- Characterization of `HasAbstractBaire`. -/
@[grind =]
lemma hasAbstractBaire_iff {X : Set R} :
    HasAbstractBaire X ↔
      ∀ (a : AR) (A : R), (matSet a A).Nonempty →
        ∃ (c : AR) (C : R), (matSet c C).Nonempty ∧ matSet c C ⊆ matSet a A ∧
          (matSet c C ⊆ X ∨ Disjoint (matSet c C) X) := by rfl

/-- Every completely Ramsey set has the abstract Baire property. -/
theorem IsCompletelyRamsey.hasAbstractBaire {X : Set R} (hX : IsCompletelyRamsey X) :
    HasAbstractBaire X := by
  intro a A hne
  obtain ⟨B, hBA, hBne, hAlt⟩ := isCompletelyRamsey_iff_matSet_nonempty.mp hX a A hne
  exact ⟨a, B, hBne, matSet_mono_right a hBA, hAlt⟩

/-- Every set with the abstract Baire property is Baire-measurable in `ellentuckTopology R`. -/
theorem HasAbstractBaire.baireMeasurableSet_ellentuckTopology {X : Set R}
    (hX : HasAbstractBaire X) : @BaireMeasurableSet R (ellentuckTopology R) X := by
  let mat : AR → R → Set R := matSet
  have hX' : ∀ (a : AR) (A : R), (mat a A).Nonempty →
      ∃ (c : AR) (C : R), (mat c C).Nonempty ∧ mat c C ⊆ mat a A ∧
        (mat c C ⊆ X ∨ Disjoint (mat c C) X) := hX
  have hmem_nhds : ∀ (V : Set R) (Z : R), V ∈ @nhds R (ellentuckTopology R) Z ↔
      ∃ (a : AR) (A : R), Z ∈ mat a A ∧ mat a A ⊆ V :=
    fun _ _ ↦ mem_nhds_ellentuckTopology_iff
  have hisOpen_mat : ∀ (c : AR) (C : R), @IsOpen R (ellentuckTopology R) (mat c C) :=
    isOpen_ellentuckTopology_matSet
  let _ : TopologicalSpace R := ellentuckTopology R
  let U : Set R := interior X
  have hU_open : IsOpen U := isOpen_interior
  have hnd : IsNowhereDense (X \ U) := by
    rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
    intro Z hZ
    obtain ⟨a, A, hZA, hAcl⟩ := (hmem_nhds _ Z).mp (mem_interior_iff_mem_nhds.mp hZ)
    obtain ⟨c, C, hne, hcsub, hAlt⟩ := hX' a A ⟨Z, hZA⟩
    rcases hAlt with hsubX | hdisj
    · have hsubU : mat c C ⊆ U := interior_maximal hsubX (hisOpen_mat c C)
      obtain ⟨W, hWC⟩ := hne
      have hWcl : W ∈ closure (X \ U) := hAcl (hcsub hWC)
      obtain ⟨Y, hYC, hYXU⟩ := mem_closure_iff.mp hWcl (mat c C) (hisOpen_mat c C) hWC
      exact hYXU.2 (hsubU hYC)
    · obtain ⟨W, hWC⟩ := hne
      have hWcl : W ∈ closure (X \ U) := hAcl (hcsub hWC)
      obtain ⟨Y, hYC, hYXU⟩ := mem_closure_iff.mp hWcl (mat c C) (hisOpen_mat c C) hWC
      exact Set.disjoint_left.mp hdisj hYC hYXU.1
  refine BaireMeasurableSet.iff_residualEq_isOpen.mpr ⟨U, hU_open, ?_⟩
  rw [Filter.eventuallyEqSet_iff]
  refine Filter.mem_of_superset hnd.isMeagre fun Z hZ ↦ ?_
  exact ⟨fun hZX ↦ by_contra fun hZU ↦ hZ ⟨hZX, hZU⟩, fun hZU ↦ interior_subset hZU⟩

/-- A set avoiding a sub-basic open set inside every nonempty `[a, A]` is nowhere dense in
`ellentuckTopology R`. -/
theorem isNowhereDense_ellentuckTopology_of_isRamseyNull {X : Set R} (hX : IsRamseyNull X) :
    @IsNowhereDense R (ellentuckTopology R) X :=
  isRamseyNull_iff_isNowhereDense_ellentuckTopology.mp hX

end StrictInitAndAbstractBaire

/-! ### 2. General Fusion Sequences -/

section GeneralFusion

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- A **general fusion sequence** is a strictly increasing sequence `n : ℕ → ℕ` together with
`Y : ℕ → R` satisfying `Y (k + 1) ∈ approxSet (n k) (Y k)` for all `k : ℕ`. -/
def IsGenFusionSeq (n : ℕ → ℕ) (Y : ℕ → R) : Prop :=
  StrictMono n ∧ ∀ k : ℕ, Y (k + 1) ∈ approxSet (n k) (Y k)

/-- Definitional unfolding of `IsGenFusionSeq`. -/
lemma isGenFusionSeq_def (n : ℕ → ℕ) (Y : ℕ → R) :
    IsGenFusionSeq n Y = (StrictMono n ∧ ∀ k : ℕ, Y (k + 1) ∈ approxSet (n k) (Y k)) := by rfl

/-- Characterization of `IsGenFusionSeq`. -/
@[grind =]
lemma isGenFusionSeq_iff {n : ℕ → ℕ} {Y : ℕ → R} :
    IsGenFusionSeq n Y ↔ StrictMono n ∧ ∀ k : ℕ, Y (k + 1) ∈ approxSet (n k) (Y k) := by rfl

/-- Every general fusion sequence is antitone in `≤`. -/
lemma IsGenFusionSeq.antitone {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) : Antitone Y :=
  antitone_nat_of_succ_le fun k ↦ (mem_approxSet_iff.mp (h.2 k)).1

/-- Along a general fusion sequence, `Y m ∈ approxSet (n k) (Y k)` for all `k ≤ m`. -/
lemma IsGenFusionSeq.mem_approxSet_of_le {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y)
    {k m : ℕ} (hkm : k ≤ m) : Y m ∈ approxSet (n k) (Y k) := by
  induction m with
  | zero =>
    obtain rfl := Nat.le_zero.mp hkm
    exact self_mem_approxSet (n 0) (Y 0)
  | succ m ih =>
    rcases hkm.eq_or_lt with rfl | hlt
    · exact self_mem_approxSet (n (m + 1)) (Y (m + 1))
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      exact mem_approxSet_iff.mpr ⟨le_trans (mem_approxSet_iff.mp (h.2 m)).1
        (mem_approxSet_iff.mp (ih hkm')).1,
        (approx_eq_of_approx_eq_of_le (mem_approxSet_iff.mp (h.2 m)).2
          (h.1.monotone hkm')).trans (mem_approxSet_iff.mp (ih hkm')).2⟩

/-- Along a general fusion sequence, `approx i (Y m) = approx i (Y k)` whenever `i ≤ n k` and
`k ≤ m`. -/
lemma IsGenFusionSeq.approx_eq_of_le {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y)
    {k m i : ℕ} (hkm : k ≤ m) (hi : i ≤ n k) : approx i (Y m) = approx i (Y k) :=
  approx_eq_of_mem_approxSet_of_le (h.mem_approxSet_of_le hkm) hi

/-- Every general fusion sequence admits a unique limit `Y_∞ ∈ ⋂ k, approxSet (n k) (Y k)`. -/
theorem IsGenFusionSeq.existsUnique_limit {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) :
    ∃! L : R, ∀ k : ℕ, L ∈ approxSet (n k) (Y k) := by
  have hprefix : ∀ N : ℕ, ∃ A : R, ∀ i ≤ N, approx i A = approx i (Y i) := fun N ↦
    ⟨Y N, fun i hi ↦ h.approx_eq_of_le hi (h.1.id_le i)⟩
  obtain ⟨L, hL⟩ := closed_in_baire (fun i ↦ approx i (Y i)) hprefix
  refine ⟨L, fun k ↦ mem_approxSet_iff.mpr ⟨?_, ?_⟩, fun L' hL' ↦ ?_⟩
  · rw [le_iff_forall_exists_approx_le]
    intro m
    have hYmk : Y (max m k) ≤ Y k := h.antitone (le_max_right m k)
    obtain ⟨p, hp⟩ := le_iff_forall_exists_approx_le.mp hYmk m
    refine ⟨p, ?_⟩
    have hm_le : m ≤ n m := h.1.id_le m
    rw [hL m, ← h.approx_eq_of_le (le_max_left m k) hm_le]
    exact hp
  · rw [hL (n k)]
    exact h.approx_eq_of_le (h.1.id_le k) le_rfl
  · refine eq_of_forall_approx_eq fun m ↦ ?_
    have hm1 := approx_eq_of_mem_approxSet_of_le (hL' m) (h.1.id_le m)
    exact hm1.trans (hL m).symm

/-- Canonical limit of a general fusion sequence `IsGenFusionSeq n Y`. -/
noncomputable def IsGenFusionSeq.limit {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) : R :=
  Classical.choose h.existsUnique_limit

/-- The limit of a general fusion sequence belongs to `approxSet (n k) (Y k)` for all `k`. -/
theorem IsGenFusionSeq.limit_mem {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) (k : ℕ) :
    h.limit ∈ approxSet (n k) (Y k) :=
  (Classical.choose_spec h.existsUnique_limit).1 k

/-- Uniqueness of the limit of a general fusion sequence. -/
theorem IsGenFusionSeq.eq_limit_of_forall_mem {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y)
    {L : R} (hL : ∀ k : ℕ, L ∈ approxSet (n k) (Y k)) : L = h.limit :=
  (Classical.choose_spec h.existsUnique_limit).2 L hL

end GeneralFusion

/-! ### 3. Strict Finitization Axiom A.2(3) -/

section StrictFinitization

/-- **Strict Finitization Axiom A.2(3)** of Todorčević: if `a ⊏ b` is a proper initial segment
and `b ≤ c` in `AR`, then there exists a proper initial segment `d ⊏ c` with `a ≤ d`. -/
class HasStrictFinitization (R : Type u) (AR : outParam (Type v))
    [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] : Prop where
  /-- Strict Axiom A.2(3): proper initial segments pull back to proper initial segments along
  `≤_fin`. -/
  exists_strictInitSeg_le_of_strictInitSeg_of_le : ∀ {a b c : AR},
    IsStrictInitSegAR R a b → b ≤ c → ∃ d : AR, IsStrictInitSegAR R d c ∧ a ≤ d

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Finiteness of `{c : AR | depth A c ≤ (m : ℕ∞)}`. -/
theorem finite_depth_le (A : R) (m : ℕ) : {c : AR | depth A c ≤ (m : ℕ∞)}.Finite :=
  ((Finset.range (m + 1)).finite_toSet.biUnion fun n _ ↦ finite_le_fin (R := R) (approx n A)).subset
    fun _ hc ↦
      let ⟨_, hnm, hn⟩ := depth_le_iff.mp hc
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm)) hn

/-- Finiteness of `{c : AR | depth A c = (m : ℕ∞)}`. -/
theorem finite_depth_eq (A : R) (m : ℕ) : {c : AR | depth A c = (m : ℕ∞)}.Finite :=
  (finite_depth_le A m).subset fun _ hc ↦ le_of_eq hc

/-- If `approx m A = approx m B` and `depth A a ≤ m`, then `depth B a = depth A a`. -/
theorem depth_eq_of_approx_eq_of_depth_le {A B : R} {a : AR} {m : ℕ}
    (hEq : approx m A = approx m B) (hdepth : depth A a ≤ (m : ℕ∞)) : depth B a = depth A a := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (lt_of_le_of_lt hdepth (ENat.natCast_lt_top m)).ne
  have hk_le : k ≤ m := Nat.cast_le.mp (hk ▸ hdepth)
  obtain ⟨h1, h2⟩ := depth_eq_coe_iff.mp hk.symm
  rw [← hk, depth_eq_coe_iff]
  refine ⟨approx_eq_of_approx_eq_of_le hEq hk_le ▸ h1, fun j hj ↦ ?_⟩
  rw [← approx_eq_of_approx_eq_of_le hEq (hj.le.trans hk_le)]
  exact h2 j hj

section WithStrictFinitization

variable [HasStrictFinitization R AR]

/-- Under strict finitization, `a ≤ approx m B` implies `lengthAR R a ≤ m`. -/
theorem lengthAR_le_of_le_approx {a : AR} {B : R} {m : ℕ} (h : a ≤ approx m B) :
    lengthAR R a ≤ m := by
  suffices ∀ (l m : ℕ) (A B : R), approx l A ≤ approx m B → l ≤ m by
    obtain ⟨A, hA⟩ := exists_approx_lengthAR R a
    exact this (lengthAR R a) m A B (hA.symm ▸ h)
  intro l
  induction l with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ l ih =>
    intro m A B hle
    have hlt : IsStrictInitSegAR R (approx l A) (approx (l + 1) A) :=
      isStrictInitSegAR_approx_iff.mpr ⟨Nat.lt_succ_self l, rfl⟩
    obtain ⟨d, hd, hld⟩ :=
      HasStrictFinitization.exists_strictInitSeg_le_of_strictInitSeg_of_le hlt hle
    obtain ⟨p, q, C, hpq, rfl, hCq⟩ := isStrictInitSegAR_iff_exists_lt.mp hd
    obtain ⟨rfl, hCB⟩ := approx_eq_iff_le hCq
    have hlp : l ≤ p := ih p A B ((hCB p hpq.le) ▸ hld)
    omega

/-- Under strict finitization, `|a| ≤ depth B a` for every `B : R` and `a : AR`. -/
theorem lengthAR_le_depth (B : R) (a : AR) : (lengthAR R a : ℕ∞) ≤ depth B a := by
  by_cases htop : depth B a = ⊤
  · exact htop ▸ le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk, Nat.cast_le]
    exact lengthAR_le_of_le_approx (depth_eq_coe_iff.mp hk.symm).1

/-- Under strict finitization, `depth B (approx n B) = n`. -/
@[simp, grind =]
theorem depth_approx_self (n : ℕ) (B : R) : depth B (approx n B) = (n : ℕ∞) :=
  le_antisymm (depth_approx_le n B) (by
    simpa only [lengthAR_approx] using lengthAR_le_depth B (approx n B))

/-- Under strict finitization, if `a ⊏ b` and `b ≤ approx k B`, then `a ≤ approx j B` for some
`j < k`. -/
theorem exists_lt_le_approx_of_isStrictInitSegAR {a b : AR} {B : R} {k : ℕ}
    (hab : IsStrictInitSegAR R a b) (hbk : b ≤ approx k B) : ∃ j < k, a ≤ approx j B := by
  obtain ⟨d, hd, had⟩ :=
    HasStrictFinitization.exists_strictInitSeg_le_of_strictInitSeg_of_le hab hbk
  obtain ⟨p, q, C, hpq, rfl, hCq⟩ := isStrictInitSegAR_iff_exists_lt.mp hd
  obtain ⟨rfl, hCB⟩ := approx_eq_iff_le hCq
  exact ⟨p, hpq, (hCB p hpq.le) ▸ had⟩

/-- Under strict finitization, depth is strictly monotone along proper initial segments of finite
depth. -/
theorem depth_lt_depth_of_isStrictInitSegAR {B : R} {a b : AR}
    (hab : IsStrictInitSegAR R a b) (hb : depth B b < ⊤) : depth B a < depth B b := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hb.ne
  obtain ⟨j, hjk, hj⟩ :=
    exists_lt_le_approx_of_isStrictInitSegAR hab (depth_eq_coe_iff.mp hk.symm).1
  exact (depth_le_of_le_approx hj).trans_lt (hk ▸ Nat.cast_lt.mpr hjk)

end WithStrictFinitization

open _root_.Descriptive in
/-- The canonical Ellentuck space `Descriptive.InfSubNat` satisfies strict finitization
**A.2(3)**. -/
instance instHasStrictFinitizationInfSubNat : HasStrictFinitization InfSubNat (Finset ℕ) where
  exists_strictInitSeg_le_of_strictInitSeg_of_le := by
    intro a b c hab hbc
    obtain ⟨n, m, B, hnm, rfl, rfl⟩ := isStrictInitSegAR_iff_exists_lt.mp hab
    rw [approx_infSubNat] at hbc
    obtain ⟨C, hC⟩ := exists_approx_lengthAR InfSubNat c
    have hC' : C.initialFinset (lengthAR InfSubNat c) = c := by
      simpa only [approx_infSubNat] using hC
    have hbm_ne : (B.initialFinset m).Nonempty :=
      ⟨B.enum n, InfSubNat.mem_initialFinset.mpr ⟨B.enum_mem n, B.enum_lt_enum.mpr hnm⟩⟩
    let x : ℕ := (B.initialFinset m).max' hbm_ne
    have hx_b : x ∈ B.initialFinset m := Finset.max'_mem _ hbm_ne
    have hx_c : x ∈ c := hbc hx_b
    have hx_C : x ∈ C := (InfSubNat.mem_initialFinset.mp (hC'.symm ▸ hx_c)).1
    have hx_lt_C : x < C.enum (lengthAR InfSubNat c) :=
      (InfSubNat.mem_initialFinset.mp (hC'.symm ▸ hx_c)).2
    obtain ⟨p, hp⟩ := C.mem_iff_exists_enum_eq.mp hx_C
    have hp_lt : p < lengthAR InfSubNat c := C.enum_lt_enum.mp (hp.symm ▸ hx_lt_C)
    refine ⟨C.initialFinset p,
      isStrictInitSegAR_iff_exists_lt.mpr
        ⟨p, lengthAR InfSubNat c, C, hp_lt, approx_infSubNat p C, hC⟩, ?_⟩
    rw [approx_infSubNat]
    intro y hy
    have hy_b : y ∈ B.initialFinset m := by
      have ⟨hyB, hylt⟩ := InfSubNat.mem_initialFinset.mp hy
      exact InfSubNat.mem_initialFinset.mpr ⟨hyB, hylt.trans (B.enum_lt_enum.mpr hnm)⟩
    have hy_c : y ∈ c := hbc hy_b
    have hy_C : y ∈ C := (InfSubNat.mem_initialFinset.mp (hC'.symm ▸ hy_c)).1
    have hlt_x : y < x := by
      have hy_lt_en : y < B.enum n := (InfSubNat.mem_initialFinset.mp hy).2
      have hen_le_x : B.enum n ≤ x :=
        Finset.le_max' _ _ (InfSubNat.mem_initialFinset.mpr ⟨B.enum_mem n, B.enum_lt_enum.mpr hnm⟩)
      exact lt_of_lt_of_le hy_lt_en hen_le_x
    exact InfSubNat.mem_initialFinset.mpr ⟨hy_C, hp ▸ hlt_x⟩

end StrictFinitization

/-! ### 4. Abstract Ellentuck TFAE and Finite Partition Corollaries -/

section AbstractEllentuckCorollaries

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Three-way equivalence of Ramsey-null, nowhere dense, and meager sets in
`ellentuckTopology R`. -/
theorem isRamseyNull_tfae (X : Set R) :
    List.TFAE [IsRamseyNull X, @IsNowhereDense R (ellentuckTopology R) X,
      @IsMeagre R (ellentuckTopology R) X] := by
  tfae_have 1 ↔ 2 := isRamseyNull_iff_isNowhereDense_ellentuckTopology
  tfae_have 1 ↔ 3 := isRamseyNull_iff_isMeagre_ellentuckTopology
  tfae_finish

/-- Three-way equivalence of completely Ramsey, abstract Baire, and Baire-measurable sets in
`ellentuckTopology R`. -/
theorem isCompletelyRamsey_tfae (X : Set R) :
    List.TFAE [IsCompletelyRamsey X, HasAbstractBaire X,
      @BaireMeasurableSet R (ellentuckTopology R) X] := by
  tfae_have 1 → 2 := fun h ↦ h.hasAbstractBaire
  tfae_have 2 → 3 := fun h ↦ h.baireMeasurableSet_ellentuckTopology
  tfae_have 3 → 1 := isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology.mpr
  tfae_finish

/-- Finite Baire-measurable partition homogeneity on cones of a topological Ramsey space. -/
theorem abstractEllentuck_partition {ι : Type*} [Finite ι] {P : ι → Set R}
    (hP : ∀ i : ι, @BaireMeasurableSet R (ellentuckTopology R) (P i))
    (hcov : (⋃ i : ι, P i) = Set.univ) : ∃ (H : R) (i : ι), cone H ⊆ P i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ (s : Finset ι) (A : R), cone A ⊆ ⋃ i ∈ s, P i →
      ∃ H ∈ cone A, ∃ i ∈ s, cone H ⊆ P i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hsub
      exact absurd (hsub (self_mem_cone A)) (by simp)
    | @insert i₀ s hi₀ ih =>
      intro A hsub
      have hRam : IsCompletelyRamsey (P i₀) :=
        isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology.mpr (hP i₀)
      obtain ⟨B, hBA, -, hAlt⟩ := isCompletelyRamsey_iff_matSet_nonempty.mp hRam
        (approx 0 A) A (by rw [← approxSet_def, approxSet_zero]; exact cone_nonempty A)
      have hmatB : matSet (approx 0 A) B = cone B := by
        rw [approx_zero_eq A B, ← approxSet_def, approxSet_zero]
      rw [hmatB] at hAlt
      rcases hAlt with hBsub | hBdisj
      · exact ⟨B, mem_cone_iff.mpr hBA, i₀, Finset.mem_insert_self i₀ s, hBsub⟩
      · obtain ⟨H, hHB, i, his, hHsub⟩ := ih B fun X hXB ↦ by
          obtain ⟨i, hi, hXi⟩ := Set.mem_iUnion₂.mp (hsub (cone_mono hBA hXB))
          rcases Finset.mem_insert.mp hi with rfl | his'
          · exact absurd hXi (Set.disjoint_left.mp hBdisj hXB)
          · exact Set.mem_biUnion his' hXi
        exact ⟨H, cone_mono hBA hHB, i, Finset.mem_insert_of_mem his, hHsub⟩
  obtain ⟨H, -, i, -, hsub⟩ := hfin Finset.univ (nonempty_space (R := R)).some fun X _ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ X)
    exact Set.mem_biUnion (Finset.mem_univ i) hi
  exact ⟨H, i, hsub⟩

end AbstractEllentuckCorollaries

end PaperLib.SetTheory.Ramsey.TopologicalRamseySpace
