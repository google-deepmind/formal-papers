module

public import PaperLib.SetTheory.Descriptive.ArseninKunugui.RectangularClass
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Linked Inseparability and Baire-Cylinder Refinement

Combinatorial and topological machinery for Saint Raymond's decomposition theorem on Borel sets with
$\sigma$-compact vertical sections (Saint Raymond 1976, *Fund. Math.* 93, 47–56, and Kechris 1995,
*Classical Descriptive Set Theory*, Section 35.G, Theorem 35.45):

1. **Rectangular $\sigma$-covering ideal**: `Descriptive.IsRectSigmaCovered E M` states that
   $M \subseteq X \times Y$ is covered by a countable union of `IsRectClosedInter` subsets of $E$,
   forming a $\sigma$-ideal (`Descriptive.isRectSigmaCovered_empty`,
   `Descriptive.IsRectSigmaCovered.mono`, `Descriptive.IsRectSigmaCovered.of_isRectClosedInter`,
   `Descriptive.isRectSigmaCovered_iUnion`, `Descriptive.IsRectSigmaCovered.union`).
2. **Baire-space cylinders**: `Descriptive.baireCyl u` is the clopen basic cylinder of sequences in
   $\mathbb{N} \to \mathbb{N}$ extending the finite prefix $u : \mathrm{List}\,\mathbb{N}$, equipped
   with openness, prefix antimonotonicity, open-neighborhood cylinder refinement, and completeness
   of nested prefix chains (`Descriptive.isOpen_baireCyl`, `Descriptive.baireCyl_nil`,
   `Descriptive.baireCyl_mono_of_prefix`, `Descriptive.exists_mem_iInter_baireCyl`).
3. **Local rectangular separation and linked inseparability**:
   `Descriptive.IsLocallyRectSeparated E V B P N` expresses local separation of $P$ and $N$ over
   $B \times Y$ along a countable family $V : \mathbb{N} \to \mathrm{Set}\,Y$ modulo rectangular
   $\sigma$-covering in $E$, and `Descriptive.IsLinkedInseparable E V M P N` states that no Borel
   tuple $(D_i)_{i < r}, (B_l)_{l < q}$ with empty joint intersection simultaneously covers
   $M_i \cap (D_i^{\mathrm{c}} \times Y)$ and locally separates $(P_l, N_l)$ over
   $B_l^{\mathrm{c}}$.
4. **Spawning, Baire-cylinder refinement, and fiberwise intersection**:
   initialization from an uncovered target
   (`Descriptive.isLinkedInseparable_singleton_of_not_isRectSigmaCovered`),
   countable splitting on left and right slots (`Descriptive.IsLinkedInseparable.exists_split_left`,
   `Descriptive.IsLinkedInseparable.exists_split_right`), spawning against $E^{\mathrm{c}}$ and
   open vertical slices (`Descriptive.IsLinkedInseparable.spawn_compl`,
   `Descriptive.IsLinkedInseparable.spawn_open_inter`), continuous Baire-cylinder diameter
   refinement (`Descriptive.IsLinkedInseparable.refine_baireCyl_left`,
   `Descriptive.IsLinkedInseparable.refine_baireCyl_right`), and nonempty base-projection
   intersection (`Descriptive.IsLinkedInseparable.nonempty_iInter_of_subset_prod`).

## Main declarations

- `Descriptive.IsRectSigmaCovered`, `Descriptive.isRectSigmaCovered_def`,
  `Descriptive.isRectSigmaCovered_iff`, `Descriptive.isRectSigmaCovered_empty`,
  `Descriptive.IsRectSigmaCovered.mono`, `Descriptive.IsRectSigmaCovered.of_isRectClosedInter`,
  `Descriptive.isRectSigmaCovered_iUnion`, `Descriptive.IsRectSigmaCovered.union`
- `Descriptive.baireCyl`, `Descriptive.baireCyl_def`, `Descriptive.baireCyl_iff`,
  `Descriptive.isOpen_baireCyl`, `Descriptive.baireCyl_nil`,
  `Descriptive.baireCyl_mono_of_prefix`, `Descriptive.exists_mem_iInter_baireCyl`,
  `Descriptive.mem_and_notMem_baireCyl_pair`
- `Descriptive.IsLocallyRectSeparated`, `Descriptive.isLocallyRectSeparated_def`,
  `Descriptive.isLocallyRectSeparated_iff`, `Descriptive.isLocallyRectSeparated_empty_base`,
  `Descriptive.IsLocallyRectSeparated.mono_base`, `Descriptive.IsLocallyRectSeparated.mono_right`,
  `Descriptive.IsLocallyRectSeparated.union_base`, `Descriptive.IsLocallyRectSeparated.iUnion_base`,
  `Descriptive.IsLocallyRectSeparated.iUnion_right`
- `Descriptive.IsLinkedInseparable`, `Descriptive.isLinkedInseparable_def`,
  `Descriptive.isLinkedInseparable_iff`,
  `Descriptive.isLinkedInseparable_singleton_of_not_isRectSigmaCovered`,
  `Descriptive.IsLinkedInseparable.exists_split_left`,
  `Descriptive.IsLinkedInseparable.exists_split_right`,
  `Descriptive.IsLinkedInseparable.spawn_compl`,
  `Descriptive.IsLinkedInseparable.spawn_open_inter`,
  `Descriptive.IsLinkedInseparable.refine_baireCyl_left`,
  `Descriptive.IsLinkedInseparable.refine_baireCyl_right`,
  `Descriptive.IsLinkedInseparable.nonempty_iInter_of_subset_prod`,
  `Descriptive.isLinkedInseparable_empty_univ_nat`

## References

* Julius Lohmann, Bernhard Schmitzer, Benedikt Wirth, *Formulation of branched transport as
  geometry optimization*, arXiv:2109.07820 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

/-! ### Rectangular $\sigma$-covering ideal -/

/-- A subset `M ⊆ X × Y` is *rectangularly $\sigma$-covered* inside `E ⊆ X × Y` if `M` is contained
in the union of a sequence `C : ℕ → Set (X × Y)` of `IsRectClosedInter` subsets of `E`. -/
def IsRectSigmaCovered {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E M : Set (X × Y)) : Prop :=
  ∃ C : ℕ → Set (X × Y),
    (∀ n : ℕ, IsRectClosedInter (C n)) ∧
      (∀ n : ℕ, C n ⊆ E) ∧
      M ⊆ ⋃ n : ℕ, C n

/-- Definitional unfolding of `Descriptive.IsRectSigmaCovered`. -/
theorem isRectSigmaCovered_def {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E M : Set (X × Y)) :
    IsRectSigmaCovered E M =
      (∃ C : ℕ → Set (X × Y),
        (∀ n : ℕ, IsRectClosedInter (C n)) ∧
          (∀ n : ℕ, C n ⊆ E) ∧
          M ⊆ ⋃ n : ℕ, C n) := rfl

/-- Logical characterization of `Descriptive.IsRectSigmaCovered`. -/
theorem isRectSigmaCovered_iff {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E M : Set (X × Y)} :
    IsRectSigmaCovered E M ↔
      ∃ C : ℕ → Set (X × Y),
        (∀ n : ℕ, IsRectClosedInter (C n)) ∧
          (∀ n : ℕ, C n ⊆ E) ∧
          M ⊆ ⋃ n : ℕ, C n := Iff.rfl

/-- The empty subset of `X × Y` is rectangularly $\sigma$-covered inside every `E ⊆ X × Y`. -/
theorem isRectSigmaCovered_empty {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E : Set (X × Y)) :
    IsRectSigmaCovered E ∅ :=
  ⟨fun _ ↦ ∅, fun _ ↦ isRectClosedInter_empty, fun _ ↦ Set.empty_subset E, Set.empty_subset _⟩

/-- Monotonicity of `Descriptive.IsRectSigmaCovered` in the covered subset `M`. -/
theorem IsRectSigmaCovered.mono {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E M M' : Set (X × Y)} (h : IsRectSigmaCovered E M) (hsub : M' ⊆ M) :
    IsRectSigmaCovered E M' := by
  obtain ⟨C, hC_rect, hC_sub, hM⟩ := h
  exact ⟨C, hC_rect, hC_sub, hsub.trans hM⟩

/-- Every `IsRectClosedInter` subset `C ⊆ E` is rectangularly $\sigma$-covered inside `E`. -/
theorem IsRectSigmaCovered.of_isRectClosedInter {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] {E C : Set (X × Y)} (hC : IsRectClosedInter C) (hCE : C ⊆ E) :
    IsRectSigmaCovered E C := by
  let seq : ℕ → Set (X × Y) := fun n ↦ Nat.casesOn n C fun _ ↦ ∅
  refine ⟨seq, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hC
    | succ _ => exact isRectClosedInter_empty
  · intro n
    cases n with
    | zero => exact hCE
    | succ _ => exact Set.empty_subset E
  · exact Set.subset_iUnion seq 0

private lemma isRectSigmaCovered_iUnion_nat {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {M : ℕ → Set (X × Y)} (h : ∀ k : ℕ, IsRectSigmaCovered E (M k)) :
    IsRectSigmaCovered E (⋃ k : ℕ, M k) := by
  choose C hC_rect hC_sub hM_sub using h
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun p ↦ C (e p).1 (e p).2, fun p ↦ hC_rect (e p).1 (e p).2,
    fun p ↦ hC_sub (e p).1 (e p).2, ?_⟩
  refine Set.iUnion_subset fun k z hz ↦ ?_
  obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp (hM_sub k hz)
  refine Set.mem_iUnion.mpr ⟨e.symm (k, n), ?_⟩
  have he : e (e.symm (k, n)) = (k, n) := e.apply_symm_apply (k, n)
  rw [he]
  exact hzn

/-- Countable unions of rectangularly $\sigma$-covered subsets inside `E` remain rectangularly
$\sigma$-covered inside `E`. -/
theorem isRectSigmaCovered_iUnion {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {ι : Sort*} [Countable ι] {E : Set (X × Y)} {M : ι → Set (X × Y)}
    (h : ∀ i : ι, IsRectSigmaCovered E (M i)) :
    IsRectSigmaCovered E (⋃ i : ι, M i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · rw [Set.iUnion_of_empty]
    exact isRectSigmaCovered_empty E
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    refine (isRectSigmaCovered_iUnion_nat fun k ↦ h (g k)).mono ?_
    refine Set.iUnion_subset fun i z hz ↦ ?_
    obtain ⟨k, rfl⟩ := hg i
    exact Set.mem_iUnion.mpr ⟨k, hz⟩

/-- Binary unions of rectangularly $\sigma$-covered subsets inside `E` remain rectangularly
$\sigma$-covered inside `E`. -/
theorem IsRectSigmaCovered.union {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E M₁ M₂ : Set (X × Y)} (h₁ : IsRectSigmaCovered E M₁) (h₂ : IsRectSigmaCovered E M₂) :
    IsRectSigmaCovered E (M₁ ∪ M₂) := by
  let seq : Bool → Set (X × Y) := fun b ↦ Bool.casesOn b M₁ M₂
  have hcov : IsRectSigmaCovered E (⋃ b : Bool, seq b) := by
    refine isRectSigmaCovered_iUnion fun b ↦ ?_
    cases b
    · exact h₁
    · exact h₂
  refine hcov.mono ?_
  rintro z (hz | hz)
  · exact Set.mem_iUnion.mpr ⟨false, hz⟩
  · exact Set.mem_iUnion.mpr ⟨true, hz⟩

/-! ### Baire-space basic cylinders -/

/-- The basic Baire-space cylinder determined by a finite word `u : List ℕ`, consisting of all
sequences `α : ℕ → ℕ` matching `u` on every index `i : Fin u.length`. -/
def baireCyl (u : List ℕ) : Set (ℕ → ℕ) :=
  {α : ℕ → ℕ | ∀ i : Fin u.length, α i.val = u.get i}

/-- Definitional unfolding of `Descriptive.baireCyl`. -/
theorem baireCyl_def (u : List ℕ) :
    baireCyl u = {α : ℕ → ℕ | ∀ i : Fin u.length, α i.val = u.get i} := rfl

/-- Membership characterization for `Descriptive.baireCyl`. -/
theorem baireCyl_iff {u : List ℕ} {α : ℕ → ℕ} :
    α ∈ baireCyl u ↔ ∀ i : Fin u.length, α i.val = u.get i := Iff.rfl

/-- Every basic Baire cylinder `baireCyl u` is open in the product topology on `ℕ → ℕ`. -/
theorem isOpen_baireCyl (u : List ℕ) : IsOpen (baireCyl u) := by
  have heq : baireCyl u = ⋂ i : Fin u.length, (fun α : ℕ → ℕ ↦ α i.val) ⁻¹' {u.get i} := by
    ext α
    simp only [baireCyl_def, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {u.get i}).preimage
      (continuous_apply i.val)

/-- The cylinder of the empty word `[]` is the whole Baire space `Set.univ`. -/
@[simp]
theorem baireCyl_nil : baireCyl [] = Set.univ := by
  ext α
  simp only [baireCyl_def, List.length_nil, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro i
  exact Fin.elim0 i

/-- Antimonotonicity of `Descriptive.baireCyl` with respect to list prefixes: if `u <+: v`, then
`baireCyl v ⊆ baireCyl u`. -/
theorem baireCyl_mono_of_prefix {u v : List ℕ} (h : u <+: v) :
    baireCyl v ⊆ baireCyl u := by
  intro α hα i
  have hlen : u.length ≤ v.length := h.length_le
  let j : Fin v.length := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩
  have hαj : α i.val = v.get j := hα j
  have hget : u.get i = v.get j := by
    simp only [List.get_eq_getElem, j]
    exact h.getElem i.isLt
  exact hαj.trans hget.symm

private lemma prefix_of_le_of_step {u : ℕ → List ℕ} (hpref : ∀ n : ℕ, u n <+: u (n + 1)) :
    ∀ {m n : ℕ}, m ≤ n → u m <+: u n := by
  intro m n hmn
  induction hmn with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (hpref _)

/-- Completeness of nested cylinders on Baire space: every prefix-increasing sequence
`u : ℕ → List ℕ` whose lengths satisfy `n ≤ (u n).length` has nonempty intersection
`⋂ n, baireCyl (u n)`. -/
theorem exists_mem_iInter_baireCyl {u : ℕ → List ℕ}
    (hpref : ∀ n : ℕ, u n <+: u (n + 1)) (hlen : ∀ n : ℕ, n ≤ (u n).length) :
    ∃ α : ℕ → ℕ, ∀ n : ℕ, α ∈ baireCyl (u n) := by
  let α : ℕ → ℕ := fun k ↦
    (u (k + 1)).get ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hlen (k + 1))⟩
  refine ⟨α, fun n i ↦ ?_⟩
  dsimp only [α]
  simp only [List.get_eq_getElem]
  rcases le_total n (i.val + 1) with hle | hge
  · exact ((prefix_of_le_of_step hpref hle).getElem i.isLt).symm
  · exact (prefix_of_le_of_step hpref hge).getElem
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) (hlen (i.val + 1)))

private lemma prefix_of_mem_baireCyl {u v : List ℕ} {α : ℕ → ℕ}
    (hu : α ∈ baireCyl u) (hv : α ∈ baireCyl v) (hlen : u.length ≤ v.length) :
    u <+: v := by
  have htake : List.take u.length v = u := by
    refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
    · rw [List.length_take, Nat.min_eq_left hlen]
    · rw [List.getElem_take]
      have hku : α k = u[k] := by
        simpa only [List.get_eq_getElem] using hu ⟨k, hk2⟩
      have hkv : α k = v[k] := by
        simpa only [List.get_eq_getElem] using hv ⟨k, Nat.lt_of_lt_of_le hk2 hlen⟩
      exact hkv.symm.trans hku
  rw [← htake]
  exact List.take_prefix u.length v

private lemma exists_baireCyl_subset_of_isOpen {W : Set (ℕ → ℕ)} (hW : IsOpen W)
    (u₀ : List ℕ) {α : ℕ → ℕ} (hαu : α ∈ baireCyl u₀) (hαW : α ∈ W) :
    ∃ v : List ℕ, u₀ <+: v ∧ α ∈ baireCyl v ∧ baireCyl v ⊆ W := by
  obtain ⟨I, U, hIU, hpiW⟩ := isOpen_pi_iff.mp hW α hαW
  let K : ℕ := max u₀.length (I.sup id + 1)
  let v : List ℕ := List.ofFn (fun i : Fin K ↦ α i.val)
  have hv_mem : α ∈ baireCyl v := by
    intro i
    simp only [v, List.get_ofFn, Fin.val_cast]
  have hu_pref : u₀ <+: v := by
    refine prefix_of_mem_baireCyl hαu hv_mem ?_
    rw [List.length_ofFn]
    exact le_max_left _ _
  refine ⟨v, hu_pref, hv_mem, fun β hβ ↦ hpiW fun a ha ↦ ?_⟩
  have haK : a < K :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (le_max_right _ _)
  have ha_len : a < v.length := by
    rw [List.length_ofFn]
    exact haK
  have hβα : β a = α a := by
    have h1 : β a = v.get ⟨a, ha_len⟩ := hβ ⟨a, ha_len⟩
    rw [h1]
    simp only [v, List.get_ofFn, Fin.val_cast]
  rw [hβα]
  exact (hIU a ha).2

private lemma baireCyl_subset_iUnion_snoc (u : List ℕ) :
    baireCyl u ⊆ ⋃ d : ℕ, baireCyl (u ++ [d]) := by
  intro α hα
  refine Set.mem_iUnion.mpr ⟨α u.length, fun i ↦ ?_⟩
  simp only [List.get_eq_getElem]
  have hi_bound : i.val < u.length + 1 := by
    simpa only [List.length_append, List.length_singleton] using i.isLt
  by_cases hlt : i.val < u.length
  · rw [List.getElem_append_left hlt]
    simpa only [List.get_eq_getElem] using hα ⟨i.val, hlt⟩
  · have heq : i.val = u.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hi_bound) (Nat.not_lt.mp hlt)
    rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
    simp only [heq, Nat.sub_self, List.getElem_cons_zero]

/-! ### Local rectangular separation and linked inseparability -/

/-- A pair of subsets `P, N ⊆ X × Y` is *locally rectangularly separated* over `B ⊆ X` with respect
to `E ⊆ X × Y` and `V : ℕ → Set Y` if there exists a sequence `A : ℕ → Set X` of measurable sets
such that each `P ∩ (A m ×ˢ V m)` is rectangularly $\sigma$-covered inside `E` while the vertical
restriction `N ∩ (B ×ˢ Set.univ)` is covered by `⋃ m, (A m ×ˢ V m)`. -/
def IsLocallyRectSeparated {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E : Set (X × Y)) (V : ℕ → Set Y) (B : Set X) (P N : Set (X × Y)) : Prop :=
  ∃ A : ℕ → Set X,
    (∀ m : ℕ, MeasurableSet (A m)) ∧
      (∀ m : ℕ, IsRectSigmaCovered E (P ∩ (A m ×ˢ V m))) ∧
      N ∩ (B ×ˢ Set.univ) ⊆ ⋃ m : ℕ, (A m ×ˢ V m)

/-- Definitional unfolding of `Descriptive.IsLocallyRectSeparated`. -/
theorem isLocallyRectSeparated_def {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E : Set (X × Y)) (V : ℕ → Set Y) (B : Set X) (P N : Set (X × Y)) :
    IsLocallyRectSeparated E V B P N =
      (∃ A : ℕ → Set X,
        (∀ m : ℕ, MeasurableSet (A m)) ∧
          (∀ m : ℕ, IsRectSigmaCovered E (P ∩ (A m ×ˢ V m))) ∧
          N ∩ (B ×ˢ Set.univ) ⊆ ⋃ m : ℕ, (A m ×ˢ V m)) := rfl

/-- Logical characterization of `Descriptive.IsLocallyRectSeparated`. -/
theorem isLocallyRectSeparated_iff {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y} {B : Set X} {P N : Set (X × Y)} :
    IsLocallyRectSeparated E V B P N ↔
      ∃ A : ℕ → Set X,
        (∀ m : ℕ, MeasurableSet (A m)) ∧
          (∀ m : ℕ, IsRectSigmaCovered E (P ∩ (A m ×ˢ V m))) ∧
          N ∩ (B ×ˢ Set.univ) ⊆ ⋃ m : ℕ, (A m ×ˢ V m) := Iff.rfl

/-- Every pair `P, N ⊆ X × Y` is locally rectangularly separated over the empty base `∅ ⊆ X`. -/
theorem isLocallyRectSeparated_empty_base {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E : Set (X × Y)) (V : ℕ → Set Y) (P N : Set (X × Y)) :
    IsLocallyRectSeparated E V ∅ P N := by
  refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun m ↦ ?_, ?_⟩
  · refine (isRectSigmaCovered_empty E).mono ?_
    rintro ⟨_, _⟩ ⟨_, hx, _⟩
    exact hx
  · rintro ⟨_, _⟩ ⟨_, hx, _⟩
    exact False.elim hx

/-- Monotonicity of `Descriptive.IsLocallyRectSeparated` in the base set `B ⊆ X`. -/
theorem IsLocallyRectSeparated.mono_base {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y} {B B' : Set X} {P N : Set (X × Y)}
    (h : IsLocallyRectSeparated E V B P N) (hsub : B' ⊆ B) :
    IsLocallyRectSeparated E V B' P N := by
  obtain ⟨A, hA_meas, hA_cov, hN_sub⟩ := h
  exact ⟨A, hA_meas, hA_cov, fun p hp ↦ hN_sub ⟨hp.1, hsub hp.2.1, hp.2.2⟩⟩

/-- Monotonicity of `Descriptive.IsLocallyRectSeparated` in the right-hand set `N ⊆ X × Y`. -/
theorem IsLocallyRectSeparated.mono_right {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y} {B : Set X} {P N N' : Set (X × Y)}
    (h : IsLocallyRectSeparated E V B P N) (hsub : N' ⊆ N) :
    IsLocallyRectSeparated E V B P N' := by
  obtain ⟨A, hA_meas, hA_cov, hN_sub⟩ := h
  exact ⟨A, hA_meas, hA_cov, (Set.inter_subset_inter_left _ hsub).trans hN_sub⟩

/-- Countable-union closure of `Descriptive.IsLocallyRectSeparated` in the base set `B ⊆ X`. -/
theorem IsLocallyRectSeparated.iUnion_base {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {ι : Sort*} [Countable ι] {E : Set (X × Y)} {V : ℕ → Set Y}
    {B : ι → Set X} {P N : Set (X × Y)}
    (h : ∀ i : ι, IsLocallyRectSeparated E V (B i) P N) :
    IsLocallyRectSeparated E V (⋃ i : ι, B i) P N := by
  choose A hA_meas hA_cov hN_sub using h
  refine ⟨fun m ↦ ⋃ i : ι, A i m, fun m ↦ MeasurableSet.iUnion fun i ↦ hA_meas i m,
    fun m ↦ ?_, ?_⟩
  · refine (isRectSigmaCovered_iUnion fun i ↦ hA_cov i m).mono ?_
    rintro ⟨x, y⟩ ⟨hpP, hx, hy⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hpP, hxi, hy⟩
  · rintro ⟨x, y⟩ ⟨hpN, hxB, hyU⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxB
    obtain ⟨m, hxm, hym⟩ := Set.mem_iUnion.mp (hN_sub i ⟨hpN, hxi, hyU⟩)
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨i, hxm⟩, hym⟩

/-- Binary-union closure of `Descriptive.IsLocallyRectSeparated` in the base set `B ⊆ X`. -/
theorem IsLocallyRectSeparated.union_base {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y} {B₁ B₂ : Set X} {P N : Set (X × Y)}
    (h₁ : IsLocallyRectSeparated E V B₁ P N) (h₂ : IsLocallyRectSeparated E V B₂ P N) :
    IsLocallyRectSeparated E V (B₁ ∪ B₂) P N := by
  let seq : Bool → Set X := fun b ↦ Bool.casesOn b B₁ B₂
  have hu : IsLocallyRectSeparated E V (⋃ b : Bool, seq b) P N := by
    refine IsLocallyRectSeparated.iUnion_base fun b ↦ ?_
    cases b
    · exact h₁
    · exact h₂
  refine hu.mono_base ?_
  rintro x (hx | hx)
  · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  · exact Set.mem_iUnion.mpr ⟨true, hx⟩

/-- Countable-union closure of `Descriptive.IsLocallyRectSeparated` in the right-hand set `N`. -/
theorem IsLocallyRectSeparated.iUnion_right {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {ι : Sort*} [Countable ι] {E : Set (X × Y)} {V : ℕ → Set Y}
    {B : Set X} {P : Set (X × Y)} {N : ι → Set (X × Y)}
    (h : ∀ i : ι, IsLocallyRectSeparated E V B P (N i)) :
    IsLocallyRectSeparated E V B P (⋃ i : ι, N i) := by
  choose A hA_meas hA_cov hN_sub using h
  refine ⟨fun m ↦ ⋃ i : ι, A i m, fun m ↦ MeasurableSet.iUnion fun i ↦ hA_meas i m,
    fun m ↦ ?_, ?_⟩
  · refine (isRectSigmaCovered_iUnion fun i ↦ hA_cov i m).mono ?_
    rintro ⟨x, y⟩ ⟨hpP, hx, hy⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hpP, hxi, hy⟩
  · rintro ⟨x, y⟩ ⟨hpN, hxB, hyU⟩
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpN
    obtain ⟨m, hxm, hym⟩ := Set.mem_iUnion.mp (hN_sub i ⟨hpi, hxB, hyU⟩)
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨i, hxm⟩, hym⟩

/-- *Linked inseparability* of a finite tuple `M : Fin r → Set (X × Y)` of target sets together
with finite tuples `P, N : Fin q → Set (X × Y)` of comparison pairs relative to `E ⊆ X × Y` and
`V : ℕ → Set Y`: there do not exist measurable base sets `D : Fin r → Set X` and
`B : Fin q → Set X` with empty joint intersection `(⋂ i, D i) ∩ (⋂ l, B l) = ∅` such that each
`M i ∩ ((D i)ᶜ ×ˢ Set.univ)` is rectangularly $\sigma$-covered in `E` and each `(P l, N l)` is
locally rectangularly separated over `(B l)ᶜ`. -/
def IsLinkedInseparable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E : Set (X × Y)) (V : ℕ → Set Y)
    {r q : ℕ} (M : Fin r → Set (X × Y)) (P N : Fin q → Set (X × Y)) : Prop :=
  ¬ ∃ (D : Fin r → Set X) (B : Fin q → Set X),
      (∀ i : Fin r, MeasurableSet (D i)) ∧
        (∀ l : Fin q, MeasurableSet (B l)) ∧
        (∀ i : Fin r, IsRectSigmaCovered E (M i ∩ ((D i)ᶜ ×ˢ Set.univ))) ∧
        (∀ l : Fin q, IsLocallyRectSeparated E V (B l)ᶜ (P l) (N l)) ∧
        ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)) = ∅

/-- Definitional unfolding of `Descriptive.IsLinkedInseparable`. -/
theorem isLinkedInseparable_def {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (E : Set (X × Y)) (V : ℕ → Set Y)
    {r q : ℕ} (M : Fin r → Set (X × Y)) (P N : Fin q → Set (X × Y)) :
    IsLinkedInseparable E V M P N =
      (¬ ∃ (D : Fin r → Set X) (B : Fin q → Set X),
          (∀ i : Fin r, MeasurableSet (D i)) ∧
            (∀ l : Fin q, MeasurableSet (B l)) ∧
            (∀ i : Fin r, IsRectSigmaCovered E (M i ∩ ((D i)ᶜ ×ˢ Set.univ))) ∧
            (∀ l : Fin q, IsLocallyRectSeparated E V (B l)ᶜ (P l) (N l)) ∧
            ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)) = ∅) := rfl

/-- Logical characterization of `Descriptive.IsLinkedInseparable`. -/
theorem isLinkedInseparable_iff {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)} :
    IsLinkedInseparable E V M P N ↔
      ¬ ∃ (D : Fin r → Set X) (B : Fin q → Set X),
          (∀ i : Fin r, MeasurableSet (D i)) ∧
            (∀ l : Fin q, MeasurableSet (B l)) ∧
            (∀ i : Fin r, IsRectSigmaCovered E (M i ∩ ((D i)ᶜ ×ˢ Set.univ))) ∧
            (∀ l : Fin q, IsLocallyRectSeparated E V (B l)ᶜ (P l) (N l)) ∧
            ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)) = ∅ := Iff.rfl

/-- If `E ⊆ X × Y` is not rectangularly $\sigma$-covered inside itself, then the singleton system
`(![E], ![], ![])` is linked-inseparable for every `V : ℕ → Set Y`. -/
theorem isLinkedInseparable_singleton_of_not_isRectSigmaCovered
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} (V : ℕ → Set Y) (hnot : ¬ IsRectSigmaCovered E E) :
    IsLinkedInseparable E V ![E] ![] ![] := by
  rintro ⟨D, B, -, -, hM, -, hempty⟩
  apply hnot
  refine (hM 0).mono ?_
  rintro ⟨x, y⟩ hxy
  refine ⟨hxy, fun hxD0 ↦ ?_, trivial⟩
  have hmem : x ∈ (⋂ i : Fin 1, D i) ∩ (⋂ l : Fin 0, B l) := by
    refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, Set.mem_iInter.mpr fun l ↦ Fin.elim0 l⟩
    rw [Fin.eq_zero i]
    exact hxD0
  rw [hempty] at hmem
  exact hmem

/-- Countable pigeonhole splitting in a left slot `M i₀`: if `IsLinkedInseparable E V M P N` and
`M i₀ ⊆ ⋃ s : ι, M' s` for a countable index type `ι`, then replacing `M i₀` by `M' s` preserves
linked inseparability for at least one `s : ι`. -/
theorem IsLinkedInseparable.exists_split_left
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {ι : Sort*} [Countable ι]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N) (i₀ : Fin r)
    {M' : ι → Set (X × Y)} (hcov : M i₀ ⊆ ⋃ s : ι, M' s) :
    ∃ s : ι, IsLinkedInseparable E V (Function.update M i₀ (M' s)) P N := by
  classical
  by_contra hnone
  push Not at hnone
  have hex : ∀ s : ι, ∃ (D : Fin r → Set X) (B : Fin q → Set X),
      (∀ i : Fin r, MeasurableSet (D i)) ∧
        (∀ l : Fin q, MeasurableSet (B l)) ∧
        (∀ i : Fin r,
          IsRectSigmaCovered E (Function.update M i₀ (M' s) i ∩ ((D i)ᶜ ×ˢ Set.univ))) ∧
        (∀ l : Fin q, IsLocallyRectSeparated E V (B l)ᶜ (P l) (N l)) ∧
        ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)) = ∅ := by
    intro s
    have hs := hnone s
    rw [isLinkedInseparable_iff] at hs
    push Not at hs
    exact hs
  choose Ds Bs hDs hBs hMs hLs hemptys using hex
  let D : Fin r → Set X := Function.update (fun i ↦ ⋂ s : ι, Ds s i) i₀ (⋃ s : ι, Ds s i₀)
  let B : Fin q → Set X := fun l ↦ ⋂ s : ι, Bs s l
  apply h
  refine ⟨D, B, ?_, fun l ↦ MeasurableSet.iInter fun s ↦ hBs s l, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · rw [hi]
      dsimp only [D]
      rw [Function.update_self]
      exact MeasurableSet.iUnion fun s ↦ hDs s i₀
    · dsimp only [D]
      rw [Function.update_of_ne hi]
      exact MeasurableSet.iInter fun s ↦ hDs s i
  · intro i
    by_cases hi : i = i₀
    · rw [hi]
      dsimp only [D]
      rw [Function.update_self]
      have hcovs : ∀ s : ι, IsRectSigmaCovered E (M' s ∩ ((Ds s i₀)ᶜ ×ˢ Set.univ)) := by
        intro s
        have hs := hMs s i₀
        rw [Function.update_self] at hs
        exact hs
      refine (isRectSigmaCovered_iUnion hcovs).mono ?_
      rintro ⟨x, y⟩ ⟨hxyM, hxD, hyU⟩
      obtain ⟨s, hxy_s⟩ := Set.mem_iUnion.mp (hcov hxyM)
      have hxs : x ∈ (Ds s i₀)ᶜ := fun hxs ↦ hxD (Set.mem_iUnion.mpr ⟨s, hxs⟩)
      exact Set.mem_iUnion.mpr ⟨s, hxy_s, hxs, hyU⟩
    · dsimp only [D]
      rw [Function.update_of_ne hi]
      have hcovs : ∀ s : ι, IsRectSigmaCovered E (M i ∩ ((Ds s i)ᶜ ×ˢ Set.univ)) := by
        intro s
        have hs := hMs s i
        rw [Function.update_of_ne hi] at hs
        exact hs
      refine (isRectSigmaCovered_iUnion hcovs).mono ?_
      rintro ⟨x, y⟩ ⟨hxyM, hxD, hyU⟩
      rw [Set.compl_iInter] at hxD
      obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hxD
      exact Set.mem_iUnion.mpr ⟨s, hxyM, hxs, hyU⟩
  · intro l
    dsimp only [B]
    rw [Set.compl_iInter]
    exact IsLocallyRectSeparated.iUnion_base fun s ↦ hLs s l
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxD, hxB⟩ ↦ ?_
    have hxDi₀ : x ∈ ⋃ s : ι, Ds s i₀ := by
      have hmem := Set.mem_iInter.mp hxD i₀
      dsimp only [D] at hmem
      rw [Function.update_self] at hmem
      exact hmem
    obtain ⟨s₀, hxs₀⟩ := Set.mem_iUnion.mp hxDi₀
    have hmem_s₀ : x ∈ (⋂ i : Fin r, Ds s₀ i) ∩ (⋂ l : Fin q, Bs s₀ l) := by
      refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, Set.mem_iInter.mpr fun l ↦ ?_⟩
      · by_cases hi : i = i₀
        · rw [hi]
          exact hxs₀
        · have hmem := Set.mem_iInter.mp hxD i
          dsimp only [D] at hmem
          rw [Function.update_of_ne hi] at hmem
          exact Set.mem_iInter.mp hmem s₀
      · exact Set.mem_iInter.mp (Set.mem_iInter.mp hxB l) s₀
    rw [hemptys s₀] at hmem_s₀
    exact hmem_s₀

/-- Countable pigeonhole splitting in a right slot `N l₀`: if `IsLinkedInseparable E V M P N` and
`N l₀ ⊆ ⋃ s : ι, N' s` for a countable index type `ι`, then replacing `N l₀` by `N' s` preserves
linked inseparability for at least one `s : ι`. -/
theorem IsLinkedInseparable.exists_split_right
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {ι : Sort*} [Countable ι]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N) (l₀ : Fin q)
    {N' : ι → Set (X × Y)} (hcov : N l₀ ⊆ ⋃ s : ι, N' s) :
    ∃ s : ι, IsLinkedInseparable E V M P (Function.update N l₀ (N' s)) := by
  classical
  by_contra hnone
  push Not at hnone
  have hex : ∀ s : ι, ∃ (D : Fin r → Set X) (B : Fin q → Set X),
      (∀ i : Fin r, MeasurableSet (D i)) ∧
        (∀ l : Fin q, MeasurableSet (B l)) ∧
        (∀ i : Fin r, IsRectSigmaCovered E (M i ∩ ((D i)ᶜ ×ˢ Set.univ))) ∧
        (∀ l : Fin q,
          IsLocallyRectSeparated E V (B l)ᶜ (P l) (Function.update N l₀ (N' s) l)) ∧
        ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)) = ∅ := by
    intro s
    have hs := hnone s
    rw [isLinkedInseparable_iff] at hs
    push Not at hs
    exact hs
  choose Ds Bs hDs hBs hMs hLs hemptys using hex
  let D : Fin r → Set X := fun i ↦ ⋂ s : ι, Ds s i
  let B : Fin q → Set X := Function.update (fun l ↦ ⋂ s : ι, Bs s l) l₀ (⋃ s : ι, Bs s l₀)
  apply h
  refine ⟨D, B, fun i ↦ MeasurableSet.iInter fun s ↦ hDs s i, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = l₀
    · rw [hl]
      dsimp only [B]
      rw [Function.update_self]
      exact MeasurableSet.iUnion fun s ↦ hBs s l₀
    · dsimp only [B]
      rw [Function.update_of_ne hl]
      exact MeasurableSet.iInter fun s ↦ hBs s l
  · intro i
    refine (isRectSigmaCovered_iUnion fun s ↦ hMs s i).mono ?_
    rintro ⟨x, y⟩ ⟨hxyM, hxD, hyU⟩
    dsimp only [D] at hxD
    rw [Set.compl_iInter] at hxD
    obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hxD
    exact Set.mem_iUnion.mpr ⟨s, hxyM, hxs, hyU⟩
  · intro l
    by_cases hl : l = l₀
    · rw [hl]
      dsimp only [B]
      rw [Function.update_self]
      refine (IsLocallyRectSeparated.iUnion_right fun s ↦ ?_).mono_right hcov
      have hlocs := hLs s l₀
      rw [Function.update_self] at hlocs
      refine hlocs.mono_base fun x hx hxs ↦ hx (Set.mem_iUnion.mpr ⟨s, hxs⟩)
    · dsimp only [B]
      rw [Function.update_of_ne hl, Set.compl_iInter]
      refine IsLocallyRectSeparated.iUnion_base fun s ↦ ?_
      have hlocs := hLs s l
      rw [Function.update_of_ne hl] at hlocs
      exact hlocs
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxD, hxB⟩ ↦ ?_
    have hxBl₀ : x ∈ ⋃ s : ι, Bs s l₀ := by
      have hmem := Set.mem_iInter.mp hxB l₀
      dsimp only [B] at hmem
      rw [Function.update_self] at hmem
      exact hmem
    obtain ⟨s₀, hxs₀⟩ := Set.mem_iUnion.mp hxBl₀
    have hmem_s₀ : x ∈ (⋂ i : Fin r, Ds s₀ i) ∩ (⋂ l : Fin q, Bs s₀ l) := by
      refine ⟨Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hxD i) s₀,
        Set.mem_iInter.mpr fun l ↦ ?_⟩
      by_cases hl : l = l₀
      · rw [hl]
        exact hxs₀
      · have hmem := Set.mem_iInter.mp hxB l
        dsimp only [B] at hmem
        rw [Function.update_of_ne hl] at hmem
        exact Set.mem_iInter.mp hmem s₀
    rw [hemptys s₀] at hmem_s₀
    exact hmem_s₀

/-! ### Spawning, Baire-cylinder refinement, and fiberwise intersection -/

/-- Spawning a complementary comparison pair `(M i₀, Eᶜ)` from a left target `M i₀` preserves
linked inseparability whenever `Set.range V` is a topological basis of `Y`. -/
theorem IsLinkedInseparable.spawn_compl
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    (hbasis : TopologicalSpace.IsTopologicalBasis (Set.range V))
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N) (i₀ : Fin r) :
    IsLinkedInseparable E V M (Fin.snoc P (M i₀)) (Fin.snoc N Eᶜ) := by
  classical
  rintro ⟨D, B, hD, hB, hM_cov, hLoc, hempty⟩
  let B₀ : Set X := B (Fin.last q)
  let B' : Fin q → Set X := Fin.init B
  have hLoc_last : IsLocallyRectSeparated E V B₀ᶜ (M i₀) Eᶜ := by
    have hlast := hLoc (Fin.last q)
    rw [Fin.snoc_last, Fin.snoc_last] at hlast
    exact hlast
  obtain ⟨A, hA_meas, hA_cov, hEc_sub⟩ := hLoc_last
  let C : Set (X × Y) :=
    (B₀ᶜ ×ˢ Set.univ) ∩ ⋂ m : ℕ, (((A m)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (V m)ᶜ))
  have hC_rect : IsRectClosedInter C := by
    refine (isRectClosedInter_prod_univ (hB (Fin.last q)).compl).inter ?_
    refine isRectClosedInter_iInter fun m ↦ ?_
    exact isRectClosedInter_single (hA_meas m).compl
      (hbasis.isOpen (Set.mem_range_self m)).isClosed_compl
  have hC_sub : C ⊆ E := by
    rintro ⟨x, y⟩ ⟨⟨hxB₀, _⟩, hmemC⟩
    by_contra hnotE
    obtain ⟨m, hxm, hym⟩ := Set.mem_iUnion.mp (hEc_sub ⟨hnotE, hxB₀, trivial⟩)
    rcases Set.mem_iInter.mp hmemC m with ⟨hxA, _⟩ | ⟨_, hyV⟩
    · exact hxA hxm
    · exact hyV hym
  have hM_B₀ : IsRectSigmaCovered E (M i₀ ∩ (B₀ᶜ ×ˢ Set.univ)) := by
    refine ((isRectSigmaCovered_iUnion hA_cov).union
      (IsRectSigmaCovered.of_isRectClosedInter hC_rect hC_sub)).mono ?_
    rintro ⟨x, y⟩ ⟨hxyM, hxB₀, _⟩
    by_cases hex : ∃ m : ℕ, x ∈ A m ∧ y ∈ V m
    · obtain ⟨m, hxm, hym⟩ := hex
      exact Or.inl (Set.mem_iUnion.mpr ⟨m, hxyM, hxm, hym⟩)
    · refine Or.inr ⟨⟨hxB₀, trivial⟩, Set.mem_iInter.mpr fun m ↦ ?_⟩
      by_cases hxm : x ∈ A m
      · exact Or.inr ⟨trivial, fun hym ↦ hex ⟨m, hxm, hym⟩⟩
      · exact Or.inl ⟨hxm, trivial⟩
  let D' : Fin r → Set X := Function.update D i₀ (D i₀ ∩ B₀)
  apply h
  refine ⟨D', B', ?_, fun l ↦ hB l.castSucc, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · rw [hi]
      dsimp only [D']
      rw [Function.update_self]
      exact (hD i₀).inter (hB (Fin.last q))
    · dsimp only [D']
      rw [Function.update_of_ne hi]
      exact hD i
  · intro i
    by_cases hi : i = i₀
    · rw [hi]
      dsimp only [D']
      rw [Function.update_self]
      refine ((hM_cov i₀).union hM_B₀).mono ?_
      rintro ⟨x, y⟩ ⟨hxyM, hxD', _⟩
      by_cases hxD : x ∈ D i₀
      · exact Or.inr ⟨hxyM, fun hxB₀ ↦ hxD' ⟨hxD, hxB₀⟩, trivial⟩
      · exact Or.inl ⟨hxyM, hxD, trivial⟩
    · dsimp only [D']
      rw [Function.update_of_ne hi]
      exact hM_cov i
  · intro l
    have hloc := hLoc l.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hloc
    exact hloc
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxD', hxB'⟩ ↦ ?_
    have hxi₀ : x ∈ D i₀ ∩ B₀ := by
      have hmem := Set.mem_iInter.mp hxD' i₀
      dsimp only [D'] at hmem
      rw [Function.update_self] at hmem
      exact hmem
    have hmem_all : x ∈ (⋂ i : Fin r, D i) ∩ (⋂ l : Fin (q + 1), B l) := by
      refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, Set.mem_iInter.mpr fun l ↦ ?_⟩
      · by_cases hi : i = i₀
        · rw [hi]
          exact hxi₀.1
        · have hmem := Set.mem_iInter.mp hxD' i
          dsimp only [D'] at hmem
          rw [Function.update_of_ne hi] at hmem
          exact hmem
      · refine Fin.lastCases hxi₀.2 (fun l₀' ↦ ?_) l
        exact Set.mem_iInter.mp hxB' l₀'
    rw [hempty] at hmem_all
    exact hmem_all

/-- Spawning a new left target `P l₀ ∩ (Set.univ ×ˢ U)` from a comparison pair `(P l₀, N l₀)` whose
right-hand set satisfies `N l₀ ⊆ Set.univ ×ˢ U` for an open set `U ⊆ Y` preserves linked
inseparability whenever `Set.range V` is a topological basis of `Y`. -/
theorem IsLinkedInseparable.spawn_open_inter
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    (hbasis : TopologicalSpace.IsTopologicalBasis (Set.range V))
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N) (l₀ : Fin q) {U : Set Y}
    (hU : IsOpen U) (hN : N l₀ ⊆ Set.univ ×ˢ U) :
    IsLinkedInseparable E V (Fin.snoc M (P l₀ ∩ (Set.univ ×ˢ U))) P N := by
  classical
  rintro ⟨D, B, hD, hB, hM_cov, hLoc, hempty⟩
  let D₀ : Set X := D (Fin.last r)
  let D' : Fin r → Set X := Fin.init D
  have hM_last : IsRectSigmaCovered E ((P l₀ ∩ (Set.univ ×ˢ U)) ∩ (D₀ᶜ ×ˢ Set.univ)) := by
    have hlast := hM_cov (Fin.last r)
    rw [Fin.snoc_last] at hlast
    exact hlast
  have hD₀_loc : IsLocallyRectSeparated E V D₀ᶜ (P l₀) (N l₀) := by
    let A : ℕ → Set X := fun m ↦ if V m ⊆ U then D₀ᶜ else ∅
    refine ⟨A, ?_, ?_, ?_⟩
    · intro m
      dsimp only [A]
      split_ifs
      · exact (hD (Fin.last r)).compl
      · exact MeasurableSet.empty
    · intro m
      dsimp only [A]
      split_ifs with hm
      · refine hM_last.mono ?_
        rintro ⟨x, y⟩ ⟨hxyP, hxD₀, hyV⟩
        exact ⟨⟨hxyP, trivial, hm hyV⟩, hxD₀, trivial⟩
      · refine (isRectSigmaCovered_empty E).mono ?_
        rintro ⟨_, _⟩ ⟨_, hx, _⟩
        exact hx
    · rintro ⟨x, y⟩ ⟨hxyN, hxD₀, _⟩
      have hyU : y ∈ U := (hN hxyN).2
      obtain ⟨t, ⟨m, rfl⟩, hym, hmU⟩ := hbasis.mem_nhds_iff.mp (hU.mem_nhds hyU)
      refine Set.mem_iUnion.mpr ⟨m, ?_, hym⟩
      dsimp only [A]
      simp only [hmU, ↓reduceIte]
      exact hxD₀
  let B' : Fin q → Set X := Function.update B l₀ (B l₀ ∩ D₀)
  apply h
  refine ⟨D', B', fun i ↦ hD i.castSucc, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = l₀
    · rw [hl]
      dsimp only [B']
      rw [Function.update_self]
      exact (hB l₀).inter (hD (Fin.last r))
    · dsimp only [B']
      rw [Function.update_of_ne hl]
      exact hB l
  · intro i
    have hcov := hM_cov i.castSucc
    rw [Fin.snoc_castSucc] at hcov
    exact hcov
  · intro l
    by_cases hl : l = l₀
    · rw [hl]
      dsimp only [B']
      rw [Function.update_self]
      refine ((hLoc l₀).union_base hD₀_loc).mono_base ?_
      intro x hx
      by_cases hxB : x ∈ B l₀
      · exact Or.inr fun hxD₀ ↦ hx ⟨hxB, hxD₀⟩
      · exact Or.inl hxB
    · dsimp only [B']
      rw [Function.update_of_ne hl]
      exact hLoc l
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxD', hxB'⟩ ↦ ?_
    have hxl₀ : x ∈ B l₀ ∩ D₀ := by
      have hmem := Set.mem_iInter.mp hxB' l₀
      dsimp only [B'] at hmem
      rw [Function.update_self] at hmem
      exact hmem
    have hmem_all : x ∈ (⋂ i : Fin (r + 1), D i) ∩ (⋂ l : Fin q, B l) := by
      refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, Set.mem_iInter.mpr fun l ↦ ?_⟩
      · refine Fin.lastCases hxl₀.2 (fun i₀' ↦ ?_) i
        exact Set.mem_iInter.mp hxD' i₀'
      · by_cases hl : l = l₀
        · rw [hl]
          exact hxl₀.1
        · have hmem := Set.mem_iInter.mp hxB' l
          dsimp only [B'] at hmem
          rw [Function.update_of_ne hl] at hmem
          exact hmem
    rw [hempty] at hmem_all
    exact hmem_all

private lemma exists_baireCyl_chain_refinement
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {Q : List ℕ → Prop} {u₁ : List ℕ} (hu₁ : Q u₁)
    (hstep : ∀ u : List ℕ, Q u → ∃ d : ℕ, Q (u ++ [d]))
    {f : (ℕ → ℕ) → X × Y} (hf : Continuous f) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u' : List ℕ) (x₀ : X) (y₀ : Y),
      u₁ <+: u' ∧
        L < u'.length ∧
        f '' baireCyl u' ⊆ Metric.ball x₀ ε ×ˢ Metric.ball y₀ ε ∧
        Q u' := by
  classical
  have hex_sub : ∀ s : {u : List ℕ // Q u}, ∃ d : ℕ, Q (s.val ++ [d]) :=
      fun s ↦ hstep s.val s.property
  choose nextDigit hnextDigit using hex_sub
  let chain : ℕ → {u : List ℕ // Q u} := fun t ↦
    Nat.rec ⟨u₁, hu₁⟩ (fun _ s ↦ ⟨s.val ++ [nextDigit s], hnextDigit s⟩) t
  have hchain_pref : ∀ t : ℕ, (chain t).val <+: (chain (t + 1)).val := fun t ↦
    List.prefix_append (chain t).val [nextDigit (chain t)]
  have hchain_len : ∀ t : ℕ, (chain t).val.length = u₁.length + t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change ((chain t).val ++ [nextDigit (chain t)]).length = u₁.length + (t + 1)
      rw [List.length_append, List.length_singleton, ih, Nat.add_assoc]
  obtain ⟨α, hα⟩ := exists_mem_iInter_baireCyl hchain_pref fun t ↦ by
    rw [hchain_len t]
    exact Nat.le_add_left t u₁.length
  let x₀ : X := (f α).1
  let y₀ : Y := (f α).2
  have hO_open : IsOpen (f ⁻¹' (Metric.ball x₀ ε ×ˢ Metric.ball y₀ ε)) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hf
  have hαO : α ∈ f ⁻¹' (Metric.ball x₀ ε ×ˢ Metric.ball y₀ ε) :=
    ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩
  have hα_nil : α ∈ baireCyl [] := by
    rw [baireCyl_nil]
    trivial
  obtain ⟨w, -, hαw, hwO⟩ := exists_baireCyl_subset_of_isOpen hO_open [] hα_nil hαO
  let t : ℕ := max (L + 1) w.length
  let u' : List ℕ := (chain t).val
  have hu₁_pref : u₁ <+: u' := prefix_of_le_of_step hchain_pref (Nat.zero_le t)
  have hL_lt : L < u'.length := by
    change L < (chain t).val.length
    rw [hchain_len t]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self L)
      (le_trans (le_max_left (L + 1) w.length) (Nat.le_add_left t u₁.length))
  have hw_pref : w <+: u' := by
    refine prefix_of_mem_baireCyl hαw (hα t) ?_
    change w.length ≤ (chain t).val.length
    rw [hchain_len t]
    exact le_trans (le_max_right (L + 1) w.length) (Nat.le_add_left t u₁.length)
  have himg : f '' baireCyl u' ⊆ Metric.ball x₀ ε ×ˢ Metric.ball y₀ ε :=
    Set.image_subset_iff.mpr ((baireCyl_mono_of_prefix hw_pref).trans hwO)
  exact ⟨u', x₀, y₀, hu₁_pref, hL_lt, himg, (chain t).property⟩

/-- Baire-cylinder diameter and open-slice refinement in a left slot `M i₀`: if `M i₀` is the
continuous image `f '' (baireCyl u₀ ∩ W)` for an open subset `W ⊆ (ℕ → ℕ)`, then `u₀` extends to a
prefix `u'` of length strictly exceeding `L` with `baireCyl u' ⊆ W`, image inside an
$\varepsilon$-ball product `Metric.ball x₀ ε ×ˢ Metric.ball y₀ ε`, and preserved linked
inseparability. -/
theorem IsLinkedInseparable.refine_baireCyl_left
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N) (i₀ : Fin r)
    {f : (ℕ → ℕ) → X × Y} (hf : Continuous f)
    {u₀ : List ℕ} {W : Set (ℕ → ℕ)} (hW : IsOpen W)
    (hM : M i₀ = f '' (baireCyl u₀ ∩ W)) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u' : List ℕ) (x₀ : X) (y₀ : Y),
      u₀ <+: u' ∧
        L < u'.length ∧
        baireCyl u' ⊆ W ∧
        f '' baireCyl u' ⊆ Metric.ball x₀ ε ×ˢ Metric.ball y₀ ε ∧
        IsLinkedInseparable E V (Function.update M i₀ (f '' baireCyl u')) P N := by
  classical
  let Idx := {v : List ℕ // u₀ <+: v ∧ baireCyl v ⊆ W}
  have hcov_W : M i₀ ⊆ ⋃ s : Idx, f '' baireCyl s.val := by
    rw [hM]
    rintro _ ⟨α, ⟨hαu, hαW⟩, rfl⟩
    obtain ⟨v, huv, hαv, hvW⟩ := exists_baireCyl_subset_of_isOpen hW u₀ hαu hαW
    exact Set.mem_iUnion.mpr ⟨⟨v, huv, hvW⟩, ⟨α, hαv, rfl⟩⟩
  obtain ⟨⟨u₁, hu₀_u₁, hu₁_W⟩, hu₁_insep⟩ := h.exists_split_left i₀ hcov_W
  have hstep : ∀ u : List ℕ,
      IsLinkedInseparable E V (Function.update M i₀ (f '' baireCyl u)) P N →
        ∃ d : ℕ,
          IsLinkedInseparable E V (Function.update M i₀ (f '' baireCyl (u ++ [d]))) P N := by
    intro u hu
    have hcov_step :
        Function.update M i₀ (f '' baireCyl u) i₀ ⊆ ⋃ d : ℕ, f '' baireCyl (u ++ [d]) := by
      rw [Function.update_self]
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨d, hαd⟩ := Set.mem_iUnion.mp (baireCyl_subset_iUnion_snoc u hα)
      exact Set.mem_iUnion.mpr ⟨d, ⟨α, hαd, rfl⟩⟩
    obtain ⟨d, hd⟩ := hu.exists_split_left i₀ hcov_step
    rw [Function.update_idem] at hd
    exact ⟨d, hd⟩
  obtain ⟨u', x₀, y₀, hu₁_u', hL_lt, himg, hu'_insep⟩ :=
    exists_baireCyl_chain_refinement hu₁_insep hstep hf L hε
  exact ⟨u', x₀, y₀, hu₀_u₁.trans hu₁_u', hL_lt,
    (baireCyl_mono_of_prefix hu₁_u').trans hu₁_W, himg, hu'_insep⟩

/-- Baire-cylinder diameter refinement in a right slot `N l₀`: if `N l₀ = g '' baireCyl w₀` for a
continuous map `g : (ℕ → ℕ) → X × Y`, then `w₀` extends to a prefix `w'` of length strictly
exceeding `L` with image inside an $\varepsilon$-ball product `Metric.ball x₀ ε ×ˢ Metric.ball z₀ ε`
and preserved linked inseparability. -/
theorem IsLinkedInseparable.refine_baireCyl_right
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N) (l₀ : Fin q)
    {g : (ℕ → ℕ) → X × Y} (hg : Continuous g)
    {w₀ : List ℕ} (hN : N l₀ = g '' baireCyl w₀) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w' : List ℕ) (x₀ : X) (z₀ : Y),
      w₀ <+: w' ∧
        L < w'.length ∧
        g '' baireCyl w' ⊆ Metric.ball x₀ ε ×ˢ Metric.ball z₀ ε ∧
        IsLinkedInseparable E V M P (Function.update N l₀ (g '' baireCyl w')) := by
  classical
  have hw₀_insep : IsLinkedInseparable E V M P (Function.update N l₀ (g '' baireCyl w₀)) := by
    rw [← hN, Function.update_eq_self]
    exact h
  have hstep : ∀ w : List ℕ,
      IsLinkedInseparable E V M P (Function.update N l₀ (g '' baireCyl w)) →
        ∃ d : ℕ,
          IsLinkedInseparable E V M P (Function.update N l₀ (g '' baireCyl (w ++ [d]))) := by
    intro w hw
    have hcov_step :
        Function.update N l₀ (g '' baireCyl w) l₀ ⊆ ⋃ d : ℕ, g '' baireCyl (w ++ [d]) := by
      rw [Function.update_self]
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨d, hαd⟩ := Set.mem_iUnion.mp (baireCyl_subset_iUnion_snoc w hα)
      exact Set.mem_iUnion.mpr ⟨d, ⟨α, hαd, rfl⟩⟩
    obtain ⟨d, hd⟩ := hw.exists_split_right l₀ hcov_step
    rw [Function.update_idem] at hd
    exact ⟨d, hd⟩
  exact exists_baireCyl_chain_refinement hw₀_insep hstep hg L hε

/-- Any linked-inseparable configuration `(M, P, N)` forces nonempty joint intersection
`((⋂ i, D i) ∩ (⋂ l, B l)).Nonempty` of measurable base enclosures satisfying `M i ⊆ D i ×ˢ univ`
and `N l ⊆ B l ×ˢ univ`. -/
theorem IsLinkedInseparable.nonempty_iInter_of_subset_prod
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P N : Fin q → Set (X × Y)}
    (h : IsLinkedInseparable E V M P N)
    {D : Fin r → Set X} {B : Fin q → Set X}
    (hD : ∀ i : Fin r, MeasurableSet (D i))
    (hB : ∀ l : Fin q, MeasurableSet (B l))
    (hM : ∀ i : Fin r, M i ⊆ D i ×ˢ Set.univ)
    (hN : ∀ l : Fin q, N l ⊆ B l ×ˢ Set.univ) :
    ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)).Nonempty := by
  by_contra hnot
  have hempty : ((⋂ i : Fin r, D i) ∩ (⋂ l : Fin q, B l)) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hnot
  apply h
  refine ⟨D, B, hD, hB, ?_, ?_, hempty⟩
  · intro i
    refine (isRectSigmaCovered_empty E).mono ?_
    rintro ⟨x, y⟩ ⟨hxyM, hxDc, _⟩
    exact False.elim (hxDc (hM i hxyM).1)
  · intro l
    refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun m ↦ ?_, ?_⟩
    · refine (isRectSigmaCovered_empty E).mono ?_
      rintro ⟨_, _⟩ ⟨_, hx, _⟩
      exact hx
    · rintro ⟨x, y⟩ ⟨hxyN, hxBc, _⟩
      exact False.elim (hxBc (hN l hxyN).1)

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete positive and negative membership witness for `Descriptive.baireCyl [1, 2]`: the shifted
identity sequence `n ↦ n + 1` belongs to `baireCyl [1, 2]`, whereas the constant zero sequence does
not. -/
theorem mem_and_notMem_baireCyl_pair :
    (fun n : ℕ ↦ n + 1) ∈ baireCyl [1, 2] ∧ (fun _ : ℕ ↦ 0) ∉ baireCyl [1, 2] := by
  refine ⟨fun i ↦ ?_, fun h0 ↦ ?_⟩
  · fin_cases i
    · rfl
    · rfl
  · have hhead : (0 : ℕ) = 1 := h0 ⟨0, by decide⟩
    exact Nat.zero_ne_one hhead

/-- Concrete inhabited witness on `ℕ × ℕ`: relative to `E = ∅` and the singleton open basis
`n ↦ {n}` of discrete `ℕ`, `![Set.univ]` with spawned pair `(![Set.univ], ![∅ᶜ])` is
linked-inseparable, whereas relative to `E = Set.univ` the system `(![Set.univ], ![], ![])` is
rectangularly covered and hence not linked-inseparable. -/
theorem isLinkedInseparable_empty_univ_nat :
    IsLinkedInseparable (∅ : Set (ℕ × ℕ)) (fun n : ℕ ↦ ({n} : Set ℕ))
        ![Set.univ] ![Set.univ] ![(∅ : Set (ℕ × ℕ))ᶜ] ∧
      ¬ IsLinkedInseparable (Set.univ : Set (ℕ × ℕ)) (fun n : ℕ ↦ ({n} : Set ℕ))
        ![Set.univ] ![] ![] := by
  have hbasis : TopologicalSpace.IsTopologicalBasis (Set.range fun n : ℕ ↦ ({n} : Set ℕ)) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact isOpen_discrete {n}
    · intro n U hnU _
      exact ⟨{n}, ⟨n, rfl⟩, rfl, Set.singleton_subset_iff.mpr hnU⟩
  have hinsep :
      IsLinkedInseparable (∅ : Set (ℕ × ℕ)) (fun n : ℕ ↦ ({n} : Set ℕ)) ![Set.univ] ![] ![] := by
    rintro ⟨D, B, -, -, hM, -, hempty⟩
    obtain ⟨C, -, hC_sub, hcov⟩ := hM 0
    have h0D : (0 : ℕ) ∉ D 0 := by
      intro h0
      have hmem : (0 : ℕ) ∈ (⋂ i : Fin 1, D i) ∩ (⋂ l : Fin 0, B l) := by
        refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, Set.mem_iInter.mpr fun l ↦ Fin.elim0 l⟩
        rw [Fin.eq_zero i]
        exact h0
      rw [hempty] at hmem
      exact hmem
    have hp : ((0 : ℕ), (0 : ℕ)) ∈ ⋃ n : ℕ, C n := hcov ⟨trivial, h0D, trivial⟩
    obtain ⟨n, hpn⟩ := Set.mem_iUnion.mp hp
    exact hC_sub n hpn
  refine ⟨?_, fun hsep ↦ hsep ⟨![∅], ![], ?_, fun l ↦ Fin.elim0 l, ?_, fun l ↦ Fin.elim0 l, ?_⟩⟩
  · have hspawn := hinsep.spawn_compl hbasis 0
    have hsnoc1 : Fin.snoc (![] : Fin 0 → Set (ℕ × ℕ)) (![Set.univ] 0) = ![Set.univ] := by
      ext l
      rw [Fin.eq_zero l]
      rfl
    have hsnoc2 :
        Fin.snoc (![] : Fin 0 → Set (ℕ × ℕ)) (∅ : Set (ℕ × ℕ))ᶜ = ![(∅ : Set (ℕ × ℕ))ᶜ] := by
      ext l
      rw [Fin.eq_zero l]
      rfl
    rw [hsnoc1, hsnoc2] at hspawn
    exact hspawn
  · intro i
    rw [Fin.eq_zero i]
    exact MeasurableSet.empty
  · intro i
    rw [Fin.eq_zero i]
    exact (IsRectSigmaCovered.of_isRectClosedInter isRectClosedInter_univ Set.Subset.rfl).mono
      (Set.subset_univ _)
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxD, _⟩ ↦ ?_
    exact Set.mem_iInter.mp hxD 0

end Descriptive
