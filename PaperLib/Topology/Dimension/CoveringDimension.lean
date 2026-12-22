module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Topology.PureDimension

/-!
# Lebesgue Covering Dimension

Lebesgue covering dimension for general topological spaces without normality hypotheses:
1. **Core API**: `HasCoveringDimLT`, `HasCoveringDimLE`, `coveringDim`, and `HasFiniteCoveringDim`.
2. **Embeddings, witnesses, and Krull bridge**: closed embeddings, homeomorphisms, discrete/finite
   $T_1$ and preconnected $T_1$ bounds, `FinThreeWedge`, `ZeroPointNat`, and pure Krull dimension
   zero on $T_2$ spaces (`topologicalKrullDim_le_zero_of_t2Space`,
   `TauCeti.isPureDimensional_zero_of_t2Space`).
3. **Refinement order and closed sum theorems**: `HasCoverOrderLE`, open-cover refinements,
   relative closed shrinking, finite and locally finite closed sum theorems, closed-shell and
   disjoint open cover bounds, and Čech's open-subspace reduction.

## Main declarations

- `HasCoveringDimLT`, `HasCoveringDimLE`, `coveringDim`, `HasFiniteCoveringDim`,
  `coveringDim_le_iff`, `coveringDim_lt_iff`, `coveringDim_eq_bot_iff`, `coveringDim_eq_top_iff`.
- `Topology.IsClosedEmbedding.coveringDim_le`, `Homeomorph.coveringDim_congr`,
  `Set.subtypeInterHomeomorph`, `Set.subtypePreimageHomeomorph`, `Set.subtypeImageHomeomorph`,
  `FinThreeWedge`, `ZeroPointNat`, `topologicalKrullDim_le_zero_of_t2Space`,
  `TauCeti.isPureDimensional_zero_of_t2Space`.
- `HasCoverOrderLE`, `hasCoveringDimLE_iff_forall_isOpenCover_exists_refinement`,
  `IsClosed.exists_open_shrinking_on_subset`, `LocallyFinite.coveringDim_eq_iSup_of_isClosed_cover`,
  `hasCoveringDimLT_of_closed_shells`, `forall_set_coveringDim_le_iff_forall_isOpen`.
-/

@[expose] public section

open Function Order Set Filter Topology TopologicalSpace

section CoreCoveringDimension

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- $X$ has Lebesgue covering dimension strictly less than $m$ if every finite open cover admits
an open shrinking covering $X$ of pointwise multiplicity at most $m$. -/
def HasCoveringDimLT (m : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
      ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ m

variable (X) in
/-- Definitional characterization of `HasCoveringDimLT`. -/
theorem hasCoveringDimLT_def (m : ℕ) :
    HasCoveringDimLT X m = ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
        ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ m := rfl

/-- Equivalence characterization of `HasCoveringDimLT`. -/
@[grind =]
theorem hasCoveringDimLT_iff {m : ℕ} :
    HasCoveringDimLT X m ↔ ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
        ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ m := Iff.rfl

variable (X) in
/-- $X$ has Lebesgue covering dimension at most $n$ if `HasCoveringDimLT X (n + 1)` holds. -/
abbrev HasCoveringDimLE (n : ℕ) : Prop := HasCoveringDimLT X (n + 1)

variable (X) in
/-- The Lebesgue covering dimension $\dim X \in \mathrm{WithBot}\,\mathbb{N}_\infty$. -/
noncomputable def coveringDim : WithBot ℕ∞ :=
  sInf {n : WithBot ℕ∞ | ∀ i : ℕ, n < i → HasCoveringDimLT X i}

variable (X) in
/-- Definitional formula for `coveringDim`. -/
theorem coveringDim_def :
    coveringDim X = sInf {n : WithBot ℕ∞ | ∀ i : ℕ, n < i → HasCoveringDimLT X i} := rfl

variable (X) in
/-- $X$ has finite Lebesgue covering dimension if `HasCoveringDimLE X n` holds for some $n$. -/
def HasFiniteCoveringDim : Prop := ∃ n : ℕ, HasCoveringDimLE X n

variable (X) in
/-- Definitional characterization of `HasFiniteCoveringDim`. -/
theorem hasFiniteCoveringDim_def : HasFiniteCoveringDim X = ∃ n : ℕ, HasCoveringDimLE X n := rfl

/-- Equivalence characterization of `HasFiniteCoveringDim`. -/
@[grind =]
theorem hasFiniteCoveringDim_iff : HasFiniteCoveringDim X ↔ ∃ n : ℕ, HasCoveringDimLE X n := Iff.rfl

/-- Any space satisfying `HasCoveringDimLE X n` has finite Lebesgue covering dimension. -/
theorem HasCoveringDimLE.hasFiniteCoveringDim {n : ℕ} (h : HasCoveringDimLE X n) :
    HasFiniteCoveringDim X := ⟨n, h⟩

/-- `HasCoveringDimLT X 0` holds if and only if $X$ is empty. -/
theorem hasCoveringDimLT_zero_iff : HasCoveringDimLT X 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h k U hU hcov ↦ ⟨U, hU, fun _ ↦ Subset.rfl, hcov, h.elim⟩⟩
  obtain ⟨V, -, -, hV_cov, hV_card⟩ := h 1 (fun _ ↦ univ) (fun _ ↦ isOpen_univ) (iUnion_const univ)
  rcases mem_iUnion.mp (hV_cov ▸ mem_univ x) with ⟨i, hxi⟩
  exact Nat.lt_irrefl 0 (((Set.ncard_pos (toFinite _)).mpr ⟨i, hxi⟩).trans_le (hV_card x))

/-- Monotonicity of `HasCoveringDimLT` in the multiplicity bound. -/
theorem HasCoveringDimLT.mono {m n : ℕ} (hmn : m ≤ n) (h : HasCoveringDimLT X m) :
    HasCoveringDimLT X n := fun k U hU hcov ↦
  let ⟨V, hVo, hVs, hVc, hVcard⟩ := h k U hU hcov; ⟨V, hVo, hVs, hVc, fun x ↦ (hVcard x).trans hmn⟩

/-- Monotonicity of `HasCoveringDimLE` in the dimension bound. -/
theorem HasCoveringDimLE.mono {m n : ℕ} (hmn : m ≤ n) (h : HasCoveringDimLE X m) :
    HasCoveringDimLE X n := HasCoveringDimLT.mono (Nat.add_le_add_right hmn 1) h

variable (X) in
/-- An empty topological space satisfies `HasCoveringDimLT X n` for every $n$. -/
theorem hasCoveringDimLT_of_isEmpty [IsEmpty X] (n : ℕ) : HasCoveringDimLT X n :=
  (hasCoveringDimLT_zero_iff.mpr ‹_›).mono (Nat.zero_le n)

/-- If $\dim X < n$ for $n \in \mathbb{N}$, then `HasCoveringDimLT X n` holds. -/
theorem hasCoveringDimLT_of_coveringDim_lt {n : ℕ} (h : coveringDim X < n) :
    HasCoveringDimLT X n := by
  by_contra hn; exact h.not_ge (le_sInf fun _ ha ↦ not_lt.mp fun hlt ↦ hn (ha n hlt))

/-- For $n \in \mathbb{N}$, $\dim X \le n$ if and only if `HasCoveringDimLE X n` holds. -/
theorem coveringDim_le_iff {n : ℕ} : coveringDim X ≤ n ↔ HasCoveringDimLE X n :=
  ⟨fun h ↦ hasCoveringDimLT_of_coveringDim_lt (h.trans_lt (by exact_mod_cast n.lt_add_one)),
    fun h ↦ sInf_le fun _ hm ↦ HasCoveringDimLT.mono (by simpa using hm) h⟩

/-- For $n \in \mathbb{N}$, $\dim X < n$ if and only if `HasCoveringDimLT X n` holds. -/
theorem coveringDim_lt_iff {n : ℕ} : coveringDim X < n ↔ HasCoveringDimLT X n :=
  ⟨hasCoveringDimLT_of_coveringDim_lt, fun h ↦ match n with
    | 0 => (show coveringDim X ≤ ⊥ from sInf_le fun _ _ ↦ h.mono (Nat.zero_le _)).trans_lt (by simp)
    | n + 1 => (coveringDim_le_iff.mpr h).trans_lt (by exact_mod_cast n.lt_add_one)⟩

/-- If `HasCoveringDimLE X n` and `¬ HasCoveringDimLT X n`, then $\dim X = n$. -/
theorem coveringDim_eq (n : ℕ) (hle : HasCoveringDimLE X n) (hlt : ¬ HasCoveringDimLT X n) :
    coveringDim X = n :=
  (coveringDim_le_iff.mpr hle).antisymm (not_lt.mp (coveringDim_lt_iff.not.mpr hlt))

/-- The covering dimension of $X$ is $\bot$ if and only if $X$ is empty. -/
@[simp, grind =]
theorem coveringDim_eq_bot_iff : coveringDim X = ⊥ ↔ IsEmpty X := by
  simp_rw [← hasCoveringDimLT_zero_iff, ← coveringDim_lt_iff,
    WithBot.lt_coe_bot.symm, bot_eq_zero', Nat.cast_zero, WithBot.coe_zero]

variable (X) in
/-- The covering dimension of an empty space is $\bot$. -/
@[simp, grind =]
theorem coveringDim_of_isEmpty [IsEmpty X] : coveringDim X = ⊥ := coveringDim_eq_bot_iff.mpr ‹_›

variable (X) in
/-- Every nonempty topological space has nonnegative covering dimension. -/
theorem coveringDim_nonneg_of_nonempty [Nonempty X] : 0 ≤ coveringDim X :=
  not_lt.mp <| coveringDim_lt_iff.not.mpr <|
    hasCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X)

/-- If $X$ is nonempty and satisfies `HasCoveringDimLE X 0`, then $\dim X = 0$. -/
theorem coveringDim_eq_zero_of_hasCoveringDimLE_zero [Nonempty X] (h : HasCoveringDimLE X 0) :
    coveringDim X = 0 :=
  coveringDim_eq 0 h (hasCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X))

/-- `coveringDim X = ⊤` holds if and only if $X$ does not have finite covering dimension. -/
theorem coveringDim_eq_top_iff : coveringDim X = ⊤ ↔ ¬ HasFiniteCoveringDim X := by
  refine ⟨fun h ⟨n, hn⟩ ↦ by
    have hle : coveringDim X ≤ n := coveringDim_le_iff.mpr hn
    exact not_lt_of_ge (by rwa [h] at hle) (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)),
    fun h ↦ ?_⟩
  rcases hd : coveringDim X with _ | _ | n
  · exact absurd (coveringDim_le_iff.mp (hd.trans_le bot_le)) fun h0 ↦ h ⟨0, h0⟩
  · rfl
  · exact absurd (coveringDim_le_iff.mp hd.le) fun hn ↦ h ⟨n, hn⟩

/-- Criterion bounding `coveringDim X ≤ d` via checking $d = \bot$ and $d = n \in \mathbb{N}$. -/
theorem coveringDim_le_of_isEmpty_of_forall_nat {d : WithBot ℕ∞}
    (hbot : d = ⊥ → IsEmpty X) (hnat : ∀ n : ℕ, d = n → HasCoveringDimLE X n) :
    coveringDim X ≤ d := by
  rcases d with _ | _ | n
  · exact le_bot_iff.mpr (coveringDim_eq_bot_iff.mpr (hbot rfl))
  · exact le_top
  · exact coveringDim_le_iff.mpr (hnat n rfl)

end CoreCoveringDimension

section EmbeddingsAndBounds

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Canonical homeomorphism between the subtype preimage `(Subtype.val : S → X) ⁻¹' T` and
`S ∩ T`. -/
def Set.subtypeInterHomeomorph (S T : Set X) :
    ↥((Subtype.val : S → X) ⁻¹' T) ≃ₜ ↥(S ∩ T) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- Forward evaluation of `Set.subtypeInterHomeomorph`. -/
@[simp, grind =]
theorem Set.subtypeInterHomeomorph_apply (S T : Set X) (x : ↥((Subtype.val : S → X) ⁻¹' T)) :
    Set.subtypeInterHomeomorph S T x = ⟨x.val.val, x.val.property, x.property⟩ := rfl

/-- Inverse evaluation of `Set.subtypeInterHomeomorph`. -/
@[simp, grind =]
theorem Set.subtypeInterHomeomorph_symm_apply (S T : Set X) (y : ↥(S ∩ T)) :
    (Set.subtypeInterHomeomorph S T).symm y = ⟨⟨y.val, y.property.1⟩, y.property.2⟩ := rfl

/-- Canonical homeomorphism between `(Subtype.val : S → X) ⁻¹' T` and `T` when `T ⊆ S`. -/
def Set.subtypePreimageHomeomorph {S T : Set X} (hTS : T ⊆ S) :
    ↥((Subtype.val : S → X) ⁻¹' T) ≃ₜ T where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, hTS y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- Forward evaluation of `Set.subtypePreimageHomeomorph`. -/
@[simp, grind =]
theorem Set.subtypePreimageHomeomorph_apply {S T : Set X} (hTS : T ⊆ S)
    (x : ↥((Subtype.val : S → X) ⁻¹' T)) :
    Set.subtypePreimageHomeomorph hTS x = ⟨x.val.val, x.property⟩ := rfl

/-- Inverse evaluation of `Set.subtypePreimageHomeomorph`. -/
@[simp, grind =]
theorem Set.subtypePreimageHomeomorph_symm_apply {S T : Set X} (hTS : T ⊆ S) (y : T) :
    (Set.subtypePreimageHomeomorph hTS).symm y = ⟨⟨y.val, hTS y.property⟩, y.property⟩ := rfl

/-- Canonical homeomorphism between a subset `E : Set A` of a subspace `A : Set X` and its image
`(Subtype.val : A → X) '' E` in `X`. -/
def Set.subtypeImageHomeomorph {A : Set X} (E : Set A) :
    E ≃ₜ ((Subtype.val : A → X) '' E : Set X) where
  toFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  invFun y := ⟨⟨y.val, let ⟨a, _, ha⟩ := y.property; ha ▸ a.property⟩,
    let ⟨a, haE, ha⟩ := y.property; (Subtype.ext ha : a = ⟨y.val, _⟩) ▸ haE⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- Coercion of `Set.subtypeImageHomeomorph E x` to `X`. -/
@[simp, grind =]
theorem Set.coe_subtypeImageHomeomorph_apply {A : Set X} (E : Set A) (x : E) :
    ((Set.subtypeImageHomeomorph E x : ((Subtype.val : A → X) '' E : Set X)) : X) = x.val.val := rfl

/-- Coercion of `(Set.subtypeImageHomeomorph E).symm y` to `X`. -/
@[simp, grind =]
theorem Set.coe_subtypeImageHomeomorph_symm_apply {A : Set X} (E : Set A)
    (y : ((Subtype.val : A → X) '' E : Set X)) :
    (((Set.subtypeImageHomeomorph E).symm y : E) : X) = y.val := rfl

private lemma isClosedEmbedding_codRestrict {f : Y → X} (hf : IsClosedEmbedding f) (s : Set X)
    (hs : ∀ y, f y ∈ s) : IsClosedEmbedding (Set.codRestrict f s hs) :=
  ⟨hf.isEmbedding.codRestrict s hs,
    (show range (Set.codRestrict f s hs) = (Subtype.val : s → X) ⁻¹' range f by ext ⟨x, _⟩; simp) ▸
      hf.isClosed_range.preimage continuous_subtypeVal⟩

/-- Closed embeddings pull back `HasCoveringDimLT`. -/
theorem Topology.IsClosedEmbedding.hasCoveringDimLT {f : Y → X} (hf : IsClosedEmbedding f)
    {m : ℕ} (h : HasCoveringDimLT X m) : HasCoveringDimLT Y m := by
  intro k U hU hcov
  choose U' hU'_open hU'_pre using fun i ↦ hf.isInducing.isOpen_iff.mp (hU i)
  let W₀ : Fin (k + 1) → Set X := Fin.cases (range f)ᶜ U'
  have hW₀_cov : (⋃ j, W₀ j) = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ range f
    · rcases hx with ⟨y, rfl⟩; rcases mem_iUnion.mp (hcov ▸ mem_univ y) with ⟨i, hyi⟩
      exact mem_iUnion.mpr ⟨i.succ, by rwa [← hU'_pre i] at hyi⟩
    · exact mem_iUnion.mpr ⟨0, hx⟩
  obtain ⟨W, hW_open, hW_sub, hW_cov, hW_card⟩ :=
    h (k + 1) W₀ (Fin.cases hf.isClosed_range.isOpen_compl hU'_open) hW₀_cov
  refine ⟨fun i ↦ f ⁻¹' W i.succ, fun i ↦ (hW_open i.succ).preimage hf.continuous,
    fun i _ hy ↦ hU'_pre i ▸ hW_sub i.succ hy, eq_univ_of_forall fun y ↦ ?_, fun y ↦ ?_⟩
  · rcases mem_iUnion.mp (hW_cov ▸ mem_univ (f y)) with ⟨j, hfyj⟩
    exact Fin.cases (fun h0 ↦ False.elim (hW_sub 0 h0 (mem_range_self y)))
      (fun i hi ↦ mem_iUnion.mpr ⟨i, hi⟩) j hfyj
  · rw [← Set.ncard_image_of_injective _ (Fin.succ_injective k)]
    exact (Set.ncard_le_ncard (t := {j : Fin (k + 1) | f y ∈ W j})
      (by rintro _ ⟨i, hi, rfl⟩; exact hi)).trans (hW_card (f y))

/-- Closed embeddings pull back `HasCoveringDimLE`. -/
theorem Topology.IsClosedEmbedding.hasCoveringDimLE {f : Y → X} (hf : IsClosedEmbedding f)
    {n : ℕ} (h : HasCoveringDimLE X n) : HasCoveringDimLE Y n := hf.hasCoveringDimLT h

/-- Closed embeddings do not increase `coveringDim`. -/
theorem Topology.IsClosedEmbedding.coveringDim_le {f : Y → X} (hf : IsClosedEmbedding f) :
    coveringDim Y ≤ coveringDim X := sInf_le_sInf fun _ hm i hi ↦ hf.hasCoveringDimLT (hm i hi)

/-- Closed embeddings preserve `HasFiniteCoveringDim`. -/
theorem Topology.IsClosedEmbedding.hasFiniteCoveringDim {f : Y → X} (hf : IsClosedEmbedding f)
    (hX : HasFiniteCoveringDim X) : HasFiniteCoveringDim Y :=
  let ⟨n, hn⟩ := hX; ⟨n, hf.hasCoveringDimLE hn⟩

/-- Homeomorphic spaces satisfy `HasCoveringDimLT` for the same bounds. -/
protected theorem Homeomorph.hasCoveringDimLT (e : X ≃ₜ Y) (m : ℕ) :
    HasCoveringDimLT X m ↔ HasCoveringDimLT Y m :=
  ⟨e.symm.isClosedEmbedding.hasCoveringDimLT, e.isClosedEmbedding.hasCoveringDimLT⟩

/-- Homeomorphic spaces satisfy `HasCoveringDimLE` for the same bounds. -/
protected theorem Homeomorph.hasCoveringDimLE (e : X ≃ₜ Y) (n : ℕ) :
    HasCoveringDimLE X n ↔ HasCoveringDimLE Y n := e.hasCoveringDimLT (n + 1)

/-- The Lebesgue covering dimension is invariant under homeomorphisms. -/
protected theorem Homeomorph.coveringDim_congr (e : X ≃ₜ Y) : coveringDim X = coveringDim Y :=
  le_antisymm e.isClosedEmbedding.coveringDim_le e.symm.isClosedEmbedding.coveringDim_le

/-- Finite Lebesgue covering dimension is invariant under homeomorphisms. -/
protected theorem Homeomorph.hasFiniteCoveringDim (e : X ≃ₜ Y) :
    HasFiniteCoveringDim X ↔ HasFiniteCoveringDim Y := exists_congr fun n ↦ e.hasCoveringDimLE n

/-- Closed subsets inherit `HasCoveringDimLT`. -/
theorem IsClosed.hasCoveringDimLT {s : Set X} (hs : IsClosed s) {m : ℕ}
    (h : HasCoveringDimLT X m) : HasCoveringDimLT s m :=
  hs.isClosedEmbedding_subtypeVal.hasCoveringDimLT h

/-- Closed subsets inherit `HasCoveringDimLE`. -/
theorem IsClosed.hasCoveringDimLE {s : Set X} (hs : IsClosed s) {n : ℕ}
    (h : HasCoveringDimLE X n) : HasCoveringDimLE s n :=
  hs.isClosedEmbedding_subtypeVal.hasCoveringDimLE h

/-- The covering dimension of a closed subset $s \subseteq X$ is at most $\dim X$. -/
theorem IsClosed.coveringDim_le {s : Set X} (hs : IsClosed s) : coveringDim s ≤ coveringDim X :=
  hs.isClosedEmbedding_subtypeVal.coveringDim_le

/-- Closed subsets inherit `HasFiniteCoveringDim`. -/
theorem IsClosed.hasFiniteCoveringDim {s : Set X} (hs : IsClosed s)
    (hX : HasFiniteCoveringDim X) : HasFiniteCoveringDim s :=
  hs.isClosedEmbedding_subtypeVal.hasFiniteCoveringDim hX

/-- Closed subsets $F \subseteq M \subseteq X$ inherit `HasCoveringDimLT` from $M$. -/
theorem IsClosed.hasCoveringDimLT_of_subset {F M : Set X} (hF : IsClosed F) (hFM : F ⊆ M) {m : ℕ}
    (hM : HasCoveringDimLT M m) : HasCoveringDimLT F m :=
  (isClosedEmbedding_codRestrict hF.isClosedEmbedding_subtypeVal M
    fun x ↦ hFM x.property).hasCoveringDimLT hM

/-- Closed subsets $F \subseteq M \subseteq X$ inherit `HasCoveringDimLE` from $M$. -/
theorem IsClosed.hasCoveringDimLE_of_subset {F M : Set X} (hF : IsClosed F) (hFM : F ⊆ M) {n : ℕ}
    (hM : HasCoveringDimLE M n) : HasCoveringDimLE F n := hF.hasCoveringDimLT_of_subset hFM hM

/-- If $F \subseteq M \subseteq X$ with $F$ closed in $X$, then $\dim F \le \dim M$. -/
theorem IsClosed.coveringDim_le_of_subset {F M : Set X} (hF : IsClosed F) (hFM : F ⊆ M) :
    coveringDim F ≤ coveringDim M :=
  (isClosedEmbedding_codRestrict hF.isClosedEmbedding_subtypeVal M fun x ↦
    hFM x.property).coveringDim_le

variable (X) in
/-- Every discrete topological space has covering dimension at most $0$. -/
theorem hasCoveringDimLE_zero_of_discreteTopology [DiscreteTopology X] : HasCoveringDimLE X 0 := by
  intro k U _ hcov
  choose f hf using fun x : X ↦ mem_iUnion.mp (hcov ▸ mem_univ x)
  refine ⟨fun i ↦ {x : X | f x = i}, fun _ ↦ isOpen_discrete _, fun i x h ↦ h ▸ hf x,
    by ext; simp, fun x ↦ ?_⟩
  rw [show {i : Fin k | x ∈ {y : X | f y = i}} = {f x} by ext i; simp [eq_comm],
    Set.ncard_singleton]

variable (X) in
/-- Every subsingleton topological space has covering dimension at most $0$. -/
theorem hasCoveringDimLE_zero_of_subsingleton [Subsingleton X] : HasCoveringDimLE X 0 :=
  hasCoveringDimLE_zero_of_discreteTopology X

variable (X) in
/-- Every nonempty discrete topological space has covering dimension $0$. -/
@[simp, grind =]
theorem coveringDim_eq_zero_of_discreteTopology [Nonempty X] [DiscreteTopology X] :
    coveringDim X = 0 :=
  coveringDim_eq_zero_of_hasCoveringDimLE_zero (hasCoveringDimLE_zero_of_discreteTopology X)

variable (X) in
/-- Every nonempty finite $T_1$ topological space has covering dimension $0$. -/
theorem coveringDim_eq_zero_of_finite_of_t1Space [Nonempty X] [Finite X] [T1Space X] :
    coveringDim X = 0 :=
  let _ := Finite.instDiscreteTopology (X := X); coveringDim_eq_zero_of_discreteTopology X

/-- No nontrivial preconnected $T_1$ topological space has covering dimension at most $0$. -/
theorem not_hasCoveringDimLE_zero_of_preconnectedSpace [PreconnectedSpace X] [T1Space X]
    [Nontrivial X] : ¬ HasCoveringDimLE X 0 := fun hdim ↦ by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let U : Fin 2 → Set X := ![{y}ᶜ, {x}ᶜ]
  obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ := hdim 2 U
    (fun i ↦ by fin_cases i <;> exact isClosed_singleton.isOpen_compl)
    (eq_univ_of_forall fun z ↦ if hzy : z = y then mem_iUnion.mpr ⟨1, by simp [U, hzy, hxy.symm]⟩
      else mem_iUnion.mpr ⟨0, by simp [U, hzy]⟩)
  have hx0 : x ∈ V 0 := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ x)
    fin_cases i <;> [exact hxi; exact False.elim ((hV_sub 1 hxi) rfl)]
  have hy1 : y ∈ V 1 := by
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ y)
    fin_cases i <;> [exact False.elim ((hV_sub 0 hyi) rfl); exact hyi]
  have hsub : univ ⊆ V 0 ∪ V 1 := fun z _ ↦ by
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ z)
    fin_cases i <;> [exact Or.inl hzi; exact Or.inr hzi]
  obtain ⟨z, -, hz0, hz1⟩ := isPreconnected_univ (V 0) (V 1) (hV_open 0) (hV_open 1) hsub
    ⟨x, trivial, hx0⟩ ⟨y, trivial, hy1⟩
  have hle := hV_card z
  rw [show {i : Fin 2 | z ∈ V i} = univ by ext i; fin_cases i <;> simp [hz0, hz1],
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega

variable (X) in
/-- Every nontrivial preconnected $T_1$ topological space has nonzero covering dimension. -/
theorem coveringDim_ne_zero_of_preconnectedSpace [PreconnectedSpace X] [T1Space X] [Nontrivial X] :
    coveringDim X ≠ 0 := fun h ↦
  not_hasCoveringDimLE_zero_of_preconnectedSpace (X := X) (coveringDim_le_iff.mp (by rw [h]; rfl))

/-- Positive witness on `Bool`: `HasCoveringDimLE Bool 0` holds. -/
theorem hasCoveringDimLE_bool_zero : HasCoveringDimLE Bool 0 :=
  hasCoveringDimLE_zero_of_discreteTopology Bool

/-- Negative witness on `Bool`: `HasCoveringDimLT Bool 0` is false. -/
theorem not_hasCoveringDimLT_bool_zero : ¬ HasCoveringDimLT Bool 0 :=
  hasCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty Bool)

/-- Positive witness on `Bool`: `HasFiniteCoveringDim Bool` holds. -/
theorem hasFiniteCoveringDim_bool : HasFiniteCoveringDim Bool :=
  hasCoveringDimLE_bool_zero.hasFiniteCoveringDim

variable (X) in
/-- Every Hausdorff ($T_2$) topological space has topological Krull dimension at most $0$. -/
theorem topologicalKrullDim_le_zero_of_t2Space [T2Space X] : topologicalKrullDim X ≤ 0 := by
  refine krullDim_nonpos_iff_forall_isMax.mpr fun Z Y h x hx ↦ ?_
  obtain ⟨z, hz⟩ :=
    Z.isIrreducible'.nonempty; rwa [Y.isIrreducible'.isPreirreducible.subsingleton hx (h hz)]

variable (X) in
/-- Every Hausdorff ($T_2$) space satisfies `TauCeti.IsPureDimensional 0 X`. -/
theorem TauCeti.isPureDimensional_zero_of_t2Space [T2Space X] : TauCeti.IsPureDimensional 0 X :=
  TauCeti.isPureDimensional_iff.mpr fun Z hZ ↦ by
    let hZirr : IrreducibleSpace Z := Subtype.irreducibleSpace hZ.1
    have hne : Nonempty (IrreducibleCloseds Z) :=
      ⟨⟨univ, @IrreducibleSpace.isIrreducible_univ Z _ hZirr, isClosed_univ⟩⟩
    exact le_antisymm (topologicalKrullDim_le_zero_of_t2Space Z)
      (@krullDim_nonneg (IrreducibleCloseds Z) _ hne)

end EmbeddingsAndBounds

section FinThreeWedgeCounterexample

/-- Dedicated carrier $\mathrm{Fin}\,3$ with the non-$T_1$ wedge topology ($0 \in s \vee 1 \in s
\implies 2 \in s$). -/
def FinThreeWedge : Type := Fin 3

namespace FinThreeWedge

/-- Finite type instance on `FinThreeWedge`. -/
instance instFintype : Fintype FinThreeWedge := inferInstanceAs (Fintype (Fin 3))

/-- Decidable equality instance on `FinThreeWedge`. -/
instance instDecidableEq : DecidableEq FinThreeWedge := inferInstanceAs (DecidableEq (Fin 3))

/-- Nonemptiness instance on `FinThreeWedge`. -/
instance instNonempty : Nonempty FinThreeWedge := inferInstanceAs (Nonempty (Fin 3))

/-- Nontriviality instance on `FinThreeWedge`. -/
instance instNontrivial : Nontrivial FinThreeWedge := inferInstanceAs (Nontrivial (Fin 3))

/-- Numeric literal instance on `FinThreeWedge`. -/
instance instOfNat (n : ℕ) : OfNat FinThreeWedge n := inferInstanceAs (OfNat (Fin 3) n)

/-- Topological space structure on `FinThreeWedge`. -/
instance instTopologicalSpace : TopologicalSpace FinThreeWedge where
  IsOpen s := (0 ∈ s → 2 ∈ s) ∧ (1 ∈ s → 2 ∈ s)
  isOpen_univ := ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _⟩
  isOpen_inter _ _ hs ht := ⟨fun h ↦ ⟨hs.1 h.1, ht.1 h.2⟩, fun h ↦ ⟨hs.2 h.1, ht.2 h.2⟩⟩
  isOpen_sUnion _ hS := ⟨fun ⟨t, ht, h0⟩ ↦ mem_sUnion_of_mem ((hS t ht).1 h0) ht,
    fun ⟨t, ht, h1⟩ ↦ mem_sUnion_of_mem ((hS t ht).2 h1) ht⟩

/-- Characterization of open sets in `FinThreeWedge`. -/
@[simp, grind =]
theorem isOpen_iff {s : Set FinThreeWedge} : IsOpen s ↔ (0 ∈ s → 2 ∈ s) ∧ (1 ∈ s → 2 ∈ s) :=
  Iff.rfl

/-- `FinThreeWedge` has cardinality $3$. -/
@[simp] theorem card_eq : Fintype.card FinThreeWedge = 3 := rfl

/-- The cardinal `Nat.card FinThreeWedge` equals $3$. -/
theorem natCard_eq : Nat.card FinThreeWedge = 3 := Nat.card_fin 3

end FinThreeWedge

/-- The finite non-$T_1$ space `FinThreeWedge` does not have covering dimension at most $0$. -/
theorem not_hasCoveringDimLE_finThreeWedge_zero : ¬ HasCoveringDimLE FinThreeWedge 0 := fun h ↦ by
  let U : Fin 2 → Set FinThreeWedge := ![{0, 2}, {1, 2}]
  obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ := h 2 U (fun i ↦ by fin_cases i <;> simp [U])
    (eq_univ_of_forall fun x ↦ by
      fin_cases x
      · exact mem_iUnion.mpr ⟨0, Or.inl rfl⟩
      · exact mem_iUnion.mpr ⟨1, Or.inl rfl⟩
      · exact mem_iUnion.mpr ⟨0, Or.inr rfl⟩)
  have h2_V0 : (2 : FinThreeWedge) ∈ V 0 := by
    rcases mem_iUnion.mp (hV_cov ▸ mem_univ (0 : FinThreeWedge)) with ⟨i, hi⟩
    fin_cases i
    · exact (FinThreeWedge.isOpen_iff.mp (hV_open 0)).1 hi
    · exact absurd (hV_sub 1 hi) (show (0 : FinThreeWedge) ∉ {1, 2} by decide)
  have h2_V1 : (2 : FinThreeWedge) ∈ V 1 := by
    rcases mem_iUnion.mp (hV_cov ▸ mem_univ (1 : FinThreeWedge)) with ⟨i, hi⟩
    fin_cases i
    · exact absurd (hV_sub 0 hi) (show (1 : FinThreeWedge) ∉ {0, 2} by decide)
    · exact (FinThreeWedge.isOpen_iff.mp (hV_open 1)).2 hi
  have hcard2 := hV_card 2
  simp [show {i : Fin 2 | (2 : FinThreeWedge) ∈ V i} = univ by
    ext i; fin_cases i <;> simp [h2_V0, h2_V1]] at hcard2

/-- The covering dimension of `FinThreeWedge` is nonzero. -/
theorem coveringDim_finThreeWedge_ne_zero : coveringDim FinThreeWedge ≠ 0 :=
  fun h ↦ not_hasCoveringDimLE_finThreeWedge_zero (coveringDim_le_iff.mp (by rw [h]; rfl))

end FinThreeWedgeCounterexample

section CoverOrderAndRefinements

/-- An indexed family $V : \iota \to \mathcal{P}(X)$ has intersection order at most $n$ (ply at
most $n + 1$) if every subfamily $S \subseteq \iota$ with $|S| > n + 1$ has empty intersection. -/
def HasCoverOrderLE {X ι : Type*} (V : ι → Set X) (n : ℕ) : Prop :=
  ∀ S : Finset ι, n + 1 < S.card → (⋂ j ∈ S, V j) = ∅

/-- Definitional characterization of `HasCoverOrderLE`. -/
theorem hasCoverOrderLE_def {X ι : Type*} (V : ι → Set X) (n : ℕ) :
    HasCoverOrderLE V n = ∀ S : Finset ι, n + 1 < S.card → (⋂ j ∈ S, V j) = ∅ := rfl

/-- Equivalence characterization of `HasCoverOrderLE`. -/
@[grind =]
theorem hasCoverOrderLE_iff {X ι : Type*} {V : ι → Set X} {n : ℕ} :
    HasCoverOrderLE V n ↔ ∀ S : Finset ι, n + 1 < S.card → (⋂ j ∈ S, V j) = ∅ := Iff.rfl

/-- Monotonicity of `HasCoverOrderLE` in the order bound $n$. -/
theorem HasCoverOrderLE.mono {X ι : Type*} {V : ι → Set X} {m n : ℕ} (hmn : m ≤ n)
    (h : HasCoverOrderLE V m) : HasCoverOrderLE V n :=
  fun S hS ↦ h S (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmn 1) hS)

/-- For finite $\iota$, `HasCoverOrderLE V n` holds iff every $x \in X$ belongs to at most $n + 1$
sets $V_j$. -/
theorem hasCoverOrderLE_iff_forall_ncard_le {X ι : Type*} [Finite ι] {V : ι → Set X} {n : ℕ} :
    HasCoverOrderLE V n ↔ ∀ x : X, {j : ι | x ∈ V j}.ncard ≤ n + 1 := by
  classical
  cases nonempty_fintype ι
  have hc (x : X) : {j : ι | x ∈ V j}.ncard = (Finset.univ.filter (fun j ↦ x ∈ V j)).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext j; simp
  refine ⟨fun h x ↦ ?_, fun h S hS ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_lt_of_ge
    ((Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, mem_iInter₂.mp hx j hj⟩).trans ((hc x).symm ▸ h x)) hS⟩
  rw [hc x]; by_contra! hgt
  exact (h _ hgt ▸ mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2 : x ∈ (∅ : Set X))

/-- Positive witness on `Bool`: the partition `![{true}, {false}]` has cover order at most $0$. -/
theorem hasCoverOrderLE_bool_pair_zero :
    HasCoverOrderLE (![({true} : Set Bool), {false}] : Fin 2 → Set Bool) 0 := by
  intro S hS; obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hS
  refine eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_
  have hi' := mem_iInter₂.mp hb i hi; have hj' := mem_iInter₂.mp hb j hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness on `Bool`: `fun _ : Fin 2 ↦ univ` does not have cover order at most $0$. -/
theorem not_hasCoverOrderLE_bool_univ_zero :
    ¬ HasCoverOrderLE (fun _ : Fin 2 ↦ (univ : Set Bool)) 0 :=
  fun h ↦ notMem_empty true (h Finset.univ (by decide) ▸ mem_iInter₂.mpr fun _ _ ↦ mem_univ true)

/-- Grouping a finite open cover $W$ refining $U$ produces an index-preserving open shrinking
without increasing pointwise multiplicity. -/
theorem exists_open_shrinking_of_refinement {X α β : Type*} [TopologicalSpace X] [Finite β]
    {U : α → Set X} {W : β → Set X} {m : ℕ} (hW_open : ∀ j, IsOpen (W j))
    (href : ∀ j, ∃ i, W j ⊆ U i) (hW_cov : (⋃ j, W j) = univ)
    (hW_card : ∀ x : X, {j : β | x ∈ W j}.ncard ≤ m) :
    ∃ V : α → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
      ∀ x : X, {i : α | x ∈ V i}.ncard ≤ m := by
  choose f hf using href
  refine ⟨fun i ↦ ⋃ (j : β) (_ : f j = i), W j,
    fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hW_open j, ?_, ?_, fun x ↦ ?_⟩
  · intro i x hx; simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨j, rfl, hxj⟩; exact hf j hxj
  · ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ x); exact ⟨f j, j, rfl, hxj⟩
  · rw [show {i : α | x ∈ ⋃ (j : β) (_ : f j = i), W j} = f '' {j : β | x ∈ W j} by
      ext i; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_image, and_comm]]
    exact (Set.ncard_image_le (toFinite _)).trans (hW_card x)

/-- `HasCoveringDimLE X n` holds iff every finite `TopologicalSpace.IsOpenCover` admits a finite
open refinement of intersection order at most $n$. -/
theorem hasCoveringDimLE_iff_forall_isOpenCover_exists_refinement {X : Type*}
    [TopologicalSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔
      ∀ (k : ℕ) (U : Fin k → Opens X), IsOpenCover U →
        ∃ (r : ℕ) (V : Fin r → Opens X),
          IsOpenCover V ∧ (∀ j, ∃ i, V j ≤ U i) ∧ HasCoverOrderLE (fun j ↦ (V j : Set X)) n := by
  refine ⟨fun h k U hU ↦ ?_, fun h k U hU_open hU_cov ↦ ?_⟩
  · obtain ⟨W, hW_open, hW_sub, hW_cov, hW_card⟩ :=
      h k (fun i ↦ (U i : Set X)) (fun i ↦ (U i).is_open') hU.iSup_set_eq_univ
    exact ⟨k, fun i ↦ ⟨W i, hW_open i⟩, IsOpenCover.of_sets hW_open hW_cov,
      fun i ↦ ⟨i, hW_sub i⟩, hasCoverOrderLE_iff_forall_ncard_le.mpr hW_card⟩
  · obtain ⟨r, V, hV_cov, href, hV_ord⟩ :=
      h k (fun i ↦ ⟨U i, hU_open i⟩) (IsOpenCover.of_sets hU_open hU_cov)
    exact exists_open_shrinking_of_refinement (fun j ↦ (V j).is_open') href hV_cov.iSup_set_eq_univ
      (hasCoverOrderLE_iff_forall_ncard_le.mp hV_ord)

/-- Dedicated carrier $\mathbb{N}$ with the zero-point topology ($U \neq \emptyset \implies
0 \in U$). -/
def ZeroPointNat : Type := ℕ

namespace ZeroPointNat

/-- Decidable equality instance on `ZeroPointNat`. -/
instance instDecidableEq : DecidableEq ZeroPointNat := inferInstanceAs (DecidableEq ℕ)

/-- Nonemptiness instance on `ZeroPointNat`. -/
instance instNonempty : Nonempty ZeroPointNat := inferInstanceAs (Nonempty ℕ)

/-- Nontriviality instance on `ZeroPointNat`. -/
instance instNontrivial : Nontrivial ZeroPointNat := inferInstanceAs (Nontrivial ℕ)

/-- Numeric literal instance on `ZeroPointNat`. -/
instance instOfNat (n : ℕ) : OfNat ZeroPointNat n := inferInstanceAs (OfNat ℕ n)

/-- Topological space structure on `ZeroPointNat` where nonempty open sets contain `0`. -/
instance instTopologicalSpace : TopologicalSpace ZeroPointNat where
  IsOpen U := U.Nonempty → (0 : ZeroPointNat) ∈ U
  isOpen_univ := fun _ ↦ mem_univ _
  isOpen_inter := fun _ _ hU hV hUV ↦
    ⟨hU ⟨hUV.some, hUV.some_mem.1⟩, hV ⟨hUV.some, hUV.some_mem.2⟩⟩
  isOpen_sUnion := fun _ hS hUS ↦ by
    obtain ⟨x, U, hU, hx⟩ := hUS; exact mem_sUnion.mpr ⟨U, hU, hS U hU ⟨x, hx⟩⟩

/-- Characterization of open sets in `ZeroPointNat`. -/
@[simp, grind =]
theorem isOpen_iff {U : Set ZeroPointNat} :
    IsOpen U ↔ (U.Nonempty → (0 : ZeroPointNat) ∈ U) := Iff.rfl

end ZeroPointNat

/-- `ZeroPointNat` does not satisfy `HasCoveringDimLE ZeroPointNat n` for any $n \in \mathbb{N}$. -/
theorem not_hasCoveringDimLE_zeroPointNat (n : ℕ) : ¬ HasCoveringDimLE ZeroPointNat n := by
  rw [hasCoveringDimLE_iff_forall_isOpenCover_exists_refinement]; intro hdim
  let k := n + 2; let toN : ZeroPointNat → ℕ := id; let ofN : ℕ → ZeroPointNat := id
  let U : Fin k → Opens ZeroPointNat := fun i ↦
    ⟨{x : ZeroPointNat | x = 0 ∨ toN x % k = i.val}, fun _ ↦ Or.inl rfl⟩
  obtain ⟨r, V, hV_cov, href, hV_ord⟩ := hdim k U <| IsOpenCover.of_sets (fun i ↦ (U i).is_open') <|
    eq_univ_of_forall fun x ↦
      mem_iUnion.mpr ⟨⟨toN x % k, Nat.mod_lt _ (Nat.succ_pos _)⟩, Or.inr rfl⟩
  let p (i : Fin k) : ZeroPointNat := ofN (i.val + k)
  choose f hf using fun i ↦ hV_cov.exists_mem (p i)
  have hp (i i' : Fin k) : p i ∈ U i' → i = i' := by
    rintro (h0 | hmod)
    · change i.val + k = 0 at h0; omega
    · change (i.val + k) % k = i'.val at hmod
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] at hmod; exact Fin.ext hmod
  have hf_sub (i : Fin k) : (V (f i) : Set ZeroPointNat) ⊆ U i := by
    obtain ⟨i', hi'⟩ := href (f i); rwa [← hp i i' (hi' (hf i))] at hi'
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ hp i₁ i₂ (hf_sub i₂ (heq ▸ hf i₁))
  let S : Finset (Fin r) := Finset.univ.image f
  have hS : n + 1 < S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]; dsimp [k]; omega
  have h0 : (0 : ZeroPointNat) ∈ ⋂ j ∈ S, (V j : Set ZeroPointNat) := by
    simp only [S, mem_iInter, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]; exact fun i ↦ (V (f i)).is_open' ⟨p i, hf i⟩
  rw [hV_ord S hS] at h0; exact h0

/-- `ZeroPointNat` does not have finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_zeroPointNat : ¬ HasFiniteCoveringDim ZeroPointNat :=
  fun ⟨n, hn⟩ ↦ not_hasCoveringDimLE_zeroPointNat n hn

/-- The Lebesgue covering dimension of `ZeroPointNat` is $\top$. -/
@[simp, grind =]
theorem coveringDim_zeroPointNat : coveringDim ZeroPointNat = ⊤ :=
  coveringDim_eq_top_iff.mpr not_hasFiniteCoveringDim_zeroPointNat

/-- `ZeroPointNat` is not Hausdorff ($T_2$). -/
theorem not_t2Space_zeroPointNat : ¬ T2Space ZeroPointNat := fun _ ↦
  let ⟨_, _, _, hVo, hxU, hyV, hUV⟩ := t2_separation (show (0 : ZeroPointNat) ≠ 1 by decide)
  Set.disjoint_left.mp hUV hxU (hVo ⟨1, hyV⟩)

end CoverOrderAndRefinements

section SumTheoremsWithoutNormality

private lemma iInter_eq_iUnion_of_stable_below {Y : Type*} {f : Y → ℝ} (S : ℕ → Set Y)
    (h_sub : ∀ N, S (N + 1) ⊆ S N)
    (h_step : ∀ N : ℕ, ∀ y, f y < (N : ℝ) → (y ∈ S (N + 1) ↔ y ∈ S N)) :
    (⋂ N : ℕ, S N) = ⋃ N : ℕ, S N ∩ {y : Y | f y < (N : ℝ)} := by
  have hm {N M : ℕ} (hNM : N ≤ M) : S M ⊆ S N := by
    induction hNM with | refl => exact Subset.rfl | @step M _ ih => exact (h_sub M).trans ih
  have hs {N M : ℕ} (hNM : N ≤ M) (y : Y) (hy : f y < (N : ℝ)) : y ∈ S M ↔ y ∈ S N := by
    induction hNM with
    | refl => rfl
    | @step M hNM ih => rw [h_step M y (hy.trans_le (Nat.cast_le.mpr hNM)), ih]
  exact Set.ext fun y ↦ ⟨fun hy ↦ let ⟨N, hN⟩ := exists_nat_gt (f y);
    mem_iUnion.mpr ⟨N, mem_iInter.mp hy N, hN⟩, fun hy ↦ mem_iInter.mpr fun M ↦ by
      rcases mem_iUnion.mp hy with ⟨N, hyN, hlt⟩
      exact (le_total N M).elim (fun hNM ↦ (hs hNM y hlt).mpr hyN) (fun hMN ↦ hm hMN hyN)⟩

/-- Any finite open cover $U$ of $X$ shrinks to an open cover $U'$ of multiplicity at most $m$ on a
closed subset $A \subseteq X$ while agreeing with $U$ outside $A$. -/
theorem IsClosed.exists_open_shrinking_on_subset {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) {m : ℕ} (hAdim : HasCoveringDimLT A m) {k : ℕ} (U : Fin k → Set X)
    (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = univ) :
    ∃ U' : Fin k → Set X, (∀ i, IsOpen (U' i)) ∧ (∀ i, U' i ⊆ U i) ∧ (⋃ i, U' i) = univ ∧
      (∀ y ∈ A, {i : Fin k | y ∈ U' i}.ncard ≤ m) ∧ ∀ y ∉ A, ∀ i, y ∈ U' i ↔ y ∈ U i := by
  obtain ⟨W, hW_open, hW_sub, hW_cov, hW_card⟩ := hAdim k _
    (fun i ↦ (hU_open i).preimage continuous_subtypeVal)
    (by rw [← preimage_iUnion, hU_cov, preimage_univ])
  choose W' hW'_open hW'_pre using fun i ↦ isOpen_induced_iff.mp (hW_open i)
  let U' : Fin k → Set X := fun i ↦ U i ∩ (W' i ∪ Aᶜ)
  refine ⟨U', fun i ↦ (hU_open i).inter ((hW'_open i).union hA.isOpen_compl),
    fun i ↦ inter_subset_left, ?_, ?_, fun y hyA i ↦ ?_⟩
  · ext y; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hy : y ∈ A
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ (⟨y, hy⟩ : A))
      exact ⟨i, hW_sub i hyi, Or.inl (mem_preimage.mp ((hW'_pre i).symm ▸ hyi))⟩
    · obtain ⟨i, hyU⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ y); exact ⟨i, hyU, Or.inr hy⟩
  · intro y hyA
    have heq : {i : Fin k | y ∈ U' i} = {i : Fin k | (⟨y, hyA⟩ : A) ∈ W i} := by
      ext i; simp only [mem_ofPred_eq, U', mem_inter_iff, mem_union, mem_compl_iff]
      refine ⟨?_, fun hyW ↦ ⟨hW_sub i hyW, Or.inl (mem_preimage.mp ((hW'_pre i).symm ▸ hyW))⟩⟩
      rintro ⟨_, hyW' | hnotA⟩ <;> [rwa [← hW'_pre i]; exact False.elim (hnotA hyA)]
    rw [heq]; exact hW_card ⟨y, hyA⟩
  · simp only [U', mem_inter_iff, mem_union, mem_compl_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr hyA⟩⟩

/-- **Locally finite closed sum theorem** (`HasCoveringDimLT` form). -/
theorem LocallyFinite.hasCoveringDimLT_of_isClosed_cover {X ι : Type*} [TopologicalSpace X]
    {F : ι → Set X} (hLF : LocallyFinite F) (hF_closed : ∀ a, IsClosed (F a))
    (hF_cov : (⋃ a, F a) = univ) {m : ℕ} (hF_dim : ∀ a, HasCoveringDimLT (F a) m) :
    HasCoveringDimLT X m := by
  classical
  intro k U hU_open hU_cov; obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let sp (a : ι) (prev : ∀ b < a, Fin k → Set X) (i : Fin k) : Set X :=
    U i ∩ ⋂ (b : ι) (hb : b < a), prev b hb i
  let W : ι → Fin k → Set X := WellFounded.fix wellFounded_lt fun a prev ↦
    if h : (∀ i, IsOpen (sp a prev i)) ∧ (⋃ i, sp a prev i) = univ then
      Classical.choose ((hF_closed a).exists_open_shrinking_on_subset (hF_dim a) _ h.1 h.2)
    else U
  let Wlt (a : ι) (i : Fin k) : Set X := U i ∩ ⋂ (b : ι) (_ : b < a), W b i
  let Valid (a : ι) : Prop := (∀ i, IsOpen (W a i)) ∧ (∀ i, W a i ⊆ Wlt a i) ∧
    (⋃ i, W a i) = univ ∧ (∀ y ∈ F a, {i : Fin k | y ∈ W a i}.ncard ≤ m) ∧
    ∀ y ∉ F a, ∀ i, y ∈ W a i ↔ y ∈ Wlt a i
  have hDown : ∀ (P : ι → Prop), (∀ {b c : ι}, c < b → P b → P c) → (∀ b, P b → Valid b) →
      (∀ i, IsOpen (U i ∩ ⋂ (b : ι) (_ : P b), W b i)) ∧
      (⋃ i, (U i ∩ ⋂ (b : ι) (_ : P b), W b i)) = univ := by
    intro P hP_down hPV
    refine ⟨fun i ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht_nhds, hfin⟩ := hLF x
      let S : Finset ι := hfin.toFinset
      have hmem : t ∩ (U i ∩ ⋂ b ∈ S, if P b then W b i else univ) ∈ 𝓝 x := by
        refine inter_mem ht_nhds (inter_mem ((hU_open i).mem_nhds hx.1) ?_)
        rw [biInter_finset_mem]; intro b _; split_ifs with hbP
        · exact ((hPV b hbP).1 i).mem_nhds (mem_iInter₂.mp hx.2 b hbP)
        · exact univ_mem
      refine mem_of_superset hmem fun y ⟨hyt, hyU, hyS⟩ ↦ ⟨hyU, mem_iInter₂.mpr fun b ↦ ?_⟩
      refine wellFounded_lt.induction (C := fun b ↦ P b → y ∈ W b i) b fun b ih hbP ↦ ?_
      by_cases hbS : b ∈ S
      · simpa [hbP] using mem_iInter₂.mp hyS b hbS
      · have hyFb : y ∉ F b := fun hyF ↦ hbS (hfin.mem_toFinset.mpr ⟨y, hyF, hyt⟩)
        rw [(hPV b hbP).2.2.2.2 y hyFb i]
        exact ⟨hyU, mem_iInter₂.mpr fun c hcb ↦ ih c hcb (hP_down hcb hbP)⟩
    · ext x; simp only [mem_iUnion, mem_univ, iff_true]
      let Tx : Finset ι := (hLF.point_finite x).toFinset.filter P
      have hex_i : ∃ i : Fin k, x ∈ U i ∧ ∀ c ∈ Tx, x ∈ W c i := by
        by_cases hTx : Tx.Nonempty
        · let bm : ι := Tx.max' hTx
          have hbm_P : P bm := (Finset.mem_filter.mp (Finset.max'_mem Tx hTx)).2
          obtain ⟨i, hxi⟩ := mem_iUnion.mp ((hPV bm hbm_P).2.2.1 ▸ mem_univ x)
          refine ⟨i, ((hPV bm hbm_P).2.1 i hxi).1, fun c hc ↦ ?_⟩
          rcases (Finset.le_max' Tx c hc).eq_or_lt with heq | hlt
          · exact heq.symm ▸ hxi
          · exact mem_iInter₂.mp ((hPV bm hbm_P).2.1 i hxi).2 c hlt
        · obtain ⟨i, hxU⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ x)
          exact ⟨i, hxU, fun _ hc ↦ False.elim (hTx ⟨_, hc⟩)⟩
      obtain ⟨i, hxU, hxTx⟩ := hex_i
      refine ⟨i, hxU, mem_iInter₂.mpr fun b ↦ ?_⟩
      refine wellFounded_lt.induction (C := fun b ↦ P b → x ∈ W b i) b fun b ih hbP ↦ ?_
      by_cases hxFb : x ∈ F b
      · exact hxTx b (Finset.mem_filter.mpr ⟨(hLF.point_finite x).mem_toFinset.mpr hxFb, hbP⟩)
      · rw [(hPV b hbP).2.2.2.2 x hxFb i]
        exact ⟨hxU, mem_iInter₂.mpr fun c hcb ↦ ih c hcb (hP_down hcb hbP)⟩
  have hValid (a : ι) : Valid a := wellFounded_lt.induction a fun a ih ↦ by
    have hc := hDown (· < a) (fun hcb hba ↦ hcb.trans hba) ih
    have hW : W a = Classical.choose ((hF_closed a).exists_open_shrinking_on_subset (hF_dim a) _
      hc.1 hc.2) := by dsimp only [W]; rw [WellFounded.fix_eq]; exact dite_eq_left hc
    simpa only [Valid, ← hW] using Classical.choose_spec
      ((hF_closed a).exists_open_shrinking_on_subset (hF_dim a) (Wlt a) hc.1 hc.2)
  have hAll := hDown (fun _ ↦ True) (fun _ _ ↦ trivial) (fun b _ ↦ hValid b)
  let V : Fin k → Set X := fun i ↦ U i ∩ ⋂ (b : ι) (_ : True), W b i
  refine ⟨V, hAll.1, fun i ↦ inter_subset_left, hAll.2, fun x ↦ ?_⟩
  let Tx : Finset ι := (hLF.point_finite x).toFinset
  obtain ⟨a₀, hxa₀⟩ := mem_iUnion.mp (hF_cov ▸ mem_univ x)
  have hTx_ne : Tx.Nonempty := ⟨a₀, (hLF.point_finite x).mem_toFinset.mpr hxa₀⟩
  let bm : ι := Tx.max' hTx_ne
  have hxbm : x ∈ F bm := (hLF.point_finite x).mem_toFinset.mp (Finset.max'_mem Tx hTx_ne)
  exact (Set.ncard_le_ncard (s := {i : Fin k | x ∈ V i})
    (fun i hi ↦ mem_iInter₂.mp hi.2 bm trivial)).trans ((hValid bm).2.2.2.1 x hxbm)

/-- **Locally finite closed sum theorem** (`HasCoveringDimLE` form). -/
theorem LocallyFinite.hasCoveringDimLE_of_isClosed_cover {X ι : Type*} [TopologicalSpace X]
    {F : ι → Set X} (hLF : LocallyFinite F) (hF_closed : ∀ a, IsClosed (F a))
    (hF_cov : (⋃ a, F a) = univ) {n : ℕ} (hF_dim : ∀ a, HasCoveringDimLE (F a) n) :
    HasCoveringDimLE X n := hLF.hasCoveringDimLT_of_isClosed_cover hF_closed hF_cov hF_dim

/-- **Locally finite closed sum theorem** (`iSup` equality form): $\dim X = \sup_a \dim(F_a)$. -/
theorem LocallyFinite.coveringDim_eq_iSup_of_isClosed_cover {X ι : Type*} [TopologicalSpace X]
    {F : ι → Set X} (hLF : LocallyFinite F) (hF_closed : ∀ a, IsClosed (F a))
    (hF_cov : (⋃ a, F a) = univ) : coveringDim X = ⨆ a, coveringDim (F a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ (hF_closed a).coveringDim_le)
  refine coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ ⟨fun x ↦ ?_⟩) (fun n hn ↦
    hLF.hasCoveringDimLE_of_isClosed_cover hF_closed hF_cov fun a ↦
      coveringDim_le_iff.mp ((le_iSup (fun b ↦ coveringDim (F b)) a).trans_eq hn))
  obtain ⟨a, hxa⟩ := mem_iUnion.mp (hF_cov ▸ mem_univ x)
  have ha_bot : coveringDim (F a) ≤ ⊥ := (le_iSup (fun b ↦ coveringDim (F b)) a).trans_eq hb
  exact (coveringDim_eq_bot_iff.mp (le_bot_iff.mp ha_bot)).false ⟨x, hxa⟩

/-- **Finite closed sum theorem** (`HasCoveringDimLT` form). -/
theorem hasCoveringDimLT_of_finite_closed_cover {X α : Type*} [TopologicalSpace X] [Finite α]
    {F : α → Set X} (hF_closed : ∀ j, IsClosed (F j)) (hF_cov : (⋃ j, F j) = univ) {m : ℕ}
    (hF_dim : ∀ j, HasCoveringDimLT (F j) m) : HasCoveringDimLT X m :=
  (locallyFinite_of_finite F).hasCoveringDimLT_of_isClosed_cover hF_closed hF_cov hF_dim

/-- **Finite closed sum theorem** (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_of_finite_closed_cover {X α : Type*} [TopologicalSpace X] [Finite α]
    {F : α → Set X} (hF_closed : ∀ j, IsClosed (F j)) (hF_cov : (⋃ j, F j) = univ) {n : ℕ}
    (hF_dim : ∀ j, HasCoveringDimLE (F j) n) : HasCoveringDimLE X n :=
  hasCoveringDimLT_of_finite_closed_cover hF_closed hF_cov hF_dim

/-- **Finite closed sum theorem** (`iSup` equality form): $\dim X = \sup_j \dim(F_j)$. -/
theorem coveringDim_eq_iSup_of_finite_isClosed_cover {X α : Type*} [TopologicalSpace X] [Finite α]
    {F : α → Set X} (hF_closed : ∀ j, IsClosed (F j)) (hF_cov : (⋃ j, F j) = univ) :
    coveringDim X = ⨆ j, coveringDim (F j) :=
  (locallyFinite_of_finite F).coveringDim_eq_iSup_of_isClosed_cover hF_closed hF_cov

/-- If $f : X \to \mathbb{R}$ is continuous and nonnegative and every closed shell
$\{x \mid N \le f(x) \le N + 1\}$ satisfies `HasCoveringDimLT` at $m$, so does $X$. -/
theorem hasCoveringDimLT_of_closed_shells {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) {m : ℕ}
    (h_shell : ∀ N : ℕ, HasCoveringDimLT {x : X | ↑N ≤ f x ∧ f x ≤ ↑N + 1} m) :
    HasCoveringDimLT X m := by
  intro k U hU_open hU_cov
  let A : ℕ → Set X := fun N ↦ {x : X | ↑N ≤ f x ∧ f x ≤ ↑N + 1}
  have hA_closed : ∀ N, IsClosed (A N) :=
    fun N ↦ (isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)
  let step : ∀ (N : ℕ) (W : Fin k → Set X), (∀ i, IsOpen (W i)) → (⋃ i, W i) = univ →
      {W' : Fin k → Set X // (∀ i, IsOpen (W' i)) ∧ (∀ i, W' i ⊆ W i) ∧ (⋃ i, W' i) = univ ∧
        (∀ x ∈ A N, {i : Fin k | x ∈ W' i}.ncard ≤ m) ∧ ∀ x ∉ A N, ∀ i, x ∈ W' i ↔ x ∈ W i} :=
    fun N W hWo hWc ↦ Classical.indefiniteDescription _
      ((hA_closed N).exists_open_shrinking_on_subset (h_shell N) W hWo hWc)
  let seq : ∀ N : ℕ, {W : Fin k → Set X // (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = univ} :=
    Nat.rec ⟨U, hU_open, hU_cov⟩ fun N prev ↦
      let s := step N prev.val prev.property.1 prev.property.2; ⟨s.val, s.property.1,
        s.property.2.2.1⟩
  let V : Fin k → Set X := fun i ↦ ⋂ N : ℕ, (seq N).val i
  have hV_eq : ∀ i, V i = ⋃ N : ℕ, (seq N).val i ∩ {x : X | f x < (N : ℝ)} := fun i ↦
    iInter_eq_iUnion_of_stable_below (fun N ↦ (seq N).val i)
      (fun N ↦
        (step N (seq N).val (seq N).property.1 (seq N).property.2).property.2.1 i) fun N x hx ↦
      (step N (seq N).val (seq N).property.1 (seq N).property.2).property.2.2.2.2 x (fun hA ↦
        not_le_of_gt hx hA.1) i
  refine ⟨V, fun i ↦ (hV_eq i) ▸ isOpen_iUnion fun N ↦
    ((seq N).property.1 i).inter (isOpen_lt hf continuous_const),
    fun i ↦ iInter_subset (fun N ↦ (seq N).val i) 0, ?_, fun x ↦ ?_⟩
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt (f x)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp ((seq N).property.2 ▸ mem_univ x)
    exact ⟨i, (hV_eq i) ▸ mem_iUnion.mpr ⟨N, hxi, hN⟩⟩
  · let N := Nat.floor (f x)
    have hxA : x ∈ A N := ⟨Nat.floor_le (hf_nonneg x), (Nat.lt_floor_add_one (f x)).le⟩
    exact (Set.ncard_le_ncard (s := {i : Fin k | x ∈ V i})
      (fun i hi ↦ iInter_subset (fun M ↦ (seq M).val i) (N + 1) hi)).trans
      ((step N (seq N).val (seq N).property.1 (seq N).property.2).property.2.2.2.1 x hxA)

/-- Continuous closed-shell upper bound (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_of_closed_shells {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) {n : ℕ}
    (h_shell : ∀ N : ℕ, HasCoveringDimLE {x : X | ↑N ≤ f x ∧ f x ≤ ↑N + 1} n) :
    HasCoveringDimLE X n := hasCoveringDimLT_of_closed_shells hf hf_nonneg h_shell

/-- Pairwise disjoint open cover upper bound (`HasCoveringDimLT` form). -/
theorem hasCoveringDimLT_of_disjoint_isOpen_cover {X ι : Type*} [TopologicalSpace X]
    {D : ι → Set X} (hD_open : ∀ i, IsOpen (D i)) (hD_disj : Pairwise (Disjoint on D))
    (hD_cov : ⋃ i, D i = univ) {m : ℕ} (hD_dim : ∀ i, HasCoveringDimLT (D i) m) :
    HasCoveringDimLT X m := by
  intro k U hU_open hU_cov
  choose W hW_open hW_sub hW_cov hW_card using fun i ↦
    hD_dim i k (fun a ↦ (Subtype.val : D i → X) ⁻¹' U a)
      (fun a ↦ (hU_open a).preimage continuous_subtypeVal)
      (by rw [← preimage_iUnion, hU_cov, preimage_univ])
  refine ⟨fun a ↦ ⋃ i, (Subtype.val : D i → X) '' W i a,
    fun a ↦ isOpen_iUnion fun i ↦ (hD_open i).isOpenMap_subtypeVal _ (hW_open i a),
    fun a x hx ↦ by rcases mem_iUnion.mp hx with ⟨i, y, hy, rfl⟩; exact hW_sub i a hy,
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hD_cov ▸ mem_univ x)
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hW_cov i ▸ mem_univ (⟨x, hxi⟩ : D i))
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i, ⟨x, hxi⟩, ha, rfl⟩⟩
  · obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hD_cov ▸ mem_univ x)
    rw [show {a : Fin k | x ∈ ⋃ i, (Subtype.val : D i → X) '' W i a} =
        {a : Fin k | (⟨x, hxi₀⟩ : D i₀) ∈ W i₀ a} from Set.ext fun a ↦ ⟨fun h ↦ by
      rcases mem_iUnion.mp h with ⟨i, ⟨y, hyD⟩, hyW, rfl⟩
      obtain rfl : i = i₀ := by by_contra hne; exact Set.disjoint_left.mp (hD_disj hne) hyD hxi₀
      exact hyW, fun h ↦ mem_iUnion.mpr ⟨i₀, ⟨x, hxi₀⟩, h, rfl⟩⟩]
    exact hW_card i₀ ⟨x, hxi₀⟩

private lemma hasCoveringDimLT_of_forall_isOpen {X : Type*} [TopologicalSpace X] {m : ℕ}
    (h_open : ∀ G : Set X, IsOpen G → HasCoveringDimLT G m) (M : Set X) :
    HasCoveringDimLT M m := fun k W hW_open hW_cov ↦ by
  choose U hU_open hU_pre using fun i ↦ isOpen_induced_iff.mp (hW_open i)
  let G : Set X := ⋃ i : Fin k, U i
  have hMG : M ⊆ G := fun x hxM ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ (⟨x, hxM⟩ : M))
    exact mem_iUnion.mpr ⟨i, by simpa [← hU_pre i] using hxi⟩
  obtain ⟨VG, hVG_open, hVG_sub, hVG_cov, hVG_card⟩ :=
    h_open G (isOpen_iUnion hU_open) k (fun i ↦ (Subtype.val : G → X) ⁻¹' U i)
      (fun i ↦ (hU_open i).preimage continuous_subtypeVal)
      (by ext ⟨x, hxG⟩; simpa using mem_iUnion.mp hxG)
  let incl : M → G := Set.inclusion hMG
  exact ⟨fun i ↦ incl ⁻¹' VG i, fun i ↦ (hVG_open i).preimage (continuous_inclusion hMG),
    fun i x hx ↦ by have hxU : (incl x : X) ∈ U i := hVG_sub i hx; rwa [← hU_pre i],
    eq_univ_of_forall fun x ↦ by simpa using mem_iUnion.mp (hVG_cov ▸ mem_univ (incl x)),
    fun x ↦ hVG_card (incl x)⟩

/-- **Čech's open-subspace reduction**: every subset $M \subseteq X$ satisfies $\dim M \le d$ iff
every open subset $G \subseteq X$ satisfies $\dim G \le d$. -/
theorem forall_set_coveringDim_le_iff_forall_isOpen {X : Type*} [TopologicalSpace X]
    {d : WithBot ℕ∞} :
    (∀ M : Set X, coveringDim M ≤ d) ↔ ∀ G : Set X, IsOpen G → coveringDim G ≤ d := by
  refine ⟨fun h G _ ↦ h G, fun h M ↦ coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ ?_)
    fun n hn ↦ hasCoveringDimLT_of_forall_isOpen (fun G hG ↦ coveringDim_le_iff.mp (hn ▸ h G hG)) M⟩
  have hu := coveringDim_eq_bot_iff.mp (le_bot_iff.mp (hb ▸ h univ isOpen_univ))
  exact ⟨fun x ↦ hu.false ⟨x.val, trivial⟩⟩

end SumTheoremsWithoutNormality
