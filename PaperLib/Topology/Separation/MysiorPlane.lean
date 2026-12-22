module

public import PaperLib.Topology.Separation.Semiregular

/-!
# Geometric Counterexamples in the Semiregular and Functional Separation Hierarchy

This module constructs three geometric topological spaces showing that none of the remaining
implications among semi-Hausdorff ($T_{\frac{1}{2} 2}$), Hausdorff ($T_2$), functionally Hausdorff,
semiregular ($\frac{1}{2}R$), regular ($R$), completely regular ($R\frac{1}{2}$),
$T_{\frac{1}{2} 3}$, $T_3$, and Tychonoff ($T_{3\frac{1}{2}}$) spaces can be reversed:
- a countable three-ray space (`TopologicalSpace.threeRayTopology`) on
  $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$, which is $T_{\frac{1}{2} 3}$ (and
  hence semiregular and semi-Hausdorff) yet neither Hausdorff, $T_3$, nor regular;
- Smirnov's $K$-topology (`TopologicalSpace.realKTopology`) on $\mathbb{R}$, which is functionally
  Hausdorff (and hence Hausdorff and semi-Hausdorff) yet not semiregular, and hence neither
  $T_{\frac{1}{2} 3}$, regular, $T_3$, nor Tychonoff;
- a two-ended Mysior plane (`TopologicalSpace.mysiorTopology`) on
  $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$, which is $T_1$ and regular (and hence
  $T_3$, Hausdorff, and $T_{\frac{1}{2} 3}$) yet identifies its two endpoints under every
  continuous real-valued map, refuting functional Hausdorffness, the Tychonoff property, and
  complete regularity.

## Main declarations

- `TopologicalSpace.threeRayTopology`, `TopologicalSpace.isSemiregularT1Space_threeRay`,
  `TopologicalSpace.not_t2Space_threeRay`, `TopologicalSpace.not_regularSpace_threeRay`:
  countable three-ray $T_{\frac{1}{2} 3}$ non-Hausdorff non-regular space.
- `TopologicalSpace.realKSeq`, `TopologicalSpace.realKTopology`,
  `TopologicalSpace.isFunctionallyHausdorff_realK`,
  `TopologicalSpace.not_isSemiregularSpace_realK`, `TopologicalSpace.not_t35Space_realK`:
  Smirnov's $K$-topology functionally Hausdorff non-semiregular space.
- `TopologicalSpace.mysiorRay`, `TopologicalSpace.mysiorTopology`,
  `TopologicalSpace.t3Space_mysior`,
  `TopologicalSpace.continuous_apply_inr_eq_mysior`,
  `TopologicalSpace.not_isFunctionallyHausdorff_mysior`,
  `TopologicalSpace.not_t35Space_mysior`, `TopologicalSpace.not_completelyRegularSpace_mysior`:
  two-ended Mysior plane $T_3$ non-functionally-Hausdorff non-completely-regular space.
-/

public section

namespace TopologicalSpace

open Filter Set Topology

section ThreeRayCounterexample

private lemma threeRay_inter_tail (b : Bool) {U V : Set ((ℕ × Fin 3) ⊕ Bool)}
    (hU : ∃ N : ℕ, ∀ n ≥ N,
      Sum.inl (n, if b then 1 else 0) ∈ U ∧ Sum.inl (n, if b then 2 else 1) ∈ U)
    (hV : ∃ N : ℕ, ∀ n ≥ N,
      Sum.inl (n, if b then 1 else 0) ∈ V ∧ Sum.inl (n, if b then 2 else 1) ∈ V) :
    ∃ N : ℕ, ∀ n ≥ N,
      Sum.inl (n, if b then 1 else 0) ∈ U ∩ V ∧
        Sum.inl (n, if b then 2 else 1) ∈ U ∩ V := by
  rcases hU with ⟨N₁, hN₁⟩
  rcases hV with ⟨N₂, hN₂⟩
  exact ⟨max N₁ N₂, fun n hn ↦ ⟨⟨(hN₁ n (le_of_max_le_left hn)).1,
    (hN₂ n (le_of_max_le_right hn)).1⟩,
    ⟨(hN₁ n (le_of_max_le_left hn)).2, (hN₂ n (le_of_max_le_right hn)).2⟩⟩⟩

private lemma threeRay_sUnion_tail (b : Bool) {S : Set (Set ((ℕ × Fin 3) ⊕ Bool))}
    {U : Set ((ℕ × Fin 3) ⊕ Bool)} (hUS : U ∈ S)
    (hU : ∃ N : ℕ, ∀ n ≥ N,
      Sum.inl (n, if b then 1 else 0) ∈ U ∧ Sum.inl (n, if b then 2 else 1) ∈ U) :
    ∃ N : ℕ, ∀ n ≥ N,
      Sum.inl (n, if b then 1 else 0) ∈ ⋃₀ S ∧
        Sum.inl (n, if b then 2 else 1) ∈ ⋃₀ S := by
  rcases hU with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ ⟨⟨U, hUS, (hN n hn).1⟩, ⟨U, hUS, (hN n hn).2⟩⟩⟩

/-- Topology on $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ in which every point of
$\mathbb{N} \times \mathrm{Fin}\,3$ is isolated, neighborhoods of $\mathrm{inr}\,\mathrm{false}$
contain cofinite tails of rays $0$ and $1$, and neighborhoods of $\mathrm{inr}\,\mathrm{true}$
contain cofinite tails of rays $1$ and $2$. -/
@[instance_reducible]
def threeRayTopology : TopologicalSpace ((ℕ × Fin 3) ⊕ Bool) where
  IsOpen U :=
    (Sum.inr false ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl (n, 0) ∈ U ∧ Sum.inl (n, 1) ∈ U) ∧
      (Sum.inr true ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl (n, 1) ∈ U ∧ Sum.inl (n, 2) ∈ U)
  isOpen_univ := ⟨fun _ ↦ ⟨0, fun _ _ ↦ ⟨trivial, trivial⟩⟩,
    fun _ ↦ ⟨0, fun _ _ ↦ ⟨trivial, trivial⟩⟩⟩
  isOpen_inter _ _ hU hV :=
    ⟨fun ⟨hu, hv⟩ ↦ threeRay_inter_tail false (hU.1 hu) (hV.1 hv),
      fun ⟨hu, hv⟩ ↦ threeRay_inter_tail true (hU.2 hu) (hV.2 hv)⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, hxU⟩ ↦ threeRay_sUnion_tail false hUS ((hS U hUS).1 hxU),
      fun ⟨U, hUS, hxU⟩ ↦ threeRay_sUnion_tail true hUS ((hS U hUS).2 hxU)⟩

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.threeRayTopology`. -/
lemma threeRayTopology_def (U : Set ((ℕ × Fin 3) ⊕ Bool)) :
    threeRayTopology.IsOpen U =
      ((Sum.inr false ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl (n, 0) ∈ U ∧ Sum.inl (n, 1) ∈ U) ∧
        (Sum.inr true ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl (n, 1) ∈ U ∧ Sum.inl (n, 2) ∈ U)) := by rfl

/-- A subset $U \subseteq (\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ is open in
`threeRayTopology` if and only if membership of $\mathrm{inr}\,\mathrm{false}$ forces cofinite
tails of rays $0$ and $1$ in $U$ and membership of $\mathrm{inr}\,\mathrm{true}$ forces cofinite
tails of rays $1$ and $2$ in $U$. -/
@[grind =]
lemma isOpen_threeRayTopology_iff {U : Set ((ℕ × Fin 3) ⊕ Bool)} :
    @IsOpen ((ℕ × Fin 3) ⊕ Bool) threeRayTopology U ↔
      (Sum.inr false ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl (n, 0) ∈ U ∧ Sum.inl (n, 1) ∈ U) ∧
        (Sum.inr true ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl (n, 1) ∈ U ∧ Sum.inl (n, 2) ∈ U) := by rfl

private abbrev ThreeRaySpace : Type :=
  WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology

private abbrev toThreeRay (x : (ℕ × Fin 3) ⊕ Bool) : ThreeRaySpace :=
  WithTopology.toTopology threeRayTopology x

private lemma isClopen_singleton_inl_threeRay (p : ℕ × Fin 3) :
    IsClopen ({toThreeRay (Sum.inl p)} : Set ThreeRaySpace) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, WithTopology.isOpen_iff]
    have hne : ∀ (n : ℕ) (i : Fin 3), n ≥ p.1 + 1 →
        toThreeRay (Sum.inl (n, i)) ∈ ({toThreeRay (Sum.inl p)}ᶜ : Set ThreeRaySpace) := by
      intro n i hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
        WithTopology.toTopology_inj, Sum.inl.injEq, Prod.ext_iff]
      omega
    exact ⟨fun _ ↦ ⟨p.1 + 1, fun n hn ↦ ⟨hne n 0 hn, hne n 1 hn⟩⟩,
      fun _ ↦ ⟨p.1 + 1, fun n hn ↦ ⟨hne n 1 hn, hne n 2 hn⟩⟩⟩
  · rw [WithTopology.isOpen_iff]
    exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩

private lemma isRegularOpen_rayNhds_threeRay (b : Bool) (N : ℕ) :
    IsRegularOpen {z : ThreeRaySpace | z.ofTopology = Sum.inr b ∨
      ∃ n ≥ N, ∃ i : Fin 3, i ≠ (if b then 0 else 2) ∧ z.ofTopology = Sum.inl (n, i)} := by
  let W : Set ThreeRaySpace := {z | z.ofTopology = Sum.inr b ∨
    ∃ n ≥ N, ∃ i : Fin 3, i ≠ (if b then 0 else 2) ∧ z.ofTopology = Sum.inl (n, i)}
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [WithTopology.isOpen_iff]
    cases b
    · refine ⟨fun _ ↦ ⟨N, fun n hn ↦ ⟨Or.inr ⟨n, hn, 0, by decide, rfl⟩,
        Or.inr ⟨n, hn, 1, by decide, rfl⟩⟩⟩, fun h ↦ ?_⟩
      rcases h with h | ⟨n, _, i, _, h⟩ <;> simp at h
    · refine ⟨fun h ↦ ?_, fun _ ↦ ⟨N, fun n hn ↦ ⟨Or.inr ⟨n, hn, 1, by decide, rfl⟩,
        Or.inr ⟨n, hn, 2, by decide, rfl⟩⟩⟩⟩
      rcases h with h | ⟨n, _, i, _, h⟩ <;> simp at h
  · by_contra hzW
    have hnot_cl_inl (p : ℕ × Fin 3) (hpW : toThreeRay (Sum.inl p) ∉ W) :
        toThreeRay (Sum.inl p) ∉ closure W := by
      intro hpcl
      rcases mem_closure_iff.mp hpcl _ (isClopen_singleton_inl_threeRay p).isOpen rfl with
        ⟨y, hy_eq, hyW⟩
      exact hpW (Set.mem_singleton_iff.mp hy_eq ▸ hyW)
    rcases hzf : z.ofTopology with p | c
    · have hz_eq : z = toThreeRay (Sum.inl p) := by rw [← z.toTopology_ofTopology, hzf]
      rw [hz_eq] at hz hzW
      exact hnot_cl_inl p hzW (interior_subset hz)
    · have hc_ne : c ≠ b := fun hcb ↦ hzW (Or.inl (hzf.trans (congrArg Sum.inr hcb)))
      have hz_open := WithTopology.isOpen_iff _ |>.mp (isOpen_interior (s := closure W))
      have hz_mem : Sum.inr c ∈ WithTopology.toTopology threeRayTopology ⁻¹'
          interior (closure W) := by
        rw [Set.mem_preimage, ← hzf, WithTopology.toTopology_ofTopology]
        exact hz
      have hex : ∃ M : ℕ, toThreeRay (Sum.inl (M, if b then 0 else 2)) ∈ closure W := by
        cases b <;> cases c
        · exact False.elim (hc_ne rfl)
        · exact (hz_open.2 hz_mem).imp fun M hM ↦ interior_subset (hM M le_rfl).2
        · exact (hz_open.1 hz_mem).imp fun M hM ↦ interior_subset (hM M le_rfl).1
        · exact False.elim (hc_ne rfl)
      rcases hex with ⟨M, hM⟩
      apply hnot_cl_inl (M, if b then 0 else 2) _ hM
      rintro (h | ⟨n, _, i, hi, h⟩)
      · simp at h
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact hi h.2.symm

private lemma exists_rayNhds_subset_of_tail_threeRay (b : Bool) {x : ThreeRaySpace}
    {O O₀ : Set ThreeRaySpace} (hO₀O : O₀ ⊆ O) (hxO₀ : x ∈ O₀) (hxf : x.ofTopology = Sum.inr b)
    (htail : ∃ N : ℕ, ∀ n ≥ N, toThreeRay (Sum.inl (n, if b then 1 else 0)) ∈ O₀ ∧
      toThreeRay (Sum.inl (n, if b then 2 else 1)) ∈ O₀) :
    ∃ U : Set ThreeRaySpace, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ O := by
  rcases htail with ⟨N, hN⟩
  refine ⟨_, isRegularOpen_rayNhds_threeRay b N, Or.inl hxf, fun z hz ↦ hO₀O ?_⟩
  rcases hz with hzf | ⟨n, hn, i, hi, hzf⟩
  · exact (WithTopology.ofTopology_injective _ (hzf.trans hxf.symm)) ▸ hxO₀
  · rw [← z.toTopology_ofTopology, hzf]
    cases b <;> fin_cases i
    · exact (hN n hn).1
    · exact (hN n hn).2
    · exact False.elim (hi rfl)
    · exact False.elim (hi rfl)
    · exact (hN n hn).1
    · exact (hN n hn).2

/-- The space $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ endowed with
`threeRayTopology` is a $T_{\frac{1}{2} 3}$-space. -/
theorem isSemiregularT1Space_threeRay :
    IsSemiregularT1Space (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) := by
  have hsr : IsSemiregularSpace ThreeRaySpace := by
    rw [isSemiregularSpace_iff_exists_isRegularOpen]
    intro x O hO
    rcases mem_nhds_iff.mp hO with ⟨O₀, hO₀O, hO₀_open, hxO₀⟩
    rw [WithTopology.isOpen_iff] at hO₀_open
    rcases hxf : x.ofTopology with p | b
    · have hx_eq : x = toThreeRay (Sum.inl p) := by rw [← x.toTopology_ofTopology, hxf]
      exact ⟨{x}, hx_eq ▸ (isClopen_singleton_inl_threeRay p).isRegularOpen, rfl,
        Set.singleton_subset_iff.mpr (hO₀O hxO₀)⟩
    · have hx_in : Sum.inr b ∈ WithTopology.toTopology threeRayTopology ⁻¹' O₀ := by
        rw [Set.mem_preimage, ← hxf, WithTopology.toTopology_ofTopology]
        exact hxO₀
      cases b
      · exact exists_rayNhds_subset_of_tail_threeRay false hO₀O hxO₀ hxf (hO₀_open.1 hx_in)
      · exact exists_rayNhds_subset_of_tail_threeRay true hO₀O hxO₀ hxf (hO₀_open.2 hx_in)
  have hsh : IsSemiHausdorffSpace ThreeRaySpace := by
    rw [isSemiHausdorffSpace_iff_exists_isRegularOpen]
    intro x y hxy
    rcases hxf : x.ofTopology with p | b
    · have hx_eq : x = toThreeRay (Sum.inl p) := by rw [← x.toTopology_ofTopology, hxf]
      exact ⟨{x}, hx_eq ▸ (isClopen_singleton_inl_threeRay p).isRegularOpen, rfl, hxy.symm⟩
    · rcases hyf : y.ofTopology with q | c
      · refine ⟨_, isRegularOpen_rayNhds_threeRay b (q.1 + 1), Or.inl hxf, ?_⟩
        rintro (h | ⟨n, hn, i, _, h⟩) <;> rw [hyf] at h
        · simp at h
        · simp only [Sum.inl.injEq, Prod.ext_iff] at h
          omega
      · refine ⟨_, isRegularOpen_rayNhds_threeRay b 0, Or.inl hxf, ?_⟩
        rintro (h | ⟨n, _, i, _, h⟩)
        · exact hxy (WithTopology.ofTopology_injective _ (hxf.trans h.symm))
        · rw [hyf] at h
          simp at h
  exact isSemiregularT1Space_iff.mpr ⟨hsr, @IsSemiHausdorffSpace.t1Space _ _ hsh⟩

/-- The space $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ endowed with
`threeRayTopology` is semiregular. -/
theorem isSemiregularSpace_threeRay :
    IsSemiregularSpace (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) :=
  isSemiregularT1Space_threeRay.toIsSemiregularSpace

/-- The space $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ endowed with
`threeRayTopology` is semi-Hausdorff. -/
theorem isSemiHausdorffSpace_threeRay :
    IsSemiHausdorffSpace (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) :=
  @IsSemiregularT1Space.isSemiHausdorffSpace _ _ isSemiregularT1Space_threeRay

/-- The space $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ endowed with
`threeRayTopology` is not Hausdorff (`T2Space`), refuting $T_{\frac{1}{2} 2} \Rightarrow T_2$. -/
theorem not_t2Space_threeRay :
    ¬ T2Space (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) := by
  intro h
  have hne : toThreeRay (Sum.inr false) ≠ toThreeRay (Sum.inr true) :=
    WithTopology.toTopology_inj _ |>.not.mpr (by decide)
  rcases @t2_separation _ _ h _ _ hne with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
  rw [WithTopology.isOpen_iff] at hU hV
  rcases hU.1 hxU with ⟨N₁, hN₁⟩
  rcases hV.2 hyV with ⟨N₂, hN₂⟩
  exact Set.disjoint_left.mp hdisj
    (hN₁ (max N₁ N₂) (le_max_left _ _)).2 (hN₂ (max N₁ N₂) (le_max_right _ _)).1

/-- The space $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ endowed with
`threeRayTopology` is not a $T_3$-space, refuting $T_{\frac{1}{2} 3} \Rightarrow T_3$. -/
theorem not_t3Space_threeRay :
    ¬ T3Space (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) :=
  fun h ↦ not_t2Space_threeRay (have := h; inferInstance)

/-- The space $(\mathbb{N} \times \mathrm{Fin}\,3) \oplus \mathrm{Bool}$ endowed with
`threeRayTopology` is not regular, refuting $\frac{1}{2}R \Rightarrow R$. -/
theorem not_regularSpace_threeRay :
    ¬ RegularSpace (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) :=
  fun h ↦ not_t3Space_threeRay (@T3Space.mk _ _ isSemiregularT1Space_threeRay.toT1Space.t0Space h)

end ThreeRayCounterexample

section SmirnovKTopologyCounterexample

/-- The reciprocal sequence $K = \{(n + 1)^{-1} \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$
underlying Smirnov's $K$-topology `realKTopology` on $\mathbb{R}$. -/
def realKSeq : Set ℝ :=
  {r : ℝ | ∃ n : ℕ, r = ((n : ℝ) + 1)⁻¹}

/-- Explicit equational unfolding of `TopologicalSpace.realKSeq`. -/
lemma realKSeq_def : realKSeq = {r : ℝ | ∃ n : ℕ, r = ((n : ℝ) + 1)⁻¹} := by rfl

/-- A real number $r \in \mathbb{R}$ belongs to `realKSeq` if and only if $r = (n + 1)^{-1}$ for
some $n \in \mathbb{N}$. -/
@[grind =]
lemma mem_realKSeq {r : ℝ} : r ∈ realKSeq ↔ ∃ n : ℕ, r = ((n : ℝ) + 1)⁻¹ := by rfl

/-- Zero does not belong to Smirnov's reciprocal sequence `realKSeq`. -/
@[simp]
lemma zero_notMem_realKSeq : (0 : ℝ) ∉ realKSeq := by
  rintro ⟨n, hn : (0 : ℝ) = ((n : ℝ) + 1)⁻¹⟩
  linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]

/-- Smirnov's $K$-topology $\tau_K$ on $\mathbb{R}$, whose open sets are all sets of the form
$U \cup (V \setminus K)$ for Euclidean open subsets $U, V \subseteq \mathbb{R}$, where $K$ is
`realKSeq`. -/
@[instance_reducible]
def realKTopology : TopologicalSpace ℝ where
  IsOpen W := ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ W = U ∪ (V \ realKSeq)
  isOpen_univ := ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, by simp⟩
  isOpen_inter _ _ hW₁ hW₂ := by
    rcases hW₁ with ⟨U₁, V₁, hU₁, hV₁, rfl⟩
    rcases hW₂ with ⟨U₂, V₂, hU₂, hV₂, rfl⟩
    refine ⟨U₁ ∩ U₂, (U₁ ∪ V₁) ∩ (U₂ ∪ V₂), hU₁.inter hU₂,
      (hU₁.union hV₁).inter (hU₂.union hV₂), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    by_cases hx : x ∈ realKSeq <;> tauto
  isOpen_sUnion S hS := by
    classical
    choose U V hU hV heq using fun W (hW : W ∈ S) ↦ hS W hW
    refine ⟨⋃ W, ⋃ (hW : W ∈ S), U W hW, ⋃ W, ⋃ (hW : W ∈ S), V W hW,
      isOpen_iUnion fun W ↦ isOpen_iUnion fun hW ↦ hU W hW,
      isOpen_iUnion fun W ↦ isOpen_iUnion fun hW ↦ hV W hW, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨W, hW, hxW⟩
      rw [heq W hW] at hxW
      rcases hxW with hxU | ⟨hxV, hxk⟩
      · exact Or.inl ⟨W, hW, hxU⟩
      · exact Or.inr ⟨⟨W, hW, hxV⟩, hxk⟩
    · rintro (⟨W, hW, hxU⟩ | ⟨⟨W, hW, hxV⟩, hxk⟩)
      · exact ⟨W, hW, (heq W hW).symm ▸ Or.inl hxU⟩
      · exact ⟨W, hW, (heq W hW).symm ▸ Or.inr ⟨hxV, hxk⟩⟩

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.realKTopology`. -/
lemma realKTopology_def (W : Set ℝ) :
    realKTopology.IsOpen W = (∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ W = U ∪ (V \ realKSeq)) := by rfl

/-- A subset $W \subseteq \mathbb{R}$ is open in `realKTopology` if and only if
$W = U \cup (V \setminus K)$ for Euclidean open subsets $U, V \subseteq \mathbb{R}$, where $K$ is
`realKSeq`. -/
@[grind =]
lemma isOpen_realKTopology_iff {W : Set ℝ} :
    @IsOpen ℝ realKTopology W ↔
      ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ W = U ∪ (V \ realKSeq) := by rfl

private abbrev RealKSpace : Type :=
  WithTopology ℝ realKTopology

private abbrev toRealK (r : ℝ) : RealKSpace :=
  WithTopology.toTopology realKTopology r

private lemma continuous_ofTopology_realK :
    Continuous (WithTopology.ofTopology (t := realKTopology)) := by
  rw [continuous_def]
  intro U hU
  rw [WithTopology.isOpen_iff]
  exact ⟨U, ∅, hU, isOpen_empty, by ext; simp⟩

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is functionally Hausdorff. -/
theorem isFunctionallyHausdorff_realK :
    IsFunctionallyHausdorff (WithTopology ℝ realKTopology) :=
  isFunctionallyHausdorff_real.of_continuous_injective continuous_ofTopology_realK
    (WithTopology.ofTopology_injective realKTopology)

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is Hausdorff (`T2Space`). -/
theorem t2Space_realK : T2Space (WithTopology ℝ realKTopology) :=
  isFunctionallyHausdorff_realK.t2Space

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is semi-Hausdorff. -/
theorem isSemiHausdorffSpace_realK :
    IsSemiHausdorffSpace (WithTopology ℝ realKTopology) :=
  isFunctionallyHausdorff_realK.isSemiHausdorffSpace

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is not semiregular. -/
theorem not_isSemiregularSpace_realK :
    ¬ IsSemiregularSpace (WithTopology ℝ realKTopology) := by
  intro h
  let O : Set RealKSpace := WithTopology.ofTopology ⁻¹' realKSeqᶜ
  have hO_open : IsOpen O := by
    rw [WithTopology.isOpen_iff]
    exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, by ext; simp [O]⟩
  have hz₀O : toRealK 0 ∈ O := by
    rintro ⟨n, hn : (0 : ℝ) = ((n : ℝ) + 1)⁻¹⟩
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rcases h.exists_nhds_interior_closure_subset (toRealK 0) O (hO_open.mem_nhds hz₀O) with
    ⟨W, hW, hWO⟩
  rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀W, hW₀_open, hz₀W₀⟩
  rcases WithTopology.isOpen_iff _ |>.mp hW₀_open with ⟨U₀, V₀, hU₀, hV₀, hW₀_eq⟩
  have h0_mem : (0 : ℝ) ∈ U₀ ∪ V₀ := by
    have h0_pre : (0 : ℝ) ∈ WithTopology.toTopology realKTopology ⁻¹' W₀ := hz₀W₀
    rw [hW₀_eq] at h0_pre
    exact h0_pre.imp_right And.left
  rcases Metric.mem_nhds_iff.mp ((hU₀.union hV₀).mem_nhds h0_mem) with ⟨δ, hδ, hball⟩
  rcases exists_nat_gt δ⁻¹ with ⟨n, hn⟩
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm_inv_lt : ((m : ℝ))⁻¹ < δ :=
    (inv_lt_comm₀ hm_pos hδ).mpr (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
  let k : ℝ := ((m : ℝ) + 1)⁻¹
  have hk_seq : k ∈ realKSeq := ⟨m, rfl⟩
  let I : Set ℝ := Set.Ioo (((m : ℝ) + 2)⁻¹) (((m : ℝ))⁻¹)
  have hkI : k ∈ I := ⟨inv_strictAnti₀ hm1_pos (by linarith), inv_strictAnti₀ hm_pos (by linarith)⟩
  have hI_diff (r : ℝ) (hr : r ∈ I) (hrk : r ≠ k) : toRealK r ∈ W := by
    have hr_pos : 0 < r := (inv_pos.mpr hm2_pos).trans hr.1
    have hr_ball : r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hr.2.trans hm_inv_lt
    have hr_not_K : r ∉ realKSeq := by
      rintro ⟨j, rfl⟩
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj1 : j + 1 < m + 2 := by exact_mod_cast (inv_lt_inv₀ hm2_pos hj_pos).mp hr.1
      have hj2 : m < j + 1 := by exact_mod_cast (inv_lt_inv₀ hj_pos hm_pos).mp hr.2
      exact hrk (by simp [k, show j = m by omega])
    apply hW₀W
    rw [← Set.mem_preimage, hW₀_eq]
    exact (hball hr_ball).imp_right fun hrV ↦ ⟨hrV, hr_not_K⟩
  have hzk_cl : toRealK k ∈ closure W := by
    rw [mem_closure_iff]
    intro M hM hzkM
    rcases WithTopology.isOpen_iff _ |>.mp hM with ⟨U₁, V₁, hU₁, _, hM_eq⟩
    have hkU₁ : k ∈ U₁ := by
      have hk_pre : k ∈ WithTopology.toTopology realKTopology ⁻¹' M := hzkM
      rw [hM_eq] at hk_pre
      exact hk_pre.resolve_right fun hnot ↦ hnot.2 hk_seq
    rcases Metric.mem_nhds_iff.mp ((hU₁.inter isOpen_Ioo).mem_nhds ⟨hkU₁, hkI⟩) with
      ⟨ε, hε, hball_k⟩
    have hr'_mem : k + ε / 2 ∈ Metric.ball k ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    rcases hball_k hr'_mem with ⟨hr'U₁, hr'I⟩
    refine ⟨toRealK (k + ε / 2), ?_, hI_diff (k + ε / 2) hr'I (by linarith)⟩
    rw [← Set.mem_preimage, hM_eq]
    exact Or.inl hr'U₁
  have hI_sub_cl : WithTopology.ofTopology ⁻¹' I ⊆ closure W := by
    intro z hz
    by_cases hzk : z.ofTopology = k
    · exact (show z = toRealK k by rw [← z.toTopology_ofTopology, hzk]) ▸ hzk_cl
    · rw [← z.toTopology_ofTopology]
      exact subset_closure (hI_diff z.ofTopology hz hzk)
  have hzk_int : toRealK k ∈ interior (closure W) :=
    interior_maximal hI_sub_cl (isOpen_Ioo.preimage continuous_ofTopology_realK) hkI
  exact hWO hzk_int hk_seq

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is not a
$T_{\frac{1}{2} 3}$-space, refuting $T_{\frac{1}{2} 2} \Rightarrow T_{\frac{1}{2} 3}$. -/
theorem not_isSemiregularT1Space_realK :
    ¬ IsSemiregularT1Space (WithTopology ℝ realKTopology) :=
  fun h ↦ not_isSemiregularSpace_realK h.toIsSemiregularSpace

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is not regular. -/
theorem not_regularSpace_realK :
    ¬ RegularSpace (WithTopology ℝ realKTopology) :=
  fun h ↦ not_isSemiregularSpace_realK (@isSemiregularSpace_of_regularSpace _ _ h)

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is not a $T_3$-space, refuting
$T_2 \Rightarrow T_3$. -/
theorem not_t3Space_realK :
    ¬ T3Space (WithTopology ℝ realKTopology) :=
  fun h ↦ not_regularSpace_realK h.toRegularSpace

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is not Tychonoff
(`T35Space`), refuting functional Hausdorffness $\Rightarrow T_{3\frac{1}{2}}$. -/
theorem not_t35Space_realK :
    ¬ T35Space (WithTopology ℝ realKTopology) :=
  fun h ↦ not_t3Space_realK (have := h; inferInstance)

end SmirnovKTopologyCounterexample

section MysiorPlane

/-- The two-segment V-shaped set attached to an abscissa $x \in \mathbb{R}$ in
$(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$, consisting of the vertical segment
$\{\mathrm{inl}\,(x, t) \mid 0 \le t \le 2\}$ and the slanted segment
$\{\mathrm{inl}\,(x + t, t) \mid 0 \le t \le 2\}$. -/
def mysiorRay (x : ℝ) : Set ((ℝ × ℝ) ⊕ Bool) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 2, p = Sum.inl (x, t) ∨ p = Sum.inl (x + t, t)}

/-- Explicit equational unfolding of `TopologicalSpace.mysiorRay`. -/
lemma mysiorRay_def (x : ℝ) :
    mysiorRay x =
      {p | ∃ t ∈ Set.Icc (0 : ℝ) 2, p = Sum.inl (x, t) ∨ p = Sum.inl (x + t, t)} := by rfl

/-- A point $p \in (\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ belongs to `mysiorRay x` if
and only if $p = \mathrm{inl}\,(x, t)$ or $p = \mathrm{inl}\,(x + t, t)$ for some
$t \in [0, 2]$. -/
@[grind =]
lemma mem_mysiorRay {x : ℝ} {p : (ℝ × ℝ) ⊕ Bool} :
    p ∈ mysiorRay x ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 2, p = Sum.inl (x, t) ∨ p = Sum.inl (x + t, t) := by rfl

/-- Every base point $\mathrm{inl}\,(x, 0)$ belongs to the Mysior V-ray `mysiorRay x`. -/
@[simp]
lemma inl_zero_mem_mysiorRay (x : ℝ) : Sum.inl (x, (0 : ℝ)) ∈ mysiorRay x :=
  ⟨0, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩

/-- No right-summand endpoint $\mathrm{inr}\,b$ belongs to any Mysior V-ray `mysiorRay x`. -/
@[simp]
lemma inr_notMem_mysiorRay (x : ℝ) (b : Bool) : Sum.inr b ∉ mysiorRay x := by
  rintro ⟨t, _, h | h⟩ <;> simp at h

private lemma mysior_inter_end (b : Bool) {W₁ W₂ : Set ((ℝ × ℝ) ⊕ Bool)}
    (h₁ : ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 →
      (if b then (n : ℝ) < x else x - y < -(n : ℝ)) → Sum.inl (x, y) ∈ W₁)
    (h₂ : ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 →
      (if b then (n : ℝ) < x else x - y < -(n : ℝ)) → Sum.inl (x, y) ∈ W₂) :
    ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 →
      (if b then (n : ℝ) < x else x - y < -(n : ℝ)) → Sum.inl (x, y) ∈ W₁ ∩ W₂ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  refine ⟨max n₁ n₂, fun x y hy hxy ↦ ?_⟩
  have hle₁ : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
  have hle₂ : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn₁ hn₂ hxy <;>
    exact ⟨hn₁ x y hy (by linarith), hn₂ x y hy (by linarith)⟩

/-- Two-ended Mysior topology on $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ in which
every point $\mathrm{inl}\,(x, y)$ with $y \neq 0$ is isolated, neighborhoods of
$\mathrm{inl}\,(x, 0)$ omit at most finitely many points of $R(x)$ (`mysiorRay`), neighborhoods of
$\mathrm{inr}\,\mathrm{false}$ contain $\{\mathrm{inl}\,(x, y) \mid 0 \le y \le 2,\; x - y < -n\}$
for some $n \in \mathbb{N}$, and neighborhoods of $\mathrm{inr}\,\mathrm{true}$ contain
$\{\mathrm{inl}\,(x, y) \mid 0 \le y \le 2,\; n < x\}$ for some $n \in \mathbb{N}$. -/
@[instance_reducible]
def mysiorTopology : TopologicalSpace ((ℝ × ℝ) ⊕ Bool) where
  IsOpen W :=
    (∀ x : ℝ, Sum.inl (x, 0) ∈ W → (mysiorRay x \ W).Finite) ∧
      (Sum.inr false ∈ W →
        ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 → x - y < -(n : ℝ) → Sum.inl (x, y) ∈ W) ∧
      (Sum.inr true ∈ W →
        ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 → (n : ℝ) < x → Sum.inl (x, y) ∈ W)
  isOpen_univ := ⟨fun _ _ ↦ by simp,
    ⟨fun _ ↦ ⟨0, fun _ _ _ _ ↦ trivial⟩, fun _ ↦ ⟨0, fun _ _ _ _ ↦ trivial⟩⟩⟩
  isOpen_inter W₁ W₂ hW₁ hW₂ := by
    refine ⟨fun x ⟨hx₁, hx₂⟩ ↦ ?_, ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩⟩
    · refine ((hW₁.1 x hx₁).union (hW₂.1 x hx₂)).subset fun p ⟨hp, hpW⟩ ↦ ?_
      by_cases hp₁ : p ∈ W₁
      · exact Or.inr ⟨hp, fun hp₂ ↦ hpW ⟨hp₁, hp₂⟩⟩
      · exact Or.inl ⟨hp, hp₁⟩
    · exact mysior_inter_end false (hW₁.2.1 h₁) (hW₂.2.1 h₂)
    · exact mysior_inter_end true (hW₁.2.2 h₁) (hW₂.2.2 h₂)
  isOpen_sUnion S hS := by
    refine ⟨fun x ⟨W, hWS, hxW⟩ ↦ ?_, ⟨fun ⟨W, hWS, hW⟩ ↦ ?_, fun ⟨W, hWS, hW⟩ ↦ ?_⟩⟩
    · exact ((hS W hWS).1 x hxW).subset fun p ⟨hp, hpS⟩ ↦ ⟨hp, fun hpW ↦ hpS ⟨W, hWS, hpW⟩⟩
    · exact ((hS W hWS).2.1 hW).imp fun n hn x y hy hxy ↦ ⟨W, hWS, hn x y hy hxy⟩
    · exact ((hS W hWS).2.2 hW).imp fun n hn x y hy hxy ↦ ⟨W, hWS, hn x y hy hxy⟩

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.mysiorTopology`. -/
lemma mysiorTopology_def (W : Set ((ℝ × ℝ) ⊕ Bool)) :
    mysiorTopology.IsOpen W =
      ((∀ x : ℝ, Sum.inl (x, 0) ∈ W → (mysiorRay x \ W).Finite) ∧
        (Sum.inr false ∈ W →
          ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 → x - y < -(n : ℝ) → Sum.inl (x, y) ∈ W) ∧
        (Sum.inr true ∈ W →
          ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 → (n : ℝ) < x → Sum.inl (x, y) ∈ W)) := by rfl

/-- A subset $W \subseteq (\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ is open in
`mysiorTopology` if and only if it omits at most finitely many points of `mysiorRay x` whenever
$\mathrm{inl}\,(x, 0) \in W$ and contains basic left or right strip neighborhoods whenever
$\mathrm{inr}\,\mathrm{false} \in W$ or $\mathrm{inr}\,\mathrm{true} \in W$. -/
@[grind =]
lemma isOpen_mysiorTopology_iff {W : Set ((ℝ × ℝ) ⊕ Bool)} :
    @IsOpen ((ℝ × ℝ) ⊕ Bool) mysiorTopology W ↔
      (∀ x : ℝ, Sum.inl (x, 0) ∈ W → (mysiorRay x \ W).Finite) ∧
        (Sum.inr false ∈ W →
          ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 → x - y < -(n : ℝ) → Sum.inl (x, y) ∈ W) ∧
        (Sum.inr true ∈ W →
          ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 → (n : ℝ) < x → Sum.inl (x, y) ∈ W) := by rfl

private abbrev MysiorSpace : Type :=
  WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology

private abbrev toMysior (p : (ℝ × ℝ) ⊕ Bool) : MysiorSpace :=
  WithTopology.toTopology mysiorTopology p

private lemma exists_nat_compl_singleton_inl_mysior (b : Bool) (x₀ y₀ : ℝ) :
    ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 →
      (if b then (n : ℝ) < x else x - y < -(n : ℝ)) →
      Sum.inl (x, y) ∈ WithTopology.toTopology mysiorTopology ⁻¹'
        ({toMysior (Sum.inl (x₀, y₀))}ᶜ : Set MysiorSpace) := by
  rcases exists_nat_gt (if b then x₀ else -(x₀ - y₀)) with ⟨n, hn⟩
  refine ⟨n, fun x y _ hxy ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
    WithTopology.toTopology_inj, Sum.inl.injEq, Prod.mk.injEq]
  rintro ⟨rfl, rfl⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn hxy <;> linarith

private lemma isClopen_singleton_inl_mysior (x₀ : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    IsClopen ({toMysior (Sum.inl (x₀, y₀))} : Set MysiorSpace) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, WithTopology.isOpen_iff]
    refine ⟨fun _ _ ↦ (Set.finite_singleton (Sum.inl (x₀, y₀))).subset fun p ⟨_, hp⟩ ↦
        by simpa [WithTopology.toTopology_inj] using hp,
      ⟨fun _ ↦ exists_nat_compl_singleton_inl_mysior false x₀ y₀,
        fun _ ↦ exists_nat_compl_singleton_inl_mysior true x₀ y₀⟩⟩
  · rw [WithTopology.isOpen_iff]
    refine ⟨fun x hx ↦ ?_, ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, WithTopology.toTopology_inj,
      Sum.inl.injEq, Prod.mk.injEq] at hx
    exact False.elim (hy₀ hx.2.symm)

private lemma isClopen_rayDiff_mysior (x₀ : ℝ) {F : Set ((ℝ × ℝ) ⊕ Bool)} (hF : F.Finite)
    (hx₀ : Sum.inl (x₀, 0) ∉ F) :
    IsClopen (WithTopology.ofTopology ⁻¹' (mysiorRay x₀ \ F) : Set MysiorSpace) := by
  have hpre : WithTopology.toTopology mysiorTopology ⁻¹'
      (WithTopology.ofTopology ⁻¹' (mysiorRay x₀ \ F) : Set MysiorSpace) = mysiorRay x₀ \ F := rfl
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, WithTopology.isOpen_iff]
    refine ⟨fun x hx ↦ ?_, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · have hxx₀ : x ≠ x₀ := fun h ↦
        hx ⟨⟨0, ⟨le_rfl, by norm_num⟩, Or.inl (by simp [h])⟩, h ▸ hx₀⟩
      refine ((Set.finite_singleton (Sum.inl (x, x - x₀))).union
        (Set.finite_singleton (Sum.inl (x₀, x₀ - x)))).subset fun p ⟨hp_x, hp_not⟩ ↦ ?_
      have hp_x₀ : p ∈ mysiorRay x₀ := by_contra fun hnot ↦ hp_not fun h ↦ hnot h.1
      rcases hp_x with ⟨s, _, rfl | rfl⟩ <;> rcases hp_x₀ with ⟨t, _, h | h⟩ <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      · exact False.elim (hxx₀ h.1)
      · exact Or.inl (by simp [show s = x - x₀ by linarith])
      · exact Or.inr (by simp [show s = x₀ - x by linarith])
      · exact False.elim (hxx₀ (by linarith))
    · rcases exists_nat_gt (2 - x₀) with ⟨n, hn⟩
      refine ⟨n, fun x y _ hxy hmem ↦ ?_⟩
      rcases hmem.1 with ⟨t, ht, h | h⟩ <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h <;> linarith [ht.1, ht.2]
    · rcases exists_nat_gt (x₀ + 2) with ⟨n, hn⟩
      refine ⟨n, fun x y _ hxy hmem ↦ ?_⟩
      rcases hmem.1 with ⟨t, ht, h | h⟩ <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h <;> linarith [ht.1, ht.2]
  · rw [WithTopology.isOpen_iff, hpre]
    refine ⟨fun x hx ↦ ?_, ⟨?_, ?_⟩⟩
    · have hxx₀ : x = x₀ := by
        rcases hx.1 with ⟨t, _, h | h⟩ <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at h <;>
          linarith
      rw [hxx₀]
      exact hF.subset fun p ⟨hp, hpnot⟩ ↦ by_contra fun hpF ↦ hpnot ⟨hp, hpF⟩
    · rintro ⟨⟨t, _, h | h⟩, _⟩ <;> simp at h
    · rintro ⟨⟨t, _, h | h⟩, _⟩ <;> simp at h

private def mysiorEndNhds (b : Bool) (n : ℕ) : Set MysiorSpace :=
  {q | q.ofTopology = Sum.inr b ∨
    ∃ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 ∧
      (if b then (n : ℝ) < x else x - y < -(n : ℝ)) ∧ q.ofTopology = Sum.inl (x, y)}

private lemma isOpen_mysiorEndNhds (b : Bool) (n : ℕ) :
    IsOpen (mysiorEndNhds b n) := by
  rw [WithTopology.isOpen_iff]
  refine ⟨fun x hx ↦ Set.finite_empty.subset fun p ⟨hp_ray, hp_not⟩ ↦ False.elim (hp_not ?_),
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hx_cond : if b then (n : ℝ) < x else x < -(n : ℝ) := by
      rcases hx with h | ⟨x', y', _, hcond, h⟩
      · simp at h
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        cases b <;> simpa using hcond
    rcases hp_ray with ⟨t, ht, rfl | rfl⟩
    · refine Or.inr ⟨x, t, ht, ?_, rfl⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx_cond ⊢ <;> linarith [ht.1]
    · refine Or.inr ⟨x + t, t, ht, ?_, rfl⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx_cond ⊢ <;> linarith [ht.1]
  · cases b
    · exact ⟨n, fun x y hy hxy ↦ Or.inr ⟨x, y, hy, hxy, rfl⟩⟩
    · rcases h with h | ⟨x, y, _, _, h⟩ <;> simp at h
  · cases b
    · rcases h with h | ⟨x, y, _, _, h⟩ <;> simp at h
    · exact ⟨n, fun x y hy hxy ↦ Or.inr ⟨x, y, hy, hxy, rfl⟩⟩

private lemma not_mem_mysiorEndNhds_false_and_true {m k : ℕ} (hmk : 3 ≤ m + k)
    {r : MysiorSpace} (hf : r ∈ mysiorEndNhds false m) (ht : r ∈ mysiorEndNhds true k) : False := by
  rcases hf with hrf | ⟨x₁, y₁, hy₁, hx₁, hrf⟩ <;>
    rcases ht with hrt | ⟨x₂, y₂, _, hx₂, hrt⟩
  · simp [hrf] at hrt
  · simp [hrf] at hrt
  · simp [hrt] at hrf
  · rw [hrf] at hrt
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hrt
    rcases hrt with ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
    have h3 : (3 : ℝ) ≤ (m : ℝ) + (k : ℝ) := by exact_mod_cast hmk
    linarith [hy₁.2]

private lemma closure_mysiorEndNhds_add_three_subset (b : Bool) (n : ℕ) :
    closure (mysiorEndNhds b (n + 3)) ⊆ mysiorEndNhds b n := by
  intro q hq
  by_contra hqn
  rcases hqf : q.ofTopology with ⟨x₀, y₀⟩ | c
  · by_cases hy₀ : y₀ = 0
    · subst hy₀
      have hray_open : IsOpen (WithTopology.ofTopology ⁻¹' mysiorRay x₀ : Set MysiorSpace) := by
        simpa using (isClopen_rayDiff_mysior x₀ Set.finite_empty (Set.notMem_empty _)).isOpen
      have hq_ray : q ∈ WithTopology.ofTopology ⁻¹' mysiorRay x₀ := by
        rw [Set.mem_preimage, hqf]
        exact ⟨0, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩
      rcases mem_closure_iff.mp hq _ hray_open hq_ray with ⟨r, hr_ray, hr_end⟩
      have hx₀_not : ¬ (if b then (n : ℝ) < x₀ else x₀ - 0 < -(n : ℝ)) :=
        fun hc ↦ hqn (Or.inr ⟨x₀, 0, ⟨le_rfl, by norm_num⟩, hc, hqf⟩)
      rcases hr_end with hrf | ⟨x, y, hy, hcond, hrf⟩
      · rcases hr_ray with ⟨t, _, h | h⟩ <;> rw [hrf] at h <;> simp at h
      · rcases hr_ray with ⟨t, ht, h | h⟩ <;> rw [hrf] at h <;>
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;>
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx₀_not hcond <;>
          push_cast at hcond <;> linarith [ht.1, ht.2]
    · have hq_eq : q = toMysior (Sum.inl (x₀, y₀)) := by rw [← q.toTopology_ofTopology, hqf]
      have hopen := (isClopen_singleton_inl_mysior x₀ hy₀).isOpen
      rcases mem_closure_iff.mp hq _ hopen (by simp [hq_eq]) with ⟨r, hr_eq, hr_end⟩
      rw [Set.mem_singleton_iff.mp hr_eq, ← hq_eq] at hr_end
      refine hqn (hr_end.imp_right fun ⟨x, y, hy, hcond, h⟩ ↦ ⟨x, y, hy, ?_, h⟩)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢ <;>
        push_cast at hcond <;> linarith
  · have hcb : c ≠ b := fun h ↦ hqn (Or.inl (hqf.trans (congrArg Sum.inr h)))
    rcases mem_closure_iff.mp hq _ (isOpen_mysiorEndNhds c 0) (Or.inl hqf) with ⟨r, hr_c, hr_b⟩
    cases b <;> cases c
    · exact False.elim (hcb rfl)
    · exact not_mem_mysiorEndNhds_false_and_true (by omega) hr_b hr_c
    · exact not_mem_mysiorEndNhds_false_and_true (by omega) hr_c hr_b
    · exact False.elim (hcb rfl)

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is a $T_1$-space. -/
theorem t1Space_mysior :
    T1Space (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) := by
  refine t1Space_iff_exists_open.mpr fun q₁ q₂ hne ↦ ?_
  rcases hq₁ : q₁.ofTopology with ⟨x₁, y₁⟩ | b₁
  · by_cases hy₁ : y₁ = 0
    · subst hy₁
      have hnotF : Sum.inl (x₁, 0) ∉ ({q₂.ofTopology} : Set ((ℝ × ℝ) ⊕ Bool)) := by
        rw [Set.mem_singleton_iff, ← hq₁]
        exact (WithTopology.ofTopology_injective mysiorTopology).ne hne
      have ho := (isClopen_rayDiff_mysior x₁ (Set.finite_singleton q₂.ofTopology) hnotF).isOpen
      have hmem : q₁ ∈ (WithTopology.ofTopology ⁻¹' (mysiorRay x₁ \ {q₂.ofTopology}) : Set _) :=
        ⟨by rw [hq₁]; exact ⟨0, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩, by simp [hnotF, hq₁]⟩
      exact ⟨_, ho, hmem, fun h ↦ h.2 rfl⟩
    · have hq₁_eq : q₁ = toMysior (Sum.inl (x₁, y₁)) := by rw [← q₁.toTopology_ofTopology, hq₁]
      exact ⟨{q₁}, hq₁_eq ▸ (isClopen_singleton_inl_mysior x₁ hy₁).isOpen, rfl, hne.symm⟩
  · rcases hq₂ : q₂.ofTopology with ⟨x₂, y₂⟩ | b₂
    · rcases exists_nat_gt (if b₁ then x₂ else -(x₂ - y₂)) with ⟨n, hn⟩
      refine ⟨mysiorEndNhds b₁ n, isOpen_mysiorEndNhds b₁ n, Or.inl hq₁, ?_⟩
      rintro (h | ⟨x, y, _, hcond, h⟩) <;> rw [hq₂] at h
      · simp at h
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn hcond <;> linarith
    · refine ⟨mysiorEndNhds b₁ 0, isOpen_mysiorEndNhds b₁ 0, Or.inl hq₁, ?_⟩
      rintro (h | ⟨x, y, _, _, h⟩)
      · exact hne (WithTopology.ofTopology_injective mysiorTopology (hq₁.trans h.symm))
      · rw [hq₂] at h
        simp at h

private lemma exists_mysiorEndNhds_closure_subset (b : Bool) {q : MysiorSpace}
    {O O₀ : Set MysiorSpace} (hO₀O : O₀ ⊆ O) (hqO₀ : q ∈ O₀) (hqf : q.ofTopology = Sum.inr b)
    (hend : ∃ n : ℕ, ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 2 →
      (if b then (n : ℝ) < x else x - y < -(n : ℝ)) → toMysior (Sum.inl (x, y)) ∈ O₀) :
    ∃ U ∈ 𝓝 q, IsClosed U ∧ U ⊆ O := by
  rcases hend with ⟨n, hn⟩
  refine ⟨closure (mysiorEndNhds b (n + 3)),
    mem_of_superset ((isOpen_mysiorEndNhds b (n + 3)).mem_nhds (Or.inl hqf)) subset_closure,
    isClosed_closure,
    (closure_mysiorEndNhds_add_three_subset b n).trans fun r hr ↦ hO₀O ?_⟩
  rcases hr with hrf | ⟨x, y, hy, hxy, hrf⟩
  · exact (WithTopology.ofTopology_injective mysiorTopology (hrf.trans hqf.symm)) ▸ hqO₀
  · rw [← r.toTopology_ofTopology, hrf]
    exact hn x y hy hxy

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is regular. -/
theorem regularSpace_mysior :
    RegularSpace (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun q O hO ↦ ?_
  rcases mem_nhds_iff.mp hO with ⟨O₀, hO₀O, hO₀_open, hqO₀⟩
  rw [WithTopology.isOpen_iff] at hO₀_open
  rcases hqf : q.ofTopology with ⟨x₀, y₀⟩ | b
  · by_cases hy₀ : y₀ = 0
    · subst hy₀
      have hx₀_in : Sum.inl (x₀, 0) ∈ WithTopology.toTopology mysiorTopology ⁻¹' O₀ := by
        rw [Set.mem_preimage, ← hqf, WithTopology.toTopology_ofTopology]
        exact hqO₀
      let F : Set ((ℝ × ℝ) ⊕ Bool) :=
        mysiorRay x₀ \ (WithTopology.toTopology mysiorTopology ⁻¹' O₀)
      have hx₀_notF : Sum.inl (x₀, 0) ∉ F := fun h ↦ h.2 hx₀_in
      let U : Set MysiorSpace := WithTopology.ofTopology ⁻¹' (mysiorRay x₀ \ F)
      have hU_clopen : IsClopen U := isClopen_rayDiff_mysior x₀ (hO₀_open.1 x₀ hx₀_in) hx₀_notF
      have hqU : q ∈ U :=
        ⟨by rw [hqf]; exact ⟨0, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩, by rw [hqf]; exact hx₀_notF⟩
      refine ⟨U, hU_clopen.isOpen.mem_nhds hqU, hU_clopen.isClosed, fun r hr ↦ hO₀O ?_⟩
      by_contra hrO₀
      exact hr.2 ⟨hr.1, by rwa [Set.mem_preimage, r.toTopology_ofTopology]⟩
    · have hq_eq : q = toMysior (Sum.inl (x₀, y₀)) := by rw [← q.toTopology_ofTopology, hqf]
      have hclopen : IsClopen ({q} : Set MysiorSpace) :=
        hq_eq ▸ isClopen_singleton_inl_mysior x₀ hy₀
      exact ⟨{q}, hclopen.isOpen.mem_nhds rfl, hclopen.isClosed,
        Set.singleton_subset_iff.mpr (hO₀O hqO₀)⟩
  · have hq_in : Sum.inr b ∈ WithTopology.toTopology mysiorTopology ⁻¹' O₀ := by
      rw [Set.mem_preimage, ← hqf, WithTopology.toTopology_ofTopology]
      exact hqO₀
    cases b
    · exact exists_mysiorEndNhds_closure_subset false hO₀O hqO₀ hqf (hO₀_open.2.1 hq_in)
    · exact exists_mysiorEndNhds_closure_subset true hO₀O hqO₀ hqf (hO₀_open.2.2 hq_in)

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is a $T_3$-space. -/
theorem t3Space_mysior :
    T3Space (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) :=
  @T3Space.mk _ _ t1Space_mysior.t0Space regularSpace_mysior

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is Hausdorff (`T2Space`). -/
theorem t2Space_mysior :
    T2Space (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) :=
  have := t3Space_mysior
  inferInstance

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is a $T_{\frac{1}{2} 3}$-space. -/
theorem isSemiregularT1Space_mysior :
    IsSemiregularT1Space (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) :=
  @isSemiregularT1Space_of_t3Space _ _ t3Space_mysior

private lemma finite_ray_dist_ge_mysior {g : MysiorSpace → ℝ} (hg : Continuous g) (x₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    {p : (ℝ × ℝ) ⊕ Bool | p ∈ mysiorRay x₀ ∧
      δ ≤ |g (toMysior p) - g (toMysior (Sum.inl (x₀, 0)))|}.Finite := by
  let c₀ : ℝ := g (toMysior (Sum.inl (x₀, 0)))
  have hV_open := WithTopology.isOpen_iff _ |>.mp
    ((Metric.isOpen_ball (x := c₀) (ε := δ)).preimage hg)
  have hx₀_in : Sum.inl (x₀, 0) ∈
      WithTopology.toTopology mysiorTopology ⁻¹' (g ⁻¹' Metric.ball c₀ δ) :=
    Metric.mem_ball_self hδ
  refine (hV_open.1 x₀ hx₀_in).subset fun p ⟨hp_ray, hp_ge⟩ ↦ ⟨hp_ray, fun hpV ↦ ?_⟩
  have hp_lt : |g (toMysior p) - c₀| < δ := by
    rwa [Set.mem_preimage, Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hpV
  linarith

private lemma not_countable_zero_shift_mysior {g : MysiorSpace → ℝ} (hg : Continuous g) (a : ℝ)
    (hK : ¬ {x : ℝ | x ∈ Set.Icc a (a + 1) ∧ g (toMysior (Sum.inl (x, 0))) = 0}.Countable) :
    ¬ {z : ℝ | z ∈ Set.Icc (a + 1) (a + 2) ∧ g (toMysior (Sum.inl (z, 0))) = 0}.Countable := by
  intro hK'
  have hIcc_nc : ¬ (Set.Icc (a + 1) (a + 2)).Countable := by
    rw [Cardinal.Real.Icc_countable_iff]
    linarith
  have hS_nc : ¬ {z : ℝ | z ∈ Set.Icc (a + 1) (a + 2) ∧
      g (toMysior (Sum.inl (z, 0))) ≠ 0}.Countable := fun hSc ↦
    hIcc_nc ((hK'.union hSc).mono fun z hz ↦
      if h0 : g (toMysior (Sum.inl (z, 0))) = 0 then Or.inl ⟨hz, h0⟩ else Or.inr ⟨hz, h0⟩)
  have hS_sub : {z : ℝ | z ∈ Set.Icc (a + 1) (a + 2) ∧ g (toMysior (Sum.inl (z, 0))) ≠ 0} ⊆
      ⋃ k : ℕ, {z : ℝ | z ∈ Set.Icc (a + 1) (a + 2) ∧
        ((k : ℝ) + 1)⁻¹ ≤ |g (toMysior (Sum.inl (z, 0)))|} := by
    intro z ⟨hzI, hzne⟩
    have hpos : 0 < |g (toMysior (Sum.inl (z, 0)))| := abs_pos.mpr hzne
    rcases exists_nat_gt (|g (toMysior (Sum.inl (z, 0)))|⁻¹) with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨k, hzI, ?_⟩
    rw [inv_le_comm₀ (by positivity) hpos]
    linarith
  have hex_k : ∃ k : ℕ, ¬ {z : ℝ | z ∈ Set.Icc (a + 1) (a + 2) ∧
      ((k : ℝ) + 1)⁻¹ ≤ |g (toMysior (Sum.inl (z, 0)))|}.Countable := by
    by_contra! hall
    exact hS_nc ((Set.countable_iUnion hall).mono hS_sub)
  rcases hex_k with ⟨k, hTk_nc⟩
  have hTk_inf : {z : ℝ | z ∈ Set.Icc (a + 1) (a + 2) ∧
      ((k : ℝ) + 1)⁻¹ ≤ |g (toMysior (Sum.inl (z, 0)))|}.Infinite :=
    fun hfin ↦ hTk_nc hfin.countable
  let emb := hTk_inf.natEmbedding
  have hz_inj : Function.Injective (fun j : ℕ ↦ (emb j : ℝ)) :=
    Subtype.val_injective.comp emb.injective
  let δ : ℝ := (((k : ℝ) + 1) * 2)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have h2δ : 2 * δ = ((k : ℝ) + 1)⁻¹ := by
    dsimp only [δ]
    field_simp
  have hE_fin (j : ℕ) : {x : ℝ | (x ∈ Set.Icc a (a + 1) ∧ g (toMysior (Sum.inl (x, 0))) = 0) ∧
      |g (toMysior (Sum.inl ((emb j : ℝ), (emb j : ℝ) - x)))| < δ}.Finite := by
    have hzj_mem := (emb j).property
    have hφ_inj : Function.Injective
        (fun x : ℝ ↦ (Sum.inl ((emb j : ℝ), (emb j : ℝ) - x) : (ℝ × ℝ) ⊕ Bool)) := fun _ _ h ↦ by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      linarith
    refine ((finite_ray_dist_ge_mysior hg (emb j : ℝ) hδ_pos).preimage hφ_inj.injOn).subset ?_
    intro x ⟨hxK, hxδ⟩
    refine ⟨⟨(emb j : ℝ) - x, ⟨by linarith [hxK.1.2, hzj_mem.1.1],
      by linarith [hxK.1.1, hzj_mem.1.2]⟩, Or.inl rfl⟩, ?_⟩
    have hge : 2 * δ ≤ |g (toMysior (Sum.inl ((emb j : ℝ), 0)))| := by
      rw [h2δ]; exact hzj_mem.2
    have htri := abs_sub_le (g (toMysior (Sum.inl ((emb j : ℝ), 0))))
      (g (toMysior (Sum.inl ((emb j : ℝ), (emb j : ℝ) - x)))) 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm] at htri
    linarith
  have hE_cnt := Set.countable_iUnion fun j ↦ (hE_fin j).countable
  have hex_x : ∃ x, (x ∈ Set.Icc a (a + 1) ∧ g (toMysior (Sum.inl (x, 0))) = 0) ∧
      ∀ j : ℕ, ¬ |g (toMysior (Sum.inl ((emb j : ℝ), (emb j : ℝ) - x)))| < δ := by
    by_contra! hsub
    refine hK (hE_cnt.mono fun x hxK ↦ ?_)
    rcases hsub x hxK with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hxK, hj⟩
  rcases hex_x with ⟨x₀, hx₀K, hx₀_ge⟩
  have hψ_inj : Function.Injective
      (fun j : ℕ ↦ (Sum.inl ((emb j : ℝ), (emb j : ℝ) - x₀) : (ℝ × ℝ) ⊕ Bool)) := fun _ _ h ↦ by
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact hz_inj h.1
  refine (Set.infinite_range_of_injective hψ_inj)
    ((finite_ray_dist_ge_mysior hg x₀ hδ_pos).subset ?_)
  rintro _ ⟨j, rfl⟩
  have hzj_I := (emb j).property.1
  refine ⟨⟨(emb j : ℝ) - x₀, ⟨by linarith [hx₀K.1.2, hzj_I.1],
    by linarith [hx₀K.1.1, hzj_I.2]⟩, Or.inr (by simp)⟩, ?_⟩
  rw [hx₀K.2, sub_zero]
  exact not_lt.mp (hx₀_ge j)

/-- Every continuous real-valued function on $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$
endowed with `mysiorTopology` takes equal values at the two endpoints $\mathrm{inr}\,\mathrm{false}$
and $\mathrm{inr}\,\mathrm{true}$. -/
theorem continuous_apply_inr_eq_mysior
    {f : WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology → ℝ} (hf : Continuous f) :
    f (WithTopology.toTopology mysiorTopology (Sum.inr false)) =
      f (WithTopology.toTopology mysiorTopology (Sum.inr true)) := by
  by_contra hne
  let c : ℝ := f (toMysior (Sum.inr false))
  let ε : ℝ := |f (toMysior (Sum.inr true)) - c| / 2
  have hdiff_pos : 0 < |f (toMysior (Sum.inr true)) - c| :=
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hε_pos : 0 < ε := half_pos hdiff_pos
  have hW_neg_open := WithTopology.isOpen_iff _ |>.mp
    ((Metric.isOpen_ball (x := c) (ε := ε)).preimage hf)
  rcases hW_neg_open.2.1 (Metric.mem_ball_self hε_pos) with ⟨N, hN⟩
  let g : MysiorSpace → ℝ := fun q ↦ max 0 (|f q - c| - ε)
  have hg_cont : Continuous g :=
    continuous_const.max (((hf.sub continuous_const).abs).sub continuous_const)
  let a₀ : ℝ := -(N : ℝ) - 2
  have hstep (m : ℕ) : ¬ {x : ℝ | x ∈ Set.Icc (a₀ + (m : ℝ)) (a₀ + (m : ℝ) + 1) ∧
      g (toMysior (Sum.inl (x, 0))) = 0}.Countable := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have heq : {x : ℝ | x ∈ Set.Icc a₀ (a₀ + 1) ∧ g (toMysior (Sum.inl (x, 0))) = 0} =
          Set.Icc a₀ (a₀ + 1) := by
        ext x
        simp only [Set.mem_ofPred, and_iff_left_iff_imp]
        intro hx
        have hmem := hN x 0 ⟨le_rfl, by norm_num⟩ (by linarith [hx.2])
        have hlt : |f (toMysior (Sum.inl (x, 0))) - c| < ε := by
          rwa [Set.mem_preimage, Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem
        simp only [g, max_eq_left_iff]
        linarith
      rw [heq, Cardinal.Real.Icc_countable_iff]
      linarith
    | succ m ih =>
      have h1 : a₀ + ((m + 1 : ℕ) : ℝ) = a₀ + (m : ℝ) + 1 := by push_cast; ring
      have h2 : a₀ + (m : ℝ) + 1 + 1 = a₀ + (m : ℝ) + 2 := by ring
      rw [h1, h2]
      exact not_countable_zero_shift_mysior hg_cont (a₀ + (m : ℝ)) ih
  have hgp₁_pos : 0 < g (toMysior (Sum.inr true)) :=
    lt_max_of_lt_right (by dsimp only [ε]; linarith [hdiff_pos])
  have hW_pos_open := WithTopology.isOpen_iff _ |>.mp
    ((isOpen_Ioi (a := (0 : ℝ))).preimage hg_cont)
  rcases hW_pos_open.2.2 hgp₁_pos with ⟨M, hM⟩
  let m₀ : ℕ := N + M + 3
  have hne_set : {x : ℝ | x ∈ Set.Icc (a₀ + (m₀ : ℝ)) (a₀ + (m₀ : ℝ) + 1) ∧
      g (toMysior (Sum.inl (x, 0))) = 0}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hstep m₀ (hempty ▸ Set.countable_empty)
  rcases hne_set with ⟨x₁, hx₁I, hx₁0⟩
  have hMx₁ : (M : ℝ) < x₁ := by
    have ha : a₀ + (m₀ : ℝ) = (M : ℝ) + 1 := by dsimp only [a₀, m₀]; push_cast; ring
    linarith [hx₁I.1]
  have hx₁_pos : 0 < g (toMysior (Sum.inl (x₁, 0))) := hM x₁ 0 ⟨le_rfl, by norm_num⟩ hMx₁
  linarith

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is not functionally Hausdorff, refuting $T_2 \Rightarrow$ functionally Hausdorff. -/
theorem not_isFunctionallyHausdorff_mysior :
    ¬ IsFunctionallyHausdorff (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) := by
  intro h
  have hne : toMysior (Sum.inr false) ≠ toMysior (Sum.inr true) :=
    WithTopology.toTopology_inj _ |>.not.mpr (by decide)
  rcases isFunctionallyHausdorff_iff.mp h hne with ⟨f, hfne⟩
  exact hfne (continuous_apply_inr_eq_mysior f.continuous)

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is not Tychonoff (`T35Space`), refuting $T_3 \Rightarrow T_{3\frac{1}{2}}$. -/
theorem not_t35Space_mysior :
    ¬ T35Space (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) :=
  fun h ↦ not_isFunctionallyHausdorff_mysior (@isFunctionallyHausdorff_of_t35Space _ _ h)

/-- The space $(\mathbb{R} \times \mathbb{R}) \oplus \mathrm{Bool}$ endowed with `mysiorTopology`
is not completely regular, refuting $R \Rightarrow R\frac{1}{2}$. -/
theorem not_completelyRegularSpace_mysior :
    ¬ CompletelyRegularSpace (WithTopology ((ℝ × ℝ) ⊕ Bool) mysiorTopology) :=
  fun h ↦ not_t35Space_mysior (@T35Space.mk _ _ t1Space_mysior.t0Space h)

end MysiorPlane

end TopologicalSpace
