module

public import PaperLib.Combinatorics.SmallUnitDistance.Basic

import Mathlib.NumberTheory.Real.Irrational

/-!
# Everywhere-Dense Unit-Distance Colorings and Typical Minkowski Norms

This module develops the theory of everywhere-dense proper colorings of ambient unit-distance
graphs on metric spaces and finite-dimensional Minkowski normed spaces:

1. **Ambient metric-space dense unit-distance coloring API**: `SimpleGraph.IsProperUnitColoring`,
   `SimpleGraph.IsEverywhereDenseColoring`, and `SimpleGraph.denseUnitChromaticNumber`
   ($\chi_{\mathrm{ed}}(E) \in \mathbb{N} \cup \{\infty\}$), together with coloring bridges to
   `SimpleGraph.unitDistGraph`, isometric and homeomorphic invariance, coordinatewise product
   density, the unconditional lower bound $\chi(\mathcal{U}(E)) \le \chi_{\mathrm{ed}}(E)$, and
   exact values on empty and subsingleton metric spaces.
2. **Separable cover-to-partition principle**: in any separable metric space whose nonempty open
   subsets are infinite, every finite cover by dense unit-distance-free sets refines to an
   everywhere-dense proper unit-distance coloring
   (`SimpleGraph.exists_proper_everywhereDense_coloring_of_dense_cover`,
   `SimpleGraph.denseUnitChromaticNumber_le_of_dense_cover`).
3. **Constructive everywhere-dense $2$-coloring of $\mathbb{R}$**: twisting the floor-parity
   coloring across $\mathbb{Q}$ and $\mathbb{R} \setminus \mathbb{Q}$ gives an explicit proper
   everywhere-dense $2$-coloring `SimpleGraph.realDenseTwoColoring` and proves
   `SimpleGraph.denseUnitChromaticNumber_real` ($\chi_{\mathrm{ed}}(\mathbb{R}) = 2$).
4. **Space of Minkowski norms on $\mathbb{R}^n$ and typical-norm conjecture**:
   `SimpleGraph.MinkowskiNorm` equipped with the uniform supremum metric on the closed $\ell_\infty$
   unit ball, the associated normed vector space `SimpleGraph.MinkowskiSpace`, the $\ell_\infty$
   witness `SimpleGraph.supMinkowskiNorm`, the canonical Baire-category open-conjecture predicates
   `SimpleGraph.TypicalNormDenseChromaticConjectureAt` and
   `SimpleGraph.TypicalNormDenseChromaticConjecture`, and unconditional proofs of the base cases
   $n = 0$ and $n = 1$ (`SimpleGraph.typicalNormDenseChromaticConjectureAt_zero`,
   `SimpleGraph.typicalNormDenseChromaticConjectureAt_one`).

## Main declarations

- `SimpleGraph.IsProperUnitColoring`, `SimpleGraph.IsEverywhereDenseColoring`,
  `SimpleGraph.denseUnitChromaticNumber`
- `SimpleGraph.IsProperUnitColoring.toColoring`, `SimpleGraph.Coloring.isProperUnitColoring`,
  `Isometry.isProperUnitColoring_comp`, `SimpleGraph.IsProperUnitColoring.comp_equiv`,
  `Homeomorph.isEverywhereDenseColoring_comp_iff`,
  `SimpleGraph.IsEverywhereDenseColoring.comp_equiv`,
  `SimpleGraph.IsEverywhereDenseColoring.pi`
- `SimpleGraph.denseUnitChromaticNumber_le_of_coloring`,
  `SimpleGraph.le_denseUnitChromaticNumber_iff`, `IsometryEquiv.denseUnitChromaticNumber_eq`,
  `SimpleGraph.chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber`,
  `SimpleGraph.denseUnitChromaticNumber_of_isEmpty`,
  `SimpleGraph.denseUnitChromaticNumber_of_subsingleton`
- `SimpleGraph.exists_proper_everywhereDense_coloring_of_dense_cover`,
  `SimpleGraph.denseUnitChromaticNumber_le_of_dense_cover`
- `SimpleGraph.realDenseTwoColoring`, `SimpleGraph.isProperUnitColoring_realDenseTwoColoring`,
  `SimpleGraph.isEverywhereDenseColoring_realDenseTwoColoring`,
  `SimpleGraph.denseUnitChromaticNumber_real`
- `SimpleGraph.MinkowskiNorm`, `SimpleGraph.MinkowskiSpace`, `SimpleGraph.supMinkowskiNorm`,
  `SimpleGraph.supMinkowskiSpaceIsometryEquiv`, `SimpleGraph.minkowskiSpaceOneIsometryEquiv`
- `SimpleGraph.TypicalNormDenseChromaticConjectureAt`,
  `SimpleGraph.TypicalNormDenseChromaticConjecture`,
  `SimpleGraph.typicalNormDenseChromaticConjectureAt_zero`,
  `SimpleGraph.typicalNormDenseChromaticConjectureAt_one`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Ambient metric-space dense unit-distance coloring API -/

section ProperUnitColoring

variable {E α β : Type*} [MetricSpace E]

/-- A map `c : E → α` on a metric space `E` is a proper unit-distance coloring if points at metric
distance `1` receive distinct colors. -/
def IsProperUnitColoring (c : E → α) : Prop :=
  ∀ ⦃x y : E⦄, Dist.dist x y = 1 → c x ≠ c y

/-- Definitional expansion of `SimpleGraph.IsProperUnitColoring`. -/
theorem isProperUnitColoring_def (c : E → α) :
    IsProperUnitColoring c = (∀ ⦃x y : E⦄, Dist.dist x y = 1 → c x ≠ c y) := rfl

/-- Unfolding equivalence for `SimpleGraph.IsProperUnitColoring`. -/
@[simp, grind =]
theorem isProperUnitColoring_iff {c : E → α} :
    IsProperUnitColoring c ↔ ∀ ⦃x y : E⦄, Dist.dist x y = 1 → c x ≠ c y := Iff.rfl

/-- Interpret a proper unit-distance coloring of `E` as a vertex coloring of `unitDistGraph E`. -/
def IsProperUnitColoring.toColoring {c : E → α} (hc : IsProperUnitColoring c) :
    (unitDistGraph E).Coloring α :=
  Coloring.mk c fun hadj ↦ hc hadj

/-- Evaluation of `SimpleGraph.IsProperUnitColoring.toColoring` at a point. -/
@[simp, grind =]
theorem IsProperUnitColoring.toColoring_apply {c : E → α} (hc : IsProperUnitColoring c) (x : E) :
    hc.toColoring x = c x := rfl

/-- Every vertex coloring of `unitDistGraph E` is a proper unit-distance coloring of `E`. -/
theorem Coloring.isProperUnitColoring (C : (unitDistGraph E).Coloring α) :
    IsProperUnitColoring C :=
  fun _ _ hd ↦ C.valid hd

/-- Postcomposing a proper unit-distance coloring with an equivalence of color sets preserves
properness. -/
theorem IsProperUnitColoring.comp_equiv {c : E → α} (hc : IsProperUnitColoring c) (e : α ≃ β) :
    IsProperUnitColoring (e ∘ c) :=
  fun _ _ hd ↦ e.injective.ne (hc hd)

end ProperUnitColoring

end SimpleGraph

/-- Pulling back a proper unit-distance coloring along a metric isometry yields a proper
unit-distance coloring. -/
theorem Isometry.isProperUnitColoring_comp {E E' α : Type*} [MetricSpace E] [MetricSpace E']
    {f : E → E'} (hf : Isometry f) {c : E' → α} (hc : SimpleGraph.IsProperUnitColoring c) :
    SimpleGraph.IsProperUnitColoring (c ∘ f) :=
  fun _ _ hd ↦ hc ((hf.dist_eq _ _).trans hd)

namespace SimpleGraph

section EverywhereDenseColoring

variable {X α β : Type*} [TopologicalSpace X]

/-- A map `c : X → α` on a topological space `X` is an everywhere-dense coloring if every color
fiber `{x : X | c x = i}` is dense in `X`. -/
def IsEverywhereDenseColoring (c : X → α) : Prop :=
  ∀ i : α, Dense {x : X | c x = i}

/-- Definitional expansion of `SimpleGraph.IsEverywhereDenseColoring`. -/
theorem isEverywhereDenseColoring_def (c : X → α) :
    IsEverywhereDenseColoring c = ∀ i : α, Dense {x : X | c x = i} := rfl

/-- Unfolding equivalence for `SimpleGraph.IsEverywhereDenseColoring`. -/
@[simp, grind =]
theorem isEverywhereDenseColoring_iff {c : X → α} :
    IsEverywhereDenseColoring c ↔ ∀ i : α, Dense {x : X | c x = i} := Iff.rfl

/-- Postcomposing an everywhere-dense coloring with an equivalence of color sets preserves
everywhere density. -/
theorem IsEverywhereDenseColoring.comp_equiv {c : X → α} (hc : IsEverywhereDenseColoring c)
    (e : α ≃ β) :
    IsEverywhereDenseColoring (e ∘ c) := by
  intro b
  have hset : {x : X | (e ∘ c) x = b} = {x : X | c x = e.symm b} := by
    ext x
    exact (e.eq_symm_apply).symm
  rw [hset]
  exact hc (e.symm b)

/-- Coordinatewise product of everywhere-dense colorings is everywhere dense in the product
topology. -/
theorem IsEverywhereDenseColoring.pi {ι : Type*} {X : ι → Type*} {α : ι → Type*}
    [∀ j, TopologicalSpace (X j)] {c : ∀ j, X j → α j}
    (hc : ∀ j : ι, IsEverywhereDenseColoring (c j)) :
    IsEverywhereDenseColoring (fun (x : ∀ j : ι, X j) ↦ fun j ↦ c j (x j)) := by
  intro i
  have hset : {x : ∀ j : ι, X j | (fun j ↦ c j (x j)) = i} =
      Set.univ.pi (fun j ↦ {y : X j | c j y = i j}) := by
    ext x
    simp [funext_iff]
  rw [hset]
  exact dense_pi Set.univ fun j _ ↦ hc j (i j)

end EverywhereDenseColoring

end SimpleGraph

/-- Precomposing a coloring with a homeomorphism preserves everywhere density in both
directions. -/
theorem Homeomorph.isEverywhereDenseColoring_comp_iff {X Y α : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {c : Y → α} :
    SimpleGraph.IsEverywhereDenseColoring (c ∘ e) ↔ SimpleGraph.IsEverywhereDenseColoring c := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hpre : {y : Y | c y = i} = e.symm ⁻¹' {x : X | (c ∘ e) x = i} := by
      ext y
      simp
    rw [hpre]
    exact (h i).preimage e.symm.isOpenMap
  · exact (h i).preimage e.isOpenMap

namespace SimpleGraph

section DenseChromaticNumber

variable {E : Type*} [MetricSpace E]

variable (E) in
/-- The everywhere-dense unit-distance chromatic number $\chi_{\mathrm{ed}}(E) \in \mathbb{N}\infty$
of a metric space `E`: the infimum of all `(k : ℕ∞)` for `k : ℕ` such that `E` admits a
`Fin k`-coloring that is both a proper unit-distance coloring and everywhere dense in `E`. -/
noncomputable def denseUnitChromaticNumber : ℕ∞ :=
  sInf {(n : ℕ∞) | ∃ (k : ℕ) (c : E → Fin k),
    IsProperUnitColoring c ∧ IsEverywhereDenseColoring c ∧ (k : ℕ∞) = n}

variable (E) in
/-- Definitional expansion of `SimpleGraph.denseUnitChromaticNumber`. -/
theorem denseUnitChromaticNumber_def :
    denseUnitChromaticNumber E =
      sInf {(n : ℕ∞) | ∃ (k : ℕ) (c : E → Fin k),
        IsProperUnitColoring c ∧ IsEverywhereDenseColoring c ∧ (k : ℕ∞) = n} := rfl

/-- Any proper everywhere-dense `Fin k`-coloring of `E` bounds `denseUnitChromaticNumber E` above
by `k`. -/
theorem denseUnitChromaticNumber_le_of_coloring {k : ℕ} {c : E → Fin k}
    (hp : IsProperUnitColoring c) (hd : IsEverywhereDenseColoring c) :
    denseUnitChromaticNumber E ≤ k :=
  sInf_le ⟨k, c, hp, hd, rfl⟩

/-- Lower-bound characterization for `SimpleGraph.denseUnitChromaticNumber`. -/
theorem le_denseUnitChromaticNumber_iff {m : ℕ∞} :
    m ≤ denseUnitChromaticNumber E ↔
      ∀ (k : ℕ) (c : E → Fin k), IsProperUnitColoring c → IsEverywhereDenseColoring c →
        m ≤ (k : ℕ∞) := by
  rw [denseUnitChromaticNumber, le_sInf_iff]
  refine ⟨fun h k c hp hd ↦ h (k : ℕ∞) ⟨k, c, hp, hd, rfl⟩, ?_⟩
  rintro h _ ⟨k, c, hp, hd, rfl⟩
  exact h k c hp hd

variable (E) in
/-- Unconditional comparison between ordinary and everywhere-dense unit-distance chromatic numbers:
`χ(unitDistGraph E) ≤ denseUnitChromaticNumber E` for every metric space `E`. -/
theorem chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber :
    (unitDistGraph E).chromaticNumber ≤ denseUnitChromaticNumber E :=
  le_denseUnitChromaticNumber_iff.mpr fun _ _ hp _ ↦
    Colorable.chromaticNumber_le ⟨hp.toColoring⟩

variable (E) in
/-- On an empty metric space, `denseUnitChromaticNumber E = 0`. -/
@[simp, grind =]
theorem denseUnitChromaticNumber_of_isEmpty [IsEmpty E] : denseUnitChromaticNumber E = 0 :=
  nonpos_iff_eq_zero.mp <|
    denseUnitChromaticNumber_le_of_coloring (k := 0) (c := isEmptyElim)
      (fun x ↦ isEmptyElim x) (fun i ↦ Fin.elim0 i)

variable (E) in
/-- On a nonempty subsingleton metric space, `denseUnitChromaticNumber E = 1`. -/
theorem denseUnitChromaticNumber_of_subsingleton [Nonempty E] [Subsingleton E] :
    denseUnitChromaticNumber E = 1 := by
  apply le_antisymm
  · refine denseUnitChromaticNumber_le_of_coloring (k := 1) (c := fun _ ↦ 0)
      (fun x y hd ↦ ?_) (fun i x ↦ ?_)
    · obtain rfl : x = y := Subsingleton.elim x y
      simp at hd
    · fin_cases i
      exact subset_closure rfl
  · refine le_denseUnitChromaticNumber_iff.mpr fun k c _ _ ↦ ?_
    obtain ⟨x₀⟩ := ‹Nonempty E›
    have hk : 1 ≤ k := Nat.succ_le_of_lt (c x₀).pos
    exact_mod_cast hk

end DenseChromaticNumber

end SimpleGraph

/-- Isometric metric spaces have equal everywhere-dense unit-distance chromatic numbers. -/
theorem IsometryEquiv.denseUnitChromaticNumber_eq {E E' : Type*} [MetricSpace E] [MetricSpace E']
    (e : E ≃ᵢ E') :
    SimpleGraph.denseUnitChromaticNumber E = SimpleGraph.denseUnitChromaticNumber E' := by
  apply le_antisymm
  · refine SimpleGraph.le_denseUnitChromaticNumber_iff.mpr fun k c hp hd ↦
      SimpleGraph.denseUnitChromaticNumber_le_of_coloring (e.isometry.isProperUnitColoring_comp hp)
        ((e.toHomeomorph.isEverywhereDenseColoring_comp_iff).mpr hd)
  · refine SimpleGraph.le_denseUnitChromaticNumber_iff.mpr fun k c hp hd ↦
      SimpleGraph.denseUnitChromaticNumber_le_of_coloring
        (e.symm.isometry.isProperUnitColoring_comp hp)
        ((e.symm.toHomeomorph.isEverywhereDenseColoring_comp_iff).mpr hd)

namespace SimpleGraph

/-! ### Separable cover-to-partition lemma -/

section CoverToPartition

private noncomputable def buildDisjointPrefix {E : Type*}
    (S : ℕ → Set E) (hS : ∀ N : ℕ, (S N).Infinite) :
    ∀ N : ℕ, {f : Fin N → E // Function.Injective f ∧ ∀ j : Fin N, f j ∈ S j.val}
  | 0 => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | N + 1 =>
      let prev := buildDisjointPrefix S hS N
      let x : E := ((hS N).sdiff (Set.finite_range prev.val)).nonempty.some
      have hx_mem : x ∈ S N \ Set.range prev.val :=
        ((hS N).sdiff (Set.finite_range prev.val)).nonempty.some_mem
      ⟨Fin.snoc (α := fun _ ↦ E) prev.val x, by
        intro i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ hij' ↦ ?_) j
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij'
          exact absurd ⟨j₀, hij'.symm⟩ hx_mem.2
        · refine Fin.lastCases (fun hij' ↦ ?_) (fun j₀ hij' ↦ ?_) j
          · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij'
            exact absurd ⟨i₀, hij'⟩ hx_mem.2
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij'
            exact congrArg Fin.castSucc (prev.property.1 hij'),
        fun j ↦ by
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · rw [Fin.snoc_last, Fin.val_last]
            exact hx_mem.1
          · rw [Fin.snoc_castSucc, Fin.val_castSucc]
            exact prev.property.2 j₀⟩

private theorem buildDisjointPrefix_le {E : Type*}
    (S : ℕ → Set E) (hS : ∀ N : ℕ, (S N).Infinite) {M N : ℕ} (hMN : M ≤ N)
    (j : ℕ) (hjM : j < M) :
    (buildDisjointPrefix S hS N).val ⟨j, lt_of_lt_of_le hjM hMN⟩ =
      (buildDisjointPrefix S hS M).val ⟨j, hjM⟩ := by
  induction hMN with
  | refl => rfl
  | @step K hMK ih =>
      have hjK : j < K := lt_of_lt_of_le hjM hMK
      have hcast : (⟨j, Nat.lt_succ_of_lt hjK⟩ : Fin (K + 1)) = (⟨j, hjK⟩ : Fin K).castSucc := rfl
      change (Fin.snoc (α := fun _ ↦ E) (buildDisjointPrefix S hS K).val _
        ⟨j, Nat.lt_succ_of_lt hjK⟩) = _
      rw [hcast, Fin.snoc_castSucc, ih]

variable {E : Type*} [MetricSpace E]

private theorem inter_infinite_of_isOpen_of_dense
    (hinf : ∀ U : Set E, IsOpen U → U.Nonempty → U.Infinite)
    {U B : Set E} (hUo : IsOpen U) (hUne : U.Nonempty) (hBd : Dense B) :
    (U ∩ B).Infinite := by
  intro hfin
  have hcl : IsClosed (U ∩ B) := hfin.isClosed
  let V : Set E := U \ (U ∩ B)
  have hVo : IsOpen V := hUo.sdiff hcl
  have hVinf : V.Infinite := (hinf U hUo hUne).sdiff hfin
  obtain ⟨z, hzV, hzB⟩ := hBd.inter_open_nonempty V hVo hVinf.nonempty
  exact hzV.2 ⟨hzV.1, hzB⟩

/-- In a separable metric space where every nonempty open set is infinite, any finite cover by
dense unit-distance-free subsets refines to an everywhere-dense proper unit-distance coloring
subordinate to the cover. -/
theorem exists_proper_everywhereDense_coloring_of_dense_cover
    [TopologicalSpace.SeparableSpace E]
    (hinf : ∀ U : Set E, IsOpen U → U.Nonempty → U.Infinite)
    {m : ℕ} (B : Fin m → Set E) (hcov : ⋃ i : Fin m, B i = Set.univ)
    (hdense : ∀ i : Fin m, Dense (B i))
    (hfree : ∀ i : Fin m, ∀ ⦃x y : E⦄, x ∈ B i → y ∈ B i → Dist.dist x y ≠ 1) :
    ∃ c : E → Fin m,
      IsProperUnitColoring c ∧ IsEverywhereDenseColoring c ∧ ∀ x : E, x ∈ B (c x) := by
  classical
  by_cases hE : IsEmpty E
  · refine ⟨isEmptyElim, fun x ↦ isEmptyElim x, fun i x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨x₀⟩ := hE
  have hx₀ : x₀ ∈ ⋃ i : Fin m, B i := hcov ▸ Set.mem_univ x₀
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp hx₀
  have hm : 0 < m := i₀.pos
  have : NeZero m := ⟨hm.ne'⟩
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨b, hb_count, hb_empty, hb_basis⟩ := TopologicalSpace.exists_countable_basis E
  rcases b.eq_empty_or_nonempty with hb_eq | hb_ne
  · exfalso
    have huniv : IsOpen (Set.univ : Set E) := isOpen_univ
    obtain ⟨t, ht, _, _⟩ := hb_basis.exists_subset_of_mem_open (Set.mem_univ x₀) huniv
    rw [hb_eq] at ht
    exact ht
  obtain ⟨W, hW_eq⟩ := hb_count.exists_eq_range hb_ne
  have hW_mem : ∀ k : ℕ, W k ∈ b := fun k ↦ hW_eq ▸ Set.mem_range_self k
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦ hb_basis.isOpen (hW_mem k)
  have hW_nonempty : ∀ k : ℕ, (W k).Nonempty := fun k ↦
    Set.ne_empty_iff_nonempty.mp fun he ↦ hb_empty (he ▸ hW_mem k)
  let decodePair : ℕ → ℕ × Fin m := fun N ↦ (N.unpair.1, Fin.ofNat m N.unpair.2)
  have hdecode_surj : Function.Surjective decodePair := by
    rintro ⟨k, i⟩
    refine ⟨Nat.pair k i.val, ?_⟩
    simp [decodePair, Nat.unpair_pair, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  let S : ℕ → Set E := fun N ↦ W (decodePair N).1 ∩ B (decodePair N).2
  have hS_inf : ∀ N : ℕ, (S N).Infinite := fun N ↦
    inter_infinite_of_isOpen_of_dense hinf (hW_open _) (hW_nonempty _) (hdense _)
  let p : ℕ → E := fun N ↦ (buildDisjointPrefix S hS_inf (N + 1)).val ⟨N, Nat.lt_succ_self N⟩
  have hp_mem : ∀ N : ℕ, p N ∈ S N := fun N ↦
    (buildDisjointPrefix S hS_inf (N + 1)).property.2 ⟨N, Nat.lt_succ_self N⟩
  have hp_inj : Function.Injective p := by
    intro N₁ N₂ heq
    wlog hle : N₁ ≤ N₂ generalizing N₁ N₂
    · exact (this heq.symm (le_of_not_ge hle)).symm
    let pre := buildDisjointPrefix S hS_inf (N₂ + 1)
    have h1 : pre.val ⟨N₁, Nat.lt_succ_of_le hle⟩ = p N₁ :=
      buildDisjointPrefix_le S hS_inf (Nat.succ_le_succ hle) N₁ (Nat.lt_succ_self N₁)
    have h2 : pre.val ⟨N₂, Nat.lt_succ_self N₂⟩ = p N₂ := rfl
    have hinj := pre.property.1 (h1.trans (heq.trans h2.symm))
    exact congrArg Fin.val hinj
  let fallback : E → Fin m := fun x ↦ (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)).choose
  have hfallback : ∀ x : E, x ∈ B (fallback x) := fun x ↦
    (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)).choose_spec
  let c : E → Fin m := fun x ↦
    if hx : ∃ N : ℕ, p N = x then (decodePair hx.choose).2 else fallback x
  have hc_p : ∀ N : ℕ, c (p N) = (decodePair N).2 := by
    intro N
    have hex : ∃ M : ℕ, p M = p N := ⟨N, rfl⟩
    have hM : hex.choose = N := hp_inj hex.choose_spec
    change (if hx : ∃ M : ℕ, p M = p N then (decodePair hx.choose).2 else fallback (p N)) = _
    rw [dite_eq_left hex, hM]
  have hc_mem : ∀ x : E, x ∈ B (c x) := by
    intro x
    by_cases hx : ∃ N : ℕ, p N = x
    · have hN := hx.choose_spec
      rw [← hN, hc_p]
      exact (hp_mem hx.choose).2
    · change x ∈ B (if h : ∃ N : ℕ, p N = x then (decodePair h.choose).2 else fallback x)
      rw [dite_eq_right hx]
      exact hfallback x
  refine ⟨c, ?_, ?_, hc_mem⟩
  · intro x y hd heq
    exact hfree (c x) (hc_mem x) (heq ▸ hc_mem y) hd
  · intro i
    refine dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_
    obtain ⟨t, ht_b, _, ht_sub⟩ := hb_basis.exists_subset_of_mem_open hxU hUo
    have ht_range : t ∈ Set.range W := hW_eq ▸ ht_b
    obtain ⟨k, rfl⟩ := ht_range
    obtain ⟨N, hN⟩ := hdecode_surj (k, i)
    refine ⟨p N, ht_sub ?_, ?_⟩
    · have hpW := (hp_mem N).1
      rwa [congrArg Prod.fst hN] at hpW
    · exact (hc_p N).trans (congrArg Prod.snd hN)

/-- Corollary of `exists_proper_everywhereDense_coloring_of_dense_cover`: a cover of a separable
open-infinite metric space `E` by `m` dense unit-distance-free sets implies
`denseUnitChromaticNumber E ≤ m`. -/
theorem denseUnitChromaticNumber_le_of_dense_cover
    [TopologicalSpace.SeparableSpace E]
    (hinf : ∀ U : Set E, IsOpen U → U.Nonempty → U.Infinite)
    {m : ℕ} (B : Fin m → Set E) (hcov : ⋃ i : Fin m, B i = Set.univ)
    (hdense : ∀ i : Fin m, Dense (B i))
    (hfree : ∀ i : Fin m, ∀ ⦃x y : E⦄, x ∈ B i → y ∈ B i → Dist.dist x y ≠ 1) :
    denseUnitChromaticNumber E ≤ m := by
  obtain ⟨c, hp, hd, _⟩ :=
    exists_proper_everywhereDense_coloring_of_dense_cover hinf B hcov hdense hfree
  exact denseUnitChromaticNumber_le_of_coloring hp hd

end CoverToPartition

/-! ### Constructive everywhere-dense `2`-coloring of `ℝ` -/

section RealDenseColoring

/-- Constructive everywhere-dense proper `2`-coloring of `ℝ`, twisting floor parity across
rational and irrational numbers. -/
noncomputable def realDenseTwoColoring (x : ℝ) : Fin 2 :=
  @ite _ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _)
    (@ite _ (Even ⌊x⌋) (Classical.propDecidable _) 0 1)
    (@ite _ (Even ⌊x⌋) (Classical.propDecidable _) 1 0)

/-- Definitional expansion of `SimpleGraph.realDenseTwoColoring`. -/
theorem realDenseTwoColoring_def (x : ℝ) :
    realDenseTwoColoring x =
      @ite _ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _)
        (@ite _ (Even ⌊x⌋) (Classical.propDecidable _) 0 1)
        (@ite _ (Even ⌊x⌋) (Classical.propDecidable _) 1 0) := rfl

private theorem exists_rat_iff_add_one {x : ℝ} :
    (∃ q : ℚ, (q : ℝ) = x + 1) ↔ (∃ q : ℚ, (q : ℝ) = x) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q - 1, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q + 1, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

/-- `SimpleGraph.realDenseTwoColoring` is a proper unit-distance coloring of `ℝ`. -/
theorem isProperUnitColoring_realDenseTwoColoring :
    IsProperUnitColoring realDenseTwoColoring := by
  classical
  have hshift : ∀ z : ℝ, realDenseTwoColoring (z + 1) ≠ realDenseTwoColoring z := by
    intro z
    simp only [realDenseTwoColoring_def, exists_rat_iff_add_one, Int.floor_add_one,
      Int.even_add_one]
    by_cases hq : ∃ q : ℚ, (q : ℝ) = z <;> by_cases he : Even ⌊z⌋ <;> simp [hq, he]
  intro x y hd
  rw [Real.dist_eq, abs_eq (by positivity)] at hd
  rcases hd with hsub | hsub
  · have hx : x = y + 1 := by linarith
    rw [hx]
    exact hshift y
  · have hy : y = x + 1 := by linarith
    rw [hy]
    exact (hshift x).symm

/-- `SimpleGraph.realDenseTwoColoring` is an everywhere-dense coloring of `ℝ`. -/
theorem isEverywhereDenseColoring_realDenseTwoColoring :
    IsEverywhereDenseColoring realDenseTwoColoring := by
  classical
  intro i
  refine dense_iff_inter_open.mpr fun U hUo ⟨x₀, hx₀⟩ ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  let u : ℝ := x₀
  let v : ℝ := min (x₀ + δ) ((⌊x₀⌋ : ℝ) + 1)
  have huv : u < v := lt_min (by linarith) (Int.lt_floor_add_one x₀)
  have hsubU : Set.Ioo u v ⊆ U := by
    intro y hy
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hy1 : x₀ < y := hy.1
    have hy2 : y < x₀ + δ := lt_of_lt_of_le hy.2 (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  have hfloor : ∀ y ∈ Set.Ioo u v, ⌊y⌋ = ⌊x₀⌋ := by
    intro y hy
    refine Int.floor_eq_iff.mpr ⟨le_trans (Int.floor_le x₀) hy.1.le, ?_⟩
    exact lt_of_lt_of_le hy.2 (min_le_right _ _)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn huv
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hq₁_hi
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have hsqrt_lt_one : Real.sqrt 2 / 2 < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let z : ℝ := (q₁ : ℝ) + ((q₂ : ℝ) - (q₁ : ℝ)) * (Real.sqrt 2 / 2)
  have hq_diff_pos : 0 < (q₂ : ℝ) - (q₁ : ℝ) := sub_pos.mpr hq₂_lo
  have hz_mem : z ∈ Set.Ioo u v := by
    refine ⟨?_, ?_⟩
    · have hpos : 0 < ((q₂ : ℝ) - (q₁ : ℝ)) * (Real.sqrt 2 / 2) := mul_pos hq_diff_pos hsqrt_pos
      dsimp only [z]
      linarith
    · have hlt : ((q₂ : ℝ) - (q₁ : ℝ)) * (Real.sqrt 2 / 2) < (q₂ : ℝ) - (q₁ : ℝ) :=
        mul_lt_of_lt_one_right hq_diff_pos hsqrt_lt_one
      dsimp only [z]
      linarith
  have hq₁_mem : (q₁ : ℝ) ∈ Set.Ioo u v := ⟨hq₁_lo, lt_trans hq₂_lo hq₂_hi⟩
  have hz_irrat : ¬ ∃ q : ℚ, (q : ℝ) = z := by
    rintro ⟨q, hq⟩
    have hrat : (((2 : ℚ) * (q - q₁) / (q₂ - q₁) : ℚ) : ℝ) = Real.sqrt 2 := by
      have hneR : (q₂ : ℝ) - (q₁ : ℝ) ≠ 0 := hq_diff_pos.ne'
      push_cast
      have hlin : (q : ℝ) - (q₁ : ℝ) = ((q₂ : ℝ) - (q₁ : ℝ)) * (Real.sqrt 2 / 2) := by
        dsimp only [z] at hq
        linarith
      rw [hlin]
      field_simp [hneR]
    exact irrational_sqrt_two ⟨2 * (q - q₁) / (q₂ - q₁), hrat⟩
  have hq₁_rat : ∃ q : ℚ, (q : ℝ) = (q₁ : ℝ) := ⟨q₁, rfl⟩
  have hcol_q₁ : realDenseTwoColoring (q₁ : ℝ) =
      @ite _ (Even ⌊x₀⌋) (Classical.propDecidable _) 0 1 := by
    rw [realDenseTwoColoring_def, hfloor (q₁ : ℝ) hq₁_mem]
    exact ite_eq_left hq₁_rat
  have hcol_z : realDenseTwoColoring z =
      @ite _ (Even ⌊x₀⌋) (Classical.propDecidable _) 1 0 := by
    rw [realDenseTwoColoring_def, hfloor z hz_mem]
    exact ite_eq_right hz_irrat
  fin_cases i
  · by_cases he : Even ⌊x₀⌋
    · exact ⟨(q₁ : ℝ), hsubU hq₁_mem, by simp [hcol_q₁, he]⟩
    · exact ⟨z, hsubU hz_mem, by simp [hcol_z, he]⟩
  · by_cases he : Even ⌊x₀⌋
    · exact ⟨z, hsubU hz_mem, by simp [hcol_z, he]⟩
    · exact ⟨(q₁ : ℝ), hsubU hq₁_mem, by simp [hcol_q₁, he]⟩

/-- Exact everywhere-dense unit-distance chromatic number of the real line:
`denseUnitChromaticNumber ℝ = 2`. -/
theorem denseUnitChromaticNumber_real : denseUnitChromaticNumber ℝ = 2 := by
  apply le_antisymm
  · exact denseUnitChromaticNumber_le_of_coloring isProperUnitColoring_realDenseTwoColoring
      isEverywhereDenseColoring_realDenseTwoColoring
  · rw [← chromaticNumber_unitDistGraph_real]
    exact chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber ℝ

end RealDenseColoring

/-! ### Space of Minkowski norms on `ℝ^n` and typical-norm conjecture -/

section MinkowskiNorms

/-- A Minkowski norm (vector-space norm) on `ℝ^n` (`Fin n → ℝ`), bundled as an `ℝ`-seminorm that
separates zero. -/
structure MinkowskiNorm (n : ℕ) where
  /-- Underlying `ℝ`-seminorm on `Fin n → ℝ`. -/
  toSeminorm : Seminorm ℝ (Fin n → ℝ)
  /-- Vanishing of the Minkowski norm implies vanishing of the vector. -/
  eq_zero_of_map_eq_zero' : ∀ {x : Fin n → ℝ}, toSeminorm x = 0 → x = 0

namespace MinkowskiNorm

variable {n : ℕ}

/-- Function coercion evaluating a `MinkowskiNorm n` on vectors in `Fin n → ℝ`. -/
instance instFunLike : FunLike (MinkowskiNorm n) (Fin n → ℝ) ℝ where
  coe N := N.toSeminorm
  coe_injective N₁ N₂ h := by
    cases N₁
    cases N₂
    congr
    exact DFunLike.coe_injective h

/-- `MinkowskiNorm n` satisfies `SeminormClass` over `ℝ` on `Fin n → ℝ`. -/
instance instSeminormClass : SeminormClass (MinkowskiNorm n) ℝ (Fin n → ℝ) where
  map_zero N := map_zero N.toSeminorm
  map_add_le_add N := map_add_le_add N.toSeminorm
  map_neg_eq_map N := map_neg_eq_map N.toSeminorm
  map_smul_eq_mul N := map_smul_eq_mul N.toSeminorm

/-- `MinkowskiNorm n` satisfies `AddGroupNormClass` on `Fin n → ℝ`. -/
instance instAddGroupNormClass : AddGroupNormClass (MinkowskiNorm n) (Fin n → ℝ) ℝ where
  eq_zero_of_map_eq_zero N := N.eq_zero_of_map_eq_zero'

/-- Two Minkowski norms on `Fin n → ℝ` are equal iff they agree on every vector. -/
@[ext]
theorem ext {N₁ N₂ : MinkowskiNorm n} (h : ∀ x : Fin n → ℝ, N₁ x = N₂ x) : N₁ = N₂ :=
  DFunLike.ext N₁ N₂ h

/-- Coercing `N.toSeminorm` to a function coincides with coercing `N`. -/
@[simp, grind =]
theorem coe_toSeminorm (N : MinkowskiNorm n) : ⇑N.toSeminorm = ⇑N := rfl

/-- Evaluating `N` at `0` gives `0`. -/
@[simp, grind =]
theorem apply_zero (N : MinkowskiNorm n) : N 0 = 0 := map_zero N

/-- Evenness of a Minkowski norm under negation. -/
theorem map_neg_eq_map' (N : MinkowskiNorm n) (x : Fin n → ℝ) : N (-x) = N x :=
  map_neg_eq_map N x

/-- Absolute homogeneity of a Minkowski norm under real scalar multiplication. -/
theorem norm_smul (N : MinkowskiNorm n) (r : ℝ) (x : Fin n → ℝ) : N (r • x) = ‖r‖ * N x :=
  map_smul_eq_mul N r x

/-- Triangle inequality for a Minkowski norm. -/
theorem add_le (N : MinkowskiNorm n) (x y : Fin n → ℝ) : N (x + y) ≤ N x + N y :=
  map_add_le_add N x y

/-- Strict positivity of a Minkowski norm away from `0`. -/
theorem pos_of_ne_zero (N : MinkowskiNorm n) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < N x :=
  map_pos_of_ne_zero N hx

private theorem apply_sum_le (N : MinkowskiNorm n) {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → ℝ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) :=
  s.le_sum_of_subadditive N (apply_zero N).le (add_le N) f

/-- Every Minkowski norm on `Fin n → ℝ` is continuous with respect to the standard topology. -/
theorem continuous (N : MinkowskiNorm n) : Continuous N := by
  let M : ℝ := ∑ i : Fin n, N (Pi.single i 1)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
  have hbound : ∀ x : Fin n → ℝ, N x ≤ M * ‖x‖ := by
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc N x = N (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) := congrArg N hx
      _ ≤ ∑ i : Fin n, N (x i • Pi.single i (1 : ℝ)) := apply_sum_le N _ _
      _ = ∑ i : Fin n, ‖x i‖ * N (Pi.single i (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact norm_smul N (x i) _
      _ ≤ ∑ i : Fin n, ‖x‖ * N (Pi.single i (1 : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg N _)
      _ = M * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff : |N y - N x| ≤ N (y - x) := abs_sub_map_le_sub N y x
  have hlt : ‖y - x‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hy
  calc |N y - N x| ≤ N (y - x) := hdiff
    _ ≤ M * ‖y - x‖ := hbound (y - x)
    _ ≤ (M + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem bddAbove_abs_sub_closedBall (N₁ N₂ : MinkowskiNorm n) :
    BddAbove ((fun x : Fin n → ℝ ↦ |N₁ x - N₂ x|) '' Metric.closedBall 0 1) :=
  (isCompact_closedBall (0 : Fin n → ℝ) 1).image
    ((N₁.continuous.sub N₂.continuous).abs) |>.bddAbove

/-- Uniform supremum distance on `MinkowskiNorm n` over the closed `ℓ_∞` unit ball
`Metric.closedBall (0 : Fin n → ℝ) 1`. -/
noncomputable instance instDist : Dist (MinkowskiNorm n) where
  dist N₁ N₂ := sSup ((fun x : Fin n → ℝ ↦ |N₁ x - N₂ x|) '' Metric.closedBall 0 1)

/-- Explicit formula for the metric distance on `MinkowskiNorm n`. -/
theorem dist_eq (N₁ N₂ : MinkowskiNorm n) :
    Dist.dist N₁ N₂ = sSup ((fun x : Fin n → ℝ ↦ |N₁ x - N₂ x|) '' Metric.closedBall 0 1) := rfl

/-- Pointwise bound `|N₁ x - N₂ x| ≤ dist N₁ N₂` on the closed unit ball `‖x‖ ≤ 1`. -/
theorem abs_sub_le_dist_of_mem_closedBall (N₁ N₂ : MinkowskiNorm n) {x : Fin n → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1) :
    |N₁ x - N₂ x| ≤ Dist.dist N₁ N₂ :=
  le_csSup (bddAbove_abs_sub_closedBall N₁ N₂) ⟨x, hx, rfl⟩

/-- Canonical `MetricSpace` structure on `MinkowskiNorm n` given by uniform convergence on the
closed unit ball of `Fin n → ℝ`. -/
noncomputable instance instMetricSpace : MetricSpace (MinkowskiNorm n) where
  dist_self N := by
    rw [dist_eq]
    have himg : ((fun x : Fin n → ℝ ↦ |N x - N x|) '' Metric.closedBall 0 1) = {0} := by
      ext r
      simp only [sub_self, abs_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm,
        fun hr ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, hr.symm⟩⟩
    rw [himg, csSup_singleton]
  dist_comm N₁ N₂ := by
    simp only [dist_eq, abs_sub_comm]
  dist_triangle N₁ N₂ N₃ := by
    rw [dist_eq]
    refine csSup_le ⟨|N₁ 0 - N₃ 0|, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    calc |N₁ x - N₃ x| ≤ |N₁ x - N₂ x| + |N₂ x - N₃ x| := abs_sub_le (N₁ x) (N₂ x) (N₃ x)
      _ ≤ Dist.dist N₁ N₂ + Dist.dist N₂ N₃ :=
        add_le_add (abs_sub_le_dist_of_mem_closedBall N₁ N₂ hx)
          (abs_sub_le_dist_of_mem_closedBall N₂ N₃ hx)
  eq_of_dist_eq_zero {N₁ N₂} hd := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : Fin n → ℝ := ‖x‖⁻¹ • x
      have hy : y ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, _root_.norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      have hle : |N₁ y - N₂ y| ≤ 0 := hd ▸ abs_sub_le_dist_of_mem_closedBall N₁ N₂ hy
      have hy_eq : N₁ y = N₂ y := sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      have hx_eq : x = ‖x‖ • y := by
        ext i
        simp [y, mul_inv_cancel_left₀ hpos.ne']
      calc N₁ x = N₁ (‖x‖ • y) := congrArg N₁ hx_eq
        _ = ‖‖x‖‖ * N₁ y := norm_smul N₁ ‖x‖ y
        _ = ‖‖x‖‖ * N₂ y := by rw [hy_eq]
        _ = N₂ (‖x‖ • y) := (norm_smul N₂ ‖x‖ y).symm
        _ = N₂ x := congrArg N₂ hx_eq.symm

end MinkowskiNorm

/-- The vector space `ℝ^n` (`Fin n → ℝ`) equipped with a specified Minkowski norm
`N : MinkowskiNorm n`. -/
@[ext]
structure MinkowskiSpace {n : ℕ} (N : MinkowskiNorm n) where
  /-- Underlying coordinate vector in `Fin n → ℝ`. -/
  toVec : Fin n → ℝ

namespace MinkowskiSpace

variable {n : ℕ} {N : MinkowskiNorm n}

/-- Additive commutative group structure on `MinkowskiSpace N`. -/
instance instAddCommGroup : AddCommGroup (MinkowskiSpace N) where
  zero := ⟨0⟩
  add x y := ⟨x.toVec + y.toVec⟩
  neg x := ⟨-x.toVec⟩
  sub x y := ⟨x.toVec - y.toVec⟩
  nsmul k x := ⟨k • x.toVec⟩
  zsmul z x := ⟨z • x.toVec⟩
  add_assoc x y z := MinkowskiSpace.ext (add_assoc x.toVec y.toVec z.toVec)
  zero_add x := MinkowskiSpace.ext (zero_add x.toVec)
  add_zero x := MinkowskiSpace.ext (add_zero x.toVec)
  nsmul_zero x := MinkowskiSpace.ext (zero_nsmul x.toVec)
  nsmul_succ k x := MinkowskiSpace.ext (succ_nsmul x.toVec k)
  zsmul_zero' x := MinkowskiSpace.ext (zero_zsmul x.toVec)
  zsmul_succ' k x := MinkowskiSpace.ext (SubNegMonoid.zsmul_succ' k x.toVec)
  zsmul_neg' k x := MinkowskiSpace.ext (SubNegMonoid.zsmul_neg' k x.toVec)
  sub_eq_add_neg x y := MinkowskiSpace.ext (sub_eq_add_neg x.toVec y.toVec)
  neg_add_cancel x := MinkowskiSpace.ext (neg_add_cancel x.toVec)
  add_comm x y := MinkowskiSpace.ext (add_comm x.toVec y.toVec)

/-- Real module structure on `MinkowskiSpace N`. -/
instance instModule : Module ℝ (MinkowskiSpace N) where
  smul r x := ⟨r • x.toVec⟩
  one_smul x := MinkowskiSpace.ext (one_smul ℝ x.toVec)
  mul_smul r s x := MinkowskiSpace.ext (mul_smul r s x.toVec)
  smul_zero r := MinkowskiSpace.ext (smul_zero r)
  smul_add r x y := MinkowskiSpace.ext (smul_add r x.toVec y.toVec)
  add_smul r s x := MinkowskiSpace.ext (add_smul r s x.toVec)
  zero_smul x := MinkowskiSpace.ext (zero_smul ℝ x.toVec)

@[simp, grind =] theorem toVec_zero : (0 : MinkowskiSpace N).toVec = 0 := rfl

@[simp, grind =] theorem toVec_add (x y : MinkowskiSpace N) :
    (x + y).toVec = x.toVec + y.toVec := rfl

@[simp, grind =] theorem toVec_neg (x : MinkowskiSpace N) : (-x).toVec = -x.toVec := rfl

@[simp, grind =] theorem toVec_sub (x y : MinkowskiSpace N) :
    (x - y).toVec = x.toVec - y.toVec := rfl

@[simp, grind =] theorem toVec_smul (r : ℝ) (x : MinkowskiSpace N) :
    (r • x).toVec = r • x.toVec := rfl

/-- Norm on `MinkowskiSpace N` given by `‖x‖ = N x.toVec`. -/
instance instNorm : Norm (MinkowskiSpace N) := ⟨fun x ↦ N x.toVec⟩

@[simp, grind =]
theorem norm_def (x : MinkowskiSpace N) : ‖x‖ = N x.toVec := rfl

/-- Normed additive commutative group structure on `MinkowskiSpace N` with
`Dist.dist x y = N (x.toVec - y.toVec)`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (MinkowskiSpace N) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ apply_nonneg N x.toVec
      norm_eq_zero_iff := fun x ↦
        ⟨fun h ↦ MinkowskiSpace.ext (N.eq_zero_of_map_eq_zero' h),
          fun h ↦ by simp [h]⟩
      norm_smul := fun r x ↦ N.norm_smul r x.toVec
      norm_triangle := fun x y ↦ N.add_le x.toVec y.toVec }

@[simp, grind =]
theorem dist_def (x y : MinkowskiSpace N) : Dist.dist x y = N (x.toVec - y.toVec) :=
  dist_eq_norm x y

/-- Real normed vector space structure on `MinkowskiSpace N`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (MinkowskiSpace N) where
  norm_smul_le r x := (N.norm_smul r x.toVec).le

/-- Subsingleton instance on `MinkowskiSpace N` when `Fin n → ℝ` is a subsingleton (`n = 0`). -/
instance instSubsingleton [Subsingleton (Fin n → ℝ)] : Subsingleton (MinkowskiSpace N) :=
  ⟨fun x y ↦ MinkowskiSpace.ext (Subsingleton.elim x.toVec y.toVec)⟩

end MinkowskiSpace

/-- The canonical `ℓ_∞` (supremum) Minkowski norm `x ↦ ‖x‖` on `Fin n → ℝ`. -/
noncomputable def supMinkowskiNorm (n : ℕ) : MinkowskiNorm n where
  toSeminorm := normSeminorm ℝ (Fin n → ℝ)
  eq_zero_of_map_eq_zero' h := norm_eq_zero.mp h

/-- Evaluating `supMinkowskiNorm n` on `x : Fin n → ℝ` returns the `ℓ_∞` norm `‖x‖`. -/
@[simp, grind =]
theorem supMinkowskiNorm_apply (n : ℕ) (x : Fin n → ℝ) : supMinkowskiNorm n x = ‖x‖ := rfl

/-- Canonical isometric equivalence `MinkowskiSpace (supMinkowskiNorm n) ≃ᵢ (Fin n → ℝ)`. -/
noncomputable def supMinkowskiSpaceIsometryEquiv (n : ℕ) :
    MinkowskiSpace (supMinkowskiNorm n) ≃ᵢ (Fin n → ℝ) where
  toFun := MinkowskiSpace.toVec
  invFun := MinkowskiSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    simp [edist_dist, dist_eq_norm]

@[simp, grind =]
theorem supMinkowskiSpaceIsometryEquiv_apply (n : ℕ) (x : MinkowskiSpace (supMinkowskiNorm n)) :
    supMinkowskiSpaceIsometryEquiv n x = x.toVec := rfl

@[simp, grind =]
theorem supMinkowskiSpaceIsometryEquiv_symm_apply (n : ℕ) (v : Fin n → ℝ) :
    (supMinkowskiSpaceIsometryEquiv n).symm v = ⟨v⟩ := rfl

/-- **Typical Minkowski Norm Chromatic Conjecture in dimension `n`**
(Didin and Voronov, *The chromatic number of Euclidean space with dense color classes*, 2026;
extending Alon, Bucić, and Sauermann, *Unit and distinct distances in typical norms*, Geom. Funct.
Anal., 2025): for a residual (comeagre) set of Minkowski norms `N : MinkowskiNorm n` on `ℝ^n`, both
the everywhere-dense unit-distance chromatic number `denseUnitChromaticNumber (MinkowskiSpace N)`
and the ordinary unit-distance chromatic number `(unitDistGraph (MinkowskiSpace N)).chromaticNumber`
equal `2 ^ n`. -/
def TypicalNormDenseChromaticConjectureAt (n : ℕ) : Prop :=
  ∀ᶠ N : MinkowskiNorm n in residual (MinkowskiNorm n),
    denseUnitChromaticNumber (MinkowskiSpace N) = (2 : ℕ∞) ^ n ∧
      (unitDistGraph (MinkowskiSpace N)).chromaticNumber = (2 : ℕ∞) ^ n

/-- Definitional expansion of `SimpleGraph.TypicalNormDenseChromaticConjectureAt`. -/
theorem typicalNormDenseChromaticConjectureAt_def (n : ℕ) :
    TypicalNormDenseChromaticConjectureAt n =
      (∀ᶠ N : MinkowskiNorm n in residual (MinkowskiNorm n),
        denseUnitChromaticNumber (MinkowskiSpace N) = (2 : ℕ∞) ^ n ∧
          (unitDistGraph (MinkowskiSpace N)).chromaticNumber = (2 : ℕ∞) ^ n) := rfl

/-- Unfolding equivalence for `SimpleGraph.TypicalNormDenseChromaticConjectureAt`. -/
@[simp, grind =]
theorem typicalNormDenseChromaticConjectureAt_iff {n : ℕ} :
    TypicalNormDenseChromaticConjectureAt n ↔
      ∀ᶠ N : MinkowskiNorm n in residual (MinkowskiNorm n),
        denseUnitChromaticNumber (MinkowskiSpace N) = (2 : ℕ∞) ^ n ∧
          (unitDistGraph (MinkowskiSpace N)).chromaticNumber = (2 : ℕ∞) ^ n := Iff.rfl

/-- **Typical Minkowski Norm Chromatic Conjecture across all dimensions**
(Didin and Voronov, *The chromatic number of Euclidean space with dense color classes*, 2026):
`TypicalNormDenseChromaticConjectureAt n` holds for every dimension `n : ℕ`. -/
def TypicalNormDenseChromaticConjecture : Prop :=
  ∀ n : ℕ, TypicalNormDenseChromaticConjectureAt n

/-- Definitional expansion of `SimpleGraph.TypicalNormDenseChromaticConjecture`. -/
theorem typicalNormDenseChromaticConjecture_def :
    TypicalNormDenseChromaticConjecture = ∀ n : ℕ, TypicalNormDenseChromaticConjectureAt n := rfl

/-- Unfolding equivalence for `SimpleGraph.TypicalNormDenseChromaticConjecture`. -/
@[simp, grind =]
theorem typicalNormDenseChromaticConjecture_iff :
    TypicalNormDenseChromaticConjecture ↔ ∀ n : ℕ, TypicalNormDenseChromaticConjectureAt n :=
  Iff.rfl

/-- Specialize `TypicalNormDenseChromaticConjecture` to dimension `n`. -/
theorem TypicalNormDenseChromaticConjecture.typicalNormDenseChromaticConjectureAt
    (h : TypicalNormDenseChromaticConjecture) (n : ℕ) :
    TypicalNormDenseChromaticConjectureAt n := h n

/-- Unconditional dimension-`0` base case of `TypicalNormDenseChromaticConjectureAt`: for every
`N : MinkowskiNorm 0`, `MinkowskiSpace N` is a nonempty subsingleton metric space, so both
`denseUnitChromaticNumber (MinkowskiSpace N)` and
`(unitDistGraph (MinkowskiSpace N)).chromaticNumber` equal `1 = 2 ^ 0`. -/
theorem typicalNormDenseChromaticConjectureAt_zero : TypicalNormDenseChromaticConjectureAt 0 := by
  rw [typicalNormDenseChromaticConjectureAt_iff]
  refine Filter.Eventually.of_forall fun N ↦ ?_
  have hd : denseUnitChromaticNumber (MinkowskiSpace N) = 1 :=
    denseUnitChromaticNumber_of_subsingleton (MinkowskiSpace N)
  have hle : (unitDistGraph (MinkowskiSpace N)).chromaticNumber ≤ 1 :=
    (chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber (MinkowskiSpace N)).trans hd.le
  have hge : ((1 : ℕ) : ℕ∞) ≤ (unitDistGraph (MinkowskiSpace N)).chromaticNumber :=
    le_chromaticNumber_iff_colorable.mpr fun m ⟨C⟩ ↦ Nat.succ_le_of_lt (C 0).pos
  have hc : (unitDistGraph (MinkowskiSpace N)).chromaticNumber = 1 :=
    le_antisymm hle (by simpa using hge)
  simp [hd, hc]

/-- Canonical isometric equivalence `MinkowskiSpace N ≃ᵢ ℝ` for any one-dimensional Minkowski norm
`N : MinkowskiNorm 1`, given by `x ↦ x.toVec 0 * N 1`. -/
noncomputable def minkowskiSpaceOneIsometryEquiv (N : MinkowskiNorm 1) :
    MinkowskiSpace N ≃ᵢ ℝ where
  toFun x := x.toVec 0 * N 1
  invFun r := ⟨fun _ ↦ r / N 1⟩
  left_inv x := by
    have h1_ne : (1 : Fin 1 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hN1 : N 1 ≠ 0 := (N.pos_of_ne_zero h1_ne).ne'
    ext i
    fin_cases i
    exact mul_div_cancel_right₀ (x.toVec 0) hN1
  right_inv r := by
    have h1_ne : (1 : Fin 1 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hN1 : N 1 ≠ 0 := (N.pos_of_ne_zero h1_ne).ne'
    exact div_mul_cancel₀ r hN1
  isometry_toFun x y := by
    simp only [edist_dist, MinkowskiSpace.dist_def, Real.dist_eq]
    congr 1
    have hvec : x.toVec - y.toVec = (x.toVec 0 - y.toVec 0) • (1 : Fin 1 → ℝ) := by
      ext i
      fin_cases i
      simp
    rw [hvec, N.norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_nonneg (apply_nonneg N 1)]

/-- Unconditional dimension-`1` base case of `TypicalNormDenseChromaticConjectureAt`: every
`N : MinkowskiNorm 1` makes `MinkowskiSpace N` isometric to `ℝ`, so both chromatic numbers equal
`2 = 2 ^ 1`. -/
theorem typicalNormDenseChromaticConjectureAt_one : TypicalNormDenseChromaticConjectureAt 1 := by
  rw [typicalNormDenseChromaticConjectureAt_iff]
  refine Filter.Eventually.of_forall fun N ↦ ?_
  let e := minkowskiSpaceOneIsometryEquiv N
  have hd : denseUnitChromaticNumber (MinkowskiSpace N) = 2 :=
    (e.denseUnitChromaticNumber_eq).trans denseUnitChromaticNumber_real
  let hiso : unitDistGraph (MinkowskiSpace N) ≃g unitDistGraph ℝ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        simp [e.dist_eq] }
  have hc : (unitDistGraph (MinkowskiSpace N)).chromaticNumber = 2 :=
    (chromaticNumber_congr hiso).trans chromaticNumber_unitDistGraph_real
  simp [hd, hc]

end MinkowskiNorms

end SimpleGraph
