module

public import PaperLib.Order.BooleanAlgebra.SigmaComplete
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Topology.Compactification.Realcompact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ExtremallyDisconnected

/-!
# Basically Disconnected Spaces, Stone $\sigma$-Completeness, and Dedekind $\sigma$-Completeness

This module develops basically disconnected topological spaces
(`TopologicalSpace.IsBasicallyDisconnected`), their separation properties, their Stone duality with
$\sigma$-complete Boolean algebras, clopen gluing lemmas, and the Nakano Dedekind
$\sigma$-completeness theorem for $C(X, \mathbb{R})$:

1. **Basically disconnected spaces and separation hierarchy**:
   `TopologicalSpace.IsBasicallyDisconnected` (openness of closures of cozero sets),
   continuous-map characterization, clopenness of cozero closures, closure disjointness of
   disjoint cozero and open sets, implications from `ExtremallyDisconnected` and
   `TopologicalSpace.IsPSpace`, homeomorphism invariance, and zero-dimensionality and total
   separation in the completely regular / Tychonoff regimes, plus infinitude of
   `TopologicalSpace.Clopens X` for infinite $T_0$ zero-dimensional spaces.
2. **Boolean $\sigma$-completeness and Stone duality**: $\sigma$-completeness of
   `TopologicalSpace.Clopens X` on basically disconnected spaces
   (`TopologicalSpace.IsBasicallyDisconnected.isSigmaComplete_clopens`) and the converse
   Stone-spectrum theorem (`StoneSpectrum.isBasicallyDisconnected_of_isSigmaComplete`).
3. **Clopen gluing and Dedekind $\sigma$-completeness of $C(X, \mathbb{R})$**: finite and
   vanishing-at-infinity countable clopen gluing (`ContinuousMap.gluingFinset`,
   `ContinuousMap.gluingTendstoZero`), existence of least upper bounds for uniformly bounded
   sequences in $C(X, \mathbb{R})$ via upper semicontinuous regularization
   (`ContinuousMap.exists_isLUB_of_bddAbove_range`), compact-space Dedekind $\sigma$-completeness
   (`ContinuousMap.exists_isLUB_of_bddAbove_range_of_compactSpace`,
   `ContinuousMap.exists_isGLB_of_bddBelow_range_of_compactSpace`), and bounded countable clopen
   gluing (`ContinuousMap.gluing_of_isBasicallyDisconnected`).
4. **Positive and negative witnesses**: discrete spaces
   (`TopologicalSpace.isBasicallyDisconnected_of_discrete`), Stone--Čech compactifications of
   discrete spaces (`StoneCech.instExtremallyDisconnectedOfDiscrete`,
   `StoneCech.isBasicallyDisconnected_of_discrete`, `StoneCech.not_isPSpace_nat`), the one-point
   Lindelöfication (`TopologicalSpace.not_extremallyDisconnected_onePointLindelof_real`), and the
   unit interval (`TopologicalSpace.not_isBasicallyDisconnected_Icc_zero_one`).

## Main declarations

- `TopologicalSpace.IsBasicallyDisconnected`, `TopologicalSpace.isBasicallyDisconnected_iff`,
  `TopologicalSpace.isBasicallyDisconnected_iff_forall_continuousMap`,
  `TopologicalSpace.IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets`,
  `TopologicalSpace.IsBasicallyDisconnected.disjoint_closure_of_mem_cozeroSets`,
  `ExtremallyDisconnected.toIsBasicallyDisconnected`,
  `TopologicalSpace.IsPSpace.toIsBasicallyDisconnected`,
  `Homeomorph.isBasicallyDisconnected_iff`: basic disconnectedness and invariance.
- `TopologicalSpace.IsBasicallyDisconnected.zeroDimensionalSpace`,
  `TopologicalSpace.IsBasicallyDisconnected.totallySeparatedSpace`,
  `TopologicalSpace.Clopens.infinite_of_zeroDimensionalSpace`: zero-dimensionality, total
  separation, and infinitude of clopen algebras.
- `TopologicalSpace.IsBasicallyDisconnected.isSigmaComplete_clopens`,
  `StoneSpectrum.isBasicallyDisconnected_of_isSigmaComplete`,
  `StoneSpectrum.isBasicallyDisconnected_iff_isSigmaComplete`: $\sigma$-completeness of clopens and
  Stone duality.
- `ContinuousMap.gluingFinset`, `ContinuousMap.gluingFinset_empty`,
  `ContinuousMap.gluingFinset_apply_of_mem`, `ContinuousMap.gluingFinset_apply_of_notMem`,
  `ContinuousMap.gluingTendstoZero`, `ContinuousMap.gluingTendstoZero_apply_of_mem`,
  `ContinuousMap.gluingTendstoZero_apply_of_notMem`: finite and vanishing-at-infinity clopen gluing.
- `ContinuousMap.exists_isLUB_of_bddAbove_range`,
  `ContinuousMap.exists_isLUB_of_bddAbove_range_of_compactSpace`,
  `ContinuousMap.exists_isGLB_of_bddBelow_range_of_compactSpace`,
  `ContinuousMap.gluing_of_isBasicallyDisconnected`: Dedekind $\sigma$-completeness of
  $C(X, \mathbb{R})$ and bounded countable clopen gluing.
- `TopologicalSpace.isBasicallyDisconnected_of_discrete`,
  `StoneCech.instExtremallyDisconnectedOfDiscrete`, `StoneCech.isBasicallyDisconnected_of_discrete`,
  `StoneCech.not_isPSpace_nat`,
  `TopologicalSpace.not_extremallyDisconnected_onePointLindelof_real`,
  `TopologicalSpace.not_isBasicallyDisconnected_Icc_zero_one`: positive, separation, and negative
  witnesses.

## References

* Evgeny Kuznetsov, *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for
  an infinite compact Hausdorff space $T$*, arXiv:2608.08251 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Function

/-! ### 1. Basically Disconnected Spaces and Separation Properties -/

namespace TopologicalSpace

section Basic

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ is *basically disconnected* if the closure of every cozero set
$U \in \mathrm{Coz}(X)$ is open in $X$. -/
class IsBasicallyDisconnected : Prop where
  /-- The closure of every cozero subset of $X$ is open. -/
  open_closure_cozero : ∀ ⦃U : Set X⦄, U ∈ cozeroSets X → IsOpen (closure U)

variable {X}

/-- Equivalence characterization of `TopologicalSpace.IsBasicallyDisconnected`. -/
@[grind =]
theorem isBasicallyDisconnected_iff :
    IsBasicallyDisconnected X ↔ ∀ ⦃U : Set X⦄, U ∈ cozeroSets X → IsOpen (closure U) :=
  ⟨fun h ↦ h.open_closure_cozero, fun h ↦ ⟨h⟩⟩

/-- Continuous-function characterization of `TopologicalSpace.IsBasicallyDisconnected`: $X$ is
basically disconnected if and only if $\overline{\{x \in X \mid f(x) \ne 0\}}$ is open for every
$f \in C(X, \mathbb{R})$. -/
theorem isBasicallyDisconnected_iff_forall_continuousMap :
    IsBasicallyDisconnected X ↔ ∀ f : C(X, ℝ), IsOpen (closure {x : X | f x ≠ 0}) := by
  rw [isBasicallyDisconnected_iff]
  exact ⟨fun h f ↦ h (mem_cozeroSets_iff.mpr ⟨f, rfl⟩), fun h U hU ↦ by
    obtain ⟨f, rfl⟩ := mem_cozeroSets_iff.mp hU
    exact h f⟩

/-- In a basically disconnected space, the closure of every cozero set is clopen. -/
theorem IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets
    [IsBasicallyDisconnected X] {U : Set X} (hU : U ∈ cozeroSets X) :
    IsClopen (closure U) :=
  ⟨isClosed_closure, IsBasicallyDisconnected.open_closure_cozero hU⟩

/-- In a basically disconnected space, a cozero set and a disjoint open set have disjoint
closures. -/
theorem IsBasicallyDisconnected.disjoint_closure_of_mem_cozeroSets
    [IsBasicallyDisconnected X] {U V : Set X} (hU : U ∈ cozeroSets X) (hV : IsOpen V)
    (hUV : Disjoint U V) : Disjoint (closure U) (closure V) :=
  (hUV.closure_left hV).closure_right (IsBasicallyDisconnected.open_closure_cozero hU)

/-- Every $P$-space is basically disconnected, since every cozero set in a $P$-space is clopen. -/
instance (priority := 100) IsPSpace.toIsBasicallyDisconnected [IsPSpace X] :
    IsBasicallyDisconnected X where
  open_closure_cozero U hU := by
    have hcl : IsClopen U := by
      simpa using (IsPSpace.isClopen_of_mem_zeroSets (compl_mem_zeroSets_iff.mpr hU)).compl
    rw [hcl.isClosed.closure_eq]
    exact hcl.isOpen

end Basic

end TopologicalSpace

/-- Every extremally disconnected space is basically disconnected. -/
instance (priority := 100) ExtremallyDisconnected.toIsBasicallyDisconnected
    {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X] :
    TopologicalSpace.IsBasicallyDisconnected X where
  open_closure_cozero _ hU :=
    ExtremallyDisconnected.open_closure _ (TopologicalSpace.isOpen_of_mem_cozeroSets hU)

private lemma isBasicallyDisconnected_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : TopologicalSpace.IsBasicallyDisconnected X) :
    TopologicalSpace.IsBasicallyDisconnected Y where
  open_closure_cozero U hU := by
    have hpre : e ⁻¹' U ∈ TopologicalSpace.cozeroSets X :=
      TopologicalSpace.preimage_mem_cozeroSets_of_continuous e.continuous hU
    have hopen : IsOpen (e '' closure (e ⁻¹' U)) :=
      e.isOpenMap _ (hX.open_closure_cozero hpre)
    rwa [e.image_closure, Set.image_preimage_eq _ e.surjective] at hopen

/-- Homeomorphisms preserve basic disconnectedness. -/
theorem Homeomorph.isBasicallyDisconnected_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsBasicallyDisconnected X ↔ TopologicalSpace.IsBasicallyDisconnected Y :=
  ⟨isBasicallyDisconnected_of_homeomorph e, isBasicallyDisconnected_of_homeomorph e.symm⟩

namespace TopologicalSpace

section SeparationHierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every completely regular basically disconnected space is zero-dimensional. -/
theorem IsBasicallyDisconnected.zeroDimensionalSpace [CompletelyRegularSpace X]
    [IsBasicallyDisconnected X] : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_,
    fun ⟨K, ⟨hK, hxK⟩, hKt⟩ ↦ mem_of_superset (hK.isOpen.mem_nhds hxK) hKt⟩⟩
  obtain ⟨U, hUt, hUo, hxU⟩ := mem_nhds_iff.mp ht
  obtain ⟨f, hf_cont, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  let g : C(X, ℝ) :=
    ⟨fun y ↦ max (1 / 2 - (f y : ℝ)) 0,
      (continuous_const.sub (continuous_subtypeVal.comp hf_cont)).max continuous_const⟩
  let C : Set X := {y : X | g y ≠ 0}
  have hC : C ∈ cozeroSets X := mem_cozeroSets_iff.mpr ⟨g, rfl⟩
  have hxC : x ∈ C := by
    have hfx0 : (f x : ℝ) = 0 := congrArg Subtype.val hfx
    change g x ≠ 0
    simp only [g, ContinuousMap.coe_mk, hfx0, sub_zero]
    norm_num
  have hC_sub : C ⊆ {y : X | (f y : ℝ) ≤ 1 / 2} := by
    intro y hyC
    have hpos : 0 < g y := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hyC)
    change 0 < max (1 / 2 - (f y : ℝ)) 0 at hpos
    rw [lt_max_iff] at hpos
    change (f y : ℝ) ≤ 1 / 2
    rcases hpos with h | h
    · linarith
    · exact False.elim (lt_irrefl (0 : ℝ) h)
  have hcl_closed : IsClosed {y : X | (f y : ℝ) ≤ 1 / 2} :=
    isClosed_le (continuous_subtypeVal.comp hf_cont) continuous_const
  have hcl_sub : closure C ⊆ U := (closure_minimal hC_sub hcl_closed).trans fun y hy ↦ by
    by_contra hyU
    have hf1 : (f y : ℝ) = 1 := congrArg Subtype.val (hfU hyU)
    have hle : (1 : ℝ) ≤ 1 / 2 := hf1 ▸ hy
    norm_num at hle
  exact ⟨closure C, ⟨IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets hC,
    subset_closure hxC⟩, hcl_sub.trans hUt⟩

/-- Every Tychonoff ($T_{3\frac{1}{2}}$) basically disconnected space is totally separated. -/
theorem IsBasicallyDisconnected.totallySeparatedSpace [T35Space X] [IsBasicallyDisconnected X] :
    TotallySeparatedSpace X := by
  have : ZeroDimensionalSpace X := IsBasicallyDisconnected.zeroDimensionalSpace
  infer_instance

/-- Every infinite $T_0$ zero-dimensional space possesses infinitely many clopen subsets. -/
theorem Clopens.infinite_of_zeroDimensionalSpace [T0Space X] [ZeroDimensionalSpace X]
    [Infinite X] : Infinite (Clopens X) := by
  have : TotallySeparatedSpace X := inferInstance
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ : Fintype (Clopens X) := Fintype.ofFinite (Clopens X)
  let φ : X → Set (Clopens X) := fun x ↦ {C : Clopens X | x ∈ C}
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨U, hUcl, hxU, hyU⟩ := exists_isClopen_of_totally_separated hne
    have hmem := Set.ext_iff.mp hxy ⟨U, hUcl⟩
    exact hyU (hmem.mp hxU)
  have : Finite X := Finite.of_injective φ hφ_inj
  exact not_finite X

end SeparationHierarchy

end TopologicalSpace

/-! ### 2. Boolean $\sigma$-Completeness of Clopens and Stone Duality -/

section StoneSigmaDuality

open TopologicalSpace

/-- If $X$ is basically disconnected, then `TopologicalSpace.Clopens X` is $\sigma$-complete,
with countable supremum $\overline{\bigcup_n E_n}$. -/
theorem TopologicalSpace.IsBasicallyDisconnected.isSigmaComplete_clopens {X : Type*}
    [TopologicalSpace X] [IsBasicallyDisconnected X] :
    BooleanAlgebra.IsSigmaComplete (Clopens X) := by
  rw [BooleanAlgebra.isSigmaComplete_iff_forall_seq]
  intro E
  have hU_cozero : (⋃ n : ℕ, (E n : Set X)) ∈ cozeroSets X :=
    iUnion_mem_cozeroSets fun n ↦ mem_cozeroSets_of_isClopen (E n).isClopen
  let C : Clopens X :=
    ⟨closure (⋃ n : ℕ, (E n : Set X)),
      IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets hU_cozero⟩
  refine ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ (Set.subset_iUnion (fun k ↦ (E k : Set X)) n).trans
    subset_closure, fun D hD ↦ ?_⟩
  exact closure_minimal (Set.iUnion_subset fun n ↦ hD (Set.mem_range_self n)) D.isClosed

namespace StoneSpectrum

/-- If $B$ is a $\sigma$-complete Boolean algebra, then its Stone spectrum `StoneSpectrum B` is
basically disconnected. -/
theorem isBasicallyDisconnected_of_isSigmaComplete {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] :
    TopologicalSpace.IsBasicallyDisconnected (StoneSpectrum B) := by
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨h, rfl⟩ := mem_cozeroSets_iff.mp hU
  let K : ℕ → Set (StoneSpectrum B) := fun n ↦ {x | (1 : ℝ) / ((n : ℝ) + 1) ≤ |h x|}
  let O : ℕ → Set (StoneSpectrum B) := fun n ↦ {x | (1 : ℝ) / ((n : ℝ) + 2) < |h x|}
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    isClosed_le continuous_const h.continuous.abs
  have hO_open : ∀ n, IsOpen (O n) := fun n ↦
    isOpen_lt continuous_const h.continuous.abs
  have hKO : ∀ n, K n ⊆ O n := fun n x hx ↦ by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt h1 (by linarith)
    exact lt_of_lt_of_le hlt hx
  have hOU : ∀ n, O n ⊆ {x | h x ≠ 0} := fun n x hx ↦ by
    have hpos : (0 : ℝ) < |h x| := lt_trans (by positivity) hx
    exact abs_pos.mp hpos
  have hex_cov : ∀ n, ∃ b : B, K n ⊆ basicSet b ∧ basicSet b ⊆ O n := fun n ↦ by
    have hpt : ∀ x : K n, ∃ a : B, x.val ∈ basicSet a ∧ basicSet a ⊆ O n := fun x ↦ by
      obtain ⟨_, ⟨a, rfl⟩, hxa, haO⟩ :=
        isTopologicalBasis_range_basicSet.exists_subset_of_mem_open (hKO n x.property) (hO_open n)
      exact ⟨a, hxa, haO⟩
    choose a ha_mem ha_sub using hpt
    obtain ⟨t, ht⟩ := (hK_closed n).isCompact.elim_finite_subcover
      (fun x : K n ↦ basicSet (a x)) (fun x ↦ isOpen_basicSet (a x))
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ha_mem ⟨x, hx⟩⟩
    refine ⟨t.sup a, ?_, ?_⟩
    · intro x hx
      rw [basicSet_finsetSup]
      exact ht hx
    · rw [basicSet_finsetSup]
      exact Set.iUnion₂_subset fun x _ ↦ ha_sub x
  choose b hbK hbO using hex_cov
  let _ : BooleanAlgebra.IsSigmaComplete (Clopens (StoneSpectrum B)) :=
    (clopensOrderIso B).isSigmaComplete
  let E : ℕ → Clopens (StoneSpectrum B) := fun n ↦ clopensOrderIso B (b n)
  let S : Clopens (StoneSpectrum B) := BooleanAlgebra.cSup E
  have hcl_eq : closure {x : StoneSpectrum B | h x ≠ 0} = (S : Set (StoneSpectrum B)) := by
    refine Set.Subset.antisymm (closure_minimal (fun x hx ↦ ?_) S.isClosed) (fun x hx ↦ ?_)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      have hxK : x ∈ K n := hn.le
      exact (BooleanAlgebra.le_cSup E n) (hbK n hxK)
    · rw [mem_closure_iff]
      intro N hNo hxN
      obtain ⟨_, ⟨c, rfl⟩, hxc, hcN⟩ :=
        isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hxN hNo
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_empty
      have hle_compl : ∀ n : ℕ, E n ≤ (basicClopen c)ᶜ := fun n y hyE ↦ by
        have hyU : y ∈ {z : StoneSpectrum B | h z ≠ 0} := hOU n (hbO n hyE)
        exact fun hyc ↦ Set.disjoint_left.mp h_empty (hcN hyc) hyU
      have hS_le : S ≤ (basicClopen c)ᶜ := BooleanAlgebra.cSup_le hle_compl
      exact hS_le hx hxc
  rw [hcl_eq]
  exact S.isOpen

/-- Stone duality characterization: the Stone spectrum `StoneSpectrum B` of a Boolean algebra $B$
is basically disconnected if and only if $B$ is $\sigma$-complete. -/
theorem isBasicallyDisconnected_iff_isSigmaComplete {B : Type*} [BooleanAlgebra B] :
    TopologicalSpace.IsBasicallyDisconnected (StoneSpectrum B) ↔
      BooleanAlgebra.IsSigmaComplete B :=
  ⟨fun h ↦
    have : TopologicalSpace.IsBasicallyDisconnected (StoneSpectrum B) := h
    have : BooleanAlgebra.IsSigmaComplete (Clopens (StoneSpectrum B)) :=
      IsBasicallyDisconnected.isSigmaComplete_clopens
    (clopensOrderIso B).symm.isSigmaComplete,
    fun h ↦
      have : BooleanAlgebra.IsSigmaComplete B := h
      isBasicallyDisconnected_of_isSigmaComplete⟩

end StoneSpectrum

end StoneSigmaDuality

/-! ### 3. Clopen Gluing Lemmas -/

namespace ContinuousMap

section ClopenGluing

variable {X : Type*} [TopologicalSpace X]

/-- Finite clopen gluing: given a finite pairwise disjoint family of clopen sets `E i` (`i ∈ s`)
and continuous functions `φ i : C(E i, ℝ)`, returns the continuous function `C(X, ℝ)` agreeing
with `φ i` on each `E i` (`i ∈ s`) and equal to `0` outside `⋃ i ∈ s, E i`. -/
noncomputable def gluingFinset {ι : Type*} (s : Finset ι) (E : ι → TopologicalSpace.Clopens X)
    (_ : (s : Set ι).Pairwise (Disjoint on E)) (φ : ∀ i, C(E i, ℝ)) : C(X, ℝ) :=
  ∑ i ∈ s,
    ⟨fun x : X ↦ by classical exact if hx : x ∈ E i then φ i ⟨x, hx⟩ else 0, by
      classical
      refine continuous_of_cover_nhds
        (s := fun b : Bool ↦ if b then (E i : Set X) else (E i : Set X)ᶜ)
        (fun x ↦ if hx : x ∈ E i then ⟨true, (E i).isOpen.mem_nhds hx⟩
          else ⟨false, (E i).isClosed.isOpen_compl.mem_nhds hx⟩) ?_
      rintro (_ | _)
      · change ContinuousOn (fun x : X ↦ if hx : x ∈ E i then φ i ⟨x, hx⟩ else 0)
          (E i : Set X)ᶜ
        exact continuousOn_const.congr fun x hx ↦ dite_eq_right hx
      · change ContinuousOn (fun x : X ↦ if hx : x ∈ E i then φ i ⟨x, hx⟩ else 0)
          (E i : Set X)
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have h_eq : (E i : Set X).domRestrict
            (fun x : X ↦ if hx : x ∈ E i then φ i ⟨x, hx⟩ else 0) = φ i := by
          ext y
          exact dite_eq_left y.property
        simpa only [h_eq] using (φ i).continuous⟩

/-- Gluing over the empty finset yields the zero continuous map. -/
@[simp]
theorem gluingFinset_empty {ι : Type*} (E : ι → TopologicalSpace.Clopens X)
    (hE : ((∅ : Finset ι) : Set ι).Pairwise (Disjoint on E)) (φ : ∀ i, C(E i, ℝ)) :
    gluingFinset (∅ : Finset ι) E hE φ = 0 := by
  ext x
  simp [gluingFinset]

/-- Evaluation of `ContinuousMap.gluingFinset` on a member clopen set `E i` (`i ∈ s`). -/
theorem gluingFinset_apply_of_mem {ι : Type*} {s : Finset ι} {E : ι → TopologicalSpace.Clopens X}
    {hE : (s : Set ι).Pairwise (Disjoint on E)} (φ : ∀ i, C(E i, ℝ)) {i : ι} (hi : i ∈ s)
    {x : X} (hx : x ∈ E i) :
    gluingFinset s E hE φ x = φ i ⟨x, hx⟩ := by
  classical
  simp only [gluingFinset, FunLike.coe_sum, Finset.sum_apply, ContinuousMap.coe_mk]
  rw [Finset.sum_eq_single i]
  · exact dite_eq_left hx
  · intro j hj hji
    have hdisj : Disjoint (E i) (E j) := hE hi hj hji.symm
    have hnot : x ∉ E j := fun hxj ↦
      (TopologicalSpace.Clopens.coe_disjoint.mpr hdisj).notMem_of_mem_left hx hxj
    exact dite_eq_right hnot
  · intro hni
    exact False.elim (hni hi)

/-- Outside `⋃ i ∈ s, E i`, `ContinuousMap.gluingFinset` evaluates to `0`. -/
@[simp]
theorem gluingFinset_apply_of_notMem {ι : Type*} {s : Finset ι}
    {E : ι → TopologicalSpace.Clopens X} {hE : (s : Set ι).Pairwise (Disjoint on E)}
    (φ : ∀ i, C(E i, ℝ)) {x : X} (hx : ∀ i ∈ s, x ∉ E i) :
    gluingFinset s E hE φ x = 0 := by
  classical
  simp only [gluingFinset, FunLike.coe_sum, Finset.sum_apply, ContinuousMap.coe_mk]
  exact Finset.sum_eq_zero fun i hi ↦ dite_eq_right (hx i hi)

private lemma gluing_mem_unique {E : ℕ → TopologicalSpace.Clopens X}
    (hE : Pairwise (Disjoint on E)) {m n : ℕ} {x : X} (hm : x ∈ E m) (hn : x ∈ E n) :
    m = n := by
  by_contra hne
  exact (TopologicalSpace.Clopens.coe_disjoint.mpr (hE hne)).notMem_of_mem_left hm hn

/-- Countable clopen gluing: given a pairwise disjoint sequence `E : ℕ → Clopens X` and continuous
functions `φ n : C(E n, ℝ)` whose uniform norms tend to `0` as `n → ∞`, returns the continuous
function `C(X, ℝ)` equal to `φ n` on each `E n` and `0` outside `⋃ n, E n`, constructed as the
uniform limit of partial finite gluings. -/
noncomputable def gluingTendstoZero (E : ℕ → TopologicalSpace.Clopens X)
    (hE : Pairwise (Disjoint on E)) (φ : ∀ n, C(E n, ℝ))
    (hφ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E n, |φ n x| ≤ ε) : C(X, ℝ) where
  toFun x := by
    classical
    exact if hx : ∃ n, x ∈ E n then φ hx.choose ⟨x, hx.choose_spec⟩ else 0
  continuous_toFun := by
    classical
    let F : ℕ → C(X, ℝ) := fun N ↦
      gluingFinset (Finset.range N) E (hE.set_pairwise _) φ
    let g : X → ℝ := fun x ↦
      if hx : ∃ n, x ∈ E n then φ hx.choose ⟨x, hx.choose_spec⟩ else 0
    have hg_mem : ∀ {n : ℕ} {x : X} (hx : x ∈ E n), g x = φ n ⟨x, hx⟩ := by
      intro n x hx
      have hex : ∃ k, x ∈ E k := ⟨n, hx⟩
      dsimp only [g]
      rw [dite_eq_left hex]
      have hkn : hex.choose = n := gluing_mem_unique hE hex.choose_spec hx
      subst hkn
      rfl
    have hg_notMem : ∀ {x : X}, (∀ n, x ∉ E n) → g x = 0 := by
      intro x hx
      dsimp only [g]
      exact dite_eq_right (not_exists.mpr hx)
    have hunif : TendstoUniformly (fun N x ↦ F N x) g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hφ (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨N₀, fun N hN x ↦ ?_⟩
      by_cases hex : ∃ n, x ∈ E n
      · obtain ⟨n, hn⟩ := hex
        rw [hg_mem hn]
        by_cases hlt : n < N
        · have hFn : F N x = φ n ⟨x, hn⟩ :=
            gluingFinset_apply_of_mem φ (Finset.mem_range.mpr hlt) hn
          rw [hFn, dist_self]
          exact hε
        · have hge : N ≤ n := Nat.le_of_not_lt hlt
          have hnot_range : ∀ m ∈ Finset.range N, x ∉ E m := fun m hm hxm ↦
            hlt (gluing_mem_unique hE hn hxm ▸ Finset.mem_range.mp hm)
          have hF0 : F N x = 0 := gluingFinset_apply_of_notMem φ hnot_range
          rw [hF0, Real.dist_eq, sub_zero]
          exact (hN₀ n (hN.trans hge) ⟨x, hn⟩).trans_lt (half_lt_self hε)
      · push Not at hex
        rw [hg_notMem hex, gluingFinset_apply_of_notMem φ fun m _ ↦ hex m, dist_self]
        exact hε
    exact hunif.continuous (eventually_atTop.mpr ⟨0, fun N _ ↦ (F N).continuous⟩).frequently

/-- Evaluation of `ContinuousMap.gluingTendstoZero` on a member clopen set `E n`. -/
theorem gluingTendstoZero_apply_of_mem (E : ℕ → TopologicalSpace.Clopens X)
    (hE : Pairwise (Disjoint on E)) (φ : ∀ n, C(E n, ℝ))
    (hφ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E n, |φ n x| ≤ ε) {n : ℕ}
    {x : X} (hx : x ∈ E n) :
    gluingTendstoZero E hE φ hφ x = φ n ⟨x, hx⟩ := by
  classical
  have hex : ∃ k, x ∈ E k := ⟨n, hx⟩
  change (if hx' : ∃ k, x ∈ E k then φ hx'.choose ⟨x, hx'.choose_spec⟩ else 0) = φ n ⟨x, hx⟩
  rw [dite_eq_left hex]
  have hkn : hex.choose = n := gluing_mem_unique hE hex.choose_spec hx
  subst hkn
  rfl

/-- Outside `⋃ n, E n`, `ContinuousMap.gluingTendstoZero` evaluates to `0`. -/
@[simp]
theorem gluingTendstoZero_apply_of_notMem (E : ℕ → TopologicalSpace.Clopens X)
    (hE : Pairwise (Disjoint on E)) (φ : ∀ n, C(E n, ℝ))
    (hφ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E n, |φ n x| ≤ ε) {x : X}
    (hx : ∀ n, x ∉ E n) :
    gluingTendstoZero E hE φ hφ x = 0 := by
  classical
  change (if hx' : ∃ k, x ∈ E k then φ hx'.choose ⟨x, hx'.choose_spec⟩ else 0) = 0
  exact dite_eq_right (not_exists.mpr hx)

end ClopenGluing

end ContinuousMap

/-! ### 4. Dedekind $\sigma$-Completeness of $C(X, \mathbb{R})$ and Bounded Gluing -/

namespace ContinuousMap

section DedekindSigmaCompleteness

variable {X : Type*} [TopologicalSpace X]

private noncomputable def pointwiseSup (f : ℕ → C(X, ℝ)) (x : X) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ f n x)

private lemma pointwiseSup_bddAbove (f : ℕ → C(X, ℝ)) {M : ℝ} (hM : ∀ n x, f n x ≤ M)
    (x : X) : BddAbove (Set.range fun n : ℕ ↦ f n x) :=
  ⟨M, Set.forall_mem_range.mpr fun n ↦ hM n x⟩

private lemma le_pointwiseSup (f : ℕ → C(X, ℝ)) {M : ℝ} (hM : ∀ n x, f n x ≤ M)
    (n : ℕ) (x : X) : f n x ≤ pointwiseSup f x :=
  le_csSup (pointwiseSup_bddAbove f hM x) (Set.mem_range_self n)

private lemma pointwiseSup_le (f : ℕ → C(X, ℝ)) (x : X) {b : ℝ}
    (hb : ∀ n, f n x ≤ b) : pointwiseSup f x ≤ b :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hb)

private lemma lt_pointwiseSup_iff (f : ℕ → C(X, ℝ)) {M : ℝ} (hM : ∀ n x, f n x ≤ M)
    {x : X} {r : ℝ} : r < pointwiseSup f x ↔ ∃ n : ℕ, r < f n x := by
  rw [pointwiseSup, lt_csSup_iff (pointwiseSup_bddAbove f hM x) (Set.range_nonempty _)]
  exact ⟨fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨f n x, Set.mem_range_self n, hn⟩⟩

private def uscNbhdSet (g : X → ℝ) (x : X) : Set ℝ :=
  {r : ℝ | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ r = sSup (g '' V)}

private lemma uscNbhdSet_nonempty (g : X → ℝ) (x : X) : (uscNbhdSet g x).Nonempty :=
  ⟨sSup (g '' Set.univ), Set.univ, isOpen_univ, Set.mem_univ x, rfl⟩

private lemma uscNbhdSet_bddBelow {g : X → ℝ} {M : ℝ} (hgM : ∀ y, g y ≤ M) (x : X) :
    BddBelow (uscNbhdSet g x) := by
  refine ⟨g x, ?_⟩
  rintro _ ⟨V, _, hxV, rfl⟩
  exact le_csSup ⟨M, by rintro _ ⟨y, _, rfl⟩; exact hgM y⟩ ⟨x, hxV, rfl⟩

private noncomputable def uscReg (g : X → ℝ) (x : X) : ℝ :=
  sInf (uscNbhdSet g x)

private lemma le_uscReg {g : X → ℝ} {M : ℝ} (hgM : ∀ y, g y ≤ M) (x : X) :
    g x ≤ uscReg g x :=
  le_csInf (uscNbhdSet_nonempty g x) fun _ ⟨V, _, hxV, hV⟩ ↦
    hV ▸ le_csSup ⟨M, by rintro _ ⟨y, _, rfl⟩; exact hgM y⟩ ⟨x, hxV, rfl⟩

private lemma uscReg_le_sSup_image {g : X → ℝ} {M : ℝ} (hgM : ∀ y, g y ≤ M)
    {V : Set X} (hVo : IsOpen V) {x : X} (hxV : x ∈ V) :
    uscReg g x ≤ sSup (g '' V) :=
  csInf_le (uscNbhdSet_bddBelow hgM x) ⟨V, hVo, hxV, rfl⟩

private lemma isOpen_uscReg_lt {g : X → ℝ} {M : ℝ} (hgM : ∀ y, g y ≤ M) (r : ℝ) :
    IsOpen {x : X | uscReg g x < r} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨_, ⟨V, hVo, hxV, rfl⟩, hVr⟩ :=
    (csInf_lt_iff (uscNbhdSet_bddBelow hgM x) (uscNbhdSet_nonempty g x)).mp hx
  refine ⟨V, fun y hyV ↦ ?_, hVo, hxV⟩
  exact lt_of_le_of_lt (uscReg_le_sSup_image hgM hVo hyV) hVr

private lemma gt_uscReg_eq_iUnion_closure {g : X → ℝ} {M : ℝ} (hgM : ∀ y, g y ≤ M) (r : ℝ) :
    {x : X | r < uscReg g x} =
      ⋃ (q : ℚ) (_ : r < (q : ℝ)), closure {y : X | (q : ℝ) < g y} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨q, hrq, hqx⟩ := exists_rat_btwn hx
    refine ⟨q, hrq, ?_⟩
    by_contra hx_not
    let V : Set X := (closure {y : X | (q : ℝ) < g y})ᶜ
    have hVo : IsOpen V := isClosed_closure.isOpen_compl
    have hxV : x ∈ V := hx_not
    have hsup_le : sSup (g '' V) ≤ (q : ℝ) := by
      refine csSup_le ⟨g x, x, hxV, rfl⟩ ?_
      rintro _ ⟨y, hyV, rfl⟩
      by_contra hqy
      exact hyV (subset_closure (not_le.mp hqy))
    exact hqx.not_ge ((uscReg_le_sSup_image hgM hVo hxV).trans hsup_le)
  · rintro ⟨q, hrq, hxq⟩
    refine lt_of_lt_of_le hrq (le_csInf (uscNbhdSet_nonempty g x) ?_)
    rintro _ ⟨V, hVo, hxV, rfl⟩
    obtain ⟨y, hyV, hqy⟩ := mem_closure_iff.mp hxq V hVo hxV
    have hbdd : BddAbove (g '' V) := ⟨M, by rintro _ ⟨z, _, rfl⟩; exact hgM z⟩
    exact le_trans (le_of_lt hqy) (le_csSup hbdd ⟨y, hyV, rfl⟩)

/-- **Nakano's theorem (sequence supremum)**: on any basically disconnected space $X$, every
sequence `f : ℕ → C(X, ℝ)` bounded above by a real constant $M$ admits a least upper bound in
`C(X, ℝ)`. -/
theorem exists_isLUB_of_bddAbove_range [TopologicalSpace.IsBasicallyDisconnected X]
    (f : ℕ → C(X, ℝ)) {M : ℝ} (hM : ∀ n x, f n x ≤ M) :
    ∃ φ : C(X, ℝ), IsLUB (Set.range f) φ := by
  let g : X → ℝ := pointwiseSup f
  have hgM : ∀ y, g y ≤ M := fun y ↦ pointwiseSup_le f y fun n ↦ hM n y
  have hcozero : ∀ q : ℚ, {y : X | (q : ℝ) < g y} ∈ TopologicalSpace.cozeroSets X := fun q ↦ by
    have heq : {y : X | (q : ℝ) < g y} = ⋃ n : ℕ, {y : X | (q : ℝ) < f n y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact lt_pointwiseSup_iff f hM
    rw [heq]
    refine TopologicalSpace.iUnion_mem_cozeroSets fun n ↦ ?_
    let hₙ : C(X, ℝ) :=
      ⟨fun y ↦ max (f n y - (q : ℝ)) 0,
        ((f n).continuous.sub continuous_const).max continuous_const⟩
    refine TopologicalSpace.mem_cozeroSets_iff.mpr ⟨hₙ, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, hₙ, ContinuousMap.coe_mk, ne_eq, max_eq_right_iff,
      sub_nonpos, not_le]
  have hcont : Continuous (uscReg g) := by
    rw [OrderTopology.continuous_iff]
    intro r
    refine ⟨?_, ?_⟩
    · change IsOpen {x : X | r < uscReg g x}
      rw [gt_uscReg_eq_iUnion_closure hgM r]
      exact isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦
        TopologicalSpace.IsBasicallyDisconnected.open_closure_cozero (hcozero q)
    · exact isOpen_uscReg_lt hgM r
  let φ : C(X, ℝ) := ⟨uscReg g, hcont⟩
  refine ⟨φ, fun _ ⟨n, hn⟩ x ↦ ?_, fun ψ hψ x ↦ ?_⟩
  · subst hn
    exact (le_pointwiseSup f hM n x).trans (le_uscReg hgM x)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let V : Set X := {y : X | ψ y < ψ x + ε}
    have hVo : IsOpen V := isOpen_lt ψ.continuous continuous_const
    have hxV : x ∈ V := by
      change ψ x < ψ x + ε
      linarith
    have hsup_le : sSup (g '' V) ≤ ψ x + ε := by
      refine csSup_le ⟨g x, x, hxV, rfl⟩ ?_
      rintro _ ⟨y, hyV, rfl⟩
      exact pointwiseSup_le f y fun n ↦
        (hψ (Set.mem_range_self n) y).trans (le_of_lt hyV)
    exact (uscReg_le_sSup_image hgM hVo hxV).trans hsup_le

/-- **Dedekind $\sigma$-completeness of $C(X, \mathbb{R})$ (suprema)**: on any compact basically
disconnected space $X$, every countable bounded-above sequence in $C(X, \mathbb{R})$ has a least
upper bound. -/
theorem exists_isLUB_of_bddAbove_range_of_compactSpace [CompactSpace X]
    [TopologicalSpace.IsBasicallyDisconnected X] (f : ℕ → C(X, ℝ))
    (hbdd : BddAbove (Set.range f)) :
    ∃ φ : C(X, ℝ), IsLUB (Set.range f) φ := by
  obtain ⟨u, hu⟩ := hbdd
  obtain ⟨M, hM⟩ := (isCompact_range u.continuous).bddAbove
  refine exists_isLUB_of_bddAbove_range f (M := M) fun n x ↦ ?_
  exact (hu (Set.mem_range_self n) x).trans (hM (Set.mem_range_self x))

/-- **Dedekind $\sigma$-completeness of $C(X, \mathbb{R})$ (infima)**: on any compact basically
disconnected space $X$, every countable bounded-below sequence in $C(X, \mathbb{R})$ has a
greatest lower bound. -/
theorem exists_isGLB_of_bddBelow_range_of_compactSpace [CompactSpace X]
    [TopologicalSpace.IsBasicallyDisconnected X] (f : ℕ → C(X, ℝ))
    (hbdd : BddBelow (Set.range f)) :
    ∃ φ : C(X, ℝ), IsGLB (Set.range f) φ := by
  obtain ⟨l, hl⟩ := hbdd
  have hbdd_neg : BddAbove (Set.range fun n ↦ -f n) := by
    refine ⟨-l, ?_⟩
    rintro _ ⟨n, rfl⟩ x
    exact neg_le_neg (hl (Set.mem_range_self n) x)
  obtain ⟨ψ, hψ⟩ := exists_isLUB_of_bddAbove_range_of_compactSpace (fun n ↦ -f n) hbdd_neg
  refine ⟨-ψ, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ x
    exact neg_le.mp (hψ.1 (Set.mem_range_self n) x)
  · intro v hv x
    have hv_ub : -v ∈ upperBounds (Set.range fun n ↦ -f n) := by
      rintro _ ⟨n, rfl⟩ y
      exact neg_le_neg (hv (Set.mem_range_self n) y)
    exact le_neg.mp (hψ.2 hv_ub x)

/-- Bounded countable clopen gluing on compact basically disconnected spaces: given a pairwise
disjoint sequence of clopen sets `b : ℕ → Clopens X` and uniformly bounded nonnegative continuous
functions `f j : C(b j, ℝ)`, there exists a global continuous function `φ : C(X, ℝ)` extending
every `f j`. -/
theorem gluing_of_isBasicallyDisconnected [CompactSpace X]
    [TopologicalSpace.IsBasicallyDisconnected X] (b : ℕ → TopologicalSpace.Clopens X)
    (hb : Pairwise (Disjoint on b)) (f : ∀ j, C(b j, ℝ)) {B : ℝ}
    (hf0 : ∀ j x, 0 ≤ f j x) (hfB : ∀ j x, f j x ≤ B) :
    ∃ φ : C(X, ℝ), ∀ j (x : b j), φ x.val = f j x := by
  let M : ℝ := max B 0
  let F : ℕ → C(X, ℝ) := fun n ↦
    gluingFinset (Finset.range (n + 1)) b (hb.set_pairwise _) f
  have hFM : ∀ n y, F n y ≤ M := fun n y ↦ by
    by_cases hex : ∃ j ∈ Finset.range (n + 1), y ∈ b j
    · obtain ⟨j, hj, hyj⟩ := hex
      rw [gluingFinset_apply_of_mem f hj hyj]
      exact (hfB j ⟨y, hyj⟩).trans (le_max_left B 0)
    · push Not at hex
      rw [gluingFinset_apply_of_notMem f hex]
      exact le_max_right B 0
  have hbdd : BddAbove (Set.range F) :=
    ⟨ContinuousMap.const X M, by rintro _ ⟨n, rfl⟩ y; exact hFM n y⟩
  obtain ⟨φ, hφ⟩ := exists_isLUB_of_bddAbove_range_of_compactSpace F hbdd
  refine ⟨φ, fun j x ↦ le_antisymm ?_ ?_⟩
  · let E₂ : Bool → TopologicalSpace.Clopens X := fun t ↦ if t then b j else (b j)ᶜ
    have hE₂ : ((Finset.univ : Finset Bool) : Set Bool).Pairwise (Disjoint on E₂) := by
      intro t₁ _ t₂ _ hne
      cases t₁ <;> cases t₂
      · exact False.elim (hne rfl)
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact False.elim (hne rfl)
    let ψ₂ : ∀ t, C(E₂ t, ℝ)
      | true => f j
      | false => ContinuousMap.const _ M
    let ψ : C(X, ℝ) := gluingFinset Finset.univ E₂ hE₂ ψ₂
    have hψ_ub : ψ ∈ upperBounds (Set.range F) := by
      rintro _ ⟨n, rfl⟩ y
      change F n y ≤ ψ y
      by_cases hy : y ∈ b j
      · have hψy : ψ y = f j ⟨y, hy⟩ :=
          gluingFinset_apply_of_mem ψ₂ (Finset.mem_univ true) (by simp [E₂, hy])
        rw [hψy]
        by_cases hj : j ∈ Finset.range (n + 1)
        · rw [gluingFinset_apply_of_mem f hj hy]
        · have hnot : ∀ k ∈ Finset.range (n + 1), y ∉ b k := fun k hk hyk ↦ by
            have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
            exact (TopologicalSpace.Clopens.coe_disjoint.mpr (hb hkj)).notMem_of_mem_left hyk hy
          rw [gluingFinset_apply_of_notMem f hnot]
          exact hf0 j ⟨y, hy⟩
      · have hψy : ψ y = M := by
          have hyc : y ∈ E₂ false := by
            change y ∈ ((b j)ᶜ : TopologicalSpace.Clopens X)
            rw [← SetLike.mem_coe, TopologicalSpace.Clopens.coe_compl]
            exact hy
          exact gluingFinset_apply_of_mem ψ₂ (Finset.mem_univ false) hyc
        rw [hψy]
        exact hFM n y
    have hle := hφ.2 hψ_ub x.val
    have hψx : ψ x.val = f j x :=
      gluingFinset_apply_of_mem ψ₂ (Finset.mem_univ true) (by simp [E₂])
    exact hle.trans_eq hψx
  · have hj_mem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
    have hFx : F j x.val = f j x := gluingFinset_apply_of_mem f hj_mem x.property
    exact hFx ▸ hφ.1 (Set.mem_range_self j) x.val

end DedekindSigmaCompleteness

end ContinuousMap

/-! ### 5. Positive, Separation, and Negative Witnesses -/

section Witnesses

namespace TopologicalSpace

/-- Every discrete topological space is basically disconnected. -/
theorem isBasicallyDisconnected_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    IsBasicallyDisconnected X :=
  IsPSpace.toIsBasicallyDisconnected

/-- Separation witness between $P$-spaces and extremally disconnected spaces: the one-point
Lindelöfication `OnePointLindelof ℝ` is a $P$-space (hence basically disconnected) that is not
extremally disconnected. -/
theorem not_extremallyDisconnected_onePointLindelof_real :
    ¬ ExtremallyDisconnected (OnePointLindelof ℝ) := by
  intro hed
  let U : Set (OnePointLindelof ℝ) :=
    {x : OnePointLindelof ℝ | ∃ r : ℝ, 0 < r ∧ x = OnePointLindelof.some r}
  have hUo : IsOpen U := by
    rw [OnePointLindelof.isOpen_iff]
    rintro ⟨r, _, h⟩
    exact False.elim (OnePointLindelof.some_ne_infty r h.symm)
  have h_open_cl : IsOpen (closure U) := hed.open_closure U hUo
  have h_inf_cl : OnePointLindelof.infty ∈ closure U := by
    rw [mem_closure_iff]
    intro V hVo hinfV
    have hcount : {d : ℝ | OnePointLindelof.some d ∉ V}.Countable :=
      (OnePointLindelof.isOpen_iff.mp hVo) hinfV
    have hIoi_uncount : ¬ (Set.Ioi (0 : ℝ)).Countable := fun hc ↦ by
      have hIio_uncount : (Set.Iio (0 : ℝ)).Countable := by
        have himg : Set.Iio (0 : ℝ) = Neg.neg '' Set.Ioi (0 : ℝ) := by
          ext r
          simp only [Set.mem_Iio, Set.mem_image, Set.mem_Ioi]
          exact ⟨fun hr ↦ ⟨-r, neg_pos.mpr hr, neg_neg r⟩,
            fun ⟨s, hs, hrs⟩ ↦ hrs ▸ neg_lt_zero.mpr hs⟩
        exact himg ▸ hc.image Neg.neg
      have huniv : (Set.univ : Set ℝ) = Set.Ioi 0 ∪ ({0} ∪ Set.Iio 0) := by
        ext r
        simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff,
          Set.mem_Iio, true_iff]
        rcases lt_trichotomy r 0 with hr | hr | hr
        · exact Or.inr (Or.inr hr)
        · exact Or.inr (Or.inl hr)
        · exact Or.inl hr
      exact Cardinal.not_countable_real
        (huniv ▸ hc.union ((Set.countable_singleton 0).union hIio_uncount))
    have hdiff : (Set.Ioi (0 : ℝ) \ {d : ℝ | OnePointLindelof.some d ∉ V}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hIoi_uncount (hcount.mono hempty)
    obtain ⟨r, hr_pos, hrV⟩ := hdiff
    exact ⟨OnePointLindelof.some r, not_not.mp hrV, r, hr_pos, rfl⟩
  have hcount_cl : {d : ℝ | OnePointLindelof.some d ∉ closure U}.Countable :=
    (OnePointLindelof.isOpen_iff.mp h_open_cl) h_inf_cl
  have hIic_sub : Set.Iic (0 : ℝ) ⊆ {d : ℝ | OnePointLindelof.some d ∉ closure U} := by
    intro d hd hcl
    have hclopen : IsClopen ({OnePointLindelof.some d} : Set (OnePointLindelof ℝ)) :=
      OnePointLindelof.isClopen_singleton_some d
    obtain ⟨_, ⟨_, rfl⟩, ⟨r, hr_pos, hr_eq⟩⟩ :=
      mem_closure_iff.mp hcl {OnePointLindelof.some d} hclopen.isOpen rfl
    have hdr : d = r := OnePointLindelof.some_inj.mp hr_eq
    linarith [Set.mem_Iic.mp hd]
  have hIic_count : (Set.Iic (0 : ℝ)).Countable := hcount_cl.mono hIic_sub
  have hIci_count : (Set.Ici (0 : ℝ)).Countable := by
    have himg : Set.Ici (0 : ℝ) = Neg.neg '' Set.Iic (0 : ℝ) := by
      ext r
      simp only [Set.mem_Ici, Set.mem_image, Set.mem_Iic]
      exact ⟨fun hr ↦ ⟨-r, neg_nonpos.mpr hr, neg_neg r⟩,
        fun ⟨s, hs, hrs⟩ ↦ hrs ▸ neg_nonneg.mpr hs⟩
    exact himg ▸ hIic_count.image Neg.neg
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 := by
    ext r
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
    exact le_total r 0
  exact Cardinal.not_countable_real (huniv ▸ hIic_count.union hIci_count)

/-- Negative witness: the unit interval `Set.Icc (0 : ℝ) 1` is not basically disconnected. -/
theorem not_isBasicallyDisconnected_Icc_zero_one :
    ¬ IsBasicallyDisconnected (Set.Icc (0 : ℝ) 1) := by
  intro hbd
  let U : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) < 1 / 2}
  have hUo : IsOpen U := isOpen_lt continuous_subtypeVal continuous_const
  have hU_cozero : U ∈ cozeroSets (Set.Icc (0 : ℝ) 1) := mem_cozeroSets_of_isOpen hUo
  have hcl_clopen : IsClopen (closure U) :=
    IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets hU_cozero
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rcases preconnectedSpace_iff_clopen.mp hpre (closure U) hcl_clopen with h0 | huniv
  · have hmem : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ closure U :=
      subset_closure (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [h0] at hmem
    exact hmem
  · have hcl_sub : closure U ⊆ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} :=
      closure_minimal (fun _ (hx : (_ : ℝ) < 1 / 2) ↦ le_of_lt hx)
        (isClosed_le continuous_subtypeVal continuous_const)
    have hmem : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ closure U := huniv.symm ▸ Set.mem_univ _
    have hle : (1 : ℝ) ≤ 1 / 2 := hcl_sub hmem
    norm_num at hle

end TopologicalSpace

namespace StoneCech

/-- The Stone--Čech compactification of any discrete space is extremally disconnected. -/
instance instExtremallyDisconnectedOfDiscrete {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] : ExtremallyDisconnected (StoneCech D) :=
  CompactT2.Projective.extremallyDisconnected StoneCech.projective

/-- The Stone--Čech compactification of any discrete space is basically disconnected. -/
theorem isBasicallyDisconnected_of_discrete {D : Type*} [TopologicalSpace D] [DiscreteTopology D] :
    TopologicalSpace.IsBasicallyDisconnected (StoneCech D) :=
  ExtremallyDisconnected.toIsBasicallyDisconnected

/-- Separation witness between basically disconnected spaces and $P$-spaces: `StoneCech ℕ` is
compact, Hausdorff, and basically disconnected (indeed extremally disconnected), yet is not a
$P$-space. -/
theorem not_isPSpace_nat : ¬ TopologicalSpace.IsPSpace (StoneCech ℕ) := by
  intro hP
  have hfin : Finite (StoneCech ℕ) := TopologicalSpace.IsPSpace.finite_of_isPseudocompact
  have hinf : Infinite (StoneCech ℕ) := Infinite.of_injective (stoneCechUnit : ℕ → StoneCech ℕ)
    isEmbedding_stoneCechUnit.injective
  exact not_finite (StoneCech ℕ)

end StoneCech

end Witnesses
