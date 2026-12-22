module

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Topology.Compactness.FeeblyCompact

/-!
# $\omega$-Limit Point Compactness, Bernstein's Ultrafilter Compactness, and Power Permanence

This module develops $\omega$-limit points (`TopologicalSpace.IsOmegaLimitPt`) and $\omega$-limit
point compactness (`TopologicalSpace.OmegaLimitPointCompactSpace`), establishes the unconditional
separation-free equivalence between $\omega$-limit point compactness and countable compactness,
proves arbitrary product permanence of $\omega$-bounded spaces
(`TopologicalSpace.omegaBoundedSpace_pi`), formalizes Bernstein's 1970 $\mathfrak{u}$-compactness
(`TopologicalSpace.UltrafilterCompactSpace`) along an ultrafilter $\mathfrak{u}$ on $\mathbb{N}$
together with its permanence under continuous surjections, closed subspaces, homeomorphisms, and
arbitrary Tychonoff products (`TopologicalSpace.instUltrafilterCompactSpacePi`), proves the
Ginsburg--Saks 1975 power theorem characterizing spaces whose Cartesian powers are all countably
compact via $\mathfrak{u}$-compactness for free ultrafilters $\mathfrak{u} \in \beta\mathbb{N}^*$,
and provides positive and sharpness witnesses on `unitInterval`, `ℕ`, and
`ℕ × WithTopology Bool ⊤`.

## Main declarations

- `TopologicalSpace.IsOmegaLimitPt`, `TopologicalSpace.isOmegaLimitPt_def`,
  `TopologicalSpace.isOmegaLimitPt_iff`, `TopologicalSpace.isOmegaLimitPt_iff_nhds`,
  `TopologicalSpace.IsOmegaLimitPt.mono`, `TopologicalSpace.not_isOmegaLimitPt_of_finite`,
  `TopologicalSpace.not_isOmegaLimitPt_empty`, `TopologicalSpace.IsOmegaLimitPt.accPt`,
  `TopologicalSpace.isOmegaLimitPt_iff_accPt`,
  `TopologicalSpace.isOmegaLimitPt_image_iff_of_isEmbedding`,
  `TopologicalSpace.isOmegaLimitPt_subtype_image_iff`: $\omega$-limit points, neighborhood and
  accumulation-point bridges, and topological embedding invariance.
- `TopologicalSpace.OmegaLimitPointCompactSpace`,
  `TopologicalSpace.omegaLimitPointCompactSpace_iff`,
  `TopologicalSpace.instLimitPointCompactSpaceOfOmegaLimitPointCompactSpace`,
  `TopologicalSpace.instOmegaLimitPointCompactSpaceOfCountablyCompactSpace`,
  `TopologicalSpace.omegaLimitPointCompactSpace_of_countablyCompactSpace`,
  `TopologicalSpace.OmegaLimitPointCompactSpace.countablyCompactSpace`,
  `TopologicalSpace.omegaLimitPointCompactSpace_iff_countablyCompactSpace`,
  `TopologicalSpace.omegaLimitPointCompactSpace_iff_limitPointCompactSpace`,
  `TopologicalSpace.OmegaLimitPointCompactSpace.of_isClosed`,
  `TopologicalSpace.OmegaLimitPointCompactSpace.of_surjective`,
  `TopologicalSpace.omegaLimitPointCompactSpace_congr`: $\omega$-limit point compactness, its
  separation-free equivalence with countable compactness, $T_1$ equivalence with limit point
  compactness, and permanence.
- `TopologicalSpace.omegaBoundedSpace_pi`,
  `TopologicalSpace.countablyCompactSpace_pi_of_omegaBoundedSpace`,
  `TopologicalSpace.countablyCompactSpace_fun_nat_of_omegaBoundedSpace`: arbitrary product
  permanence of $\omega$-bounded spaces and countable compactness of their products and countable
  powers.
- `TopologicalSpace.UltrafilterCompactSpace`, `TopologicalSpace.ultrafilterCompactSpace_iff`,
  `TopologicalSpace.instUltrafilterCompactSpaceOfCompactSpace`,
  `TopologicalSpace.ultrafilterCompactSpace_pure`,
  `TopologicalSpace.UltrafilterCompactSpace.of_surjective`,
  `TopologicalSpace.UltrafilterCompactSpace.of_isClosed`,
  `TopologicalSpace.ultrafilterCompactSpace_congr`,
  `TopologicalSpace.instUltrafilterCompactSpacePi`: Bernstein's $\mathfrak{u}$-compactness and
  permanence under continuous surjections, closed subspaces, homeomorphisms, and arbitrary products.
- `TopologicalSpace.ultrafilter_mem_remainderSet_iff_le_cofinite`,
  `TopologicalSpace.ultrafilter_le_cofinite_iff_forall_ne_pure`,
  `TopologicalSpace.UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_le_cofinite`,
  `TopologicalSpace.UltrafilterCompactSpace.countablyCompactSpace_of_le_cofinite`,
  `TopologicalSpace.UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_mem_remainderSet`,
  `TopologicalSpace.UltrafilterCompactSpace.countablyCompactSpace_of_mem_remainderSet`,
  `TopologicalSpace.countablyCompactSpace_pi_of_ultrafilterCompactSpace`,
  `TopologicalSpace.countablyCompactSpace_fun_of_ultrafilterCompactSpace`,
  `TopologicalSpace.countablyCompactSpace_pi_of_ultrafilterCompactSpace_mem_remainderSet`,
  `TopologicalSpace.countablyCompactSpace_fun_of_ultrafilterCompactSpace_mem_remainderSet`,
  `TopologicalSpace.exists_ultrafilterCompactSpace_of_countablyCompactSpace_power`,
  `TopologicalSpace.forall_countablyCompactSpace_fun_iff_exists_ultrafilterCompactSpace`: free
  ultrafilter characterization, upgrade to countable compactness, and the Ginsburg--Saks power
  theorem.
- `TopologicalSpace.ultrafilterCompactSpace_unitInterval`,
  `TopologicalSpace.omegaLimitPointCompactSpace_unitInterval`,
  `TopologicalSpace.omegaBoundedSpace_fun_unitInterval`,
  `TopologicalSpace.not_omegaLimitPointCompactSpace_nat`,
  `TopologicalSpace.not_ultrafilterCompactSpace_nat_of_le_cofinite`,
  `TopologicalSpace.not_ultrafilterCompactSpace_nat_of_mem_remainderSet`,
  `TopologicalSpace.not_ultrafilterCompactSpace_hyperfilter_nat`,
  `TopologicalSpace.ultrafilterCompactSpace_pure_zero_nat`,
  `TopologicalSpace.not_omegaLimitPointCompactSpace_nat_prod_indiscreteBool`,
  `TopologicalSpace.exists_limitPointCompactSpace_not_omegaLimitPointCompactSpace`: positive and
  sharpness witnesses.

## References

* David V. Feldman, Alexander Wilce, *A Note on Compactness and Clique Size*, arXiv:2608.13320
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. $\omega$-limit points and $\omega$-limit point compactness -/

section IsOmegaLimitPt

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point $x \in X$ is an *$\omega$-limit point* of a subset $A \subseteq X$ if every open subset
$U \subseteq X$ containing $x$ meets $A$ in an infinite set. -/
def IsOmegaLimitPt (x : X) (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A).Infinite

/-- Explicit equational unfolding of `TopologicalSpace.IsOmegaLimitPt`. -/
lemma isOmegaLimitPt_def (x : X) (A : Set X) :
    IsOmegaLimitPt x A = ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A).Infinite := by
  rfl

/-- Characterization of `TopologicalSpace.IsOmegaLimitPt` via open neighborhoods of $x$. -/
@[simp, grind =]
theorem isOmegaLimitPt_iff {x : X} {A : Set X} :
    IsOmegaLimitPt x A ↔ ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A).Infinite := by
  rfl

/-- Neighborhood-filter characterization of `TopologicalSpace.IsOmegaLimitPt`: $x$ is an
$\omega$-limit point of $A$ if and only if every neighborhood $V \in \mathcal{N}(x)$ meets $A$ in
an infinite set. -/
theorem isOmegaLimitPt_iff_nhds {x : X} {A : Set X} :
    IsOmegaLimitPt x A ↔ ∀ V ∈ 𝓝 x, (V ∩ A).Infinite := by
  refine ⟨fun h V hV ↦ ?_, fun h U hUo hxU ↦ h U (hUo.mem_nhds hxU)⟩
  rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUo, hxU⟩
  exact (h U hUo hxU).mono (inter_subset_inter_left A hUV)

/-- Monotonicity of `TopologicalSpace.IsOmegaLimitPt` in the subset argument. -/
theorem IsOmegaLimitPt.mono {x : X} {A B : Set X} (h : IsOmegaLimitPt x A) (hAB : A ⊆ B) :
    IsOmegaLimitPt x B :=
  fun U hUo hxU ↦ (h U hUo hxU).mono (inter_subset_inter_right U hAB)

/-- No point of a topological space is an $\omega$-limit point of a finite subset. -/
theorem not_isOmegaLimitPt_of_finite {x : X} {A : Set X} (hA : A.Finite) :
    ¬ IsOmegaLimitPt x A :=
  fun h ↦ isOmegaLimitPt_iff.mp h univ isOpen_univ (mem_univ x) (hA.subset inter_subset_right)

/-- No point of a topological space is an $\omega$-limit point of the empty set. -/
theorem not_isOmegaLimitPt_empty {x : X} : ¬ IsOmegaLimitPt x (∅ : Set X) :=
  not_isOmegaLimitPt_of_finite finite_empty

/-- Unconditionally in every topological space (with no separation axiom), every $\omega$-limit
point of $A$ is an accumulation point of $A$. -/
theorem IsOmegaLimitPt.accPt {x : X} {A : Set X} (h : IsOmegaLimitPt x A) :
    AccPt x (𝓟 A) := by
  rw [accPt_iff_nhds]
  intro V hV
  rcases ((isOmegaLimitPt_iff_nhds.mp h V hV).sdiff (finite_singleton x)).nonempty with
    ⟨y, hyVA, hyx⟩
  exact ⟨y, hyVA, mem_singleton_iff.not.mp hyx⟩

/-- In a $T_1$ topological space, $x$ is an $\omega$-limit point of $A$ if and only if $x$ is an
accumulation point of $A$. -/
theorem isOmegaLimitPt_iff_accPt [T1Space X] {x : X} {A : Set X} :
    IsOmegaLimitPt x A ↔ AccPt x (𝓟 A) := by
  refine ⟨IsOmegaLimitPt.accPt, fun h ↦ isOmegaLimitPt_iff.mpr fun U hUo hxU hfin ↦ ?_⟩
  have hWo : IsOpen (U \ ((U ∩ A) \ {x})) :=
    hUo.sdiff hfin.sdiff.isClosed
  have hxW : x ∈ U \ ((U ∩ A) \ {x}) := ⟨hxU, fun hx' ↦ hx'.2 rfl⟩
  rcases accPt_iff_nhds.mp h _ (hWo.mem_nhds hxW) with ⟨y, ⟨⟨hyU, hy_not⟩, hyA⟩, hyx⟩
  exact hy_not ⟨⟨hyU, hyA⟩, hyx⟩

/-- A topological embedding preserves and reflects $\omega$-limit points. -/
theorem isOmegaLimitPt_image_iff_of_isEmbedding {f : X → Y} (hf : IsEmbedding f) {x : X}
    {A : Set X} : IsOmegaLimitPt x A ↔ IsOmegaLimitPt (f x) (f '' A) := by
  rw [isOmegaLimitPt_iff_nhds, isOmegaLimitPt_iff_nhds]
  constructor
  · intro h V hV
    have hinf : (f ⁻¹' V ∩ A).Infinite :=
      h (f ⁻¹' V) (hf.continuous.continuousAt.preimage_mem_nhds hV)
    rw [← image_preimage_inter]
    exact hinf.image hf.injective.injOn
  · intro h U hU
    rw [hf.nhds_eq_comap, mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have hinf : (f '' (f ⁻¹' V ∩ A)).Infinite := by
      rw [image_preimage_inter]
      exact h V hV
    have hpre : (f ⁻¹' V ∩ A).Infinite := fun hfin ↦ hinf (hfin.image f)
    exact hpre.mono (inter_subset_inter_left A hVU)

/-- In a subtype $S \subseteq X$, $x \in S$ is an $\omega$-limit point of $A \subseteq S$ if and
only if $(x : X)$ is an $\omega$-limit point of the image of $A$ in $X$. -/
theorem isOmegaLimitPt_subtype_image_iff {p : X → Prop} {x : {x // p x}}
    {A : Set {x // p x}} :
    IsOmegaLimitPt x A ↔ IsOmegaLimitPt (x : X) ((↑) '' A : Set X) :=
  isOmegaLimitPt_image_iff_of_isEmbedding IsEmbedding.subtypeVal

end IsOmegaLimitPt

/-- A topological space $X$ is *$\omega$-limit point compact* if every infinite subset
$A \subseteq X$ admits at least one $\omega$-limit point in $X$. -/
class OmegaLimitPointCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every infinite subset of $X$ admits an $\omega$-limit point in $X$. -/
  exists_isOmegaLimitPt : ∀ A : Set X, A.Infinite → ∃ x : X, IsOmegaLimitPt x A

section OmegaLimitPointCompactSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding characterization of `TopologicalSpace.OmegaLimitPointCompactSpace`. -/
@[simp, grind =]
theorem omegaLimitPointCompactSpace_iff :
    OmegaLimitPointCompactSpace X ↔ ∀ A : Set X, A.Infinite → ∃ x : X, IsOmegaLimitPt x A :=
  ⟨fun h ↦ h.exists_isOmegaLimitPt, fun h ↦ ⟨h⟩⟩

/-- Every $\omega$-limit point compact space is limit point compact (with no separation axiom). -/
instance (priority := 100) instLimitPointCompactSpaceOfOmegaLimitPointCompactSpace
    [OmegaLimitPointCompactSpace X] : LimitPointCompactSpace X :=
  limitPointCompactSpace_iff.mpr fun A hA ↦
    let ⟨x, hx⟩ := OmegaLimitPointCompactSpace.exists_isOmegaLimitPt A hA
    ⟨x, hx.accPt⟩

/-- Every countably compact space is $\omega$-limit point compact (with no separation axiom). -/
instance (priority := 100) instOmegaLimitPointCompactSpaceOfCountablyCompactSpace
    [CountablyCompactSpace X] : OmegaLimitPointCompactSpace X where
  exists_isOmegaLimitPt A hA := by
    let e := hA.natEmbedding
    let u : ℕ → X := fun n ↦ (e n).val
    have hu_inj : Injective u := Subtype.val_injective.comp e.injective
    obtain ⟨x, -, hx⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt u
      (Eventually.of_forall fun _ ↦ mem_univ _)
    refine ⟨x, isOmegaLimitPt_iff.mpr fun U hUo hxU ↦ ?_⟩
    have hfreq : ∃ᶠ n in atTop, u n ∈ U :=
      mapClusterPt_iff_frequently.mp hx U (hUo.mem_nhds hxU)
    have hinf_nat : {n : ℕ | u n ∈ U}.Infinite := by
      rwa [← Nat.cofinite_eq_atTop, frequently_cofinite_iff_infinite] at hfreq
    exact (hinf_nat.image hu_inj.injOn).mono (by
      rintro _ ⟨n, hnU, rfl⟩
      exact ⟨hnU, (e n).property⟩)

/-- Every countably compact space is $\omega$-limit point compact (with no separation axiom). -/
theorem omegaLimitPointCompactSpace_of_countablyCompactSpace [CountablyCompactSpace X] :
    OmegaLimitPointCompactSpace X :=
  inferInstance

/-- Every $\omega$-limit point compact space is countably compact (with no separation axiom). -/
theorem OmegaLimitPointCompactSpace.countablyCompactSpace [OmegaLimitPointCompactSpace X] :
    CountablyCompactSpace X := by
  classical
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
  intro U hUo hcov
  by_contra hnofin
  push Not at hnofin
  let V : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range (n + 1), U k
  have hVo : ∀ n, IsOpen (V n) := fun n ↦ isOpen_biUnion fun k _ ↦ hUo k
  have hV_mono : Monotone V := fun m n hmn ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hex : ∀ n : ℕ, ∃ x : X, x ∉ V n := fun n ↦
    let ⟨x, _, hx⟩ := not_subset.mp (hnofin (Finset.range (n + 1)))
    ⟨x, hx⟩
  choose x hx using hex
  have hfin_inter : ∀ N : ℕ, (V N ∩ range x).Finite := fun N ↦ by
    refine ((finite_lt_nat N).image x).subset ?_
    rintro _ ⟨hyV, i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    exact hx i (hV_mono (Nat.le_of_not_lt hi) hyV)
  have hrange_inf : (range x).Infinite := fun hfin ↦ by
    obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover U hUo ((subset_univ _).trans hcov)
    let M : ℕ := t.sup id
    have hxM : x M ∈ V M := by
      rcases mem_iUnion₂.mp (ht (mem_range_self M)) with ⟨k, hkt, hxk⟩
      exact mem_iUnion₂.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hkt)), hxk⟩
    exact hx M hxM
  obtain ⟨y, hy⟩ := OmegaLimitPointCompactSpace.exists_isOmegaLimitPt (range x) hrange_inf
  rcases mem_iUnion.mp (hcov (mem_univ y)) with ⟨N, hyN⟩
  have hyVN : y ∈ V N :=
    mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), hyN⟩
  exact isOmegaLimitPt_iff.mp hy (V N) (hVo N) hyVN (hfin_inter N)

/-- Unconditionally in every topological space (with no separation axiom), $\omega$-limit point
compactness is equivalent to countable compactness. -/
theorem omegaLimitPointCompactSpace_iff_countablyCompactSpace :
    OmegaLimitPointCompactSpace X ↔ CountablyCompactSpace X :=
  ⟨fun _ ↦ OmegaLimitPointCompactSpace.countablyCompactSpace,
    fun _ ↦ omegaLimitPointCompactSpace_of_countablyCompactSpace⟩

/-- In a $T_1$ topological space, $\omega$-limit point compactness is equivalent to limit point
compactness. -/
theorem omegaLimitPointCompactSpace_iff_limitPointCompactSpace [T1Space X] :
    OmegaLimitPointCompactSpace X ↔ LimitPointCompactSpace X :=
  omegaLimitPointCompactSpace_iff_countablyCompactSpace.trans
    limitPointCompactSpace_iff_countablyCompactSpace.symm

/-- Every closed subspace of an $\omega$-limit point compact space is $\omega$-limit point
compact. -/
theorem OmegaLimitPointCompactSpace.of_isClosed [OmegaLimitPointCompactSpace X] {s : Set X}
    (hs : IsClosed s) : OmegaLimitPointCompactSpace s := by
  have : CountablyCompactSpace X := OmegaLimitPointCompactSpace.countablyCompactSpace
  have : CountablyCompactSpace s :=
    isCountablyCompact_iff_countablyCompactSpace.mp hs.isCountablyCompact
  exact omegaLimitPointCompactSpace_of_countablyCompactSpace

/-- Continuous surjections preserve $\omega$-limit point compactness. -/
theorem OmegaLimitPointCompactSpace.of_surjective [OmegaLimitPointCompactSpace X]
    {f : X → Y} (hf : Surjective f) (hc : Continuous f) : OmegaLimitPointCompactSpace Y := by
  have : CountablyCompactSpace X := OmegaLimitPointCompactSpace.countablyCompactSpace
  have : CountablyCompactSpace Y :=
    isCountablyCompact_univ_iff.mp
      (image_univ_of_surjective hf ▸ CountablyCompactSpace.isCountablyCompact_univ.image hc)
  exact omegaLimitPointCompactSpace_of_countablyCompactSpace

/-- $\omega$-limit point compactness is invariant under homeomorphisms. -/
theorem omegaLimitPointCompactSpace_congr (e : X ≃ₜ Y) :
    OmegaLimitPointCompactSpace X ↔ OmegaLimitPointCompactSpace Y :=
  ⟨fun _ ↦ OmegaLimitPointCompactSpace.of_surjective e.surjective e.continuous,
    fun _ ↦ OmegaLimitPointCompactSpace.of_surjective e.symm.surjective e.symm.continuous⟩

end OmegaLimitPointCompactSpace

/-! ### 2. Arbitrary product permanence of $\omega$-bounded spaces -/

section OmegaBoundedProducts

/-- Arbitrary Tychonoff products of $\omega$-bounded topological spaces are $\omega$-bounded
(with no separation axiom required on the factors). -/
theorem omegaBoundedSpace_pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, OmegaBoundedSpace (X i)) :
    OmegaBoundedSpace (∀ i, X i) where
  isCompact_closure_of_countable D hD := by
    let K : ∀ i, Set (X i) := fun i ↦ closure (Function.eval i '' D)
    have hK_comp : IsCompact (univ.pi K) :=
      isCompact_univ_pi fun i ↦
        (hX i).isCompact_closure_of_countable _ (hD.image (Function.eval i))
    have hK_closed : IsClosed (univ.pi K) :=
      isClosed_set_pi fun _ _ ↦ isClosed_closure
    have hD_sub : D ⊆ univ.pi K :=
      fun f hf i _ ↦ subset_closure (mem_image_of_mem (Function.eval i) hf)
    exact hK_comp.of_isClosed_subset isClosed_closure (closure_minimal hD_sub hK_closed)

/-- Every arbitrary product of $\omega$-bounded topological spaces is countably compact (with no
separation axiom required). -/
theorem countablyCompactSpace_pi_of_omegaBoundedSpace {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, OmegaBoundedSpace (X i)) :
    CountablyCompactSpace (∀ i, X i) :=
  have : OmegaBoundedSpace (∀ i, X i) := omegaBoundedSpace_pi hX
  have : TotallyCountablyCompactSpace (∀ i, X i) :=
    OmegaBoundedSpace.toTotallyCountablyCompactSpace
  TotallyCountablyCompactSpace.toCountablyCompactSpace

/-- For every $\omega$-bounded topological space $X$, the countable power `ℕ → X` is countably
compact. -/
theorem countablyCompactSpace_fun_nat_of_omegaBoundedSpace {X : Type*}
    [TopologicalSpace X] (hX : OmegaBoundedSpace X) :
    CountablyCompactSpace (ℕ → X) :=
  countablyCompactSpace_pi_of_omegaBoundedSpace fun _ ↦ hX

end OmegaBoundedProducts

/-! ### 3. Bernstein's $\mathfrak{u}$-compactness and Ginsburg--Saks power theorem -/

/-- Following Bernstein (1970), a topological space $X$ is *$\mathfrak{u}$-compact* with respect to
an ultrafilter $u$ on $\mathbb{N}$ if every sequence $f : \mathbb{N} \to X$ converges along $u$ to
at least one point $x \in X$. -/
class UltrafilterCompactSpace (u : Ultrafilter ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence in $X$ converges along the ultrafilter $u$ to some point of $X$. -/
  exists_tendsto : ∀ f : ℕ → X, ∃ x : X, Tendsto f u (𝓝 x)

section UltrafilterCompactSpace

variable {u : Ultrafilter ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding characterization of `TopologicalSpace.UltrafilterCompactSpace`. -/
@[simp, grind =]
theorem ultrafilterCompactSpace_iff :
    UltrafilterCompactSpace u X ↔ ∀ f : ℕ → X, ∃ x : X, Tendsto f u (𝓝 x) :=
  ⟨fun h ↦ h.exists_tendsto, fun h ↦ ⟨h⟩⟩

/-- Every compact topological space is $\mathfrak{u}$-compact for every ultrafilter
$u \in \beta\mathbb{N}$. -/
instance (priority := 100) instUltrafilterCompactSpaceOfCompactSpace (u : Ultrafilter ℕ)
    [CompactSpace X] : UltrafilterCompactSpace u X where
  exists_tendsto f :=
    let ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds (u.map f) (by simp)
    ⟨x, hx⟩

/-- Continuous surjections preserve $\mathfrak{u}$-compactness (with no separation axiom). -/
theorem UltrafilterCompactSpace.of_surjective [UltrafilterCompactSpace u X]
    {f : X → Y} (hf : Surjective f) (hc : Continuous f) :
    UltrafilterCompactSpace u Y where
  exists_tendsto g := by
    choose s hs using fun n ↦ hf (g n)
    obtain ⟨x, hx⟩ := UltrafilterCompactSpace.exists_tendsto (u := u) s
    refine ⟨f x, ?_⟩
    simpa only [Function.comp_def, hs] using hc.continuousAt.tendsto.comp hx

/-- Closed subspaces of $\mathfrak{u}$-compact spaces are $\mathfrak{u}$-compact (with no
separation axiom). -/
theorem UltrafilterCompactSpace.of_isClosed [UltrafilterCompactSpace u X] {s : Set X}
    (hs : IsClosed s) : UltrafilterCompactSpace u s where
  exists_tendsto f := by
    obtain ⟨x, hx⟩ := UltrafilterCompactSpace.exists_tendsto (u := u) (fun n ↦ (f n : X))
    have hxs : x ∈ s := hs.mem_of_tendsto hx (Eventually.of_forall fun n ↦ (f n).property)
    exact ⟨⟨x, hxs⟩, tendsto_subtype_rng.mpr hx⟩

/-- $\mathfrak{u}$-compactness is invariant under homeomorphisms. -/
theorem ultrafilterCompactSpace_congr (e : X ≃ₜ Y) :
    UltrafilterCompactSpace u X ↔ UltrafilterCompactSpace u Y :=
  ⟨fun _ ↦ UltrafilterCompactSpace.of_surjective e.surjective e.continuous,
    fun _ ↦ UltrafilterCompactSpace.of_surjective e.symm.surjective e.symm.continuous⟩

end UltrafilterCompactSpace

/-- Every topological space $X$ is $\mathfrak{u}$-compact along every principal ultrafilter
`pure n` ($n \in \mathbb{N}$). -/
theorem ultrafilterCompactSpace_pure (n : ℕ) (X : Type*) [TopologicalSpace X] :
    UltrafilterCompactSpace (pure n) X where
  exists_tendsto f := ⟨f n, by simp [tendsto_pure_nhds]⟩

/-- **Bernstein's product theorem (1970)**: for every ultrafilter $u \in \beta\mathbb{N}$,
arbitrary Tychonoff products of $u$-compact spaces are $u$-compact. -/
instance instUltrafilterCompactSpacePi (u : Ultrafilter ℕ) {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, UltrafilterCompactSpace u (X i)] :
    UltrafilterCompactSpace u (∀ i, X i) where
  exists_tendsto f := by
    choose x hx using fun i ↦ UltrafilterCompactSpace.exists_tendsto (u := u) (fun n ↦ f n i)
    exact ⟨x, tendsto_pi_nhds.mpr hx⟩

section GinsburgSaks

/-- An ultrafilter $u$ on $\mathbb{N}$ belongs to the Stone--Čech remainder
`Ultrafilter.remainderSet ℕ` if and only if
$(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$. -/
theorem ultrafilter_mem_remainderSet_iff_le_cofinite {u : Ultrafilter ℕ} :
    u ∈ Ultrafilter.remainderSet ℕ ↔ (u : Filter ℕ) ≤ Filter.cofinite := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ Ultrafilter.mem_remainderSet_iff.mpr fun n hn ↦ ?_⟩
  · rcases u.le_cofinite_or_eq_pure with hcof | ⟨n, rfl⟩
    · exact hcof
    · exact False.elim (Ultrafilter.mem_remainderSet_iff.mp hu n rfl)
  · have hcompl : ({n}ᶜ : Set ℕ) ∈ (u : Filter ℕ) := hu (finite_singleton n).compl_mem_cofinite
    have hmem : ({n} : Set ℕ) ∈ (u : Filter ℕ) := hn ▸ mem_pure.mpr rfl
    exact compl_notMem hmem hcompl

/-- An ultrafilter $u$ on $\mathbb{N}$ satisfies
$(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$ if and only if $u \neq \mathrm{pure}\ n$
for every $n \in \mathbb{N}$. -/
theorem ultrafilter_le_cofinite_iff_forall_ne_pure {u : Ultrafilter ℕ} :
    (u : Filter ℕ) ≤ Filter.cofinite ↔ ∀ n : ℕ, u ≠ pure n := by
  rw [← ultrafilter_mem_remainderSet_iff_le_cofinite, Ultrafilter.mem_remainderSet_iff]

/-- If $u$ is a free ultrafilter on $\mathbb{N}$
($(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$), every $u$-compact space is
$\omega$-limit point compact (with no separation axiom). -/
theorem UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_le_cofinite
    {u : Ultrafilter ℕ} {X : Type*} [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : (u : Filter ℕ) ≤ Filter.cofinite) : OmegaLimitPointCompactSpace X where
  exists_isOmegaLimitPt A hA := by
    let e := hA.natEmbedding
    let f : ℕ → X := fun n ↦ (e n).val
    have hf_inj : Injective f := Subtype.val_injective.comp e.injective
    obtain ⟨x, hx⟩ := UltrafilterCompactSpace.exists_tendsto (u := u) f
    refine ⟨x, isOmegaLimitPt_iff.mpr fun U hUo hxU ↦ ?_⟩
    have hpre_mem : f ⁻¹' U ∈ (u : Filter ℕ) := hx (hUo.mem_nhds hxU)
    have hpre_inf : (f ⁻¹' U).Infinite := fun hfin ↦
      compl_notMem hpre_mem (hu hfin.compl_mem_cofinite)
    exact (hpre_inf.image hf_inj.injOn).mono (by
      rintro _ ⟨n, hnU, rfl⟩
      exact ⟨hnU, (e n).property⟩)

/-- If $u$ is a free ultrafilter on $\mathbb{N}$
($(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$), every $u$-compact space is countably
compact (with no separation axiom). -/
theorem UltrafilterCompactSpace.countablyCompactSpace_of_le_cofinite
    {u : Ultrafilter ℕ} {X : Type*} [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : (u : Filter ℕ) ≤ Filter.cofinite) : CountablyCompactSpace X :=
  have : OmegaLimitPointCompactSpace X :=
    UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_le_cofinite hu
  OmegaLimitPointCompactSpace.countablyCompactSpace

/-- If $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$, every $u$-compact space is
$\omega$-limit point compact. -/
theorem UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_mem_remainderSet
    {u : Ultrafilter ℕ} {X : Type*} [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : u ∈ Ultrafilter.remainderSet ℕ) : OmegaLimitPointCompactSpace X :=
  UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_le_cofinite
    (ultrafilter_mem_remainderSet_iff_le_cofinite.mp hu)

/-- If $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$, every $u$-compact space is countably
compact. -/
theorem UltrafilterCompactSpace.countablyCompactSpace_of_mem_remainderSet
    {u : Ultrafilter ℕ} {X : Type*} [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : u ∈ Ultrafilter.remainderSet ℕ) : CountablyCompactSpace X :=
  UltrafilterCompactSpace.countablyCompactSpace_of_le_cofinite
    (ultrafilter_mem_remainderSet_iff_le_cofinite.mp hu)

/-- **Ginsburg--Saks product theorem (1975)**: if
$(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$ and $(X_i)_{i \in \iota}$ is any family of
$u$-compact topological spaces, then the Tychonoff product $\prod_{i \in \iota} X_i$ is countably
compact. -/
theorem countablyCompactSpace_pi_of_ultrafilterCompactSpace
    {u : Ultrafilter ℕ} {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, UltrafilterCompactSpace u (X i)]
    (hu : (u : Filter ℕ) ≤ Filter.cofinite) : CountablyCompactSpace (∀ i, X i) :=
  UltrafilterCompactSpace.countablyCompactSpace_of_le_cofinite hu

/-- **Ginsburg--Saks power theorem (1975)**: if
$(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$ and $X$ is $u$-compact, then for every
index type $\iota$, the Cartesian power `ι → X` is countably compact. -/
theorem countablyCompactSpace_fun_of_ultrafilterCompactSpace
    {u : Ultrafilter ℕ} {ι : Type v} {X : Type u}
    [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : (u : Filter ℕ) ≤ Filter.cofinite) : CountablyCompactSpace (ι → X) :=
  countablyCompactSpace_pi_of_ultrafilterCompactSpace hu

/-- Remainder-set formulation of `countablyCompactSpace_pi_of_ultrafilterCompactSpace`: for any
free ultrafilter $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$, arbitrary products of
$u$-compact spaces are countably compact. -/
theorem countablyCompactSpace_pi_of_ultrafilterCompactSpace_mem_remainderSet
    {u : Ultrafilter ℕ} {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, UltrafilterCompactSpace u (X i)]
    (hu : u ∈ Ultrafilter.remainderSet ℕ) : CountablyCompactSpace (∀ i, X i) :=
  countablyCompactSpace_pi_of_ultrafilterCompactSpace
    (ultrafilter_mem_remainderSet_iff_le_cofinite.mp hu)

/-- Remainder-set formulation of `countablyCompactSpace_fun_of_ultrafilterCompactSpace`: if $X$ is
$u$-compact for some $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$, then every Cartesian
power `ι → X` is countably compact. -/
theorem countablyCompactSpace_fun_of_ultrafilterCompactSpace_mem_remainderSet
    {u : Ultrafilter ℕ} {ι : Type v} {X : Type u}
    [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : u ∈ Ultrafilter.remainderSet ℕ) : CountablyCompactSpace (ι → X) :=
  countablyCompactSpace_fun_of_ultrafilterCompactSpace
    (ultrafilter_mem_remainderSet_iff_le_cofinite.mp hu)

/-- **Ginsburg--Saks converse (1975)**: if the power space `(ℕ → X) → X` is countably compact
(with no separation axiom required on $X$), then there exists a free ultrafilter
$u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$ such that $X$ is $u$-compact. -/
theorem exists_ultrafilterCompactSpace_of_countablyCompactSpace_power
    {X : Type u} [TopologicalSpace X] [CountablyCompactSpace ((ℕ → X) → X)] :
    ∃ u ∈ Ultrafilter.remainderSet ℕ, UltrafilterCompactSpace u X := by
  let d : ℕ → (ℕ → X) → X := fun n f ↦ f n
  obtain ⟨g, -, hg⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt d
    (Eventually.of_forall fun _ ↦ mem_univ _)
  let L : Filter ℕ := comap d (𝓝 g) ⊓ atTop
  have hL : L.NeBot := by
    refine forall_mem_nonempty_iff_neBot.mp fun S hS ↦ ?_
    rcases mem_inf_iff.mp hS with ⟨A, hA, B, hB, hAB⟩
    rcases mem_comap.mp hA with ⟨W, hW, hWA⟩
    obtain ⟨n, hdnW, hnB⟩ := ((mapClusterPt_iff_frequently.mp hg W hW).and_eventually hB).exists
    exact ⟨n, hAB ▸ ⟨hWA hdnW, hnB⟩⟩
  let u : Ultrafilter ℕ := Ultrafilter.of L
  have huL : (u : Filter ℕ) ≤ L := Ultrafilter.of_le L
  have hu_cof : (u : Filter ℕ) ≤ Filter.cofinite :=
    huL.trans (inf_le_right.trans_eq Nat.cofinite_eq_atTop.symm)
  have hd_tendsto : Tendsto d u (𝓝 g) := tendsto_iff_comap.mpr (huL.trans inf_le_left)
  exact ⟨u, ultrafilter_mem_remainderSet_iff_le_cofinite.mpr hu_cof,
    ⟨fun f ↦ ⟨g f, (tendsto_pi_nhds.mp hd_tendsto) f⟩⟩⟩

/-- **Ginsburg--Saks equivalence (1975)**: for any topological space $X$ in universe `u`, every
power `ι → X` (`ι : Type u`) is countably compact if and only if $X$ is $u$-compact for some free
ultrafilter $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$. -/
theorem forall_countablyCompactSpace_fun_iff_exists_ultrafilterCompactSpace
    {X : Type u} [TopologicalSpace X] :
    (∀ ι : Type u, CountablyCompactSpace (ι → X)) ↔
      ∃ u ∈ Ultrafilter.remainderSet ℕ, UltrafilterCompactSpace u X :=
  ⟨fun h ↦
    have : CountablyCompactSpace ((ℕ → X) → X) := h (ℕ → X)
    exists_ultrafilterCompactSpace_of_countablyCompactSpace_power,
    fun ⟨_, hu, hX⟩ ι ↦
      have : UltrafilterCompactSpace _ X := hX
      countablyCompactSpace_fun_of_ultrafilterCompactSpace_mem_remainderSet (ι := ι) hu⟩

end GinsburgSaks

/-! ### 4. Domain-authentic positive and sharpness witnesses -/

section Witnesses

/-- The compact Hausdorff unit interval $[0, 1]$ is $u$-compact for every ultrafilter
$u \in \beta\mathbb{N}$. -/
theorem ultrafilterCompactSpace_unitInterval (u : Ultrafilter ℕ) :
    UltrafilterCompactSpace u unitInterval :=
  inferInstance

/-- The compact Hausdorff unit interval $[0, 1]$ is $\omega$-limit point compact. -/
theorem omegaLimitPointCompactSpace_unitInterval :
    OmegaLimitPointCompactSpace unitInterval :=
  omegaLimitPointCompactSpace_of_countablyCompactSpace

/-- Every Cartesian power `ι → unitInterval` of $[0, 1]$ is $\omega$-bounded. -/
theorem omegaBoundedSpace_fun_unitInterval (ι : Type*) :
    OmegaBoundedSpace (ι → unitInterval) :=
  omegaBoundedSpace_pi fun _ ↦ omegaBoundedSpace_unitInterval

/-- The discrete space $\mathbb{N}$ is not $\omega$-limit point compact. -/
theorem not_omegaLimitPointCompactSpace_nat : ¬ OmegaLimitPointCompactSpace ℕ := fun h ↦ by
  obtain ⟨k, hk⟩ := h.exists_isOmegaLimitPt univ infinite_univ
  exact isOmegaLimitPt_iff.mp hk {k} (isOpen_discrete {k}) (mem_singleton k)
    ((finite_singleton k).subset inter_subset_left)

/-- Sharpness witness on discrete $\mathbb{N}$: for any free ultrafilter $u$ on $\mathbb{N}$
($(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$), $\mathbb{N}$ is not $u$-compact. -/
theorem not_ultrafilterCompactSpace_nat_of_le_cofinite {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ Filter.cofinite) : ¬ UltrafilterCompactSpace u ℕ := fun h ↦
  not_omegaLimitPointCompactSpace_nat
    (@UltrafilterCompactSpace.omegaLimitPointCompactSpace_of_le_cofinite u ℕ _ h hu)

/-- For every free ultrafilter $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$, discrete
$\mathbb{N}$ is not $u$-compact. -/
theorem not_ultrafilterCompactSpace_nat_of_mem_remainderSet {u : Ultrafilter ℕ}
    (hu : u ∈ Ultrafilter.remainderSet ℕ) : ¬ UltrafilterCompactSpace u ℕ :=
  not_ultrafilterCompactSpace_nat_of_le_cofinite
    (ultrafilter_mem_remainderSet_iff_le_cofinite.mp hu)

/-- Concrete non-existence witness: discrete $\mathbb{N}$ is not `Filter.hyperfilter ℕ`-compact. -/
theorem not_ultrafilterCompactSpace_hyperfilter_nat :
    ¬ UltrafilterCompactSpace (Filter.hyperfilter ℕ) ℕ :=
  not_ultrafilterCompactSpace_nat_of_le_cofinite Filter.hyperfilter_le_cofinite

/-- Sharpness of the non-principal hypothesis: discrete $\mathbb{N}$ is `pure 0`-compact despite
failing to be countably compact. -/
theorem ultrafilterCompactSpace_pure_zero_nat :
    UltrafilterCompactSpace (pure 0) ℕ :=
  ultrafilterCompactSpace_pure 0 ℕ

/-- Non-$T_1$ sharpness witness: the product `ℕ × WithTopology Bool ⊤` of discrete $\mathbb{N}$
with the two-point indiscrete space is not $\omega$-limit point compact (whereas
`TopologicalSpace.limitPointCompactSpace_nat_prod_indiscreteBool` shows it is limit point
compact). -/
theorem not_omegaLimitPointCompactSpace_nat_prod_indiscreteBool :
    ¬ OmegaLimitPointCompactSpace (ℕ × WithTopology Bool ⊤) := fun h ↦
  not_countablyCompactSpace_nat_prod_indiscreteBool
    (omegaLimitPointCompactSpace_iff_countablyCompactSpace.mp h)

/-- There exists a nontrivial topological space that is limit point compact yet neither $T_1$ nor
$\omega$-limit point compact, witnessed by `ℕ × WithTopology Bool ⊤`. -/
theorem exists_limitPointCompactSpace_not_omegaLimitPointCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @LimitPointCompactSpace X t ∧ ¬ @T1Space X t ∧
        ¬ @OmegaLimitPointCompactSpace X t :=
  ⟨ℕ × WithTopology Bool ⊤, inferInstance,
    ⟨(0, WithTopology.toTopology ⊤ false), (1, WithTopology.toTopology ⊤ false),
      fun h ↦ Nat.zero_ne_one (congrArg Prod.fst h)⟩,
    limitPointCompactSpace_nat_prod_indiscreteBool,
    not_t1Space_nat_prod_indiscreteBool,
    not_omegaLimitPointCompactSpace_nat_prod_indiscreteBool⟩

end Witnesses

end TopologicalSpace

end
