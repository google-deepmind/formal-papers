module

public import PaperLib.Topology.UniformSpace.ConvergenceSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Pretopological Convergence Spaces and Separation Axioms

This module develops vicinity filters, Kent pretopological convergence spaces, and the $T_1$ and
Hausdorff ($T_2$) separation axioms for Choquet–Beattie–Butzmann filter convergence spaces
(`PaperLib.ConvergenceSpace`). We characterize pretopological convergence spaces via convergence of
the vicinity filter, establish compatibility of pretopologicality, `IsT1`, and `IsHausdorff` with
`PaperLib.ConvergenceSpace.ofTopologicalSpace`, prove permanence under injective continuous maps,
point-separating initial (`induced`) structures, products, continuous-convergence function spaces
(`PaperLib.ConvergenceSpace.ContinuousMap`), and proper-filter equalizer limits, and construct
`[Nontrivial]` witnesses on $\mathbb{Z}$, `CofiniteTopology ℤ`, and $\mathbb{R}$ separating the
hierarchy.

## Main definitions

- `PaperLib.ConvergenceSpace.vicinity`, `PaperLib.ConvergenceSpace.instNeBotVicinity`: vicinity
  filter at a point and properness.
- `PaperLib.ConvergenceSpace.IsPretopological`, `PaperLib.ConvergenceSpace.IsChoquet`,
  `PaperLib.ConvergenceSpace.IsT1`, `PaperLib.ConvergenceSpace.IsHausdorff`: Kent
  pretopological, Choquet (pseudotopological), $T_1$, and Hausdorff ($T_2$) convergence space
  classes.
- `PaperLib.ConvergenceSpace.finiteSupportConvergenceInt`: finite-support non-pretopological
  convergence space on $\mathbb{Z}$.

## Main results

- `PaperLib.ConvergenceSpace.mem_vicinity_iff`,
  `PaperLib.ConvergenceSpace.converges_iff_le_vicinity`,
  `PaperLib.ConvergenceSpace.isPretopological_iff_forall_converges_iff_le_vicinity`,
  `PaperLib.ConvergenceSpace.sSup_converges`,
  `PaperLib.ConvergenceSpace.isPretopological_iff_sSup_converges`,
  `PaperLib.ConvergenceSpace.isChoquet_iff`,
  `PaperLib.ConvergenceSpace.instIsChoquetOfIsPretopological`,
  `PaperLib.ConvergenceSpace.vicinity_ofTopologicalSpace`,
  `PaperLib.ConvergenceSpace.isPretopological_ofTopologicalSpace`: vicinity filter, Kent
  pretopological and Choquet characterizations, and neighborhood compatibility.
- `PaperLib.ConvergenceSpace.converges_pure_iff`, `PaperLib.ConvergenceSpace.converges_unique`,
  `PaperLib.ConvergenceSpace.isT1_ofTopologicalSpace_iff`,
  `PaperLib.ConvergenceSpace.isHausdorff_ofTopologicalSpace_iff`: $T_1$ and Hausdorff ($T_2$)
  characterizations and equivalence with `T1Space` and `T2Space`.
- `PaperLib.ConvergenceSpace.instIsT1OfIsHausdorff`,
  `PaperLib.ConvergenceSpace.IsContinuous.isT1_of_injective`,
  `PaperLib.ConvergenceSpace.IsContinuous.isHausdorff_of_injective`,
  `PaperLib.ConvergenceSpace.isT1_induced_of_separatesPoints`,
  `PaperLib.ConvergenceSpace.isHausdorff_induced_of_separatesPoints`,
  `PaperLib.ConvergenceSpace.instIsT1Prod`, `PaperLib.ConvergenceSpace.instIsHausdorffProd`,
  `PaperLib.ConvergenceSpace.instIsT1ContinuousMap`,
  `PaperLib.ConvergenceSpace.instIsHausdorffContinuousMap`,
  `PaperLib.ConvergenceSpace.eq_of_eventuallyEq_of_converges`: permanence and equalizer limit
  closure.
- `PaperLib.ConvergenceSpace.not_isPretopological_finiteSupportConvergenceInt`,
  `PaperLib.ConvergenceSpace.finiteSupportConvergenceInt_ne_ofTopologicalSpace`,
  `PaperLib.ConvergenceSpace.isT1_cofiniteTopology_int`,
  `PaperLib.ConvergenceSpace.not_isHausdorff_cofiniteTopology_int`,
  `PaperLib.ConvergenceSpace.isHausdorff_ofTopologicalSpace_real`: non-topological and
  separation-hierarchy witnesses on $\mathbb{Z}$ and $\mathbb{R}$.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, 2002, doi:10.1007/978-94-015-9942-9.
- N. Bourbaki, *General Topology*, Springer, 1989 (original 1966),
  doi:10.1007/978-3-642-61703-4.
- D. C. Kent, *Convergence functions and their related topologies*, Fund. Math. **54** (1964),
  125–133, doi:10.4064/fm-54-2-125-133.
-/

public section

universe u v

namespace PaperLib.ConvergenceSpace

/-! ### Vicinity filters and Kent pretopological convergence spaces -/

section Vicinity

variable {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]

/-- The *vicinity filter* $\mathcal{V}(x)$ at a point $x$ of a convergence space $X$ is the
supremum `sSup` of all convergent filters at $x$ in the filter refinement lattice `Filter X`.
Since $\mathfrak{y} \le \mathfrak{x}$ in `Filter X` means $\mathfrak{x}.\mathrm{sets} \subseteq
\mathfrak{y}.\mathrm{sets}$, the sets belonging to `vicinity x` form the intersection of all
filters on $X$ converging to $x$. -/
@[expose] def vicinity (x : X) : Filter X := sSup {𝔵 : Filter X | Converges 𝔵 x}

/-- Unfolding equation for `ConvergenceSpace.vicinity`. -/
lemma vicinity_def (x : X) : vicinity x = sSup {𝔵 : Filter X | Converges 𝔵 x} := rfl

/-- A set $s$ belongs to `vicinity x` if and only if $s$ belongs to every filter on $X$
converging to $x$. -/
@[grind =]
lemma mem_vicinity_iff {x : X} {s : Set X} :
    s ∈ vicinity x ↔ ∀ 𝔵 : Filter X, Converges 𝔵 x → s ∈ 𝔵 := by
  rw [vicinity_def, Filter.mem_sSup]
  rfl

/-- Every filter converging to $x$ refines the vicinity filter `vicinity x`. -/
lemma Converges.le_vicinity {𝔵 : Filter X} {x : X} (h : Converges 𝔵 x) :
    𝔵 ≤ vicinity x := by
  rw [vicinity_def]
  exact le_sSup h

/-- For every point $x$ in a convergence space, `pure x` refines `vicinity x`. -/
lemma pure_le_vicinity (x : X) : pure x ≤ vicinity x := (converges_pure x).le_vicinity

/-- The vicinity filter `vicinity x` at any point $x$ of a convergence space is proper. -/
instance instNeBotVicinity (x : X) : (vicinity x).NeBot :=
  Filter.pure_neBot.mono (pure_le_vicinity x)

/-- Every continuous map $f : X \to Y$ between convergence spaces sends `vicinity x` into a
refinement of `vicinity (f x)`. -/
lemma IsContinuous.map_vicinity_le {f : X → Y} (hf : IsContinuous f) (x : X) :
    Filter.map f (vicinity x) ≤ vicinity (f x) := by
  intro s hs
  rw [Filter.mem_map, mem_vicinity_iff]
  exact fun 𝔵 h𝔵 ↦ ((isContinuous_iff f).mp hf 𝔵 x h𝔵).le_vicinity hs

end Vicinity

/-- A convergence space $X$ is *pretopological* (in the sense of Kent) if at every point $x \in X$,
the vicinity filter `vicinity x` itself converges to $x$. -/
class IsPretopological (X : Type u) [ConvergenceSpace X] : Prop where
  /-- At every point $x \in X$, the vicinity filter `vicinity x` converges to $x$. -/
  converges_vicinity : ∀ x : X, Converges (vicinity x) x

section Pretopological

variable {X : Type u} [ConvergenceSpace X]

/-- A convergence space $X$ is pretopological if and only if `vicinity x` converges to $x$ for
every $x \in X$. -/
@[grind =]
lemma isPretopological_iff : IsPretopological X ↔ ∀ x : X, Converges (vicinity x) x :=
  ⟨fun h ↦ h.converges_vicinity, fun h ↦ ⟨h⟩⟩

/-- In a pretopological convergence space, `vicinity x` converges to $x$ for every $x \in X$. -/
lemma converges_vicinity [IsPretopological X] (x : X) : Converges (vicinity x) x :=
  IsPretopological.converges_vicinity x

/-- In a pretopological convergence space, a filter $\mathfrak{x}$ converges to $x$ if and only if
$\mathfrak{x}$ refines `vicinity x`. -/
lemma converges_iff_le_vicinity [IsPretopological X] (𝔵 : Filter X) (x : X) :
    Converges 𝔵 x ↔ 𝔵 ≤ vicinity x :=
  ⟨Converges.le_vicinity, (converges_vicinity x).of_le⟩

/-- A convergence space $X$ is pretopological if and only if at every point $x \in X$, convergence
to $x$ coincides with refinement of `vicinity x`. -/
lemma isPretopological_iff_forall_converges_iff_le_vicinity :
    IsPretopological X ↔
      ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x ↔ 𝔵 ≤ vicinity x :=
  ⟨fun h 𝔵 x ↦ @converges_iff_le_vicinity X _ h 𝔵 x,
    fun h ↦ ⟨fun x ↦ (h (vicinity x) x).mpr le_rfl⟩⟩

/-- In a pretopological `ConvergenceSpace` $X$, convergence to any point $x \in X$ is closed under
arbitrary suprema `sSup` of filter families on $X$. -/
lemma sSup_converges [IsPretopological X] {Φ : Set (Filter X)} {x : X}
    (hΦ : ∀ 𝔵 ∈ Φ, Converges 𝔵 x) :
    Converges (sSup Φ) x :=
  (converges_iff_le_vicinity (sSup Φ) x).mpr (sSup_le fun 𝔵 h𝔵 ↦ (hΦ 𝔵 h𝔵).le_vicinity)

/-- A `ConvergenceSpace` $X$ satisfies `PaperLib.ConvergenceSpace.IsPretopological` iff convergence
at every point $x \in X$ is closed under arbitrary filter suprema `sSup`. -/
lemma isPretopological_iff_sSup_converges :
    IsPretopological X ↔ ∀ {Φ : Set (Filter X)} {x : X},
      (∀ 𝔵 ∈ Φ, Converges 𝔵 x) → Converges (sSup Φ) x := by
  refine ⟨fun h {_ _} hΦ ↦ @sSup_converges X _ h _ _ hΦ, fun h ↦ ?_⟩
  rw [isPretopological_iff]
  intro x
  rw [vicinity_def]
  exact h fun _ h𝔵 ↦ h𝔵

end Pretopological

/-- A `ConvergenceSpace` $X$ is a *Choquet* (or *pseudotopological*) convergence space if a filter
$\mathfrak{x}$ converges to $x \in X$ whenever every ultrafilter finer than $\mathfrak{x}$
converges to $x$. -/
class IsChoquet (X : Type u) [ConvergenceSpace X] : Prop where
  /-- Ultrafilter determination of convergence: if every ultrafilter $\mathcal{U} \le \mathfrak{x}$
  converges to $x$, then $\mathfrak{x}$ converges to $x$. -/
  converges_of_ultrafilter : ∀ {𝔵 : Filter X} {x : X},
    (∀ U : Ultrafilter X, (U : Filter X) ≤ 𝔵 → Converges (U : Filter X) x) → Converges 𝔵 x

section Choquet

variable {X : Type u} [ConvergenceSpace X]

/-- Unfolding characterization of `PaperLib.ConvergenceSpace.IsChoquet`. -/
@[grind =]
lemma isChoquet_iff : IsChoquet X ↔ ∀ {𝔵 : Filter X} {x : X},
    (∀ U : Ultrafilter X, (U : Filter X) ≤ 𝔵 → Converges (U : Filter X) x) → Converges 𝔵 x :=
  ⟨fun h {_ _} hx ↦ h.converges_of_ultrafilter hx, fun h ↦ ⟨h⟩⟩

/-- Every pretopological `ConvergenceSpace` is a Choquet (pseudotopological) convergence space. -/
instance instIsChoquetOfIsPretopological [IsPretopological X] : IsChoquet X where
  converges_of_ultrafilter {𝔵 x} hx := by
    let Φ : Set (Filter X) := {G : Filter X | ∃ U : Ultrafilter X, (U : Filter X) = G ∧ G ≤ 𝔵}
    have hΦ : ∀ G ∈ Φ, Converges G x := fun _ ⟨U, hU, hU𝔵⟩ ↦ hU ▸ hx U (hU.symm ▸ hU𝔵)
    have hle : 𝔵 ≤ sSup Φ := fun s hs ↦ Filter.mem_iff_ultrafilter.mpr fun U hU𝔵 ↦
      Filter.mem_sSup.mp hs U ⟨U, rfl, hU𝔵⟩
    exact (sSup_converges hΦ).of_le hle

end Choquet

section PretopologicalTopological

/-- In `ofTopologicalSpace T` for a topological space $T$, `vicinity x` coincides with `nhds x`. -/
@[simp, grind =]
lemma vicinity_ofTopologicalSpace {T : Type u} [TopologicalSpace T] (x : T) :
    @vicinity T (ofTopologicalSpace T) x = nhds x := by
  rw [@vicinity_def T (ofTopologicalSpace T)]
  simp only [converges_ofTopologicalSpace_iff]
  exact le_antisymm (sSup_le fun _ h ↦ Set.mem_ofPred.mp h) (le_sSup (Set.mem_ofPred.mpr le_rfl))

/-- Every neighborhood convergence space `ofTopologicalSpace T` of a topological space $T$ is
pretopological. -/
lemma isPretopological_ofTopologicalSpace (T : Type u) [TopologicalSpace T] :
    @IsPretopological T (ofTopologicalSpace T) := by
  rw [@isPretopological_iff T (ofTopologicalSpace T)]
  intro x
  rw [vicinity_ofTopologicalSpace, converges_ofTopologicalSpace_iff]

end PretopologicalTopological

/-! ### $T_1$ and Hausdorff ($T_2$) separation axioms -/

/-- A convergence space $X$ satisfies the *$T_1$ separation axiom* if principal filters converge
only to their generating points: whenever `pure x` converges to $y$, one has $x = y$. -/
class IsT1 (X : Type u) [ConvergenceSpace X] : Prop where
  /-- If the principal filter `pure x` converges to $y$, then $x = y$. -/
  eq_of_converges_pure : ∀ ⦃x y : X⦄, Converges (pure x) y → x = y

/-- A convergence space $X$ is *Hausdorff* ($T_2$) if every proper (`Filter.NeBot`) filter on $X$
converges to at most one point. -/
class IsHausdorff (X : Type u) [ConvergenceSpace X] : Prop where
  /-- Every proper (`Filter.NeBot`) filter on $X$ has at most one limit. -/
  eq_of_converges : ∀ ⦃𝔵 : Filter X⦄ [𝔵.NeBot] ⦃x y : X⦄,
    Converges 𝔵 x → Converges 𝔵 y → x = y

section SeparationAxioms

variable {X : Type u} [ConvergenceSpace X]

/-- A convergence space $X$ satisfies `IsT1` if and only if whenever `pure x` converges to $y$,
one has $x = y$. -/
@[grind =]
lemma isT1_iff : IsT1 X ↔ ∀ ⦃x y : X⦄, Converges (pure x) y → x = y :=
  ⟨fun h ↦ h.eq_of_converges_pure, fun h ↦ ⟨h⟩⟩

/-- In a $T_1$ convergence space, `pure x` converges to $y$ if and only if $x = y$. -/
@[simp, grind =]
lemma converges_pure_iff [IsT1 X] {x y : X} : Converges (pure x) y ↔ x = y :=
  ⟨fun h ↦ IsT1.eq_of_converges_pure h, fun h ↦ h ▸ converges_pure y⟩

/-- A convergence space $X$ is Hausdorff if and only if every proper (`Filter.NeBot`) filter on
$X$ converges to at most one point. -/
@[grind =]
lemma isHausdorff_iff :
    IsHausdorff X ↔ ∀ (𝔵 : Filter X), 𝔵.NeBot →
      ∀ ⦃x y : X⦄, Converges 𝔵 x → Converges 𝔵 y → x = y :=
  ⟨fun h 𝔵 hne _ _ hx hy ↦ @IsHausdorff.eq_of_converges X _ h 𝔵 hne _ _ hx hy,
    fun h ↦ ⟨fun {𝔵} [hne : 𝔵.NeBot] {_ _} hx hy ↦ h 𝔵 hne hx hy⟩⟩

/-- Uniqueness of proper filter limits in a Hausdorff convergence space. -/
lemma converges_unique [IsHausdorff X] {𝔵 : Filter X} [𝔵.NeBot] {x y : X}
    (hx : Converges 𝔵 x) (hy : Converges 𝔵 y) : x = y :=
  IsHausdorff.eq_of_converges hx hy

end SeparationAxioms

section TopologicalSeparation

/-- The neighborhood convergence space `ofTopologicalSpace T` of a topological space $T$ satisfies
`ConvergenceSpace.IsT1` if and only if $T$ is a $T_1$ topological space (`T1Space`). -/
@[grind =]
lemma isT1_ofTopologicalSpace_iff (T : Type u) [TopologicalSpace T] :
    @IsT1 T (ofTopologicalSpace T) ↔ _root_.T1Space T := by
  rw [@isT1_iff T (ofTopologicalSpace T), t1Space_iff_specializes_imp_eq]
  simp only [converges_ofTopologicalSpace_iff, ← specializes_iff_pure]

/-- The neighborhood convergence space `ofTopologicalSpace T` of a topological space $T$ satisfies
`ConvergenceSpace.IsHausdorff` if and only if $T$ is a Hausdorff topological space (`T2Space`). -/
@[grind =]
lemma isHausdorff_ofTopologicalSpace_iff (T : Type u) [TopologicalSpace T] :
    @IsHausdorff T (ofTopologicalSpace T) ↔ _root_.T2Space T := by
  rw [@isHausdorff_iff T (ofTopologicalSpace T), t2_iff_nhds]
  simp only [converges_ofTopologicalSpace_iff]
  exact ⟨fun h x y hne ↦ h (nhds x ⊓ nhds y) hne inf_le_left inf_le_right,
    fun h 𝔵 hne x y hx hy ↦ h (hne.mono (le_inf hx hy))⟩

end TopologicalSeparation

/-! ### Permanence properties and equalizer limit closure -/

section Permanence

variable {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]

/-- Every Hausdorff convergence space is $T_1$, since principal filters are proper. -/
instance instIsT1OfIsHausdorff [IsHausdorff X] : IsT1 X where
  eq_of_converges_pure {x _} hx := converges_unique (converges_pure x) hx

/-- Every subsingleton convergence space is Hausdorff. -/
instance instIsHausdorffOfSubsingleton [Subsingleton X] : IsHausdorff X where
  eq_of_converges {_} _ {x y} _ _ := Subsingleton.elim x y

/-- Pullback of `IsT1` along an injective continuous map of convergence spaces. -/
lemma IsContinuous.isT1_of_injective {f : X → Y} [IsT1 Y]
    (hf : IsContinuous f) (hinj : Function.Injective f) : IsT1 X where
  eq_of_converges_pure {x y} hxy := by
    have hmap := (isContinuous_iff f).mp hf (pure x) y hxy
    rw [Filter.map_pure, converges_pure_iff] at hmap
    exact hinj hmap

/-- Pullback of `IsHausdorff` along an injective continuous map of convergence spaces. -/
lemma IsContinuous.isHausdorff_of_injective {f : X → Y} [IsHausdorff Y]
    (hf : IsContinuous f) (hinj : Function.Injective f) : IsHausdorff X where
  eq_of_converges {𝔵} _ {x y} hx hy :=
    hinj (converges_unique ((isContinuous_iff f).mp hf 𝔵 x hx)
      ((isContinuous_iff f).mp hf 𝔵 y hy))

/-- Initial (`induced`) convergence spaces with respect to a point-separating family of maps into
$T_1$ convergence spaces are $T_1$. -/
lemma isT1_induced_of_separatesPoints {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] [∀ i, IsT1 (W i)] {g : ∀ i : ι, A → W i}
    (hsep : ∀ ⦃a₁ a₂ : A⦄, (∀ i : ι, g i a₁ = g i a₂) → a₁ = a₂) :
    @IsT1 A (induced g) := by
  rw [@isT1_iff A (induced g)]
  intro a₁ a₂ ha
  rw [converges_induced_iff] at ha
  refine hsep fun i ↦ ?_
  have hi := ha i
  rwa [Filter.map_pure, converges_pure_iff] at hi

/-- Initial (`induced`) convergence spaces with respect to a point-separating family of maps into
Hausdorff convergence spaces are Hausdorff. -/
lemma isHausdorff_induced_of_separatesPoints {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] [∀ i, IsHausdorff (W i)] {g : ∀ i : ι, A → W i}
    (hsep : ∀ ⦃a₁ a₂ : A⦄, (∀ i : ι, g i a₁ = g i a₂) → a₁ = a₂) :
    @IsHausdorff A (induced g) := by
  rw [@isHausdorff_iff A (induced g)]
  intro 𝔵 hne a₁ a₂ ha₁ ha₂
  rw [converges_induced_iff] at ha₁ ha₂
  have : 𝔵.NeBot := hne
  exact hsep fun i ↦ converges_unique (ha₁ i) (ha₂ i)

/-- The product of two $T_1$ convergence spaces is $T_1$. -/
instance instIsT1Prod [IsT1 X] [IsT1 Y] : IsT1 (X × Y) where
  eq_of_converges_pure {_ _} hpq := by
    rw [converges_prod_iff, Filter.map_pure, Filter.map_pure,
      converges_pure_iff, converges_pure_iff] at hpq
    exact Prod.ext hpq.1 hpq.2

/-- The product of two Hausdorff convergence spaces is Hausdorff. -/
instance instIsHausdorffProd [IsHausdorff X] [IsHausdorff Y] : IsHausdorff (X × Y) where
  eq_of_converges {_} _ {_ _} hp hq := by
    rw [converges_prod_iff] at hp hq
    exact Prod.ext (converges_unique hp.1 hq.1) (converges_unique hp.2 hq.2)

/-- If $Y$ is a $T_1$ convergence space, then `ContinuousMap X Y` is $T_1$ for every convergence
space $X$. -/
instance instIsT1ContinuousMap [IsT1 Y] : IsT1 (ContinuousMap X Y) where
  eq_of_converges_pure {f g} hfg := by
    refine DFunLike.ext f g fun x ↦ ?_
    have hx := (converges_continuousMap_iff (pure f) g).mp hfg (pure x) x (converges_pure x)
    rwa [Filter.pure_prod, Filter.map_map, Filter.map_pure, converges_pure_iff] at hx

/-- If $Y$ is a Hausdorff convergence space, then `ContinuousMap X Y` is Hausdorff for every
convergence space $X$. -/
instance instIsHausdorffContinuousMap [IsHausdorff Y] : IsHausdorff (ContinuousMap X Y) where
  eq_of_converges {𝔉} _ {f g} hf hg :=
    DFunLike.ext f g fun x ↦
      converges_unique
        ((converges_continuousMap_iff 𝔉 f).mp hf (pure x) x (converges_pure x))
        ((converges_continuousMap_iff 𝔉 g).mp hg (pure x) x (converges_pure x))

/-- Equalizer limit closure: if $f, g : X \to Y$ are continuous maps from a convergence space $X$
into a Hausdorff convergence space $Y$ that agree eventually along a proper filter $\mathfrak{x}$
converging to $x \in X$, then $f(x) = g(x)$. -/
lemma eq_of_eventuallyEq_of_converges [IsHausdorff Y] {f g : X → Y}
    (hf : IsContinuous f) (hg : IsContinuous g) {𝔵 : Filter X} [𝔵.NeBot] {x : X}
    (heq : f =ᶠ[𝔵] g) (hx : Converges 𝔵 x) : f x = g x := by
  have hf' := (isContinuous_iff f).mp hf 𝔵 x hx
  rw [Filter.map_congr heq] at hf'
  exact converges_unique hf' ((isContinuous_iff g).mp hg 𝔵 x hx)

end Permanence

/-! ### Non-pretopological and separation-hierarchy witnesses on $\mathbb{Z}$ and $\mathbb{R}$ -/

section Witnesses

/-- The *finite-support convergence space* on $\mathbb{Z}$: at nonzero $x$, a filter converges to
$x$ iff it refines `pure x`; at $0$, a filter converges to $0$ iff it contains some `Finset ℤ`. -/
@[expose, instance_reducible]
def finiteSupportConvergenceInt : ConvergenceSpace ℤ where
  converges := {p : Filter ℤ × ℤ |
    (p.2 ≠ 0 ∧ p.1 ≤ pure p.2) ∨ (p.2 = 0 ∧ ∃ s : Finset ℤ, (↑s : Set ℤ) ∈ p.1)}
  pure_converges x := Set.mem_ofPred.mpr <|
    (ne_or_eq x 0).elim (fun hx ↦ Or.inl ⟨hx, le_rfl⟩)
      (fun hx ↦ Or.inr ⟨hx, {x}, Filter.mem_pure.mpr
        (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩)
  converges_of_le h₁ h₂ := Set.mem_ofPred.mpr <|
    (Set.mem_ofPred.mp h₁).imp (fun ⟨hx, hle⟩ ↦ ⟨hx, h₂.trans hle⟩)
      (fun ⟨hx, s, hs⟩ ↦ ⟨hx, s, h₂ hs⟩)
  sup_converges h₁ h₂ := Set.mem_ofPred.mpr <|
    match Set.mem_ofPred.mp h₁, Set.mem_ofPred.mp h₂ with
    | Or.inl ⟨hx, hle₁⟩, Or.inl ⟨_, hle₂⟩ => Or.inl ⟨hx, sup_le hle₁ hle₂⟩
    | Or.inl ⟨hx, _⟩, Or.inr ⟨hx₀, _⟩ => absurd hx₀ hx
    | Or.inr ⟨hx, _⟩, Or.inl ⟨hx₀, _⟩ => absurd hx hx₀
    | Or.inr ⟨hx, s₁, hs₁⟩, Or.inr ⟨_, s₂, hs₂⟩ =>
      Or.inr ⟨hx, s₁ ∪ s₂, Finset.coe_union s₁ s₂ ▸ Filter.mem_sup.mpr
        ⟨Filter.mem_of_superset hs₁ Set.subset_union_left,
          Filter.mem_of_superset hs₂ Set.subset_union_right⟩⟩

/-- Unfolding equation for `ConvergenceSpace.finiteSupportConvergenceInt`. -/
lemma finiteSupportConvergenceInt_def :
    finiteSupportConvergenceInt =
      { converges := {p : Filter ℤ × ℤ |
          (p.2 ≠ 0 ∧ p.1 ≤ pure p.2) ∨
            (p.2 = 0 ∧ ∃ s : Finset ℤ, (↑s : Set ℤ) ∈ p.1)}
        pure_converges := fun x ↦ Set.mem_ofPred.mpr <|
          (ne_or_eq x 0).elim (fun hx ↦ Or.inl ⟨hx, le_rfl⟩)
            (fun hx ↦ Or.inr ⟨hx, {x}, Filter.mem_pure.mpr
              (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩)
        converges_of_le := fun h₁ h₂ ↦ Set.mem_ofPred.mpr <|
          (Set.mem_ofPred.mp h₁).imp (fun ⟨hx, hle⟩ ↦ ⟨hx, h₂.trans hle⟩)
            (fun ⟨hx, s, hs⟩ ↦ ⟨hx, s, h₂ hs⟩)
        sup_converges := fun h₁ h₂ ↦ Set.mem_ofPred.mpr <|
          match Set.mem_ofPred.mp h₁, Set.mem_ofPred.mp h₂ with
          | Or.inl ⟨hx, hle₁⟩, Or.inl ⟨_, hle₂⟩ => Or.inl ⟨hx, sup_le hle₁ hle₂⟩
          | Or.inl ⟨hx, _⟩, Or.inr ⟨hx₀, _⟩ => absurd hx₀ hx
          | Or.inr ⟨hx, _⟩, Or.inl ⟨hx₀, _⟩ => absurd hx hx₀
          | Or.inr ⟨hx, s₁, hs₁⟩, Or.inr ⟨_, s₂, hs₂⟩ =>
            Or.inr ⟨hx, s₁ ∪ s₂, Finset.coe_union s₁ s₂ ▸ Filter.mem_sup.mpr
              ⟨Filter.mem_of_superset hs₁ Set.subset_union_left,
                Filter.mem_of_superset hs₂ Set.subset_union_right⟩⟩ } := rfl

/-- Underlying convergence relation of `ConvergenceSpace.finiteSupportConvergenceInt`. -/
lemma finiteSupportConvergenceInt_converges :
    finiteSupportConvergenceInt.converges =
      {p : Filter ℤ × ℤ |
        (p.2 ≠ 0 ∧ p.1 ≤ pure p.2) ∨
          (p.2 = 0 ∧ ∃ s : Finset ℤ, (↑s : Set ℤ) ∈ p.1)} :=
  rfl

/- `grind norm` registers this characterization in `grind`'s normalizer (`grind =` erases the
class-typed argument `finiteSupportConvergenceInt` to `_` during pattern extraction). -/
/-- In `finiteSupportConvergenceInt` on $\mathbb{Z}$, a filter $\mathfrak{x}$ converges to $x$ if
and only if either $x \ne 0$ and $\mathfrak{x}$ refines `pure x`, or $x = 0$ and $\mathfrak{x}$
contains some `Finset ℤ`. -/
@[grind norm]
lemma converges_finiteSupportConvergenceInt_iff (𝔵 : Filter ℤ) (x : ℤ) :
    @Converges ℤ finiteSupportConvergenceInt 𝔵 x ↔
      (x ≠ 0 ∧ 𝔵 ≤ pure x) ∨ (x = 0 ∧ ∃ s : Finset ℤ, (↑s : Set ℤ) ∈ 𝔵) :=
  Iff.rfl

/-- In `finiteSupportConvergenceInt` on $\mathbb{Z}$, the vicinity filter at $0$ is $\top$, since
every `pure n` ($n \in \mathbb{Z}$) contains `{n}` and therefore converges to $0$. -/
lemma vicinity_zero_finiteSupportConvergenceInt :
    @vicinity ℤ finiteSupportConvergenceInt 0 = ⊤ := by
  refine le_antisymm le_top fun s hs ↦ ?_
  rw [@mem_vicinity_iff ℤ finiteSupportConvergenceInt] at hs
  exact Filter.mem_top.mpr <| Set.eq_univ_of_forall fun n ↦
    hs (pure n) ((converges_finiteSupportConvergenceInt_iff (pure n) 0).mpr
      (Or.inr ⟨rfl, {n}, by simp⟩))

/-- The finite-support convergence space on $\mathbb{Z}$ is not pretopological, because its
vicinity filter $\top$ at $0$ contains no finite subset of the infinite type $\mathbb{Z}$. -/
theorem not_isPretopological_finiteSupportConvergenceInt :
    ¬ @IsPretopological ℤ finiteSupportConvergenceInt := by
  rw [@isPretopological_iff ℤ finiteSupportConvergenceInt]
  intro h
  have h0 := h 0
  rw [vicinity_zero_finiteSupportConvergenceInt,
    converges_finiteSupportConvergenceInt_iff] at h0
  rcases h0 with ⟨hne, _⟩ | ⟨_, s, hs⟩
  · exact hne rfl
  · rw [Filter.mem_top] at hs
    exact Set.infinite_univ (hs ▸ s.finite_toSet)

/-- For every topology `t` on $\mathbb{Z}$, `finiteSupportConvergenceInt` is distinct from the
neighborhood convergence space `@ofTopologicalSpace ℤ t`. -/
theorem finiteSupportConvergenceInt_ne_ofTopologicalSpace (t : TopologicalSpace ℤ) :
    finiteSupportConvergenceInt ≠ @ofTopologicalSpace ℤ t := fun heq ↦
  not_isPretopological_finiteSupportConvergenceInt
    (heq ▸ @isPretopological_ofTopologicalSpace ℤ t)

/-- The finite-support convergence space on $\mathbb{Z}$ fails `IsT1`, since `pure 1` converges to
$0$. -/
theorem not_isT1_finiteSupportConvergenceInt :
    ¬ @IsT1 ℤ finiteSupportConvergenceInt := by
  rw [@isT1_iff ℤ finiteSupportConvergenceInt]
  exact fun h ↦ one_ne_zero <| h <|
    (converges_finiteSupportConvergenceInt_iff (pure 1) 0).mpr (Or.inr ⟨rfl, {1}, by simp⟩)

/-- The neighborhood convergence space of `CofiniteTopology ℤ` is pretopological. -/
theorem isPretopological_cofiniteTopology_int :
    @IsPretopological (CofiniteTopology ℤ) (ofTopologicalSpace (CofiniteTopology ℤ)) :=
  isPretopological_ofTopologicalSpace (CofiniteTopology ℤ)

/-- The neighborhood convergence space of `CofiniteTopology ℤ` satisfies `IsT1`. -/
theorem isT1_cofiniteTopology_int :
    @IsT1 (CofiniteTopology ℤ) (ofTopologicalSpace (CofiniteTopology ℤ)) := by
  rw [isT1_ofTopologicalSpace_iff]
  infer_instance

/-- The neighborhood convergence space of `CofiniteTopology ℤ` is not Hausdorff, since the
cofinite filter on `CofiniteTopology ℤ` is proper and converges both to `CofiniteTopology.of 0`
and to `CofiniteTopology.of 1`. -/
theorem not_isHausdorff_cofiniteTopology_int :
    ¬ @IsHausdorff (CofiniteTopology ℤ) (ofTopologicalSpace (CofiniteTopology ℤ)) := by
  rw [@isHausdorff_iff (CofiniteTopology ℤ) (ofTopologicalSpace (CofiniteTopology ℤ))]
  intro h
  have hinf : Infinite (CofiniteTopology ℤ) :=
    Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  have hne : (Filter.cofinite : Filter (CofiniteTopology ℤ)).NeBot :=
    @Filter.cofinite_neBot (CofiniteTopology ℤ) hinf
  have hc (n : ℤ) :
      @Converges (CofiniteTopology ℤ) (ofTopologicalSpace (CofiniteTopology ℤ))
        Filter.cofinite (CofiniteTopology.of n) := by
    rw [converges_ofTopologicalSpace_iff, CofiniteTopology.nhds_eq]
    exact le_sup_right
  exact zero_ne_one (CofiniteTopology.of.injective (h Filter.cofinite hne (hc 0) (hc 1)))

/-- The neighborhood convergence space `ofTopologicalSpace ℝ` of $\mathbb{R}$ is Hausdorff. -/
theorem isHausdorff_ofTopologicalSpace_real : @IsHausdorff ℝ (ofTopologicalSpace ℝ) := by
  rw [isHausdorff_ofTopologicalSpace_iff]
  infer_instance

/-- Non-vacuity witness: there exists a nontrivial pretopological convergence space. -/
theorem exists_nontrivial_isPretopological :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X, @IsPretopological X C :=
  ⟨ℝ, inferInstance, ofTopologicalSpace ℝ, isPretopological_ofTopologicalSpace ℝ⟩

/-- Non-tautology witness: there exists a nontrivial non-pretopological convergence space. -/
theorem exists_nontrivial_not_isPretopological :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X, ¬ @IsPretopological X C :=
  ⟨ℤ, inferInstance, finiteSupportConvergenceInt,
    not_isPretopological_finiteSupportConvergenceInt⟩

/-- Non-vacuity witness: there exists a nontrivial $T_1$ convergence space. -/
theorem exists_nontrivial_isT1 :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X, @IsT1 X C :=
  ⟨CofiniteTopology ℤ, CofiniteTopology.of.symm.nontrivial,
    ofTopologicalSpace (CofiniteTopology ℤ), isT1_cofiniteTopology_int⟩

/-- Non-tautology witness: there exists a nontrivial convergence space failing `IsT1`. -/
theorem exists_nontrivial_not_isT1 :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X, ¬ @IsT1 X C :=
  ⟨ℤ, inferInstance, finiteSupportConvergenceInt, not_isT1_finiteSupportConvergenceInt⟩

/-- Non-vacuity witness: there exists a nontrivial Hausdorff convergence space. -/
theorem exists_nontrivial_isHausdorff :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X, @IsHausdorff X C :=
  ⟨ℝ, inferInstance, ofTopologicalSpace ℝ, isHausdorff_ofTopologicalSpace_real⟩

/-- Non-tautology witness: there exists a nontrivial convergence space failing `IsHausdorff`. -/
theorem exists_nontrivial_not_isHausdorff :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X, ¬ @IsHausdorff X C :=
  ⟨CofiniteTopology ℤ, CofiniteTopology.of.symm.nontrivial,
    ofTopologicalSpace (CofiniteTopology ℤ), not_isHausdorff_cofiniteTopology_int⟩

/-- Strictness of the separation hierarchy: there exists a nontrivial pretopological $T_1$
convergence space that is not Hausdorff. -/
theorem exists_nontrivial_isT1_and_not_isHausdorff :
    ∃ X : Type, Nontrivial X ∧ ∃ C : ConvergenceSpace X,
      @IsPretopological X C ∧ @IsT1 X C ∧ ¬ @IsHausdorff X C :=
  ⟨CofiniteTopology ℤ, CofiniteTopology.of.symm.nontrivial,
    ofTopologicalSpace (CofiniteTopology ℤ), isPretopological_cofiniteTopology_int,
    isT1_cofiniteTopology_int, not_isHausdorff_cofiniteTopology_int⟩

end Witnesses

end PaperLib.ConvergenceSpace
