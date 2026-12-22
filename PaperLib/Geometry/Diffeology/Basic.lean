module

public import TauCeti.Geometry.Diffeology.Induced
public import TauCeti.Geometry.Diffeology.Prod
/-!
# Extremal Diffeologies, Coproducts, Products, Smooth Maps, and Diffeomorphisms

Foundational constructions and bundled morphisms for diffeological spaces, built on
`Mathlib.Geometry.Diffeology.Basic` and `TauCeti.Geometry.Diffeology`:

1. **Monotonicity of the D-topology and lattice endpoints**: `dTopology_mono`, plot and
   D-topology characterizations of the discrete (`⊥`) and coarse (`⊤`) diffeologies, mixin
   classes `IsDiscreteDiffeology` and `IsCoarseDiffeology`, and separation witnesses on `ℝ`.
2. **Indexed products and coproducts**: diffeologies on `∀ i, X i`, `Σ i, X i`, and `X ⊕ Y`,
   their universal smoothness properties, induction inclusions, and D-topologies.
3. **Bundled smooth maps (`DSmoothMap`)**: categorical constructors, universal product bijection
   `DSmoothMap.piEquiv`, and pointwise `AddCommGroup` and `Module ℝ` structures on `DSmoothMap X V`.
4. **Diffeomorphisms (`DDiffeomorph`, `X ≃ᵈ Y`)**: induction and subduction criteria, range
   corestriction of inductions, induced homeomorphisms, self-diffeomorphism group `Group (X ≃ᵈ X)`
   and faithful action on `X`, and structural product/coproduct diffeomorphisms.

## Main declarations

* `Diffeology.dTopology_mono`, `Diffeology.isPlot_bot_iff`, `Diffeology.dTopology_bot`,
  `Diffeology.IsDiscreteDiffeology`, `Diffeology.isPlot_top`, `Diffeology.isPlot_top_iff`,
  `Diffeology.dTopology_top`, `Diffeology.IsCoarseDiffeology`.
* `Diffeology.instDiffeologicalSpacePi`, `Diffeology.isPlotOn_pi_iff`,
  `Diffeology.instDiffeologicalSpaceSigma`, `Diffeology.isPlot_sigma_iff`,
  `Diffeology.instDiffeologicalSpaceSum`, `Diffeology.isPlot_sum_iff`.
* `Diffeology.DSmoothMap`, `Diffeology.DSmoothMap.piEquiv`.
* `Diffeology.DDiffeomorph` (`≃ᵈ`), `Diffeology.DDiffeomorph.smul_def`.
-/
@[expose] public section

noncomputable section

open Function Set TauCeti.Diffeology
open scoped ContDiff Topology
namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))
/-- Because `𝔼ⁿ` is connected, any map `p : 𝔼ⁿ → α` whose composites with smooth maps into open
neighborhoods of every point are constant is globally constant on `𝔼ⁿ`. -/
theorem eq_of_locally_contDiff_const {α : Type*} {n : ℕ} {p : 𝔼ⁿ → α}
    (hp : ∀ x : 𝔼ⁿ, ∃ u : Set 𝔼ⁿ, IsOpen u ∧ x ∈ u ∧
      ∀ {m : ℕ} {g : 𝔼ᵐ → 𝔼ⁿ}, (∀ y, g y ∈ u) → ContDiff ℝ ∞ g → ∀ a b, (p ∘ g) a = (p ∘ g) b)
    (z w : 𝔼ⁿ) : p z = p w := by
  have hball : ∀ x : 𝔼ⁿ, ∃ v : Set 𝔼ⁿ, IsOpen v ∧ x ∈ v ∧ ∀ y ∈ v, p y = p x := fun x ↦ by
    obtain ⟨u, hu, hxu, h⟩ := hp x
    obtain ⟨ε, hε, hbu⟩ := Metric.isOpen_iff.mp hu x hxu
    let φ := OpenPartialHomeomorph.univBall x ε
    have htarget : φ.target = Metric.ball x ε := OpenPartialHomeomorph.univBall_target x hε
    have hφu : ∀ y, φ y ∈ u := fun y ↦
      hbu (htarget ▸ φ.map_source (by simp [φ, OpenPartialHomeomorph.univBall_source]))
    have hconst := h hφu OpenPartialHomeomorph.contDiff_univBall
    refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun y hy ↦ ?_⟩
    exact (congrArg p (φ.right_inv (htarget ▸ hy))).symm.trans ((hconst (φ.symm y) (φ.symm x)).trans
      (congrArg p (φ.right_inv (htarget ▸ Metric.mem_ball_self hε))))
  let s : Set 𝔼ⁿ := {y | p y = p w}
  have hs_open : IsOpen s := isOpen_iff_forall_mem_open.mpr fun x hx ↦
    let ⟨v, hv, hxv, h⟩ := hball x; ⟨v, fun y hy ↦ (h y hy).trans hx, hv, hxv⟩
  have hsc_open : IsOpen sᶜ := isOpen_iff_forall_mem_open.mpr fun x hx ↦
    let ⟨v, hv, hxv, h⟩ := hball x; ⟨v, fun y hy hys ↦ hx ((h y hy).symm.trans hys), hv, hxv⟩
  rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hsc_open, hs_open⟩ with h_empty | h_univ
  · exact False.elim ((Set.ext_iff.mp h_empty w).mp rfl)
  · exact (Set.ext_iff.mp h_univ z).mpr trivial

/-! ### 1. D-topology monotonicity and extremal diffeologies -/

/-- Monotonicity of the D-topology: if `d₁ ≤ d₂`, then `@dTopology X d₁ ≤ @dTopology X d₂`. -/
theorem dTopology_mono {X : Type*} {d₁ d₂ : DiffeologicalSpace X} (h : d₁ ≤ d₂) :
    @dTopology X d₁ ≤ @dTopology X d₂ :=
  TopologicalSpace.le_def.mpr fun _ hu ↦ (@isOpen_iff_preimages_plots X d₁).mpr fun n p hp ↦
    (@isOpen_iff_preimages_plots X d₂).mp hu n p (DiffeologicalSpace.le_iff'.mp h n p hp)

@[instance_reducible]
private def constPlotsDiffeology (X : Type*) : DiffeologicalSpace X where
  plots n := {p : 𝔼ⁿ → X | ∀ z w, p z = p w}
  constant_plots _ _ _ := rfl
  plot_reparam hp _ _ _ := hp _ _
  locality hp z w := eq_of_locally_contDiff_const hp z w

private lemma bot_eq_constPlotsDiffeology (X : Type*) :
    (⊥ : DiffeologicalSpace X) = constPlotsDiffeology X := by
  refine (eq_bot_iff.mpr (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_)).symm
  have hp_const : ∀ z w, p z = p w := hp
  have hp_eq : p = fun _ ↦ p 0 := funext fun z ↦ hp_const z 0
  rw [hp_eq]; exact @isPlot_const X ⊥ n (p 0)

/-- In the discrete diffeology `⊥`, plots are precisely the globally constant maps. -/
@[simp, grind =] theorem isPlot_bot_iff {X : Type*} {n : ℕ} {p : 𝔼ⁿ → X} :
    @IsPlot X ⊥ n p ↔ ∀ z w, p z = p w := by rw [bot_eq_constPlotsDiffeology X]; rfl

/-- Every function out of `(X, ⊥)` into a diffeological space is smooth. -/
theorem dSmooth_bot {X Y : Type*} [DiffeologicalSpace Y] (f : X → Y) :
    @DSmooth X Y ⊥ ‹_› f := fun _ p hp ↦ by
  have hfp : f ∘ p = fun _ ↦ f (p 0) := funext fun z ↦ congrArg f (isPlot_bot_iff.mp hp z 0)
  rw [hfp]; exact isPlot_const

/-- The D-topology of the discrete diffeology `⊥` is the discrete topology `⊥`. -/
@[simp] theorem dTopology_bot {X : Type*} : @dTopology X ⊥ = ⊥ := by
  rw [eq_bot_iff, TopologicalSpace.le_def]; intro u _; rw [@isOpen_iff_preimages_plots X ⊥]
  intro n p hp
  have hp_eq : p = fun _ ↦ p 0 := funext fun z ↦ isPlot_bot_iff.mp hp z 0
  rw [hp_eq]
  by_cases h0 : p 0 ∈ u
  · convert isOpen_univ using 1; ext; simp [h0]
  · convert isOpen_empty using 1; ext; simp [h0]

/-- Predicate class asserting that `X` carries the discrete diffeology `⊥`. -/
class IsDiscreteDiffeology (X : Type*) [DiffeologicalSpace X] : Prop where
  /-- The ambient diffeology on `X` equals `⊥`. -/
  eq_bot : ‹DiffeologicalSpace X› = ⊥

/-- A diffeological space `X` is discrete if and only if its diffeology equals `⊥`. -/
@[simp, grind =] theorem isDiscreteDiffeology_iff_eq_bot {X : Type*} [d : DiffeologicalSpace X] :
    IsDiscreteDiffeology X ↔ d = ⊥ := ⟨fun h ↦ h.eq_bot, fun h ↦ ⟨h⟩⟩

/-- On a discrete diffeological space, plots are precisely the globally constant maps. -/
theorem IsDiscreteDiffeology.isPlot_iff {X : Type*} [DiffeologicalSpace X]
    [IsDiscreteDiffeology X] {n : ℕ} {p : 𝔼ⁿ → X} : IsPlot p ↔ ∀ z w, p z = p w := by
  rw [IsDiscreteDiffeology.eq_bot (X := X), isPlot_bot_iff]

/-- Every map out of a discrete diffeological space is smooth. -/
theorem IsDiscreteDiffeology.dSmooth {X Y : Type*} [DiffeologicalSpace X]
    [IsDiscreteDiffeology X] [DiffeologicalSpace Y] (f : X → Y) : DSmooth f := by
  rw [IsDiscreteDiffeology.eq_bot (X := X)]; exact dSmooth_bot f

/-- The D-topology of a discrete diffeological space is `⊥`. -/
theorem IsDiscreteDiffeology.dTopology_eq_bot {X : Type*} [DiffeologicalSpace X]
    [IsDiscreteDiffeology X] : (dTopology : TopologicalSpace X) = ⊥ := by
  rw [IsDiscreteDiffeology.eq_bot (X := X), dTopology_bot]

/-- Every subsingleton diffeological space is discrete. -/
instance instIsDiscreteDiffeologyOfSubsingleton {X : Type*} [DiffeologicalSpace X]
    [Subsingleton X] : IsDiscreteDiffeology X where
  eq_bot := by
    ext n p; rw [isPlot_bot_iff]; refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ?_⟩
    have hp : p = fun _ ↦ p 0 := funext fun z ↦ Subsingleton.elim (p z) (p 0)
    rw [hp]; exact isPlot_const

@[instance_reducible]
private def univPlotsDiffeology (X : Type*) : DiffeologicalSpace X where
  plots _ := univ
  constant_plots _ := trivial
  plot_reparam _ _ := trivial
  locality _ := trivial

private lemma top_eq_univPlotsDiffeology (X : Type*) :
    (⊤ : DiffeologicalSpace X) = univPlotsDiffeology X :=
  top_unique (DiffeologicalSpace.le_iff'.mpr fun _ _ _ ↦ trivial)

/-- Every parametrization `p : 𝔼ⁿ → X` is a plot of the coarse diffeology `⊤`. -/
@[simp] theorem isPlot_top {X : Type*} {n : ℕ} (p : 𝔼ⁿ → X) : @IsPlot X ⊤ n p := by
  rw [top_eq_univPlotsDiffeology X]; trivial

/-- Equivalence form of `isPlot_top`: being a plot of the coarse diffeology `⊤` is always true. -/
theorem isPlot_top_iff {X : Type*} {n : ℕ} {p : 𝔼ⁿ → X} : @IsPlot X ⊤ n p ↔ True :=
  iff_true_intro (isPlot_top p)

/-- Every function into `(X, ⊤)` from a diffeological space is smooth. -/
theorem dSmooth_top {X Y : Type*} [DiffeologicalSpace Y] (g : Y → X) :
    @DSmooth Y X ‹_› ⊤ g := fun _ _ _ ↦ isPlot_top _

/-- The D-topology of the coarse diffeology `⊤` is the indiscrete topology `⊤`. -/
@[simp] theorem dTopology_top {X : Type*} : @dTopology X ⊤ = ⊤ := by
  classical
  ext u; rw [TopologicalSpace.isOpen_top_iff]; refine ⟨fun hu ↦ ?_, ?_⟩
  · by_contra! h
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₀, hx₀⟩⟩ := And.intro h.1 (nonempty_compl.mpr h.2)
    let p : 𝔼¹ → X := fun z ↦ if z = 0 then x₁ else x₀
    have hpopen : IsOpen (p ⁻¹' u) := (@isOpen_iff_preimages_plots X ⊤).mp hu 1 p (isPlot_top p)
    have hpre : p ⁻¹' u = ({0} : Set 𝔼¹) := by
      ext z; by_cases hz : z = 0 <;> simp [p, hz, hx₁, show x₀ ∉ u from hx₀]
    exact not_isOpen_singleton (0 : 𝔼¹) (hpre ▸ hpopen)
  · rintro (rfl | rfl)
    · exact @isOpen_empty X (@dTopology X ⊤)
    · exact @isOpen_univ X (@dTopology X ⊤)

/-- Predicate class asserting that `X` carries the coarse (indiscrete) diffeology `⊤`. -/
class IsCoarseDiffeology (X : Type*) [DiffeologicalSpace X] : Prop where
  /-- The ambient diffeology on `X` equals `⊤`. -/
  eq_top : ‹DiffeologicalSpace X› = ⊤

/-- A diffeological space `X` is coarse if and only if its diffeology equals `⊤`. -/
@[simp, grind =] theorem isCoarseDiffeology_iff_eq_top {X : Type*} [d : DiffeologicalSpace X] :
    IsCoarseDiffeology X ↔ d = ⊤ := ⟨fun h ↦ h.eq_top, fun h ↦ ⟨h⟩⟩

/-- On a coarse diffeological space, every map `p : 𝔼ⁿ → X` is a plot. -/
theorem IsCoarseDiffeology.isPlot {X : Type*} [DiffeologicalSpace X] [IsCoarseDiffeology X]
    {n : ℕ} (p : 𝔼ⁿ → X) : IsPlot p := by
  rw [IsCoarseDiffeology.eq_top (X := X)]; exact isPlot_top p

/-- Every map into a coarse diffeological space is smooth. -/
theorem IsCoarseDiffeology.dSmooth {X Y : Type*} [DiffeologicalSpace X] [IsCoarseDiffeology X]
    [DiffeologicalSpace Y] (g : Y → X) : DSmooth g := by
  rw [IsCoarseDiffeology.eq_top (X := X)]; exact dSmooth_top g

/-- The D-topology of a coarse diffeological space is `⊤`. -/
theorem IsCoarseDiffeology.dTopology_eq_top {X : Type*} [DiffeologicalSpace X]
    [IsCoarseDiffeology X] : (dTopology : TopologicalSpace X) = ⊤ := by
  rw [IsCoarseDiffeology.eq_top (X := X), dTopology_top]

/-- Every subsingleton diffeological space is coarse. -/
instance instIsCoarseDiffeologyOfSubsingleton {X : Type*} [DiffeologicalSpace X]
    [Subsingleton X] : IsCoarseDiffeology X where
  eq_top := by
    ext n p; simp only [isPlot_top, iff_true]
    have hp : p = fun _ ↦ p 0 := funext fun z ↦ Subsingleton.elim (p z) (p 0)
    rw [hp]; exact isPlot_const

/-- Equipped with its standard smooth diffeology, `ℝ` is not discrete. -/
theorem not_isDiscreteDiffeology_real : ¬ IsDiscreteDiffeology ℝ := fun h ↦ by
  let p : 𝔼¹ → ℝ := EuclideanSpace.proj 0
  have hp : IsPlot p := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot
  have hconst := h.isPlot_iff.mp hp 0 (EuclideanSpace.single 0 1)
  simp [p] at hconst

/-- Equipped with its standard smooth diffeology, `ℝ` is not coarse. -/
theorem not_isCoarseDiffeology_real : ¬ IsCoarseDiffeology ℝ := fun h ↦ by
  classical
  let q : 𝔼¹ → ℝ := fun z ↦ if z = 0 then 1 else 0
  have hopen : IsOpen (q ⁻¹' ({0}ᶜ : Set ℝ)) :=
    (h.isPlot q).contDiff.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hpre : q ⁻¹' ({0}ᶜ : Set ℝ) = ({0} : Set 𝔼¹) := by
    ext z; by_cases hz : z = 0 <;> simp [q, hz]
  exact not_isOpen_singleton (0 : 𝔼¹) (hpre ▸ hopen)

/-- Non-vacuity witness on `ℝ`: `ℝ` admits a discrete diffeology. -/
theorem exists_diffeology_isDiscreteDiffeology_real :
    ∃ d : DiffeologicalSpace ℝ, @IsDiscreteDiffeology ℝ d := ⟨⊥, @IsDiscreteDiffeology.mk ℝ ⊥ rfl⟩

/-- Non-vacuity witness on `ℝ`: `ℝ` admits a coarse diffeology. -/
theorem exists_diffeology_isCoarseDiffeology_real :
    ∃ d : DiffeologicalSpace ℝ, @IsCoarseDiffeology ℝ d := ⟨⊤, @IsCoarseDiffeology.mk ℝ ⊤ rfl⟩
/-! ### 2. Indexed products, indexed coproducts, and binary coproducts -/
section Pi
variable {ι : Type*} {X : ι → Type*} [∀ i, DiffeologicalSpace (X i)]

/-- Indexed product diffeology on `∀ i, X i`: plots are coordinatewise plots. -/
instance instDiffeologicalSpacePi : DiffeologicalSpace (∀ i, X i) :=
  DiffeologicalSpace.ofCorePlotsOn {
    isPlotOn := fun {_ u} _ p ↦ ∀ i, IsPlotOn u (fun z ↦ p z i)
    isPlotOn_congr := fun _ _ _ h ↦ forall_congr' fun i ↦
      ⟨fun hp ↦ hp.congr fun z hz ↦ congr_fun (h hz) i,
       fun hp ↦ hp.congr fun z hz ↦ congr_fun (h.symm hz) i⟩
    isPlot := fun p ↦ ∀ i, IsPlot (fun z ↦ p z i)
    isPlotOn_univ := by simp only [isPlotOn_univ_iff, implies_true]
    isPlot_const := fun _ _ ↦ isPlot_const
    isPlotOn_reparam := fun _ _ _ h hp hf i ↦ (hp i).comp_contDiffOn hf h
    locality := fun _ _ hp i ↦ isPlotOn_of_locally fun z hz ↦
      let ⟨v, hv, hzv, h⟩ := hp z hz; ⟨v, hv, hzv, (h i).mono inter_subset_right⟩ }

/-- A parametrization into `∀ i, X i` is a plot if and only if each coordinate map is a plot. -/
@[simp, grind =] theorem isPlot_pi_iff {n : ℕ} {p : 𝔼ⁿ → ∀ i, X i} :
    IsPlot p ↔ ∀ i, IsPlot (fun z ↦ p z i) := Iff.rfl

/-- The indexed product diffeology equals `⨅ i, inducedDiffeology (Function.eval i)`. -/
theorem pi_eq_iInf_induced :
    (instDiffeologicalSpacePi : DiffeologicalSpace (∀ i, X i)) =
      ⨅ i, inducedDiffeology (Function.eval i) := by
  ext n p
  simp only [isPlot_pi_iff, DiffeologicalSpace.isPlot_iInf_iff, isPlot_inducedDiffeology_iff]; rfl

/-- Local plots on `u ⊆ 𝔼ⁿ` into `∀ i, X i` are coordinatewise local plots. -/
theorem isPlotOn_pi_iff {n : ℕ} {u : Set 𝔼ⁿ} {p : 𝔼ⁿ → ∀ i, X i} :
    IsPlotOn u p ↔ ∀ i, IsPlotOn u (fun z ↦ p z i) :=
  ⟨fun hp i ↦ isPlotOn_iff.mpr fun _ hfu hf ↦ isPlot_pi_iff.mp (hp.isPlot_comp hfu hf) i,
   fun hp ↦ isPlotOn_iff.mpr fun _ hfu hf ↦ isPlot_pi_iff.mpr fun i ↦ (hp i).isPlot_comp hfu hf⟩

/-- Coordinate evaluation at `i` is smooth on `∀ j, X j`. -/
@[fun_prop] theorem dSmooth_apply (i : ι) : DSmooth (fun f : ∀ j, X j ↦ f i) :=
  fun _ _ hp ↦ isPlot_pi_iff.mp hp i

/-- A map into `∀ i, X i` is smooth if every coordinate projection is smooth. -/
@[fun_prop] theorem DSmooth.pi {Y : Type*} [DiffeologicalSpace Y] {f : Y → ∀ i, X i}
    (hf : ∀ i, DSmooth (fun y ↦ f y i)) : DSmooth f :=
  fun n p hp ↦ isPlot_pi_iff.mpr fun i ↦ hf i n p hp

/-- A map into `∀ i, X i` is smooth if and only if every coordinate projection is smooth. -/
@[simp, grind =] theorem dSmooth_pi_iff {Y : Type*} [DiffeologicalSpace Y] {f : Y → ∀ i, X i} :
    DSmooth f ↔ ∀ i, DSmooth (fun y ↦ f y i) := ⟨fun hf i ↦ (dSmooth_apply i).comp hf, DSmooth.pi⟩

/-- The D-topology of `∀ i, X i` is finer than or equal to the product of the D-topologies. -/
theorem dTopology_pi_le :
    (dTopology : TopologicalSpace (∀ i, X i)) ≤ @Pi.topologicalSpace ι X (fun _ ↦ dTopology) :=
  le_iInf fun i ↦ continuous_iff_le_induced.mp (dSmooth_apply i).continuous
end Pi
section PiNormedSpace
variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, DiffeologicalSpace (E i)] [∀ i, IsContDiffCompatible (E i)]
/-- A finite product of smooth-compatible real normed spaces is smooth-compatible. -/
instance instIsContDiffCompatiblePi [Fintype ι] : IsContDiffCompatible (∀ i, E i) where
  isPlot_iff {_ _} := by
    rw [isPlot_pi_iff, contDiff_pi]; exact forall_congr' fun _ ↦ IsContDiffCompatible.isPlot_iff

/-- A finite product of finite-dimensional smooth-compatible real normed spaces has compatible
D-topology. -/
instance instIsDTopologyCompatiblePi [Finite ι] [∀ i, FiniteDimensional ℝ (E i)] :
    IsDTopologyCompatible (∀ i, E i) where
  dTop_eq := by
    cases nonempty_fintype ι
    rw [NormedSpace.isContDiffCompatible_iff_eq_toDiffeology.mp instIsContDiffCompatiblePi]; rfl
end PiNormedSpace
section Sigma
variable {ι : Type*} {X : ι → Type*} [∀ i, DiffeologicalSpace (X i)]

/-- Coproduct diffeology on `Σ i, X i`: plots factor globally through a single summand `X i`. -/
instance instDiffeologicalSpaceSigma : DiffeologicalSpace (Σ i, X i) where
  plots n := {p : 𝔼ⁿ → Σ i, X i | ∃ (i : ι) (q : 𝔼ⁿ → X i), IsPlot q ∧ p = Sigma.mk i ∘ q}
  constant_plots := fun ⟨i, x⟩ ↦ ⟨i, fun _ ↦ x, isPlot_const, rfl⟩
  plot_reparam := fun ⟨i, q, hq, hp⟩ hf ↦
    ⟨i, q ∘ _, isPlot_reparam hq hf, by rw [hp, comp_assoc]⟩
  locality {n p} hp := by
    have hmk : ∀ {j : ι} (s : Σ i, X i) (hs : s.1 = j), s = ⟨j, hs ▸ s.2⟩ := by
      rintro _ ⟨_, _⟩ rfl; rfl
    let i₀ : ι := (p 0).1
    have hi₀ : ∀ z : 𝔼ⁿ, (p z).1 = i₀ := fun z ↦
      eq_of_locally_contDiff_const (p := fun y ↦ (p y).1)
        (fun x ↦
          let ⟨u, hu, hxu, h⟩ := hp x
          ⟨u, hu, hxu, fun hgu hg a b ↦
            let ⟨_, _, _, hpq⟩ := h hgu hg
            (congrArg Sigma.fst (congr_fun hpq a)).trans
              (congrArg Sigma.fst (congr_fun hpq b)).symm⟩) z 0
    let q : 𝔼ⁿ → X i₀ := fun z ↦ hi₀ z ▸ (p z).2
    have hpq : p = Sigma.mk i₀ ∘ q := funext fun z ↦ hmk (p z) (hi₀ z)
    refine ⟨i₀, q, DiffeologicalSpace.locality fun x ↦ ?_, hpq⟩
    obtain ⟨u, hu, hxu, h⟩ := hp x
    refine ⟨u, hu, hxu, fun {m f} hfu hf ↦ ?_⟩
    obtain ⟨j, r, hr, hpf⟩ := h hfu hf
    have hj : i₀ = j := congrArg Sigma.fst <| (congr_fun hpq (f 0)).symm.trans (congr_fun hpf 0)
    subst hj
    have hqr : q ∘ f = r := funext fun y ↦
      eq_of_heq (Sigma.mk.inj_iff.mp ((congr_fun hpq (f y)).symm.trans (congr_fun hpf y))).2
    exact hqr ▸ hr

/-- Plots of `Σ i, X i` are precisely parametrizations factoring globally through one summand. -/
@[grind =] theorem isPlot_sigma_iff {n : ℕ} {p : 𝔼ⁿ → Σ i, X i} :
    IsPlot p ↔ ∃ (i : ι) (q : 𝔼ⁿ → X i), IsPlot q ∧ p = Sigma.mk i ∘ q := Iff.rfl

/-- Each canonical injection `Sigma.mk i : X i → Σ j, X j` is smooth. -/
@[fun_prop] theorem dSmooth_sigmaMk (i : ι) : DSmooth (Sigma.mk i : X i → Σ j, X j) :=
  fun _ q hq ↦ isPlot_sigma_iff.mpr ⟨i, q, hq, rfl⟩

/-- The coproduct diffeology on `Σ i, X i` equals `⨆ i, coinducedDiffeology (Sigma.mk i)`. -/
theorem sigma_eq_iSup_coinduced :
    (instDiffeologicalSpaceSigma : DiffeologicalSpace (Σ i, X i)) =
      ⨆ i, coinducedDiffeology (Sigma.mk i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ (coinducedDiffeology_le_iff (Sigma.mk i)).mpr
    (dSmooth_sigmaMk i))
  refine DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_
  obtain ⟨i, q, hq, rfl⟩ := isPlot_sigma_iff.mp hp
  exact (coinducedDiffeology_le_iff (Sigma.mk i)).mp
    (le_iSup (fun k ↦ coinducedDiffeology (Sigma.mk k : X k → Σ j, X j)) i) n q hq

/-- Each canonical injection `Sigma.mk i : X i → Σ j, X j` is an induction. -/
theorem isInduction_sigmaMk (i : ι) : IsInduction (Sigma.mk i : X i → Σ j, X j) where
  injective _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  isPlot_iff {n q} := ⟨dSmooth_sigmaMk i n q, fun h ↦ by
    obtain ⟨j, r, hr, h⟩ := isPlot_sigma_iff.mp h
    have hj : i = j := congrArg Sigma.fst (congr_fun h 0)
    subst hj
    exact (funext fun z ↦ eq_of_heq (Sigma.mk.inj_iff.mp (congr_fun h z)).2) ▸ hr⟩

/-- A map out of `Σ i, X i` is smooth if and only if its restriction to each summand is smooth. -/
@[simp, grind =] theorem dSmooth_sigma_iff {Z : Type*} [DiffeologicalSpace Z]
    {g : (Σ i, X i) → Z} : DSmooth g ↔ ∀ i, DSmooth (g ∘ Sigma.mk i) :=
  ⟨fun hg i ↦ hg.comp (dSmooth_sigmaMk i), fun hg n _ hp ↦ by
    obtain ⟨i, q, hq, rfl⟩ := isPlot_sigma_iff.mp hp; exact hg i n q hq⟩

/-- The D-topology of `Σ i, X i` equals the disjoint-union topology of the summand D-topologies. -/
theorem dTopology_sigma :
    (dTopology : TopologicalSpace (Σ i, X i)) =
      @instTopologicalSpaceSigma ι X (fun _ ↦ dTopology) := by
  let : ∀ i, TopologicalSpace (X i) := fun _ ↦ dTopology
  ext u; rw [@isOpen_iff_preimages_plots (Σ i, X i), isOpen_sigma_iff]
  refine ⟨fun h i ↦ (@isOpen_iff_preimages_plots (X i) _).mpr fun n q hq ↦
    h n (Sigma.mk i ∘ q) (isPlot_sigma_iff.mpr ⟨i, q, hq, rfl⟩), fun h n p hp ↦ ?_⟩
  obtain ⟨i, q, hq, rfl⟩ := isPlot_sigma_iff.mp hp
  exact (@isOpen_iff_preimages_plots (X i) _).mp (h i) n q hq

/-- Compatibility with the D-topology passes to arbitrary coproducts `Σ i, X i`. -/
instance instIsDTopologyCompatibleSigma [∀ i, TopologicalSpace (X i)]
    [∀ i, IsDTopologyCompatible (X i)] : IsDTopologyCompatible (Σ i, X i) where
  dTop_eq := by rw [dTopology_sigma]; congr 1; funext i; exact IsDTopologyCompatible.dTop_eq (X i)
end Sigma
section Sum

private lemma exists_isPlot_comp_inl_of_locally {X Y : Type*}
    [DiffeologicalSpace X] [DiffeologicalSpace Y] {n : ℕ} {p : 𝔼ⁿ → X ⊕ Y} (x₀ : X)
    (htag : ∀ z : 𝔼ⁿ, (p z).isLeft = true)
    (hp : ∀ x : 𝔼ⁿ, ∃ u : Set 𝔼ⁿ, IsOpen u ∧ x ∈ u ∧
      ∀ {m : ℕ} {f : 𝔼ᵐ → 𝔼ⁿ}, (∀ y, f y ∈ u) → ContDiff ℝ ∞ f →
        (∃ q : 𝔼ᵐ → X, IsPlot q ∧ p ∘ f = Sum.inl ∘ q) ∨
        (∃ q : 𝔼ᵐ → Y, IsPlot q ∧ p ∘ f = Sum.inr ∘ q)) :
    ∃ q : 𝔼ⁿ → X, IsPlot q ∧ p = Sum.inl ∘ q := by
  let q : 𝔼ⁿ → X := fun z ↦ match p z with | Sum.inl x => x | Sum.inr _ => x₀
  have hpq : p = Sum.inl ∘ q := funext fun z ↦ by
    have hz := htag z; rcases h : p z with x | y <;> simp [q, h] at hz ⊢
  refine ⟨q, DiffeologicalSpace.locality fun x ↦ ?_, hpq⟩
  obtain ⟨u, hu, hxu, h⟩ := hp x
  refine ⟨u, hu, hxu, fun {m f} hfu hf ↦ ?_⟩
  rcases h hfu hf with ⟨r, hr, hpf⟩ | ⟨r, _, hpf⟩
  · have hqr : q ∘ f = r := funext fun y ↦
      Sum.inl_injective <| (congr_fun hpq (f y)).symm.trans (congr_fun hpf y)
    exact hqr ▸ hr
  · have h0 : Sum.inl (q (f 0)) = Sum.inr (r 0) :=
      (congr_fun hpq (f 0)).symm.trans (congr_fun hpf 0)
    cases h0

variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- Binary coproduct diffeology on `X ⊕ Y`: plots factor globally through `Sum.inl` or `Sum.inr`. -/
instance instDiffeologicalSpaceSum : DiffeologicalSpace (X ⊕ Y) where
  plots n := {p : 𝔼ⁿ → X ⊕ Y |
    (∃ q : 𝔼ⁿ → X, IsPlot q ∧ p = Sum.inl ∘ q) ∨ (∃ q : 𝔼ⁿ → Y, IsPlot q ∧ p = Sum.inr ∘ q)}
  constant_plots
    | Sum.inl x => Or.inl ⟨fun _ ↦ x, isPlot_const, rfl⟩
    | Sum.inr y => Or.inr ⟨fun _ ↦ y, isPlot_const, rfl⟩
  plot_reparam
    | Or.inl ⟨q, hq, hp⟩, hf => Or.inl ⟨q ∘ _, isPlot_reparam hq hf, by rw [hp, comp_assoc]⟩
    | Or.inr ⟨q, hq, hp⟩, hf => Or.inr ⟨q ∘ _, isPlot_reparam hq hf, by rw [hp, comp_assoc]⟩
  locality {n p} hp := by
    have htag : ∀ z : 𝔼ⁿ, (p z).isLeft = (p 0).isLeft := fun z ↦
      eq_of_locally_contDiff_const (p := fun y ↦ (p y).isLeft)
        (fun x ↦
          let ⟨u, hu, hxu, h⟩ := hp x
          ⟨u, hu, hxu, fun hgu hg a b ↦ by
            rcases h hgu hg with ⟨_, _, hpq⟩ | ⟨_, _, hpq⟩ <;>
              exact (congrArg Sum.isLeft (congr_fun hpq a)).trans
                (congrArg Sum.isLeft (congr_fun hpq b)).symm⟩) z 0
    rcases hp0 : p 0 with x₀ | y₀
    · exact Or.inl <| exists_isPlot_comp_inl_of_locally x₀ (fun z ↦ by rw [htag z, hp0]; rfl) hp
    · obtain ⟨q, hq, hpq⟩ := exists_isPlot_comp_inl_of_locally (p := Sum.swap ∘ p) y₀
        (fun z ↦ by
          rcases h : p z with x | y
          · have hz := htag z; simp [h, hp0] at hz
          · simp [h])
        (fun x ↦
          let ⟨u, hu, hxu, h⟩ := hp x
          ⟨u, hu, hxu, fun hfu hf ↦ by
            rcases h hfu hf with ⟨r, hr, hpf⟩ | ⟨r, hr, hpf⟩
            · exact Or.inr ⟨r, hr, funext fun w ↦ by
                simpa using congrArg Sum.swap (congr_fun hpf w)⟩
            · exact Or.inl ⟨r, hr, funext fun w ↦ by
                simpa using congrArg Sum.swap (congr_fun hpf w)⟩⟩)
      exact Or.inr ⟨q, hq, funext fun z ↦ by simpa using congrArg Sum.swap (congr_fun hpq z)⟩

/-- Plots of `X ⊕ Y` factor globally through either `Sum.inl` or `Sum.inr`. -/
@[grind =] theorem isPlot_sum_iff {n : ℕ} {p : 𝔼ⁿ → X ⊕ Y} :
    IsPlot p ↔ (∃ q : 𝔼ⁿ → X, IsPlot q ∧ p = Sum.inl ∘ q) ∨
      (∃ q : 𝔼ⁿ → Y, IsPlot q ∧ p = Sum.inr ∘ q) := Iff.rfl

/-- The left inclusion `Sum.inl : X → X ⊕ Y` is smooth. -/
@[fun_prop] theorem dSmooth_inl : DSmooth (Sum.inl : X → X ⊕ Y) :=
  fun _ q hq ↦ isPlot_sum_iff.mpr (Or.inl ⟨q, hq, rfl⟩)

/-- The right inclusion `Sum.inr : Y → X ⊕ Y` is smooth. -/
@[fun_prop] theorem dSmooth_inr : DSmooth (Sum.inr : Y → X ⊕ Y) :=
  fun _ q hq ↦ isPlot_sum_iff.mpr (Or.inr ⟨q, hq, rfl⟩)

/-- The sum diffeology on `X ⊕ Y` is `coinducedDiffeology Sum.inl ⊔ coinducedDiffeology Sum.inr`. -/
theorem sum_eq_sup_coinduced :
    (instDiffeologicalSpaceSum : DiffeologicalSpace (X ⊕ Y)) =
      coinducedDiffeology Sum.inl ⊔ coinducedDiffeology Sum.inr := by
  refine le_antisymm ?_ (sup_le ((coinducedDiffeology_le_iff Sum.inl).mpr dSmooth_inl)
    ((coinducedDiffeology_le_iff Sum.inr).mpr dSmooth_inr))
  refine DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_
  rcases isPlot_sum_iff.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact (coinducedDiffeology_le_iff Sum.inl).mp le_sup_left n q hq
  · exact (coinducedDiffeology_le_iff Sum.inr).mp le_sup_right n q hq

/-- The left inclusion `Sum.inl : X → X ⊕ Y` is an induction. -/
theorem isInduction_inl : IsInduction (Sum.inl : X → X ⊕ Y) where
  injective := Sum.inl_injective
  isPlot_iff {n q} := ⟨dSmooth_inl n q, fun h ↦ by
    rcases isPlot_sum_iff.mp h with ⟨r, hr, h⟩ | ⟨_, _, h⟩
    · exact (funext fun z ↦ Sum.inl_injective (congr_fun h z)) ▸ hr
    · have h0 := congr_fun h 0; dsimp at h0; cases h0⟩

/-- The right inclusion `Sum.inr : Y → X ⊕ Y` is an induction. -/
theorem isInduction_inr : IsInduction (Sum.inr : Y → X ⊕ Y) where
  injective := Sum.inr_injective
  isPlot_iff {n q} := ⟨dSmooth_inr n q, fun h ↦ by
    rcases isPlot_sum_iff.mp h with ⟨_, _, h⟩ | ⟨r, hr, h⟩
    · have h0 := congr_fun h 0; dsimp at h0; cases h0
    · exact (funext fun z ↦ Sum.inr_injective (congr_fun h z)) ▸ hr⟩

/-- `Sum.elim f g : X ⊕ Y → Z` is smooth whenever `f` and `g` are smooth. -/
@[fun_prop] theorem DSmooth.sumElim {Z : Type*} [DiffeologicalSpace Z] {f : X → Z} {g : Y → Z}
    (hf : DSmooth f) (hg : DSmooth g) : DSmooth (Sum.elim f g) := fun n p hp ↦ by
  rcases isPlot_sum_iff.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · simpa only [← comp_assoc, Sum.elim_comp_inl] using hf n q hq
  · simpa only [← comp_assoc, Sum.elim_comp_inr] using hg n q hq

/-- `Sum.elim f g : X ⊕ Y → Z` is smooth if and only if both `f` and `g` are smooth. -/
@[simp, grind =] theorem dSmooth_sumElim_iff {Z : Type*} [DiffeologicalSpace Z]
    {f : X → Z} {g : Y → Z} : DSmooth (Sum.elim f g) ↔ DSmooth f ∧ DSmooth g :=
  ⟨fun h ↦ ⟨by simpa only [Sum.elim_comp_inl] using h.comp dSmooth_inl,
    by simpa only [Sum.elim_comp_inr] using h.comp dSmooth_inr⟩, fun ⟨hf, hg⟩ ↦ hf.sumElim hg⟩

/-- `Sum.map f g` is smooth whenever `f` and `g` are smooth. -/
@[fun_prop] theorem DSmooth.sumMap {X' Y' : Type*} [DiffeologicalSpace X'] [DiffeologicalSpace Y']
    {f : X → X'} {g : Y → Y'} (hf : DSmooth f) (hg : DSmooth g) : DSmooth (Sum.map f g) :=
  (dSmooth_inl.comp hf).sumElim (dSmooth_inr.comp hg)

/-- The D-topology of `X ⊕ Y` equals the disjoint-union topology of the D-topologies. -/
theorem dTopology_sum :
    (dTopology : TopologicalSpace (X ⊕ Y)) =
      @instTopologicalSpaceSum X Y dTopology dTopology := by
  let : TopologicalSpace X := dTopology
  let : TopologicalSpace Y := dTopology
  ext u; rw [@isOpen_iff_preimages_plots (X ⊕ Y), isOpen_sum_iff]
  refine ⟨fun h ↦ ⟨(@isOpen_iff_preimages_plots X _).mpr fun n q hq ↦
    h n _ (isPlot_sum_iff.mpr (Or.inl ⟨q, hq, rfl⟩)),
    (@isOpen_iff_preimages_plots Y _).mpr fun n q hq ↦
    h n _ (isPlot_sum_iff.mpr (Or.inr ⟨q, hq, rfl⟩))⟩, fun ⟨hx, hy⟩ n p hp ↦ ?_⟩
  rcases isPlot_sum_iff.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact (@isOpen_iff_preimages_plots X _).mp hx n q hq
  · exact (@isOpen_iff_preimages_plots Y _).mp hy n q hq

/-- Compatibility with the D-topology passes to binary coproducts `X ⊕ Y`. -/
instance instIsDTopologyCompatibleSum [TopologicalSpace X] [IsDTopologyCompatible X]
    [TopologicalSpace Y] [IsDTopologyCompatible Y] : IsDTopologyCompatible (X ⊕ Y) where
  dTop_eq := by rw [dTopology_sum, IsDTopologyCompatible.dTop_eq X, IsDTopologyCompatible.dTop_eq Y]
end Sum
section NormedOperations
variable {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V]
/-- Pointwise sum of smooth maps into a smooth-compatible real normed space is smooth. -/
@[fun_prop] theorem DSmooth.add {f g : X → V} (hf : DSmooth f) (hg : DSmooth g) :
    DSmooth (fun x ↦ f x + g x) :=
  fun n p hp ↦ ((hf n p hp).contDiff.add (hg n p hp).contDiff).isPlot

/-- Pointwise negation of a smooth map into a smooth-compatible real normed space is smooth. -/
@[fun_prop] theorem DSmooth.neg {f : X → V} (hf : DSmooth f) : DSmooth (fun x ↦ -f x) :=
  fun n p hp ↦ (hf n p hp).contDiff.neg.isPlot

/-- Pointwise difference of smooth maps into a smooth-compatible real normed space is smooth. -/
@[fun_prop] theorem DSmooth.sub {f g : X → V} (hf : DSmooth f) (hg : DSmooth g) :
    DSmooth (fun x ↦ f x - g x) :=
  fun n p hp ↦ ((hf n p hp).contDiff.sub (hg n p hp).contDiff).isPlot

/-- Pointwise scalar product of smooth maps is smooth. -/
@[fun_prop] theorem DSmooth.smul {c : X → ℝ} {f : X → V} (hc : DSmooth c) (hf : DSmooth f) :
    DSmooth (fun x ↦ c x • f x) :=
  fun n p hp ↦ ((hc n p hp).contDiff.smul (hf n p hp).contDiff).isPlot

/-- Scaling a smooth vector-valued map by a constant `r : ℝ` is smooth. -/
@[fun_prop] theorem DSmooth.const_smul (r : ℝ) {f : X → V} (hf : DSmooth f) :
    DSmooth (fun x ↦ r • f x) := dSmooth_const.smul hf
end NormedOperations
/-! ### 3. Bundled smooth maps `DSmoothMap X Y` -/
/-- Bundled smooth maps between diffeological spaces `X` and `Y`. -/
structure DSmoothMap (X Y : Type*) [DiffeologicalSpace X] [DiffeologicalSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Smoothness of the underlying function. -/
  dSmooth_toFun : DSmooth toFun
namespace DSmoothMap
section Basic
variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- `DSmoothMap X Y` coerces to functions `X → Y` with injective coercion. -/
instance instFunLike : FunLike (DSmoothMap X Y) X Y where
  coe f := f.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Two bundled smooth maps are equal if they agree pointwise. -/
@[ext] theorem ext {f g : DSmoothMap X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The underlying function of `⟨f, hf⟩ : DSmoothMap X Y` is `f`. -/
@[simp, grind =] theorem coe_mk (f : X → Y) (hf : DSmooth f) : ⇑(⟨f, hf⟩ : DSmoothMap X Y) = f :=
  rfl

/-- Every bundled smooth map is diffeologically smooth. -/
@[fun_prop] protected theorem dSmooth (f : DSmoothMap X Y) : DSmooth f := f.dSmooth_toFun

/-- Every bundled smooth map is continuous for the D-topologies. -/
protected theorem continuous (f : DSmoothMap X Y) : Continuous[dTopology, dTopology] f :=
  f.dSmooth.continuous

variable (X) in
/-- The identity bundled smooth map on `X`. -/
protected def id : DSmoothMap X X := ⟨_root_.id, dSmooth_id⟩

/-- Underlying function of `DSmoothMap.id X`. -/
theorem id_def : ⇑(DSmoothMap.id X) = _root_.id := rfl

/-- Evaluating `DSmoothMap.id X` at `x` returns `x`. -/
@[simp, grind =] theorem id_apply (x : X) : DSmoothMap.id X x = x := rfl

/-- Composition of bundled smooth maps. -/
def comp {Z : Type*} [DiffeologicalSpace Z] (g : DSmoothMap Y Z) (f : DSmoothMap X Y) :
    DSmoothMap X Z := ⟨g ∘ f, g.dSmooth.comp f.dSmooth⟩

/-- Underlying function of `g.comp f`. -/
theorem comp_def {Z : Type*} [DiffeologicalSpace Z] (g : DSmoothMap Y Z) (f : DSmoothMap X Y) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Evaluating `g.comp f` at `x` returns `g (f x)`. -/
@[simp, grind =] theorem comp_apply {Z : Type*} [DiffeologicalSpace Z]
    (g : DSmoothMap Y Z) (f : DSmoothMap X Y) (x : X) : g.comp f x = g (f x) := rfl

/-- Right identity law for composition of bundled smooth maps. -/
@[simp, grind =] theorem comp_id (f : DSmoothMap X Y) : f.comp (DSmoothMap.id X) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for composition of bundled smooth maps. -/
@[simp, grind =] theorem id_comp (f : DSmoothMap X Y) : (DSmoothMap.id Y).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of bundled smooth maps. -/
@[simp, grind =] theorem comp_assoc {Z W : Type*} [DiffeologicalSpace Z] [DiffeologicalSpace W]
    (h : DSmoothMap Z W) (g : DSmoothMap Y Z) (f : DSmoothMap X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (X) in
/-- The constant bundled smooth map with value `y : Y`. -/
def const (y : Y) : DSmoothMap X Y := ⟨fun _ ↦ y, dSmooth_const⟩

/-- Underlying function of `const X y`. -/
theorem const_def (y : Y) : ⇑(const X y) = fun _ ↦ y := rfl

/-- Evaluating `const X y` at `x` returns `y`. -/
@[simp, grind =] theorem const_apply (y : Y) (x : X) : const X y x = y := rfl

/-- Postcomposing a constant smooth map with `g` yields the constant smooth map at `g y`. -/
@[simp, grind =] theorem comp_const {Z : Type*} [DiffeologicalSpace Z]
    (g : DSmoothMap Y Z) (y : Y) : g.comp (const X y) = const X (g y) := ext fun _ ↦ rfl

/-- Precomposing a constant smooth map with `f` yields the constant smooth map on the domain. -/
@[simp, grind =] theorem const_comp {Z : Type*} [DiffeologicalSpace Z]
    (z : Z) (f : DSmoothMap X Y) : (const Y z).comp f = const X z := ext fun _ ↦ rfl

/-- First projection `X × Y → X` as a bundled smooth map. -/
def fst : DSmoothMap (X × Y) X := ⟨Prod.fst, dSmooth_fst⟩

/-- Underlying function of `fst`. -/
theorem fst_def : ⇑(fst : DSmoothMap (X × Y) X) = Prod.fst := rfl

/-- Evaluating `fst` on `p : X × Y` returns `p.1`. -/
@[simp, grind =] theorem fst_apply (p : X × Y) : (fst : DSmoothMap (X × Y) X) p = p.1 := rfl

/-- Second projection `X × Y → Y` as a bundled smooth map. -/
def snd : DSmoothMap (X × Y) Y := ⟨Prod.snd, dSmooth_snd⟩

/-- Underlying function of `snd`. -/
theorem snd_def : ⇑(snd : DSmoothMap (X × Y) Y) = Prod.snd := rfl

/-- Evaluating `snd` on `p : X × Y` returns `p.2`. -/
@[simp, grind =] theorem snd_apply (p : X × Y) : (snd : DSmoothMap (X × Y) Y) p = p.2 := rfl

/-- Pairing of two bundled smooth maps into `X × Y`. -/
def prodMk {Z : Type*} [DiffeologicalSpace Z] (f : DSmoothMap Z X) (g : DSmoothMap Z Y) :
    DSmoothMap Z (X × Y) := ⟨fun z ↦ (f z, g z), f.dSmooth.prodMk g.dSmooth⟩

/-- Underlying function of `prodMk f g`. -/
theorem prodMk_def {Z : Type*} [DiffeologicalSpace Z] (f : DSmoothMap Z X)
    (g : DSmoothMap Z Y) : ⇑(prodMk f g) = fun z ↦ (f z, g z) := rfl

/-- Evaluating `prodMk f g` at `z` returns `(f z, g z)`. -/
@[simp, grind =] theorem prodMk_apply {Z : Type*} [DiffeologicalSpace Z]
    (f : DSmoothMap Z X) (g : DSmoothMap Z Y) (z : Z) : prodMk f g z = (f z, g z) := rfl

/-- Left coproduct inclusion `Sum.inl` as a bundled smooth map. -/
def inl : DSmoothMap X (X ⊕ Y) := ⟨Sum.inl, dSmooth_inl⟩

/-- Underlying function of `inl`. -/
theorem inl_def : ⇑(inl : DSmoothMap X (X ⊕ Y)) = Sum.inl := rfl

/-- Evaluating `inl` at `x` returns `Sum.inl x`. -/
@[simp, grind =] theorem inl_apply (x : X) : (inl : DSmoothMap X (X ⊕ Y)) x = Sum.inl x := rfl

/-- Right coproduct inclusion `Sum.inr` as a bundled smooth map. -/
def inr : DSmoothMap Y (X ⊕ Y) := ⟨Sum.inr, dSmooth_inr⟩

/-- Underlying function of `inr`. -/
theorem inr_def : ⇑(inr : DSmoothMap Y (X ⊕ Y)) = Sum.inr := rfl

/-- Evaluating `inr` at `y` returns `Sum.inr y`. -/
@[simp, grind =] theorem inr_apply (y : Y) : (inr : DSmoothMap Y (X ⊕ Y)) y = Sum.inr y := rfl

/-- Coproduct elimination `Sum.elim` for bundled smooth maps. -/
def sumElim {Z : Type*} [DiffeologicalSpace Z] (f : DSmoothMap X Z) (g : DSmoothMap Y Z) :
    DSmoothMap (X ⊕ Y) Z := ⟨Sum.elim f g, f.dSmooth.sumElim g.dSmooth⟩

/-- Underlying function of `sumElim f g`. -/
theorem sumElim_def {Z : Type*} [DiffeologicalSpace Z] (f : DSmoothMap X Z) (g : DSmoothMap Y Z) :
    ⇑(sumElim f g) = Sum.elim f g := rfl

/-- Evaluating `sumElim f g` on `s : X ⊕ Y` returns `Sum.elim f g s`. -/
@[simp, grind =] theorem sumElim_apply {Z : Type*} [DiffeologicalSpace Z]
    (f : DSmoothMap X Z) (g : DSmoothMap Y Z) (s : X ⊕ Y) :
    sumElim f g s = Sum.elim f g s := rfl
end Basic
section ProdMap
variable {X₁ X₂ Y₁ Y₂ : Type*} [DiffeologicalSpace X₁] [DiffeologicalSpace X₂]
  [DiffeologicalSpace Y₁] [DiffeologicalSpace Y₂]
/-- Cartesian product of two bundled smooth maps. -/
def prodMap (f : DSmoothMap X₁ X₂) (g : DSmoothMap Y₁ Y₂) : DSmoothMap (X₁ × Y₁) (X₂ × Y₂) :=
  ⟨Prod.map f g, f.dSmooth.prodMap g.dSmooth⟩

/-- Underlying function of `prodMap f g`. -/
theorem prodMap_def (f : DSmoothMap X₁ X₂) (g : DSmoothMap Y₁ Y₂) : ⇑(prodMap f g) = Prod.map f g :=
  rfl

/-- Evaluating `prodMap f g` on `p : X₁ × Y₁` returns `(f p.1, g p.2)`. -/
@[simp, grind =] theorem prodMap_apply (f : DSmoothMap X₁ X₂) (g : DSmoothMap Y₁ Y₂)
    (p : X₁ × Y₁) : prodMap f g p = (f p.1, g p.2) := rfl
end ProdMap
section Pi
variable {ι : Type*} {X : ι → Type*} [∀ i, DiffeologicalSpace (X i)]

/-- Coordinate evaluation at `i` on `∀ j, X j` as a bundled smooth map. -/
def eval (i : ι) : DSmoothMap (∀ j, X j) (X i) := ⟨Function.eval i, dSmooth_apply i⟩

/-- Underlying function of `eval i`. -/
theorem eval_def (i : ι) : ⇑(eval i : DSmoothMap (∀ j, X j) (X i)) = Function.eval i := rfl

/-- Evaluating `eval i` on `f : ∀ j, X j` returns `f i`. -/
@[simp, grind =] theorem eval_apply (i : ι) (f : ∀ j, X j) : eval i f = f i := rfl

variable {Y : Type*} [DiffeologicalSpace Y]

/-- Tupling of an indexed family of bundled smooth maps into `∀ i, X i`. -/
def pi (f : ∀ i, DSmoothMap Y (X i)) : DSmoothMap Y (∀ i, X i) :=
  ⟨fun y i ↦ f i y, DSmooth.pi fun i ↦ (f i).dSmooth⟩

/-- Underlying function of `pi f`. -/
theorem pi_def (f : ∀ i, DSmoothMap Y (X i)) : ⇑(pi f) = fun y i ↦ f i y := rfl

/-- Evaluating `pi f` at `y` and coordinate `i` returns `f i y`. -/
@[simp, grind =] theorem pi_apply (f : ∀ i, DSmoothMap Y (X i)) (y : Y) (i : ι) :
    pi f y i = f i y := rfl

/-- Universal bijection identifying `DSmoothMap Y (∀ i, X i)` with `∀ i, DSmoothMap Y (X i)`. -/
def piEquiv : DSmoothMap Y (∀ i, X i) ≃ ∀ i, DSmoothMap Y (X i) where
  toFun f i := (eval i).comp f
  invFun := pi
  left_inv _ := ext fun _ ↦ funext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ ext fun _ ↦ rfl

/-- Evaluating `piEquiv f` at coordinate `i` composes `f` with `eval i`. -/
@[simp, grind =] theorem piEquiv_apply (f : DSmoothMap Y (∀ i, X i)) (i : ι) :
    piEquiv f i = (eval i).comp f := rfl

/-- Formula for `piEquiv f` as the family `i ↦ (eval i).comp f`. -/
theorem piEquiv_def (f : DSmoothMap Y (∀ i, X i)) :
    (piEquiv : DSmoothMap Y (∀ i, X i) ≃ _) f = fun i ↦ (eval i).comp f := rfl

/-- The inverse of `piEquiv` is `pi`. -/
@[simp, grind =] theorem piEquiv_symm_apply (f : ∀ i, DSmoothMap Y (X i)) :
    piEquiv.symm f = pi f := rfl
end Pi
section Zero
variable {X V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace V] [Zero V]

/-- Pointwise zero on `DSmoothMap X V`. -/
instance instZero : Zero (DSmoothMap X V) := ⟨const X 0⟩

/-- Evaluating the zero smooth map at `x` returns `0`. -/
@[simp, grind =] theorem zero_apply (x : X) : (0 : DSmoothMap X V) x = 0 := rfl
end Zero
section Algebra
variable {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V]
/-- Pointwise addition on `DSmoothMap X V`. -/
instance instAdd : Add (DSmoothMap X V) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x + g x, f.dSmooth.add g.dSmooth⟩⟩

/-- Pointwise negation on `DSmoothMap X V`. -/
instance instNeg : Neg (DSmoothMap X V) := ⟨fun f ↦ ⟨fun x ↦ -f x, f.dSmooth.neg⟩⟩

/-- Pointwise subtraction on `DSmoothMap X V`. -/
instance instSub : Sub (DSmoothMap X V) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x - g x, f.dSmooth.sub g.dSmooth⟩⟩

/-- Pointwise natural-number scalar multiplication on `DSmoothMap X V`. -/
instance instSMulNat : SMul ℕ (DSmoothMap X V) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f x, by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using f.dSmooth.const_smul (n : ℝ)⟩⟩

/-- Pointwise integer scalar multiplication on `DSmoothMap X V`. -/
instance instSMulInt : SMul ℤ (DSmoothMap X V) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f x, by
    simpa only [Int.cast_smul_eq_zsmul ℝ] using f.dSmooth.const_smul (n : ℝ)⟩⟩

/-- Pointwise real scalar multiplication on `DSmoothMap X V`. -/
instance instSMulReal : SMul ℝ (DSmoothMap X V) :=
  ⟨fun r f ↦ ⟨fun x ↦ r • f x, f.dSmooth.const_smul r⟩⟩

/-- Pointwise evaluation of the sum of two bundled smooth maps. -/
@[simp, grind =] theorem add_apply (f g : DSmoothMap X V) (x : X) : (f + g) x = f x + g x := rfl

/-- Pointwise evaluation of the negation of a bundled smooth map. -/
@[simp, grind =] theorem neg_apply (f : DSmoothMap X V) (x : X) : (-f) x = -f x := rfl

/-- Pointwise evaluation of the difference of two bundled smooth maps. -/
@[simp, grind =] theorem sub_apply (f g : DSmoothMap X V) (x : X) : (f - g) x = f x - g x := rfl

/-- Pointwise evaluation of a natural-number multiple of a bundled smooth map. -/
@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : DSmoothMap X V) (x : X) : (n • f) x = n • f x :=
  rfl

/-- Pointwise evaluation of an integer multiple of a bundled smooth map. -/
@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : DSmoothMap X V) (x : X) : (n • f) x = n • f x :=
  rfl

/-- Pointwise evaluation of a real scalar multiple of a bundled smooth map. -/
@[simp, grind =] theorem smul_apply (r : ℝ) (f : DSmoothMap X V) (x : X) :
    (r • f) x = r • f x := rfl

/-- Pointwise additive commutative group structure on `DSmoothMap X V`. -/
instance instAddCommGroup : AddCommGroup (DSmoothMap X V) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector space structure on `DSmoothMap X V`. -/
instance instModuleReal : Module ℝ (DSmoothMap X V) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)
end Algebra
end DSmoothMap
/-! ### 4. Diffeomorphisms `DDiffeomorph X Y` (`X ≃ᵈ Y`) -/
/-- A diffeomorphism between diffeological spaces `X` and `Y`: a bijection whose forward and
inverse maps are both diffeologically smooth. -/
structure DDiffeomorph (X Y : Type*) [DiffeologicalSpace X] [DiffeologicalSpace Y]
    extends X ≃ Y where
  /-- Smoothness of the forward bijection. -/
  dSmooth_toFun : DSmooth toFun
  /-- Smoothness of the inverse bijection. -/
  dSmooth_invFun : DSmooth invFun
/-- Scoped notation `X ≃ᵈ Y` for diffeomorphisms between diffeological spaces. -/
scoped[Diffeology] infixl:25 " ≃ᵈ " => Diffeology.DDiffeomorph
namespace DDiffeomorph

/-- Identity diffeomorphism on `X`. -/
protected def refl (X : Type*) [DiffeologicalSpace X] : X ≃ᵈ X where
  toEquiv := Equiv.refl X
  dSmooth_toFun := dSmooth_id
  dSmooth_invFun := dSmooth_id
section Core
variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- Forgetting smoothness of a diffeomorphism to its underlying bijection is injective. -/
theorem toEquiv_injective : Injective (toEquiv : (X ≃ᵈ Y) → X ≃ Y)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `X ≃ᵈ Y` is an `EquivLike` type of bijections between `X` and `Y`. -/
instance instEquivLike : EquivLike (X ≃ᵈ Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective <| DFunLike.ext' h

/-- Two diffeomorphisms are equal if their forward maps agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : X ≃ᵈ Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- The underlying function of `e.toEquiv` agrees with `e`. -/
@[simp, grind =] theorem coe_toEquiv (e : X ≃ᵈ Y) : ⇑e.toEquiv = e := rfl

/-- Inverse of a diffeomorphism. -/
@[symm] protected def symm (e : X ≃ᵈ Y) : Y ≃ᵈ X where
  toEquiv := e.toEquiv.symm
  dSmooth_toFun := e.dSmooth_invFun
  dSmooth_invFun := e.dSmooth_toFun

/-- Underlying equivalence of `e.symm`. -/
theorem symm_def (e : X ≃ᵈ Y) : e.symm.toEquiv = e.toEquiv.symm := rfl

/-- The underlying function of `e.toEquiv.symm` agrees with `e.symm`. -/
@[simp, grind =] theorem coe_symm_toEquiv (e : X ≃ᵈ Y) : ⇑e.toEquiv.symm = e.symm := rfl

/-- Composition of diffeomorphisms (`e₁` followed by `e₂`). -/
@[trans] protected def trans {Z : Type*} [DiffeologicalSpace Z]
    (e₁ : X ≃ᵈ Y) (e₂ : Y ≃ᵈ Z) : X ≃ᵈ Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  dSmooth_toFun := e₂.dSmooth_toFun.comp e₁.dSmooth_toFun
  dSmooth_invFun := e₁.dSmooth_invFun.comp e₂.dSmooth_invFun

/-- Underlying equivalence of `e₁.trans e₂`. -/
theorem trans_def {Z : Type*} [DiffeologicalSpace Z] (e₁ : X ≃ᵈ Y) (e₂ : Y ≃ᵈ Z) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

/-- Underlying bundled smooth map of a diffeomorphism. -/
def toDSmoothMap (e : X ≃ᵈ Y) : DSmoothMap X Y := ⟨e, e.dSmooth_toFun⟩

/-- Underlying function of `e.toDSmoothMap`. -/
theorem toDSmoothMap_def (e : X ≃ᵈ Y) : ⇑e.toDSmoothMap = e := rfl

/-- Evaluating `e.toDSmoothMap` at `x` returns `e x`. -/
@[simp, grind =] theorem toDSmoothMap_apply (e : X ≃ᵈ Y) (x : X) : e.toDSmoothMap x = e x := rfl

/-- Every diffeomorphism is smooth in the forward direction. -/
@[fun_prop] protected theorem dSmooth (e : X ≃ᵈ Y) : DSmooth e := e.dSmooth_toFun

/-- The inverse of a diffeomorphism is smooth. -/
@[fun_prop] protected theorem dSmooth_symm (e : X ≃ᵈ Y) : DSmooth e.symm := e.dSmooth_invFun

/-- Applying `e.symm` after `e` returns the original point. -/
@[simp, grind =] theorem symm_apply_apply (e : X ≃ᵈ Y) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Applying `e` after `e.symm` returns the original point. -/
@[simp, grind =] theorem apply_symm_apply (e : X ≃ᵈ Y) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Evaluating `e₁.trans e₂` at `x` returns `e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply {Z : Type*} [DiffeologicalSpace Z]
    (e₁ : X ≃ᵈ Y) (e₂ : Y ≃ᵈ Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Evaluating `(e₁.trans e₂).symm` at `z` returns `e₁.symm (e₂.symm z)`. -/
@[simp, grind =] theorem symm_trans_apply {Z : Type*} [DiffeologicalSpace Z]
    (e₁ : X ≃ᵈ Y) (e₂ : Y ≃ᵈ Z) (z : Z) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Taking the inverse of a diffeomorphism twice recovers the original diffeomorphism. -/
@[simp, grind =] theorem symm_symm (e : X ≃ᵈ Y) : e.symm.symm = e := rfl

/-- Composing a diffeomorphism with its inverse gives `DDiffeomorph.refl X`. -/
@[simp, grind =] theorem self_trans_symm (e : X ≃ᵈ Y) : e.trans e.symm = DDiffeomorph.refl X :=
  ext e.symm_apply_apply

/-- Composing the inverse of a diffeomorphism with itself gives `DDiffeomorph.refl Y`. -/
@[simp, grind =] theorem symm_trans_self (e : X ≃ᵈ Y) : e.symm.trans e = DDiffeomorph.refl Y :=
  ext e.apply_symm_apply

/-- Postcomposing a parametrization with a diffeomorphism preserves and reflects plots. -/
@[simp, grind =] theorem isPlot_comp_iff (e : X ≃ᵈ Y) {n : ℕ} {p : 𝔼ⁿ → X} :
    IsPlot (e ∘ p) ↔ IsPlot p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ e.dSmooth n p hp⟩
  convert e.dSmooth_symm n (e ∘ p) hp using 1
  exact funext fun z ↦ (e.symm_apply_apply (p z)).symm

/-- Every diffeomorphism is an induction. -/
theorem isInduction (e : X ≃ᵈ Y) : IsInduction e where
  injective := EquivLike.injective e
  isPlot_iff := e.isPlot_comp_iff.symm

/-- Every diffeomorphism is a subduction. -/
theorem isSubduction (e : X ≃ᵈ Y) : IsSubduction e where
  surjective := EquivLike.surjective e
  dSmooth := e.dSmooth
  locallyLifts {n p} hp := by
    have hcomp : e ∘ (e.symm ∘ p) = p := funext fun w ↦ e.apply_symm_apply (p w)
    rw [← hcomp]
    exact ((e.dSmooth_symm n p hp).isPlotOn univ).locallyLifts_comp e isOpen_univ

/-- Every diffeomorphism induces a homeomorphism between the D-topologies on `X` and `Y`. -/
def toHomeomorphDTopology (e : X ≃ᵈ Y) : @Homeomorph X Y dTopology dTopology :=
  let : TopologicalSpace X := dTopology
  let : TopologicalSpace Y := dTopology
  { toEquiv := e.toEquiv
    continuous_toFun := e.dSmooth.continuous
    continuous_invFun := e.dSmooth_symm.continuous }

/-- Definitional unfolding of `e.toHomeomorphDTopology`. -/
theorem toHomeomorphDTopology_def (e : X ≃ᵈ Y) :
    e.toHomeomorphDTopology =
      @Homeomorph.mk X Y dTopology dTopology e.toEquiv e.dSmooth.continuous
        e.dSmooth_symm.continuous := rfl

/-- The underlying equivalence of `e.toHomeomorphDTopology` is `e.toEquiv`. -/
@[simp, grind =] theorem toHomeomorphDTopology_toEquiv (e : X ≃ᵈ Y) :
    @Homeomorph.toEquiv X Y dTopology dTopology e.toHomeomorphDTopology = e.toEquiv := rfl

/-- Every diffeomorphism between spaces with compatible ambient topologies induces `X ≃ₜ Y`. -/
def toHomeomorph (e : X ≃ᵈ Y) [TopologicalSpace X] [IsDTopologyCompatible X]
    [TopologicalSpace Y] [IsDTopologyCompatible Y] : X ≃ₜ Y where
  toEquiv := e.toEquiv
  continuous_toFun := e.dSmooth.continuous'
  continuous_invFun := e.dSmooth_symm.continuous'

/-- Underlying equivalence of `e.toHomeomorph`. -/
theorem toHomeomorph_def (e : X ≃ᵈ Y) [TopologicalSpace X] [IsDTopologyCompatible X]
    [TopologicalSpace Y] [IsDTopologyCompatible Y] : e.toHomeomorph.toEquiv = e.toEquiv := rfl

/-- Applying `e.toHomeomorph` at `x` returns `e x`. -/
@[simp, grind =] theorem toHomeomorph_apply (e : X ≃ᵈ Y) [TopologicalSpace X]
    [IsDTopologyCompatible X] [TopologicalSpace Y] [IsDTopologyCompatible Y] (x : X) :
    e.toHomeomorph x = e x := rfl

/-- Applying `e.toHomeomorph.symm` at `y` returns `e.symm y`. -/
@[simp, grind =] theorem toHomeomorph_symm_apply (e : X ≃ᵈ Y) [TopologicalSpace X]
    [IsDTopologyCompatible X] [TopologicalSpace Y] [IsDTopologyCompatible Y] (y : Y) :
    e.toHomeomorph.symm y = e.symm y := rfl

/-- A surjective induction is a diffeomorphism. -/
def ofIsInduction {f : Y → X} (hf : IsInduction f) (hsurj : Surjective f) : Y ≃ᵈ X where
  toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
  dSmooth_toFun := hf.dSmooth
  dSmooth_invFun := fun _ p hp ↦ hf.isPlot_iff.mpr <| by
    convert hp using 1
    exact funext fun z ↦ Equiv.ofBijective_apply_symm_apply f ⟨hf.injective, hsurj⟩ (p z)

/-- Underlying equivalence of `ofIsInduction hf hsurj`. -/
theorem ofIsInduction_def {f : Y → X} (hf : IsInduction f) (hsurj : Surjective f) :
    (ofIsInduction hf hsurj).toEquiv = Equiv.ofBijective f ⟨hf.injective, hsurj⟩ := rfl

/-- Applying `ofIsInduction hf hsurj` at `y` returns `f y`. -/
@[simp, grind =] theorem ofIsInduction_apply {f : Y → X}
    (hf : IsInduction f) (hsurj : Surjective f) (y : Y) : ofIsInduction hf hsurj y = f y := rfl

/-- An injective subduction is a diffeomorphism. -/
def ofIsSubduction {q : X → Y} (hq : IsSubduction q) (hinj : Injective q) : X ≃ᵈ Y where
  toEquiv := Equiv.ofBijective q ⟨hinj, hq.surjective⟩
  dSmooth_toFun := hq.dSmooth
  dSmooth_invFun := by
    have hbij : Bijective q := ⟨hinj, hq.surjective⟩
    let e := Equiv.ofBijective q hbij
    intro n p hp
    refine isPlotOn_univ_iff.mp (isPlotOn_of_locally fun z hz ↦ ?_)
    obtain ⟨v, hv, hzv, -, lift, hlift, hqlift⟩ := locallyLifts_iff.mp (hq.locallyLifts hp) z hz
    refine ⟨v, hv, hzv, (hlift.congr fun w hw ↦ hinj ?_).mono inter_subset_right⟩
    exact (hqlift hw).trans (Equiv.ofBijective_apply_symm_apply q hbij (p w)).symm

/-- Underlying equivalence of `ofIsSubduction hq hinj`. -/
theorem ofIsSubduction_def {q : X → Y} (hq : IsSubduction q) (hinj : Injective q) :
    (ofIsSubduction hq hinj).toEquiv = Equiv.ofBijective q ⟨hinj, hq.surjective⟩ := rfl

/-- Applying `ofIsSubduction hq hinj` at `x` returns `q x`. -/
@[simp, grind =] theorem ofIsSubduction_apply {q : X → Y}
    (hq : IsSubduction q) (hinj : Injective q) (x : X) : ofIsSubduction hq hinj x = q x := rfl
end Core
section Group
variable {X : Type*} [DiffeologicalSpace X]

/-- Underlying equivalence of `DDiffeomorph.refl X`. -/
theorem refl_def : (DDiffeomorph.refl X).toEquiv = Equiv.refl X := rfl

/-- Applying `DDiffeomorph.refl X` at `x` returns `x`. -/
@[simp, grind =] theorem refl_apply (x : X) : DDiffeomorph.refl X x = x := rfl

/-- The inverse of `DDiffeomorph.refl X` is `DDiffeomorph.refl X`. -/
@[simp, grind =] theorem refl_symm : (DDiffeomorph.refl X).symm = DDiffeomorph.refl X := rfl

/-- Identity element `1 = DDiffeomorph.refl X` of the self-diffeomorphism group. -/
instance instOne : One (X ≃ᵈ X) := ⟨DDiffeomorph.refl X⟩

/-- Group multiplication on `X ≃ᵈ X` given by composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instMul : Mul (X ≃ᵈ X) := ⟨fun e₁ e₂ ↦ e₂.trans e₁⟩

/-- Group inversion on `X ≃ᵈ X` given by `e⁻¹ = e.symm`. -/
instance instInv : Inv (X ≃ᵈ X) := ⟨DDiffeomorph.symm⟩

/-- Group division on `X ≃ᵈ X` given by `e₁ / e₂ = e₁ * e₂⁻¹`. -/
instance instDiv : Div (X ≃ᵈ X) := ⟨fun e₁ e₂ ↦ e₁ * e₂⁻¹⟩

/-- Applying the identity self-diffeomorphism `1 : X ≃ᵈ X` to `x` returns `x`. -/
@[simp, grind =] theorem one_apply (x : X) : (1 : X ≃ᵈ X) x = x := rfl

/-- Applying the product `e₁ * e₂` of self-diffeomorphisms to `x` returns `e₁ (e₂ x)`. -/
@[simp, grind =] theorem mul_apply (e₁ e₂ : X ≃ᵈ X) (x : X) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

/-- Applying the inverse `e⁻¹` of a self-diffeomorphism to `x` returns `e.symm x`. -/
@[simp, grind =] theorem inv_apply (e : X ≃ᵈ X) (x : X) : e⁻¹ x = e.symm x := rfl

/-- Self-diffeomorphisms of `X` form a group under composition. -/
instance instGroup : Group (X ≃ᵈ X) where
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := e.self_trans_symm
  div_eq_mul_inv _ _ := rfl

/-- Left action of `X ≃ᵈ X` on `X` by evaluation. -/
instance instMulAction : MulAction (X ≃ᵈ X) X where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Evaluation formula for the canonical action of `X ≃ᵈ X` on `X`. -/
@[grind =] theorem smul_def (e : X ≃ᵈ X) (x : X) : e • x = e x := rfl

/-- The evaluation action of `X ≃ᵈ X` on `X` is faithful. -/
instance instFaithfulSMul : FaithfulSMul (X ≃ᵈ X) X where
  eq_of_smul_eq_smul h := ext h
end Group
section Structural
variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- Symmetry diffeomorphism `X × Y ≃ᵈ Y × X` of binary products. -/
def prodComm : X × Y ≃ᵈ Y × X where
  toEquiv := Equiv.prodComm X Y
  dSmooth_toFun := dSmooth_snd.prodMk dSmooth_fst
  dSmooth_invFun := dSmooth_snd.prodMk dSmooth_fst

/-- Underlying equivalence of `prodComm`. -/
theorem prodComm_def : (prodComm : X × Y ≃ᵈ Y × X).toEquiv = Equiv.prodComm X Y := rfl

/-- Applying `prodComm` to `p : X × Y` swaps its components. -/
@[simp, grind =] theorem prodComm_apply (p : X × Y) : (prodComm : X × Y ≃ᵈ Y × X) p = p.swap := rfl

/-- Applying `prodComm.symm` to `p : Y × X` swaps its components. -/
@[simp, grind =] theorem prodComm_symm_apply (p : Y × X) :
    (prodComm : X × Y ≃ᵈ Y × X).symm p = p.swap := rfl

/-- Associativity diffeomorphism `(X × Y) × Z ≃ᵈ X × (Y × Z)` of binary products. -/
def prodAssoc {Z : Type*} [DiffeologicalSpace Z] : (X × Y) × Z ≃ᵈ X × (Y × Z) where
  toEquiv := Equiv.prodAssoc X Y Z
  dSmooth_toFun :=
    (dSmooth_fst.comp dSmooth_fst).prodMk ((dSmooth_snd.comp dSmooth_fst).prodMk dSmooth_snd)
  dSmooth_invFun :=
    (dSmooth_fst.prodMk (dSmooth_fst.comp dSmooth_snd)).prodMk (dSmooth_snd.comp dSmooth_snd)

/-- Underlying equivalence of `prodAssoc`. -/
theorem prodAssoc_def {Z : Type*} [DiffeologicalSpace Z] :
    (prodAssoc : (X × Y) × Z ≃ᵈ X × (Y × Z)).toEquiv = Equiv.prodAssoc X Y Z := rfl

/-- Applying `prodAssoc` reassociates `((x, y), z)` to `(x, (y, z))`. -/
@[simp, grind =] theorem prodAssoc_apply {Z : Type*} [DiffeologicalSpace Z] (p : (X × Y) × Z) :
    (prodAssoc : (X × Y) × Z ≃ᵈ X × (Y × Z)) p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Applying `prodAssoc.symm` reassociates `(x, (y, z))` to `((x, y), z)`. -/
@[simp, grind =] theorem prodAssoc_symm_apply {Z : Type*} [DiffeologicalSpace Z]
    (p : X × (Y × Z)) : (prodAssoc : (X × Y) × Z ≃ᵈ X × (Y × Z)).symm p = ((p.1, p.2.1), p.2.2) :=
  rfl

/-- Symmetry diffeomorphism `X ⊕ Y ≃ᵈ Y ⊕ X` of binary coproducts. -/
def sumComm : X ⊕ Y ≃ᵈ Y ⊕ X where
  toEquiv := Equiv.sumComm X Y
  dSmooth_toFun := dSmooth_inr.sumElim dSmooth_inl
  dSmooth_invFun := dSmooth_inr.sumElim dSmooth_inl

/-- Underlying equivalence of `sumComm`. -/
theorem sumComm_def : (sumComm : X ⊕ Y ≃ᵈ Y ⊕ X).toEquiv = Equiv.sumComm X Y := rfl

/-- Applying `sumComm` to `s : X ⊕ Y` swaps the summands. -/
@[simp, grind =] theorem sumComm_apply (s : X ⊕ Y) : (sumComm : X ⊕ Y ≃ᵈ Y ⊕ X) s = s.swap := rfl

/-- Applying `sumComm.symm` to `s : Y ⊕ X` swaps the summands. -/
@[simp, grind =] theorem sumComm_symm_apply (s : Y ⊕ X) :
    (sumComm : X ⊕ Y ≃ᵈ Y ⊕ X).symm s = s.swap := rfl

/-- Distributivity diffeomorphism `(X ⊕ Y) × Z ≃ᵈ (X × Z) ⊕ (Y × Z)` of products over sums. -/
def sumProdDistrib {Z : Type*} [DiffeologicalSpace Z] : (X ⊕ Y) × Z ≃ᵈ (X × Z) ⊕ (Y × Z) where
  toEquiv := Equiv.sumProdDistrib X Y Z
  dSmooth_toFun _ p hp := by
    obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
    rcases isPlot_sum_iff.mp hp₁ with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
    · refine isPlot_sum_iff.mpr (Or.inl ⟨fun w ↦ (q w, (p w).2),
        isPlot_prod_iff.mpr ⟨hq, hp₂⟩, funext fun w ↦ ?_⟩)
      have hw : (p w).1 = Sum.inl (q w) := congr_fun hqp w
      rcases hpw : p w with ⟨s, z⟩; rw [hpw] at hw; cases hw; simp [hpw]
    · refine isPlot_sum_iff.mpr (Or.inr ⟨fun w ↦ (q w, (p w).2),
        isPlot_prod_iff.mpr ⟨hq, hp₂⟩, funext fun w ↦ ?_⟩)
      have hw : (p w).1 = Sum.inr (q w) := congr_fun hqp w
      rcases hpw : p w with ⟨s, z⟩; rw [hpw] at hw; cases hw; simp [hpw]
  dSmooth_invFun := (dSmooth_inl.prodMap dSmooth_id).sumElim (dSmooth_inr.prodMap dSmooth_id)

/-- Underlying equivalence of `sumProdDistrib`. -/
theorem sumProdDistrib_def {Z : Type*} [DiffeologicalSpace Z] :
    (sumProdDistrib : (X ⊕ Y) × Z ≃ᵈ (X × Z) ⊕ (Y × Z)).toEquiv = Equiv.sumProdDistrib X Y Z := rfl

/-- Applying `sumProdDistrib` agrees with `Equiv.sumProdDistrib X Y Z`. -/
@[simp, grind =] theorem sumProdDistrib_apply {Z : Type*} [DiffeologicalSpace Z]
    (p : (X ⊕ Y) × Z) :
    (sumProdDistrib : (X ⊕ Y) × Z ≃ᵈ (X × Z) ⊕ (Y × Z)) p = Equiv.sumProdDistrib X Y Z p := rfl

/-- Applying `sumProdDistrib.symm` agrees with `(Equiv.sumProdDistrib X Y Z).symm`. -/
@[simp, grind =] theorem sumProdDistrib_symm_apply {Z : Type*} [DiffeologicalSpace Z]
    (s : (X × Z) ⊕ (Y × Z)) :
    (sumProdDistrib : (X ⊕ Y) × Z ≃ᵈ (X × Z) ⊕ (Y × Z)).symm s =
      (Equiv.sumProdDistrib X Y Z).symm s := rfl
end Structural
section Congr
variable {X₁ X₂ Y₁ Y₂ : Type*} [DiffeologicalSpace X₁] [DiffeologicalSpace X₂]
  [DiffeologicalSpace Y₁] [DiffeologicalSpace Y₂]
/-- Congruence of binary products under componentwise diffeomorphisms. -/
def prodCongr (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) : X₁ × Y₁ ≃ᵈ X₂ × Y₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  dSmooth_toFun := e₁.dSmooth.prodMap e₂.dSmooth
  dSmooth_invFun := e₁.dSmooth_symm.prodMap e₂.dSmooth_symm

/-- Underlying equivalence of `e₁.prodCongr e₂`. -/
theorem prodCongr_def (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) :
    (e₁.prodCongr e₂).toEquiv = e₁.toEquiv.prodCongr e₂.toEquiv := rfl

/-- Applying `e₁.prodCongr e₂` acts componentwise by `e₁` and `e₂`. -/
@[simp, grind =] theorem prodCongr_apply (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) (p : X₁ × Y₁) :
    e₁.prodCongr e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- Applying `(e₁.prodCongr e₂).symm` acts componentwise by `e₁.symm` and `e₂.symm`. -/
@[simp, grind =] theorem prodCongr_symm_apply (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) (p : X₂ × Y₂) :
    (e₁.prodCongr e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

/-- Congruence of binary coproducts under summand-wise diffeomorphisms. -/
def sumCongr (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) : X₁ ⊕ Y₁ ≃ᵈ X₂ ⊕ Y₂ where
  toEquiv := e₁.toEquiv.sumCongr e₂.toEquiv
  dSmooth_toFun := e₁.dSmooth.sumMap e₂.dSmooth
  dSmooth_invFun := e₁.dSmooth_symm.sumMap e₂.dSmooth_symm

/-- Underlying equivalence of `e₁.sumCongr e₂`. -/
theorem sumCongr_def (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) :
    (e₁.sumCongr e₂).toEquiv = e₁.toEquiv.sumCongr e₂.toEquiv := rfl

/-- Applying `e₁.sumCongr e₂` acts summand-wise by `Sum.map e₁ e₂`. -/
@[simp, grind =] theorem sumCongr_apply (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) (s : X₁ ⊕ Y₁) :
    e₁.sumCongr e₂ s = Sum.map e₁ e₂ s := rfl

/-- Applying `(e₁.sumCongr e₂).symm` acts summand-wise by `Sum.map e₁.symm e₂.symm`. -/
@[simp, grind =] theorem sumCongr_symm_apply (e₁ : X₁ ≃ᵈ X₂) (e₂ : Y₁ ≃ᵈ Y₂) (s : X₂ ⊕ Y₂) :
    (e₁.sumCongr e₂).symm s = Sum.map e₁.symm e₂.symm s := rfl
end Congr
section PiCongr
variable {ι : Type*} {X Y : ι → Type*} [∀ i, DiffeologicalSpace (X i)]
  [∀ i, DiffeologicalSpace (Y i)]
/-- Congruence of indexed products under coordinatewise diffeomorphisms. -/
def piCongrRight (e : ∀ i, X i ≃ᵈ Y i) : (∀ i, X i) ≃ᵈ (∀ i, Y i) where
  toEquiv := Equiv.piCongrRight fun i ↦ (e i).toEquiv
  dSmooth_toFun := DSmooth.pi fun i ↦ (e i).dSmooth.comp (dSmooth_apply i)
  dSmooth_invFun := DSmooth.pi fun i ↦ (e i).dSmooth_symm.comp (dSmooth_apply i)

/-- Underlying equivalence of `piCongrRight e`. -/
theorem piCongrRight_def (e : ∀ i, X i ≃ᵈ Y i) :
    (piCongrRight e).toEquiv = Equiv.piCongrRight fun i ↦ (e i).toEquiv := rfl

/-- Applying `piCongrRight e` acts on coordinate `i` by `e i`. -/
@[simp, grind =] theorem piCongrRight_apply (e : ∀ i, X i ≃ᵈ Y i) (f : ∀ i, X i) (i : ι) :
    piCongrRight e f i = e i (f i) := rfl

/-- Applying `(piCongrRight e).symm` acts on coordinate `i` by `(e i).symm`. -/
@[simp, grind =] theorem piCongrRight_symm_apply (e : ∀ i, X i ≃ᵈ Y i) (g : ∀ i, Y i) (i : ι) :
    (piCongrRight e).symm g i = (e i).symm (g i) := rfl
end PiCongr
end DDiffeomorph
section DiffeomorphCriteria
variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- A map `f : Y → X` is the underlying map of a diffeomorphism if and only if `f` is a
surjective induction. -/
theorem isInduction_and_surjective_iff_exists_dDiffeomorph {f : Y → X} :
    IsInduction f ∧ Surjective f ↔ ∃ e : Y ≃ᵈ X, ⇑e = f :=
  ⟨fun ⟨hf, hsurj⟩ ↦ ⟨DDiffeomorph.ofIsInduction hf hsurj, rfl⟩,
   fun ⟨e, h⟩ ↦ h ▸ ⟨e.isInduction, EquivLike.surjective e⟩⟩

/-- Every induction `f : Y → X` restricts to a canonical diffeomorphism `Y ≃ᵈ Set.range f` onto
its range equipped with the subspace diffeology. -/
def _root_.TauCeti.Diffeology.IsInduction.rangeRestrict {f : Y → X} (hf : IsInduction f) :
    Y ≃ᵈ Set.range f where
  toEquiv := Equiv.ofInjective f hf.injective
  dSmooth_toFun := hf.dSmooth_ofInjective
  dSmooth_invFun := hf.dSmooth_ofInjective_symm

/-- Underlying equivalence of `hf.rangeRestrict`. -/
theorem _root_.TauCeti.Diffeology.IsInduction.rangeRestrict_def {f : Y → X} (hf : IsInduction f) :
    hf.rangeRestrict.toEquiv = Equiv.ofInjective f hf.injective := rfl

/-- Coercion of `hf.rangeRestrict y` to `X` equals `f y`. -/
@[simp, grind =] theorem _root_.TauCeti.Diffeology.IsInduction.coe_rangeRestrict_apply
    {f : Y → X} (hf : IsInduction f) (y : Y) : (hf.rangeRestrict y : X) = f y := rfl

/-- A map `q : X → Q` is the underlying map of a diffeomorphism if and only if `q` is an
injective subduction. -/
theorem isSubduction_and_injective_iff_exists_dDiffeomorph {Q : Type*} [DiffeologicalSpace Q]
    {q : X → Q} : IsSubduction q ∧ Injective q ↔ ∃ e : X ≃ᵈ Q, ⇑e = q :=
  ⟨fun ⟨hq, hinj⟩ ↦ ⟨DDiffeomorph.ofIsSubduction hq hinj, rfl⟩,
   fun ⟨e, h⟩ ↦ h ▸ ⟨e.isSubduction, EquivLike.injective e⟩⟩

/-- A map `f : X → Y` is the underlying map of a diffeomorphism if and only if it is
simultaneously an induction and a subduction. -/
theorem isInduction_and_isSubduction_iff_exists_dDiffeomorph {f : X → Y} :
    IsInduction f ∧ IsSubduction f ↔ ∃ e : X ≃ᵈ Y, ⇑e = f :=
  ⟨fun ⟨hind, hsub⟩ ↦ ⟨DDiffeomorph.ofIsInduction hind hsub.surjective, rfl⟩,
   fun ⟨e, h⟩ ↦ h ▸ ⟨e.isInduction, e.isSubduction⟩⟩
end DiffeomorphCriteria
end Diffeology
