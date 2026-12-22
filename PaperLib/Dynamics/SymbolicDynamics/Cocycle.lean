module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Group.Shrink
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Multidimensional Topological Mixing, Gibbs Equivalence, Strip Gluing, and Cocycles

Topological mixing for additive subshifts, continuous group-valued cocycles and uniform word-length
obstructions (`Group.wordLength`), Gibbs equivalence, weak strip gluing on `ℤ × ℤ`, and
cohomological triviality criteria (Schmidt / Chandgotia–Gangloff–Hellouin de Menibus–Oprocha).
-/

@[expose] public section

noncomputable section

open Set

namespace SymbolicDynamics.FullShift

/-! ### Centered boxes in `ℤ × ℤ` and private helpers -/

/-- The centered square box `[-r, r] × [-r, r]` of radius `r : ℕ` in `ℤ × ℤ`. -/
def z2Box (r : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r

theorem z2Box_def (r : ℕ) :
    z2Box r = Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r := rfl

@[simp, grind =]
theorem mem_z2Box_iff {r : ℕ} {u : ℤ × ℤ} :
    u ∈ z2Box r ↔ |u.1| ≤ (r : ℤ) ∧ |u.2| ≤ (r : ℤ) := by
  simp only [z2Box_def, Finset.mem_product, Finset.mem_Icc, abs_le]

theorem mem_z2Box_iff_max_natAbs {r : ℕ} {u : ℤ × ℤ} :
    u ∈ z2Box r ↔ max u.1.natAbs u.2.natAbs ≤ r := by
  simp only [z2Box_def, Finset.mem_product, Finset.mem_Icc, max_le_iff]; omega

theorem z2Box_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : z2Box r₁ ⊆ z2Box r₂ := fun _ hu ↦
  mem_z2Box_iff_max_natAbs.mpr ((mem_z2Box_iff_max_natAbs.mp hu).trans h)

theorem zero_mem_z2Box (r : ℕ) : ((0 : ℤ × ℤ)) ∈ z2Box r := by rw [mem_z2Box_iff]; simp

/-- Every finite subset of `ℤ × ℤ` is contained in `z2Box r` for some radius `r : ℕ`. -/
theorem exists_subset_z2Box (S : Finset (ℤ × ℤ)) : ∃ r : ℕ, S ⊆ z2Box r :=
  ⟨S.sup fun u ↦ max u.1.natAbs u.2.natAbs, fun _ hu ↦ mem_z2Box_iff_max_natAbs.mpr
    (Finset.le_sup (f := fun u : ℤ × ℤ ↦ max u.1.natAbs u.2.natAbs) hu)⟩

private lemma add_not_mem_z2Box_of_lt {R r : ℕ} {w u : ℤ × ℤ}
    (hw : R + r < max w.1.natAbs w.2.natAbs) (hu : u ∈ z2Box r) : w + u ∉ z2Box R := by
  have := mem_z2Box_iff_max_natAbs.mp hu; intro hmem
  have hwu := mem_z2Box_iff_max_natAbs.mp hmem
  simp only [Prod.fst_add, Prod.snd_add] at hwu; omega

private lemma exists_cylinder_subset_of_isOpen {A G : Type*} [TopologicalSpace A]
    [AddMonoid G] {X : Subshift A G} {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) : ∃ S : Finset G, Subtype.val ⁻¹' cylinder S x.val ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨S, u, hu, hpi⟩ := isOpen_pi_iff.mp hV x.val hx
  exact ⟨S, fun _ hy ↦ hpi fun i hi ↦ by rw [hy i (Finset.mem_coe.mp hi)]; exact (hu i hi).2⟩

private lemma exists_finset_eq_of_continuous_discrete {A G B : Type*} [TopologicalSpace A]
    [CompactSpace A] [AddMonoid G] [TopologicalSpace B] [DiscreteTopology B]
    {X : Subshift A G} {f : X → B} (hf : Continuous f) :
    ∃ U : Finset G, ∀ x₁ x₂ : X, (∀ u ∈ U, x₁.val u = x₂.val u) → f x₁ = f x₂ := by
  classical
  have hloc : ∀ x : X, ∃ (Ux : Finset G) (ux : G → Set A),
      (∀ i ∈ Ux, IsOpen (ux i) ∧ x.val i ∈ ux i) ∧
      ∀ x' : X, x'.val ∈ (↑Ux : Set G).pi ux → f x' = f x := fun x ↦ by
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp ((isOpen_discrete {f x}).preimage hf)
    obtain ⟨Ux, ux, hux, hpi⟩ := isOpen_pi_iff.mp hV x.val
      (show x ∈ Subtype.val ⁻¹' V from hVe.symm ▸ mem_singleton _)
    exact ⟨Ux, ux, fun i hi ↦ hux i (Finset.mem_coe.mp hi), fun x' hx' ↦
      mem_singleton_iff.mp (show x' ∈ f ⁻¹' {f x} from hVe ▸ (hpi hx' : x' ∈ _ ⁻¹' V))⟩
  choose Ux ux hux_open hux_eq using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Subtype.val ⁻¹' ((↑(Ux x) : Set G).pi (ux x)))
    (fun x ↦ (isOpen_set_pi (Ux x).finite_toSet fun i hi ↦ (hux_open x i hi).1).preimage
      continuous_subtypeVal)
    fun x _ ↦ mem_iUnion.mpr ⟨x, fun i hi ↦ (hux_open x i (Finset.mem_coe.mp hi)).2⟩
  refine ⟨t.biUnion Ux, fun x₁ x₂ heq ↦ ?_⟩
  obtain ⟨z, hzt, hx₁O⟩ := mem_iUnion₂.mp (ht (mem_univ x₁))
  refine (hux_eq z x₁ hx₁O).trans (hux_eq z x₂ fun i hi ↦ ?_).symm
  rw [← heq i (Finset.subset_biUnion_of_mem Ux hzt (Finset.mem_coe.mp hi))]; exact hx₁O i hi

private lemma exists_z2Box_eq_of_continuous_discrete {A B : Type*} [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {X : Subshift A (ℤ × ℤ)} {f : X → B} (hf : Continuous f) :
    ∃ r : ℕ, ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) → f x₁ = f x₂ :=
  let ⟨U, hU⟩ := exists_finset_eq_of_continuous_discrete hf
  let ⟨r, hr⟩ := exists_subset_z2Box U
  ⟨r, fun x₁ x₂ h ↦ hU x₁ x₂ fun u hu ↦ h u (hr hu)⟩

private lemma continuous_of_depends_on_z2Box {A B : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] {X : Subshift A (ℤ × ℤ)} {f : X → B} {r : ℕ}
    (hf : ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) → f x₁ = f x₂) : Continuous f :=
  continuous_def.mpr fun _ _ ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦
    ⟨Subtype.val ⁻¹' cylinder (z2Box r) x.val, fun y hy ↦ by simpa [hf y x hy] using hx,
      (isOpen_cylinder (z2Box r) x.val).preimage continuous_subtypeVal, fun _ _ ↦ rfl⟩

private lemma eq_const_of_dense_discrete {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] [DiscreteTopology B] {S : Set X} (hS : Dense S) {f : X → B}
    (hf : Continuous f) {b : B} (hfb : ∀ x ∈ S, f x = b) (x : X) : f x = b :=
  let ⟨y, hyf, hyS⟩ := hS.inter_open_nonempty _ ((isOpen_discrete {f x}).preimage hf)
    ⟨x, mem_singleton _⟩
  (mem_singleton_iff.mp hyf).symm.trans (hfb y hyS)

/-- The two-point subshift consisting of the constant configurations `const a` and `const b`. -/
def twoConstSubshift {A G : Type*} [TopologicalSpace A] [T1Space A] [AddMonoid G]
    (a b : A) : Subshift A G where
  carrier := {Function.const G a, Function.const G b}
  isClosed := isClosed_singleton.union isClosed_singleton
  mapsTo _ := by rintro x (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem twoConstSubshift_def {A G : Type*} [TopologicalSpace A] [T1Space A] [AddMonoid G]
    (a b : A) : (twoConstSubshift (G := G) a b : Set (G → A)) =
      {Function.const G a, Function.const G b} := rfl

@[simp, grind =]
theorem mem_twoConstSubshift_iff {A G : Type*} [TopologicalSpace A] [T1Space A] [AddMonoid G]
    {a b : A} {x : G → A} :
    x ∈ twoConstSubshift (G := G) a b ↔
      x = Function.const G a ∨ x = Function.const G b := Iff.rfl

/-! ### Topological mixing for additive subshifts -/

namespace Subshift

section TopologicalMixing

variable {A G : Type*} [TopologicalSpace A] [AddMonoid G]

/-- An additive subshift `X : Subshift A G` is *topologically mixing* if it is nonempty and for
all nonempty open sets `U, V ⊆ X`, `{g : G | (U ∩ σ_g⁻¹(V)).Nonempty}ᶜ` is finite. -/
def IsTopologicallyMixing (X : Subshift A G) : Prop :=
  (X : Set (G → A)).Nonempty ∧
    ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      {g : G | (U ∩ X.restrictShift g ⁻¹' V).Nonempty}ᶜ.Finite

theorem isTopologicallyMixing_def (X : Subshift A G) :
    X.IsTopologicallyMixing = ((X : Set (G → A)).Nonempty ∧
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        {g : G | (U ∩ X.restrictShift g ⁻¹' V).Nonempty}ᶜ.Finite) := rfl

@[simp]
theorem isTopologicallyMixing_iff (X : Subshift A G) :
    X.IsTopologicallyMixing ↔ (X : Set (G → A)).Nonempty ∧
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        {g : G | (U ∩ X.restrictShift g ⁻¹' V).Nonempty}ᶜ.Finite := Iff.rfl

theorem IsTopologicallyMixing.nonempty {X : Subshift A G} (hX : X.IsTopologicallyMixing) :
    (X : Set (G → A)).Nonempty := hX.1

/-- `Finset`-exception characterization of `Subshift.IsTopologicallyMixing`. -/
theorem isTopologicallyMixing_iff_finset (X : Subshift A G) :
    X.IsTopologicallyMixing ↔ (X : Set (G → A)).Nonempty ∧
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ F : Finset G, ∀ g ∉ F, ∃ x : X, x ∈ U ∧ X.restrictShift g x ∈ V :=
  and_congr_right fun _ ↦ forall₄_congr fun _ _ _ _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun hfin ↦ ⟨hfin.toFinset, fun _ hg ↦ by_contra fun hne ↦
        hg (hfin.mem_toFinset.mpr fun ⟨x, hxU, hxV⟩ ↦ hne ⟨x, hxU, hxV⟩)⟩,
      fun ⟨F, hF⟩ ↦ F.finite_toSet.subset fun g hg ↦ by_contra fun hgF ↦
        let ⟨x, hxU, hxV⟩ := hF g hgF; hg ⟨x, hxU, hxV⟩⟩

/-- The empty subshift `⊥` is not topologically mixing. -/
theorem not_isTopologicallyMixing_bot : ¬ (⊥ : Subshift A G).IsTopologicallyMixing :=
  fun h ↦ by simpa using h.nonempty

/-- Cylinder characterization of topological mixing over a discrete alphabet. -/
theorem isTopologicallyMixing_iff_cylinder [DiscreteTopology A] (X : Subshift A G) :
    X.IsTopologicallyMixing ↔ (X : Set (G → A)).Nonempty ∧
      ∀ (S₁ S₂ : Finset G) (x₁ : G → A), x₁ ∈ X → ∀ (x₂ : G → A), x₂ ∈ X →
        ∃ F : Finset G, ∀ g ∉ F, ∃ z ∈ X,
          (∀ u ∈ S₁, z u = x₁ u) ∧ (∀ u ∈ S₂, shift g z u = x₂ u) := by
  rw [isTopologicallyMixing_iff_finset]
  refine and_congr_right fun _ ↦ ⟨fun hmix S₁ S₂ x₁ hx₁ x₂ hx₂ ↦ ?_,
    fun hcyl U V hU ⟨x₁, hx₁⟩ hV ⟨x₂, hx₂⟩ ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hmix (Subtype.val ⁻¹' cylinder S₁ x₁) (Subtype.val ⁻¹' cylinder S₂ x₂)
      ((isOpen_cylinder S₁ x₁).preimage continuous_subtypeVal) ⟨⟨x₁, hx₁⟩, fun _ _ ↦ rfl⟩
      ((isOpen_cylinder S₂ x₂).preimage continuous_subtypeVal) ⟨⟨x₂, hx₂⟩, fun _ _ ↦ rfl⟩
    exact ⟨F, fun g hg ↦ let ⟨z, hzU, hzV⟩ := hF g hg; ⟨z.val, z.property, hzU, hzV⟩⟩
  · obtain ⟨S₁, hS₁⟩ := exists_cylinder_subset_of_isOpen hU hx₁
    obtain ⟨S₂, hS₂⟩ := exists_cylinder_subset_of_isOpen hV hx₂
    obtain ⟨F, hF⟩ := hcyl S₁ S₂ x₁.val x₁.property x₂.val x₂.property
    exact ⟨F, fun g hg ↦
      let ⟨z, hzX, hz₁, hz₂⟩ := hF g hg; ⟨⟨z, hzX⟩, hS₁ hz₁, hS₂ hz₂⟩⟩

/-- Box characterization of topological mixing for `ℤ × ℤ` subshifts over a discrete alphabet. -/
theorem isTopologicallyMixing_z2_iff_box [DiscreteTopology A] (X : Subshift A (ℤ × ℤ)) :
    X.IsTopologicallyMixing ↔ (X : Set ((ℤ × ℤ) → A)).Nonempty ∧
      ∀ (r : ℕ) (x₁ : (ℤ × ℤ) → A), x₁ ∈ X → ∀ (x₂ : (ℤ × ℤ) → A), x₂ ∈ X →
        ∃ R : ℕ, ∀ v : ℤ × ℤ, R ≤ max v.1.natAbs v.2.natAbs → ∃ z ∈ X,
          (∀ u ∈ z2Box r, z u = x₁ u) ∧ (∀ u ∈ z2Box r, shift v z u = x₂ u) := by
  rw [isTopologicallyMixing_iff_cylinder]
  refine and_congr_right fun _ ↦ ⟨fun hcyl r x₁ hx₁ x₂ hx₂ ↦ ?_,
    fun hbox S₁ S₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hcyl (z2Box r) (z2Box r) x₁ hx₁ x₂ hx₂
    obtain ⟨M, hM⟩ := exists_subset_z2Box F
    refine ⟨M + 1, fun v hv ↦ hF v fun hvF ↦ ?_⟩
    have := mem_z2Box_iff_max_natAbs.mp (hM hvF); omega
  · classical
    obtain ⟨r, hr⟩ := exists_subset_z2Box (S₁ ∪ S₂)
    obtain ⟨R, hR⟩ := hbox r x₁ hx₁ x₂ hx₂
    refine ⟨z2Box R, fun v hv ↦ ?_⟩
    have hvR : R ≤ max v.1.natAbs v.2.natAbs := by rw [mem_z2Box_iff_max_natAbs] at hv; omega
    obtain ⟨z, hzX, hz₁, hz₂⟩ := hR v hvR
    exact ⟨z, hzX, fun u hu ↦ hz₁ u (hr (Finset.mem_union_left S₂ hu)),
      fun u hu ↦ hz₂ u (hr (Finset.mem_union_right S₁ hu))⟩

/-- Topological mixing is preserved under topological conjugacy of subshifts. -/
theorem isTopologicallyMixing_of_subshiftEquiv {B : Type*} [TopologicalSpace B]
    {X : Subshift A G} {Y : Subshift B G} (e : SubshiftEquiv X Y)
    (hX : X.IsTopologicallyMixing) : Y.IsTopologicallyMixing := by
  refine ⟨let ⟨x, hx⟩ := hX.nonempty; ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property⟩,
    fun U V hU ⟨y₁, hy₁⟩ hV ⟨y₂, hy₂⟩ ↦ ?_⟩
  have hfin := hX.2 (e ⁻¹' U) (e ⁻¹' V) (hU.preimage e.continuous)
    ⟨e.symm y₁, by simp [hy₁]⟩ (hV.preimage e.continuous) ⟨e.symm y₂, by simp [hy₂]⟩
  refine hfin.subset fun g hg ⟨x, hxU, hxV⟩ ↦ hg ⟨e x, hxU, ?_⟩
  change Y.restrictShift g (e x) ∈ V; rw [← e.map_restrictShift g x]; exact hxV

/-- Topological mixing is invariant under topological conjugacy of subshifts. -/
theorem isTopologicallyMixing_iff_of_subshiftEquiv {B : Type*} [TopologicalSpace B]
    {X : Subshift A G} {Y : Subshift B G} (e : SubshiftEquiv X Y) :
    X.IsTopologicallyMixing ↔ Y.IsTopologicallyMixing :=
  ⟨isTopologicallyMixing_of_subshiftEquiv e, isTopologicallyMixing_of_subshiftEquiv e.symm⟩

end TopologicalMixing

/-! ### Continuous group-valued cocycles, coboundaries, cohomology, and word-length bounds -/

/-- The coboundary cocycle `b x * (b (σ_g x))⁻¹` determined by a transfer function `b : X → Γ`. -/
def coboundary {A G Γ : Type*} [TopologicalSpace A] [AddMonoid G] [Group Γ]
    (X : Subshift A G) (b : X → Γ) (x : X) (g : G) : Γ :=
  b x * (b (X.restrictShift g x))⁻¹

theorem coboundary_def {A G Γ : Type*} [TopologicalSpace A] [AddMonoid G] [Group Γ]
    (X : Subshift A G) (b : X → Γ) (x : X) (g : G) :
    X.coboundary b x g = b x * (b (X.restrictShift g x))⁻¹ := rfl

@[simp, grind =]
theorem coboundary_apply {A G Γ : Type*} [TopologicalSpace A] [AddMonoid G] [Group Γ]
    (X : Subshift A G) (b : X → Γ) (x : X) (g : G) :
    X.coboundary b x g = b x * (b (X.restrictShift g x))⁻¹ := rfl

section Cocycles

variable {A G Γ : Type*} [TopologicalSpace A] [AddMonoid G] [Group Γ] [TopologicalSpace Γ]

/-- A map `c : X → G → Γ` is a continuous *cocycle* on `X : Subshift A G` if each slice
`x ↦ c x g` is continuous and `c x (g₁ + g₂) = c x g₁ * c (σ_{g₁} x) g₂`. -/
def IsCocycle (X : Subshift A G) (c : X → G → Γ) : Prop :=
  (∀ g : G, Continuous fun x ↦ c x g) ∧
    ∀ (x : X) (g₁ g₂ : G), c x (g₁ + g₂) = c x g₁ * c (X.restrictShift g₁ x) g₂

theorem isCocycle_def (X : Subshift A G) (c : X → G → Γ) :
    X.IsCocycle c = ((∀ g : G, Continuous fun x ↦ c x g) ∧
      ∀ (x : X) (g₁ g₂ : G), c x (g₁ + g₂) = c x g₁ * c (X.restrictShift g₁ x) g₂) := rfl

@[simp, grind =]
theorem isCocycle_iff (X : Subshift A G) (c : X → G → Γ) :
    X.IsCocycle c ↔ (∀ g : G, Continuous fun x ↦ c x g) ∧
      ∀ (x : X) (g₁ g₂ : G), c x (g₁ + g₂) = c x g₁ * c (X.restrictShift g₁ x) g₂ := Iff.rfl

theorem IsCocycle.continuous {X : Subshift A G} {c : X → G → Γ} (hc : X.IsCocycle c) (g : G) :
    Continuous fun x ↦ c x g := hc.1 g

theorem IsCocycle.map_add {X : Subshift A G} {c : X → G → Γ} (hc : X.IsCocycle c)
    (x : X) (g₁ g₂ : G) :
    c x (g₁ + g₂) = c x g₁ * c (X.restrictShift g₁ x) g₂ := hc.2 x g₁ g₂

theorem IsCocycle.map_zero {X : Subshift A G} {c : X → G → Γ} (hc : X.IsCocycle c) (x : X) :
    c x 0 = 1 := by
  have h := hc.map_add x 0 0; rw [add_zero, X.restrictShift_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem IsCocycle.map_neg {G : Type*} [AddGroup G] {X : Subshift A G} {c : X → G → Γ}
    (hc : X.IsCocycle c) (x : X) (g : G) : c x (-g) = (c (X.restrictShift (-g) x) g)⁻¹ := by
  have h := hc.map_add x (-g) g; rw [neg_add_cancel, hc.map_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem IsCocycle.comp_monoidHom {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [DiscreteTopology Γ] {X : Subshift A G} {c : X → G → Γ} (hc : X.IsCocycle c)
    (φ : Γ →* Γ') : X.IsCocycle (fun x g ↦ φ (c x g)) :=
  ⟨fun g ↦ continuous_of_discreteTopology.comp (hc.continuous g),
    fun x g₁ g₂ ↦ by dsimp only; rw [hc.map_add, map_mul]⟩

theorem isCocycle_coboundary [IsTopologicalGroup Γ] (X : Subshift A G) {b : X → Γ}
    (hb : Continuous b) : X.IsCocycle (X.coboundary b) :=
  ⟨fun g ↦ hb.mul ((hb.comp (X.continuous_restrictShift g)).inv), fun _ _ _ ↦ by
    simp only [coboundary_apply, X.restrictShift_add, mul_assoc, inv_mul_cancel_left]⟩

/-- A cocycle `c` is a *coboundary* if `c x g = b x * (b (σ_g x))⁻¹` for a continuous `b`. -/
def IsCoboundary (X : Subshift A G) (c : X → G → Γ) : Prop :=
  ∃ b : X → Γ, Continuous b ∧ ∀ x g, c x g = b x * (b (X.restrictShift g x))⁻¹

theorem isCoboundary_def (X : Subshift A G) (c : X → G → Γ) :
    X.IsCoboundary c =
      (∃ b : X → Γ, Continuous b ∧ ∀ x g, c x g = b x * (b (X.restrictShift g x))⁻¹) := rfl

@[simp, grind =]
theorem isCoboundary_iff (X : Subshift A G) (c : X → G → Γ) :
    X.IsCoboundary c ↔
      ∃ b : X → Γ, Continuous b ∧ ∀ x g, c x g = b x * (b (X.restrictShift g x))⁻¹ := Iff.rfl

/-- Two cocycles `c₁, c₂` are *cohomologous* if `c₁ x g = b x * c₂ x g * (b (σ_g x))⁻¹` for
some continuous `b : X → Γ`. -/
def IsCohomologous (X : Subshift A G) (c₁ c₂ : X → G → Γ) : Prop :=
  ∃ b : X → Γ, Continuous b ∧ ∀ x g, c₁ x g = b x * c₂ x g * (b (X.restrictShift g x))⁻¹

theorem isCohomologous_def (X : Subshift A G) (c₁ c₂ : X → G → Γ) :
    X.IsCohomologous c₁ c₂ = (∃ b : X → Γ, Continuous b ∧
      ∀ x g, c₁ x g = b x * c₂ x g * (b (X.restrictShift g x))⁻¹) := rfl

@[simp, grind =]
theorem isCohomologous_iff (X : Subshift A G) (c₁ c₂ : X → G → Γ) :
    X.IsCohomologous c₁ c₂ ↔ ∃ b : X → Γ, Continuous b ∧
      ∀ x g, c₁ x g = b x * c₂ x g * (b (X.restrictShift g x))⁻¹ := Iff.rfl

theorem equivalence_isCohomologous [IsTopologicalGroup Γ] (X : Subshift A G) :
    Equivalence (X.IsCohomologous (Γ := Γ)) where
  refl _ := ⟨fun _ ↦ 1, continuous_const, fun _ _ ↦ by simp⟩
  symm := fun ⟨b, hb, h⟩ ↦ ⟨fun x ↦ (b x)⁻¹, hb.inv, fun x g ↦ by rw [h x g]; group⟩
  trans := fun ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦
    ⟨fun x ↦ b₁ x * b₂ x, hb₁.mul hb₂, fun x g ↦ by rw [h₁ x g, h₂ x g, mul_inv_rev]; group⟩

/-- A cocycle `c` is *trivial* if it is cohomologous to a homomorphism
`θ : Multiplicative G →* Γ`. -/
def IsTrivialCocycle (X : Subshift A G) (c : X → G → Γ) : Prop :=
  ∃ (θ : Multiplicative G →* Γ) (b : X → Γ), Continuous b ∧
    ∀ x g, c x g = b x * θ (Multiplicative.ofAdd g) * (b (X.restrictShift g x))⁻¹

theorem isTrivialCocycle_def (X : Subshift A G) (c : X → G → Γ) :
    X.IsTrivialCocycle c = (∃ (θ : Multiplicative G →* Γ) (b : X → Γ), Continuous b ∧
      ∀ x g, c x g = b x * θ (Multiplicative.ofAdd g) * (b (X.restrictShift g x))⁻¹) := rfl

@[simp, grind =]
theorem isTrivialCocycle_iff (X : Subshift A G) (c : X → G → Γ) :
    X.IsTrivialCocycle c ↔ ∃ (θ : Multiplicative G →* Γ) (b : X → Γ), Continuous b ∧
      ∀ x g, c x g = b x * θ (Multiplicative.ofAdd g) * (b (X.restrictShift g x))⁻¹ :=
  Iff.rfl

theorem isTrivialCocycle_iff_isCohomologous_hom (X : Subshift A G) (c : X → G → Γ) :
    X.IsTrivialCocycle c ↔ ∃ θ : Multiplicative G →* Γ,
      X.IsCohomologous c (fun _ g ↦ θ (Multiplicative.ofAdd g)) := Iff.rfl

theorem IsCoboundary.isTrivialCocycle {X : Subshift A G} {c : X → G → Γ}
    (hc : X.IsCoboundary c) : X.IsTrivialCocycle c :=
  let ⟨b, hb, h⟩ := hc; ⟨1, b, hb, fun x g ↦ by simpa using h x g⟩

theorem IsTrivialCocycle.comp_monoidHom {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [DiscreteTopology Γ] {X : Subshift A G} {c : X → G → Γ} (hc : X.IsTrivialCocycle c)
    (φ : Γ →* Γ') : X.IsTrivialCocycle (fun x g ↦ φ (c x g)) := by
  obtain ⟨θ, b, hb, h⟩ := hc
  refine ⟨φ.comp θ, fun x ↦ φ (b x), continuous_of_discreteTopology.comp hb, fun x g ↦ ?_⟩
  dsimp only; rw [h x g, map_mul, map_mul, map_inv, MonoidHom.comp_apply]

/-- **Uniform word-length obstruction for trivial cocycles**: over a compact alphabet and a
discrete group `Γ` generated by `S`, `Nat.dist (Group.wordLength S (c x g)) (Group.wordLength S
(c x' g))` is uniformly bounded across all `x, x' : X` and `g : G`. -/
theorem IsTrivialCocycle.exists_natDist_wordLength_le [CompactSpace A] [DiscreteTopology Γ]
    {X : Subshift A G} {c : X → G → Γ} (hc : X.IsTrivialCocycle c)
    {S : Set Γ} (hS : Subgroup.closure S = ⊤) :
    ∃ K : ℕ, ∀ (x x' : X) (g : G),
      Nat.dist (Group.wordLength S (c x g)) (Group.wordLength S (c x' g)) ≤ K := by
  obtain ⟨θ, b, hb, hcb⟩ := hc
  have hfin : (range b).Finite := (isCompact_range hb).finite_of_discrete
  let M : ℕ := hfin.toFinset.sup (Group.wordLength S)
  have hb_le : ∀ x : X, Group.wordLength S (b x) ≤ M := fun x ↦
    Finset.le_sup (f := Group.wordLength S) (hfin.mem_toFinset.mpr ⟨x, rfl⟩)
  have hbound : ∀ (x : X) (g : G),
      Group.wordLength S (c x g) ≤ Group.wordLength S (θ (Multiplicative.ofAdd g)) + 2 * M ∧
      Group.wordLength S (θ (Multiplicative.ofAdd g)) ≤ Group.wordLength S (c x g) + 2 * M := by
    intro x g; have hx := hb_le x; have hgx := hb_le (X.restrictShift g x)
    refine ⟨?_, ?_⟩
    · rw [hcb x g]
      have h1 := Group.wordLength_mul_le hS (b x * θ (Multiplicative.ofAdd g))
        (b (X.restrictShift g x))⁻¹
      have h2 := Group.wordLength_mul_le hS (b x) (θ (Multiplicative.ofAdd g))
      rw [Group.wordLength_inv] at h1; omega
    · rw [show θ (Multiplicative.ofAdd g) = (b x)⁻¹ * c x g * b (X.restrictShift g x) by
        rw [hcb x g]; group]
      have h1 := Group.wordLength_mul_le hS ((b x)⁻¹ * c x g) (b (X.restrictShift g x))
      have h2 := Group.wordLength_mul_le hS (b x)⁻¹ (c x g)
      rw [Group.wordLength_inv] at h2; omega
  refine ⟨4 * M, fun x x' g ↦ ?_⟩
  have ⟨h1, h4⟩ := hbound x g; have ⟨h3, h2⟩ := hbound x' g; rw [Nat.dist]; omega

end Cocycles

section CohomologicalTrivialityDef

variable {A G : Type*} [TopologicalSpace A] [AddMonoid G]

/-- A subshift `X : Subshift A G` is *cohomologically trivial* if every continuous cocycle on `X`
taking values in a `Type`-small discrete group is trivial. -/
def IsCohomologicallyTrivial (X : Subshift A G) : Prop :=
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] (c : X → G → Γ),
    X.IsCocycle c → X.IsTrivialCocycle c

theorem isCohomologicallyTrivial_def (X : Subshift A G) :
    X.IsCohomologicallyTrivial =
      (∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] (c : X → G → Γ),
        X.IsCocycle c → X.IsTrivialCocycle c) := rfl

@[simp]
theorem isCohomologicallyTrivial_iff (X : Subshift A G) :
    X.IsCohomologicallyTrivial ↔
      ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] (c : X → G → Γ),
        X.IsCocycle c → X.IsTrivialCocycle c := Iff.rfl

theorem isCohomologicallyTrivial_of_subshiftEquiv {B : Type*} [TopologicalSpace B]
    {X : Subshift A G} {Y : Subshift B G} (e : SubshiftEquiv X Y)
    (hX : X.IsCohomologicallyTrivial) : Y.IsCohomologicallyTrivial := by
  intro Γ _ _ _ c hc
  obtain ⟨θ, b, hb, hcb⟩ := hX Γ (fun x g ↦ c (e x) g)
    ⟨fun g ↦ (hc.continuous g).comp e.continuous, fun x g₁ g₂ ↦ by
      dsimp only; rw [hc.map_add, e.map_restrictShift]⟩
  refine ⟨θ, fun y ↦ b (e.symm y), hb.comp e.symm.continuous, fun y g ↦ ?_⟩
  simpa only [e.apply_symm_apply, e.symm.map_restrictShift] using hcb (e.symm y) g

theorem isCohomologicallyTrivial_iff_of_subshiftEquiv {B : Type*} [TopologicalSpace B]
    {X : Subshift A G} {Y : Subshift B G} (e : SubshiftEquiv X Y) :
    X.IsCohomologicallyTrivial ↔ Y.IsCohomologicallyTrivial :=
  ⟨isCohomologicallyTrivial_of_subshiftEquiv e,
    isCohomologicallyTrivial_of_subshiftEquiv e.symm⟩

private lemma countable_subgroup_closure {Γ : Type*} [Group Γ] {S : Set Γ} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  have : Countable (Group.symmUnit S) :=
    ((hS.union (hS.preimage inv_injective)).union (Set.countable_singleton 1)).to_subtype
  let f : List (Group.symmUnit S) → Subgroup.closure S := fun l ↦
    ⟨(l.map Subtype.val).prod, by
      rw [← SetLike.mem_coe, ← Group.submonoid_closure_symmUnit_eq_subgroup_closure]
      exact Submonoid.list_prod_mem _ fun _ hx ↦ by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact Submonoid.subset_closure a.property⟩
  refine Function.Surjective.countable (f := f) fun ⟨g, hg⟩ ↦ ?_
  rw [← SetLike.mem_coe, ← Group.submonoid_closure_symmUnit_eq_subgroup_closure] at hg
  obtain ⟨w, hw, rfl⟩ := Monoid.mem_closure_iff_exists_isWordOver.mp hg
  exact ⟨w.pmap Subtype.mk hw, Subtype.ext (by simp [f, List.map_pmap])⟩

/-- Universe-polymorphic transfer of cohomological triviality: over a compact alphabet and
countable index monoid, `X.IsCohomologicallyTrivial` implies triviality of every continuous
cocycle into a discrete group `Γ : Type*` in any universe. -/
theorem IsCohomologicallyTrivial.isTrivialCocycle [CompactSpace A] [Countable G]
    {X : Subshift A G} (hX : X.IsCohomologicallyTrivial) {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {c : X → G → Γ} (hc : X.IsCocycle c) :
    X.IsTrivialCocycle c := by
  let S : Set Γ := ⋃ g : G, range fun x : X ↦ c x g
  let H : Subgroup Γ := Subgroup.closure S
  have : Countable H := countable_subgroup_closure (Set.countable_iUnion fun g ↦
    ((isCompact_range (hc.continuous g)).finite_of_discrete).countable)
  let _ : TopologicalSpace (Shrink.{0} H) := ⊥
  have : DiscreteTopology (Shrink.{0} H) := ⟨rfl⟩
  let φ : Shrink.{0} H ≃* H := Shrink.mulEquiv
  let ι : Shrink.{0} H →* Γ := H.subtype.comp φ.toMonoidHom
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp φ.injective
  let c₀ : X → G → Shrink.{0} H := fun x g ↦
    φ.symm ⟨c x g, Subgroup.subset_closure (mem_iUnion.mpr ⟨g, x, rfl⟩)⟩
  have hι_c₀ : ∀ x g, ι (c₀ x g) = c x g := fun x g ↦ by simp [ι, c₀]
  have hc₀ : X.IsCocycle c₀ :=
    ⟨fun g ↦ continuous_discrete_rng.mpr fun γ ↦
        (show (fun x ↦ c₀ x g) ⁻¹' {γ} = (fun x ↦ c x g) ⁻¹' {ι γ} from Set.ext fun x ↦
          ⟨fun h ↦ by simp only [mem_preimage, mem_singleton_iff] at h ⊢; rw [← h, hι_c₀],
           fun h ↦ hι_inj ((hι_c₀ x g).trans h)⟩) ▸
          (isOpen_discrete {ι γ}).preimage (hc.continuous g),
      fun x g₁ g₂ ↦ hι_inj (by rw [map_mul, hι_c₀, hι_c₀, hι_c₀, hc.map_add])⟩
  simpa only [hι_c₀] using (hX (Shrink.{0} H) c₀ hc₀).comp_monoidHom ι

end CohomologicalTrivialityDef

end Subshift

/-! ### Gibbs equivalence and weak strip gluing on `ℤ × ℤ` -/

section GibbsEquivalence

variable {A G : Type*}

/-- Two configurations `x, y : G → A` are *Gibbs equivalent* (homoclinic) if they differ at only
finitely many coordinates. -/
def IsGibbsEquiv (x y : G → A) : Prop := {g : G | x g ≠ y g}.Finite

theorem isGibbsEquiv_def (x y : G → A) :
    IsGibbsEquiv x y = {g : G | x g ≠ y g}.Finite := rfl

@[simp, grind =]
theorem isGibbsEquiv_iff {x y : G → A} :
    IsGibbsEquiv x y ↔ {g : G | x g ≠ y g}.Finite := Iff.rfl

theorem equivalence_isGibbsEquiv : Equivalence (IsGibbsEquiv (A := A) (G := G)) where
  refl x := by simp [isGibbsEquiv_iff]
  symm h := h.subset fun _ h' ↦ h'.symm
  trans {x y _} hxy hyz := (hxy.union hyz).subset fun g hxz ↦ by
    by_cases hxy' : x g = y g
    · exact Or.inr fun hyz' ↦ hxz (hxy'.trans hyz')
    · exact Or.inl hxy'

theorem IsGibbsEquiv.shift [AddMonoid G] [IsLeftCancelAdd G] {x y : G → A}
    (h : IsGibbsEquiv x y) (g : G) : IsGibbsEquiv (shift g x) (shift g y) :=
  h.preimage (add_right_injective g).injOn

/-- The Gibbs equivalence class of a reference configuration `x₀` inside a subshift `X`. -/
def Subshift.gibbsClass [TopologicalSpace A] [AddMonoid G] (X : Subshift A G) (x₀ : G → A) :
    Set X := {x : X | IsGibbsEquiv x.val x₀}

theorem Subshift.gibbsClass_def [TopologicalSpace A] [AddMonoid G] (X : Subshift A G)
    (x₀ : G → A) : X.gibbsClass x₀ = {x : X | IsGibbsEquiv x.val x₀} := rfl

@[simp, grind =]
theorem Subshift.mem_gibbsClass_iff [TopologicalSpace A] [AddMonoid G] {X : Subshift A G}
    {x₀ : G → A} {x : X} : x ∈ X.gibbsClass x₀ ↔ IsGibbsEquiv x.val x₀ := Iff.rfl

theorem Subshift.mem_gibbsClass_self [TopologicalSpace A] [AddMonoid G] (X : Subshift A G)
    {x₀ : G → A} (hx₀ : x₀ ∈ X) : (⟨x₀, hx₀⟩ : X) ∈ X.gibbsClass x₀ :=
  equivalence_isGibbsEquiv.refl x₀

theorem isGibbsEquiv_z2_iff_exists_z2Box {x y : (ℤ × ℤ) → A} :
    IsGibbsEquiv x y ↔ ∃ R : ℕ, ∀ u : ℤ × ℤ, u ∉ z2Box R → x u = y u := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hR⟩ ↦ (z2Box R).finite_toSet.subset
    fun u hu ↦ by_contra fun hnot ↦ hu (hR u hnot)⟩
  obtain ⟨R, hR⟩ := exists_subset_z2Box h.toFinset
  exact ⟨R, fun u hu ↦ by_contra fun hne ↦ hu (hR (h.mem_toFinset.mpr hne))⟩

end GibbsEquivalence

namespace Subshift

section StripGluing

variable {A : Type*} [TopologicalSpace A]

/-- A `ℤ × ℤ` subshift `X` satisfies the *weak strip gluing property* relative to `x₀` if there
is a threshold `r₀` such that for all `r ≥ r₀` and `x, x' ∈ X.gibbsClass x₀` agreeing on
`z2Box r`, some `z ∈ X.gibbsClass x₀` agrees with `x` on `[-r, ∞) × [-r, r]` and with `x'` on
`(-∞, r] × [-r, r]`. -/
def HasWeakStripGluing (X : Subshift A (ℤ × ℤ)) (x₀ : (ℤ × ℤ) → A) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x ∈ X.gibbsClass x₀, ∀ x' ∈ X.gibbsClass x₀,
    (∀ u ∈ z2Box r, x.val u = x'.val u) → ∃ z ∈ X.gibbsClass x₀,
      (∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u) ∧
      (∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u)

theorem hasWeakStripGluing_def (X : Subshift A (ℤ × ℤ)) (x₀ : (ℤ × ℤ) → A) :
    X.HasWeakStripGluing x₀ = (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x ∈ X.gibbsClass x₀,
      ∀ x' ∈ X.gibbsClass x₀, (∀ u ∈ z2Box r, x.val u = x'.val u) → ∃ z ∈ X.gibbsClass x₀,
        (∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u) ∧
        (∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u)) := rfl

@[simp]
theorem hasWeakStripGluing_iff (X : Subshift A (ℤ × ℤ)) (x₀ : (ℤ × ℤ) → A) :
    X.HasWeakStripGluing x₀ ↔ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x ∈ X.gibbsClass x₀,
      ∀ x' ∈ X.gibbsClass x₀, (∀ u ∈ z2Box r, x.val u = x'.val u) → ∃ z ∈ X.gibbsClass x₀,
        (∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u) ∧
        (∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u) := Iff.rfl

/-- A `ℤ × ℤ` subshift `X` satisfies *uniform weak strip gluing* if weak strip gluing holds with
a single threshold `r₀` across all Gibbs-equivalent pairs `(x, x')` in `X`. -/
def HasUniformWeakStripGluing (X : Subshift A (ℤ × ℤ)) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x x' : X, IsGibbsEquiv x.val x'.val →
    (∀ u ∈ z2Box r, x.val u = x'.val u) → ∃ z : X, IsGibbsEquiv z.val x.val ∧
      (∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u) ∧
      (∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u)

theorem hasUniformWeakStripGluing_def (X : Subshift A (ℤ × ℤ)) :
    X.HasUniformWeakStripGluing = (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x x' : X, IsGibbsEquiv x.val x'.val →
      (∀ u ∈ z2Box r, x.val u = x'.val u) → ∃ z : X, IsGibbsEquiv z.val x.val ∧
        (∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u) ∧
        (∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u)) := rfl

@[simp]
theorem hasUniformWeakStripGluing_iff (X : Subshift A (ℤ × ℤ)) :
    X.HasUniformWeakStripGluing ↔ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x x' : X, IsGibbsEquiv x.val x'.val →
      (∀ u ∈ z2Box r, x.val u = x'.val u) → ∃ z : X, IsGibbsEquiv z.val x.val ∧
        (∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u) ∧
        (∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u) := Iff.rfl

theorem HasUniformWeakStripGluing.hasWeakStripGluing {X : Subshift A (ℤ × ℤ)}
    (h : X.HasUniformWeakStripGluing) (x₀ : (ℤ × ℤ) → A) : X.HasWeakStripGluing x₀ :=
  let ⟨r₀, hr₀⟩ := h
  ⟨r₀, fun r hr x hx x' hx' heq ↦
    let ⟨z, hzx, hright, hleft⟩ := hr₀ r hr x x'
      (equivalence_isGibbsEquiv.trans hx (equivalence_isGibbsEquiv.symm hx')) heq
    ⟨z, equivalence_isGibbsEquiv.trans hzx hx, hright, hleft⟩⟩

end StripGluing

/-! ### Proof machinery and main cohomological triviality theorems -/

section CohomologicalTrivialityHelpers

private lemma int_const_of_unit_steps {α : Type*} {g : ℤ → α}
    (hpos : ∀ n : ℕ, g ((n : ℤ) + 1) = g (n : ℤ))
    (hneg : ∀ n : ℕ, g (-(n : ℤ) - 1) = g (-(n : ℤ))) (k : ℤ) : g k = g 0 := by
  have hp : ∀ n : ℕ, g (n : ℤ) = g 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_add, Nat.cast_one]; exact (hpos n).trans ih
  have hn : ∀ n : ℕ, g (-(n : ℤ)) = g 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega]; exact (hneg n).trans ih
  rcases le_or_gt 0 k with hk | hk
  · rw [← Int.natAbs_of_nonneg hk]; exact hp k.natAbs
  · rw [show k = -(k.natAbs : ℤ) by omega]; exact hn k.natAbs

private lemma exterior_const_of_unit_steps {α : Type*} {f : (ℤ × ℤ) → α} {L : ℕ}
    (hstep : ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs →
      f (w + (1, 0)) = f w ∧ f (w + (-1, 0)) = f w ∧
      f (w + (0, 1)) = f w ∧ f (w + (0, -1)) = f w) :
    ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs → f w = f ((L + 1 : ℤ), 0) := by
  have hvert : ∀ (a : ℤ), L < a.natAbs → ∀ b : ℤ, f (a, b) = f (a, 0) := fun a ha ↦
    int_const_of_unit_steps
      (fun n ↦ by simpa [Prod.mk_add_mk] using
        (hstep (a, n) (lt_of_lt_of_le ha (le_max_left _ _))).2.2.1)
      (fun n ↦ by simpa [Prod.mk_add_mk, sub_eq_add_neg] using
        (hstep (a, -(n : ℤ)) (lt_of_lt_of_le ha (le_max_left _ _))).2.2.2)
  have hhoriz : ∀ (b : ℤ), L < b.natAbs → ∀ a : ℤ, f (a, b) = f (0, b) := fun b hb ↦
    int_const_of_unit_steps
      (fun n ↦ by simpa [Prod.mk_add_mk] using
        (hstep (n, b) (lt_of_lt_of_le hb (le_max_right _ _))).1)
      (fun n ↦ by simpa [Prod.mk_add_mk, sub_eq_add_neg] using
        (hstep (-(n : ℤ), b) (lt_of_lt_of_le hb (le_max_right _ _))).2.1)
  have hL1 : L < ((L + 1 : ℤ)).natAbs := by omega
  rintro ⟨a, b⟩ hw
  rcases lt_max_iff.mp hw with ha | hb
  · exact (hvert a ha b).trans ((hvert a ha (L + 1 : ℤ)).symm.trans
      ((hhoriz _ hL1 a).trans
        ((hhoriz _ hL1 (L + 1 : ℤ)).symm.trans (hvert _ hL1 (L + 1 : ℤ)))))
  · exact (hhoriz b hb a).trans
      ((hhoriz b hb (L + 1 : ℤ)).symm.trans (hvert _ hL1 b))

private lemma exists_sight_radius {A Γ : Type*} [TopologicalSpace A] [CompactSpace A]
    [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {X : Subshift A (ℤ × ℤ)} {c : X → (ℤ × ℤ) → Γ} (hc : X.IsCocycle c) (r₀ : ℕ) :
    ∃ r : ℕ, r₀ ≤ r ∧ ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) →
      c x₁ (1, 0) = c x₂ (1, 0) ∧ c x₁ (-1, 0) = c x₂ (-1, 0) ∧
      c x₁ (0, 1) = c x₂ (0, 1) ∧ c x₁ (0, -1) = c x₂ (0, -1) := by
  obtain ⟨r₁, hr₁⟩ := exists_z2Box_eq_of_continuous_discrete (hc.continuous (1, 0))
  obtain ⟨r₂, hr₂⟩ := exists_z2Box_eq_of_continuous_discrete (hc.continuous (-1, 0))
  obtain ⟨r₃, hr₃⟩ := exists_z2Box_eq_of_continuous_discrete (hc.continuous (0, 1))
  obtain ⟨r₄, hr₄⟩ := exists_z2Box_eq_of_continuous_discrete (hc.continuous (0, -1))
  exact ⟨max r₀ (max (max r₁ r₂) (max r₃ r₄)), le_max_left _ _, fun _ _ h ↦
    ⟨hr₁ _ _ fun u hu ↦ h u (z2Box_mono (by omega) hu),
     hr₂ _ _ fun u hu ↦ h u (z2Box_mono (by omega) hu),
     hr₃ _ _ fun u hu ↦ h u (z2Box_mono (by omega) hu),
     hr₄ _ _ fun u hu ↦ h u (z2Box_mono (by omega) hu)⟩⟩

private lemma exists_gibbs_limit {A Γ : Type*} [TopologicalSpace A] [Group Γ]
    [TopologicalSpace Γ] {X : Subshift A (ℤ × ℤ)} {c : X → (ℤ × ℤ) → Γ} (hc : X.IsCocycle c)
    {r : ℕ} (hr : ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) →
      c x₁ (1, 0) = c x₂ (1, 0) ∧ c x₁ (-1, 0) = c x₂ (-1, 0) ∧
      c x₁ (0, 1) = c x₂ (0, 1) ∧ c x₁ (0, -1) = c x₂ (0, -1))
    {x y : X} (hxy : IsGibbsEquiv x.val y.val) :
    ∃ (γ : Γ) (L : ℕ),
      ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs → c x w * (c y w)⁻¹ = γ := by
  obtain ⟨R, hR⟩ := isGibbsEquiv_z2_iff_exists_z2Box.mp hxy
  have hratio : ∀ {w s : ℤ × ℤ}, c (X.restrictShift w x) s = c (X.restrictShift w y) s →
      c x (w + s) * (c y (w + s))⁻¹ = c x w * (c y w)⁻¹ := fun hs ↦ by
    rw [hc.map_add, hc.map_add y, mul_inv_rev, hs]; group
  refine ⟨_, R + r, exterior_const_of_unit_steps fun w hw ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hr (X.restrictShift w x) (X.restrictShift w y) fun u hu ↦
    hR (w + u) (add_not_mem_z2Box_of_lt hw hu)
  exact ⟨hratio h1, hratio h2, hratio h3, hratio h4⟩

private lemma cocycle_eq_horiz_ray {A Γ : Type*} [TopologicalSpace A] [Group Γ]
    [TopologicalSpace Γ] {X : Subshift A (ℤ × ℤ)} {c : X → (ℤ × ℤ) → Γ} (hc : X.IsCocycle c)
    {r : ℕ} {dir : ℤ} (hr : ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) →
      c x₁ (dir, 0) = c x₂ (dir, 0))
    {z x : X} (hstrip : ∀ (k : ℕ) (u : ℤ × ℤ), u ∈ z2Box r →
      z.val (((k : ℤ) * dir, 0) + u) = x.val (((k : ℤ) * dir, 0) + u)) (k : ℕ) :
    c z ((k : ℤ) * dir, 0) = c x ((k : ℤ) * dir, 0) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]; change c z 0 = c x 0
    exact (hc.map_zero z).trans (hc.map_zero x).symm
  | succ k ih =>
    have heq : (((k + 1 : ℕ) : ℤ) * dir, (0 : ℤ)) = ((k : ℤ) * dir, 0) + (dir, 0) := by
      ext <;> simp [add_mul]
    rw [heq, hc.map_add, hc.map_add, ih]
    exact congrArg _ (hr _ _ fun u hu ↦ hstrip k u hu)

private lemma gibbs_ratio_eq_of_gluing {A Γ : Type*} [TopologicalSpace A] [Group Γ]
    [TopologicalSpace Γ] {X : Subshift A (ℤ × ℤ)} {c : X → (ℤ × ℤ) → Γ} (hc : X.IsCocycle c)
    {r : ℕ} (hr : ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) →
      c x₁ (1, 0) = c x₂ (1, 0) ∧ c x₁ (-1, 0) = c x₂ (-1, 0) ∧
      c x₁ (0, 1) = c x₂ (0, 1) ∧ c x₁ (0, -1) = c x₂ (0, -1))
    {z x x' y : X} {γz γx γx' : Γ} {Lz Lx Lx' : ℕ}
    (hright : ∀ u : ℤ × ℤ, -(r : ℤ) ≤ u.1 → |u.2| ≤ r → z.val u = x.val u)
    (hleft : ∀ u : ℤ × ℤ, u.1 ≤ r → |u.2| ≤ r → z.val u = x'.val u)
    (hLz : ∀ w : ℤ × ℤ, Lz < max w.1.natAbs w.2.natAbs → c z w * (c y w)⁻¹ = γz)
    (hLx : ∀ w : ℤ × ℤ, Lx < max w.1.natAbs w.2.natAbs → c x w * (c y w)⁻¹ = γx)
    (hLx' : ∀ w : ℤ × ℤ, Lx' < max w.1.natAbs w.2.natAbs → c x' w * (c y w)⁻¹ = γx') :
    γx = γx' := by
  let kR : ℕ := max Lz Lx + 1; let kL : ℕ := max Lz Lx' + 1
  have hR := cocycle_eq_horiz_ray hc (dir := 1) (z := z) (x := x)
    (fun a b h ↦ (hr a b h).1) (fun k u hu ↦ by
      obtain ⟨hu1, hu2⟩ := mem_z2Box_iff.mp hu
      have h1 : -(r : ℤ) ≤ (((k : ℤ) * 1, (0 : ℤ)) + u).1 := by
        rw [abs_le] at hu1; simp only [Prod.fst_add, mul_one]; omega
      have h2 : |(((k : ℤ) * 1, (0 : ℤ)) + u).2| ≤ r := by
        simpa only [Prod.snd_add, zero_add] using hu2
      exact hright _ h1 h2) kR
  have hL := cocycle_eq_horiz_ray hc (dir := -1) (z := z) (x := x')
    (fun a b h ↦ (hr a b h).2.1) (fun k u hu ↦ by
      obtain ⟨hu1, hu2⟩ := mem_z2Box_iff.mp hu
      have h1 : (((k : ℤ) * -1, (0 : ℤ)) + u).1 ≤ r := by
        rw [abs_le] at hu1; simp only [Prod.fst_add, mul_neg, mul_one]; omega
      have h2 : |(((k : ℤ) * -1, (0 : ℤ)) + u).2| ≤ r := by
        simpa only [Prod.snd_add, zero_add] using hu2
      exact hleft _ h1 h2) kL
  have hzx : γz = γx := by
    rw [← hLz ((kR : ℤ) * 1, 0) (by dsimp only [kR]; omega),
      ← hLx ((kR : ℤ) * 1, 0) (by dsimp only [kR]; omega), hR]
  have hzx' : γz = γx' := by
    rw [← hLz ((kL : ℤ) * -1, 0) (by dsimp only [kL]; omega),
      ← hLx' ((kL : ℤ) * -1, 0) (by dsimp only [kL]; omega), hL]
  exact hzx.symm.trans hzx'

private lemma cocycle_conj_pow_eq_self {A Γ : Type*} [TopologicalSpace A] [CompactSpace A]
    [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {X : Subshift A (ℤ × ℤ)} {c' : X → (ℤ × ℤ) → Γ} (hc' : X.IsCocycle c')
    {v : ℤ × ℤ} {γ : Γ} (hconst : ∀ x : X, c' x v = γ) (u : ℤ × ℤ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : X, c' (X.restrictShift (m • v) x) u = c' x u := by
  have hstep : ∀ x : X, c' (X.restrictShift v x) u = γ⁻¹ * c' x u * γ := fun x ↦ by
    have h1 := hc'.map_add x u v; have h2 := hc'.map_add x v u
    rw [add_comm u v, hconst (X.restrictShift u x)] at h1; rw [hconst x] at h2
    rw [mul_assoc, ← h2.symm.trans h1, inv_mul_cancel_left]
  have hpow : ∀ (k : ℕ) (x : X),
      c' (X.restrictShift (k • v) x) u = (γ ^ k)⁻¹ * c' x u * γ ^ k := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [succ_nsmul, X.restrictShift_add, hstep, ih x, pow_succ, mul_inv_rev]; group
  let R : Set Γ := range fun x : X ↦ c' x u
  let _ : Fintype R := ((isCompact_range (hc'.continuous u)).finite_of_discrete).fintype
  let g : ℕ → (R → R) := fun k y ↦
    ⟨(γ ^ k)⁻¹ * y.val * γ ^ k,
      let ⟨x, hx⟩ := y.property; ⟨X.restrictShift (k • v) x, hx ▸ hpow k x⟩⟩
  obtain ⟨k₁, k₂, hne, hgk⟩ := Finite.exists_ne_map_eq_of_infinite g
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hgk.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨k₂ - k₁, Nat.sub_pos_of_lt hlt, fun x ↦ ?_⟩
  let y : X := X.restrictShift (-(k₁ • v)) x
  have hval : c' (X.restrictShift (k₁ • v) y) u = c' (X.restrictShift (k₂ • v) y) u := by
    rw [hpow k₁ y, hpow k₂ y]; exact congrArg Subtype.val (congrFun hgk ⟨c' y u, y, rfl⟩)
  have hyk₁ : X.restrictShift (k₁ • v) y = x := by
    simp only [y, ← X.restrictShift_add, neg_add_cancel, X.restrictShift_zero]
  have hyk₂ : X.restrictShift (k₂ • v) y = X.restrictShift ((k₂ - k₁) • v) x := by
    conv_lhs => rw [← Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [add_smul, X.restrictShift_add, hyk₁]
  rw [hyk₁, hyk₂] at hval; exact hval.symm

private lemma exists_gibbs_eq_on_z2Box {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A (ℤ × ℤ)} {x₀ : (ℤ × ℤ) → A} (hdense : Dense (X.gibbsClass x₀))
    (M : ℕ) (x : X) : ∃ y ∈ X.gibbsClass x₀, ∀ u ∈ z2Box M, y.val u = x.val u :=
  let ⟨y, hycyl, hygibbs⟩ := hdense.inter_open_nonempty _
    ((isOpen_cylinder (z2Box M) x.val).preimage continuous_subtypeVal) ⟨x, fun _ _ ↦ rfl⟩
  ⟨y, hygibbs, hycyl⟩

private lemma isTrivialCocycle_of_const_conj {A Γ : Type*} [TopologicalSpace A] [Group Γ]
    [TopologicalSpace Γ] {X : Subshift A (ℤ × ℤ)} {c : X → (ℤ × ℤ) → Γ} {b : X → Γ}
    (hb : Continuous b)
    (hc' : X.IsCocycle fun x v ↦ (b x)⁻¹ * c x v * b (X.restrictShift v x))
    {x₀' : X} (hconst : ∀ (v : ℤ × ℤ) (x : X),
      (b x)⁻¹ * c x v * b (X.restrictShift v x) =
        (b x₀')⁻¹ * c x₀' v * b (X.restrictShift v x₀')) : X.IsTrivialCocycle c := by
  let c' : X → (ℤ × ℤ) → Γ := fun x v ↦ (b x)⁻¹ * c x v * b (X.restrictShift v x)
  change X.IsCocycle c' at hc'; change ∀ v x, c' x v = c' x₀' v at hconst
  refine ⟨{ toFun := fun v ↦ c' x₀' (Multiplicative.toAdd v)
            map_one' := hc'.map_zero x₀'
            map_mul' := fun v₁ v₂ ↦ by
              change c' x₀' (Multiplicative.toAdd v₁ + Multiplicative.toAdd v₂) = _
              rw [hc'.map_add, hconst (Multiplicative.toAdd v₂)] }, b, hb, fun x v ↦ ?_⟩
  have h : (b x)⁻¹ * c x v * b (X.restrictShift v x) = c' x₀' v := hconst v x
  change c x v = b x * c' x₀' v * (b (X.restrictShift v x))⁻¹
  rw [← h]; group

end CohomologicalTrivialityHelpers

section CohomologicalTriviality

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [DiscreteTopology A]

private lemma exists_transfer_cocycle_of_hasWeakStripGluing {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] (X : Subshift A (ℤ × ℤ)) {x₀ : (ℤ × ℤ) → A}
    (hx₀ : x₀ ∈ X) (hdense : Dense (X.gibbsClass x₀)) (hglue : X.HasWeakStripGluing x₀)
    {c : X → (ℤ × ℤ) → Γ} (hc : X.IsCocycle c) :
    ∃ b : X → Γ, Continuous b ∧
      X.IsCocycle (fun x v ↦ (b x)⁻¹ * c x v * b (X.restrictShift v x)) ∧
      (∀ x ∈ X.gibbsClass x₀, ∃ L : ℕ, ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs →
        (b x)⁻¹ * c x w * b (X.restrictShift w x) =
          (b ⟨x₀, hx₀⟩)⁻¹ * c ⟨x₀, hx₀⟩ w * b (X.restrictShift w ⟨x₀, hx₀⟩)) := by
  let x₀' : X := ⟨x₀, hx₀⟩
  obtain ⟨r₀, hr₀⟩ := hglue; obtain ⟨r, hr_ge, hr⟩ := exists_sight_radius hc r₀
  have hlim : ∀ x ∈ X.gibbsClass x₀, ∃ (γ : Γ) (L : ℕ),
      ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs → c x w * (c x₀' w)⁻¹ = γ :=
    fun _ hx ↦ exists_gibbs_limit hc hr hx
  let ψ : ∀ x : X, x ∈ X.gibbsClass x₀ → Γ := fun x hx ↦ Classical.choose (hlim x hx)
  have hψ_spec : ∀ x (hx : x ∈ X.gibbsClass x₀), ∃ L : ℕ,
      ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs → c x w * (c x₀' w)⁻¹ = ψ x hx :=
    fun x hx ↦ Classical.choose_spec (hlim x hx)
  have hψ_eq : ∀ x (hx : x ∈ X.gibbsClass x₀) x' (hx' : x' ∈ X.gibbsClass x₀),
      (∀ u ∈ z2Box r, x.val u = x'.val u) → ψ x hx = ψ x' hx' := fun x hx x' hx' heq ↦ by
    obtain ⟨z, hz, hright, hleft⟩ := hr₀ r hr_ge x hx x' hx' heq
    obtain ⟨Lz, hLz⟩ := hψ_spec z hz; obtain ⟨Lx, hLx⟩ := hψ_spec x hx
    obtain ⟨Lx', hLx'⟩ := hψ_spec x' hx'
    exact gibbs_ratio_eq_of_gluing hc hr hright hleft hLz hLx hLx'
  let g : X → X := fun x ↦ Classical.choose (exists_gibbs_eq_on_z2Box hdense r x)
  have hg : ∀ x : X, g x ∈ X.gibbsClass x₀ ∧ ∀ u ∈ z2Box r, (g x).val u = x.val u :=
    fun x ↦ Classical.choose_spec (exists_gibbs_eq_on_z2Box hdense r x)
  let b : X → Γ := fun x ↦ ψ (g x) (hg x).1
  have hb_gibbs : ∀ x (hx : x ∈ X.gibbsClass x₀), b x = ψ x hx :=
    fun x hx ↦ hψ_eq (g x) (hg x).1 x hx (hg x).2
  have hb_box : ∀ x₁ x₂ : X, (∀ u ∈ z2Box r, x₁.val u = x₂.val u) → b x₁ = b x₂ :=
    fun x₁ x₂ heq ↦ hψ_eq (g x₁) (hg x₁).1 (g x₂) (hg x₂).1 fun u hu ↦
      (hg x₁).2 u hu |>.trans ((heq u hu).trans ((hg x₂).2 u hu).symm)
  have hb_cont : Continuous b := continuous_of_depends_on_z2Box hb_box
  have hc'_coc : X.IsCocycle (fun x v ↦ (b x)⁻¹ * c x v * b (X.restrictShift v x)) :=
    ⟨fun v ↦ ((continuous_of_discreteTopology.comp hb_cont).mul (hc.continuous v)).mul
      (hb_cont.comp (X.continuous_restrictShift v)),
     fun x v₁ v₂ ↦ by dsimp only; rw [hc.map_add, X.restrictShift_add]; group⟩
  have hb_x0 : b x₀' = 1 := by
    rw [hb_gibbs x₀' (X.mem_gibbsClass_self hx₀)]
    obtain ⟨L₀, hL₀⟩ := hψ_spec x₀' (X.mem_gibbsClass_self hx₀)
    simpa only [mul_inv_cancel] using (hL₀ (((L₀ + 1 : ℕ) : ℤ), 0) (by omega)).symm
  refine ⟨b, hb_cont, hc'_coc, fun x hx ↦ ?_⟩
  obtain ⟨L, hL⟩ := hψ_spec x hx; obtain ⟨R, hR⟩ := isGibbsEquiv_z2_iff_exists_z2Box.mp hx
  refine ⟨max L (R + r), fun w hw ↦ ?_⟩
  have hbx : c x w * (c x₀' w)⁻¹ = b x :=
    (hL w (lt_of_le_of_lt (le_max_left _ _) hw)).trans (hb_gibbs x hx).symm
  have hbw : b (X.restrictShift w x) = b (X.restrictShift w x₀') := hb_box _ _ fun u hu ↦
    hR (w + u) (add_not_mem_z2Box_of_lt (lt_of_le_of_lt (le_max_right _ _) hw) hu)
  rw [show (b x)⁻¹ * c x w = c x₀' w by rw [← hbx]; group, hbw, hb_x0, inv_one, one_mul]

/-- **Cohomological triviality from dense Gibbs class and weak strip gluing** (Schmidt /
Chandgotia–Gangloff–Hellouin de Menibus–Oprocha): if `X : Subshift A (ℤ × ℤ)` over a compact
discrete alphabet has a point `x₀ ∈ X` asymptotically periodic along some `v ≠ 0`
(`IsGibbsEquiv (shift v x₀) x₀`), with dense Gibbs class `X.gibbsClass x₀` and weak strip gluing
relative to `x₀`, then `X` is cohomologically trivial. -/
theorem isCohomologicallyTrivial_of_hasWeakStripGluing (X : Subshift A (ℤ × ℤ))
    {x₀ : (ℤ × ℤ) → A} (hx₀ : x₀ ∈ X)
    (hper : ∃ v : ℤ × ℤ, v ≠ 0 ∧ IsGibbsEquiv (shift v x₀) x₀)
    (hdense : Dense (X.gibbsClass x₀)) (hglue : X.HasWeakStripGluing x₀) :
    X.IsCohomologicallyTrivial := by
  intro Γ _ _ _ c hc; let x₀' : X := ⟨x₀, hx₀⟩
  obtain ⟨b, hb_cont, hc'_coc, hc'_stab⟩ :=
    exists_transfer_cocycle_of_hasWeakStripGluing X hx₀ hdense hglue hc
  let c' : X → (ℤ × ℤ) → Γ := fun x v ↦ (b x)⁻¹ * c x v * b (X.restrictShift v x)
  change X.IsCocycle c' at hc'_coc
  change ∀ x ∈ X.gibbsClass x₀, ∃ L, ∀ w,
    L < max w.1.natAbs w.2.natAbs → c' x w = c' x₀' w at hc'_stab
  obtain ⟨v₀, hv₀_ne, hv₀_gibbs⟩ := hper
  have hv₀_const : ∀ x : X, c' x v₀ = c' x₀' v₀ :=
    eq_const_of_dense_discrete hdense (hc'_coc.continuous v₀) fun x hx ↦ by
      obtain ⟨L₁, hL₁⟩ := hc'_stab x hx
      obtain ⟨L₂, hL₂⟩ := hc'_stab (X.restrictShift v₀ x)
        (equivalence_isGibbsEquiv.trans (hx.shift v₀) hv₀_gibbs)
      obtain ⟨L₃, hL₃⟩ := hc'_stab (X.restrictShift v₀ x₀') hv₀_gibbs
      let w : ℤ × ℤ := (((max L₁ (max L₂ L₃) + max v₀.1.natAbs v₀.2.natAbs + 1 : ℕ) : ℤ), 0)
      have h1 := hL₁ (v₀ + w) (by dsimp only [w, Prod.fst_add, Prod.snd_add]; omega)
      rw [hc'_coc.map_add x v₀ w, hc'_coc.map_add x₀' v₀ w,
        hL₂ w (by dsimp only [w]; omega), hL₃ w (by dsimp only [w]; omega)] at h1
      exact mul_right_cancel h1
  refine isTrivialCocycle_of_const_conj (x₀' := x₀') hb_cont hc'_coc fun u ↦ ?_
  obtain ⟨m, hm_pos, hm_inv⟩ := cocycle_conj_pow_eq_self hc'_coc hv₀_const u
  have hiter : ∀ (k : ℕ) (x : X),
      c' (X.restrictShift ((k * m) • v₀) x) u = c' x u := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [Nat.succ_mul, add_smul, X.restrictShift_add, hm_inv, ih x]
  obtain ⟨Ru, hRu⟩ := exists_z2Box_eq_of_continuous_discrete (hc'_coc.continuous u)
  have hnorm_pos : 0 < max v₀.1.natAbs v₀.2.natAbs := by
    by_contra h0; exact hv₀_ne (Prod.ext (show v₀.1 = 0 by omega) (show v₀.2 = 0 by omega))
  exact eq_const_of_dense_discrete hdense (hc'_coc.continuous u) fun x hx ↦ by
    obtain ⟨Rx, hRx⟩ := isGibbsEquiv_z2_iff_exists_z2Box.mp hx
    let k : ℕ := Rx + Ru + 1; let w : ℤ × ℤ := (k * m) • v₀
    have hw_gt : Rx + Ru < max w.1.natAbs w.2.natAbs := by
      have hkm : Rx + Ru + 1 ≤ k * m := Nat.le_mul_of_pos_right k hm_pos
      rw [show w.1.natAbs = (k * m) * v₀.1.natAbs by simp [w, Int.natAbs_mul],
        show w.2.natAbs = (k * m) * v₀.2.natAbs by simp [w, Int.natAbs_mul],
        ← mul_max_of_nonneg _ _ (Nat.zero_le _)]
      have := Nat.le_mul_of_pos_right (k * m) hnorm_pos; omega
    change c' x u = c' x₀' u
    rw [← hiter k x, ← hiter k x₀']
    exact hRu _ _ fun t ht ↦ hRx (w + t) (add_not_mem_z2Box_of_lt hw_gt ht)

/-- Specialization of `isCohomologicallyTrivial_of_hasWeakStripGluing` when `x₀ ∈ X` is periodic
under some nonzero shift `v ≠ 0`. -/
theorem isCohomologicallyTrivial_of_hasWeakStripGluing_of_periodic (X : Subshift A (ℤ × ℤ))
    {x₀ : (ℤ × ℤ) → A} (hx₀ : x₀ ∈ X) {v : ℤ × ℤ} (hv : v ≠ 0) (hper : shift v x₀ = x₀)
    (hdense : Dense (X.gibbsClass x₀)) (hglue : X.HasWeakStripGluing x₀) :
    X.IsCohomologicallyTrivial :=
  X.isCohomologicallyTrivial_of_hasWeakStripGluing hx₀
    ⟨v, hv, by rw [hper]; exact equivalence_isGibbsEquiv.refl x₀⟩ hdense hglue

/-- **Cohomological triviality from topological mixing and uniform weak strip gluing**: if
`X : Subshift A (ℤ × ℤ)` over a compact discrete alphabet is topologically mixing, admits an
arbitrary point `x₀ ∈ X` (not required to be periodic) with dense Gibbs class, and satisfies
uniform weak strip gluing, then `X` is cohomologically trivial. -/
theorem isCohomologicallyTrivial_of_hasUniformWeakStripGluing (X : Subshift A (ℤ × ℤ))
    (hmix : X.IsTopologicallyMixing) {x₀ : (ℤ × ℤ) → A} (hx₀ : x₀ ∈ X)
    (hdense : Dense (X.gibbsClass x₀)) (hglue : X.HasUniformWeakStripGluing) :
    X.IsCohomologicallyTrivial := by
  intro Γ _ _ _ c hc; let x₀' : X := ⟨x₀, hx₀⟩; obtain ⟨r₀, hr₀⟩ := hglue
  obtain ⟨b, hb_cont, hc'_coc, hc'_stab⟩ :=
    exists_transfer_cocycle_of_hasWeakStripGluing X hx₀ hdense
      (HasUniformWeakStripGluing.hasWeakStripGluing ⟨r₀, hr₀⟩ x₀) hc
  let c' : X → (ℤ × ℤ) → Γ := fun x v ↦ (b x)⁻¹ * c x v * b (X.restrictShift v x)
  change X.IsCocycle c' at hc'_coc
  change ∀ x ∈ X.gibbsClass x₀, ∃ L, ∀ w,
    L < max w.1.natAbs w.2.natAbs → c' x w = c' x₀' w at hc'_stab
  obtain ⟨r, hr_ge, hr⟩ := exists_sight_radius hc'_coc r₀
  have hphi'_eq : ∀ x y : X, IsGibbsEquiv x.val y.val → (∀ u ∈ z2Box r, x.val u = y.val u) →
      ∃ L : ℕ, ∀ w : ℤ × ℤ, L < max w.1.natAbs w.2.natAbs → c' x w = c' y w :=
    fun x y hxy heq ↦ by
      obtain ⟨z, hzx, hright, hleft⟩ := hr₀ r hr_ge x y hxy heq
      obtain ⟨γz, Lz, hLz⟩ :=
        exists_gibbs_limit hc'_coc hr (equivalence_isGibbsEquiv.trans hzx hxy)
      obtain ⟨γx, Lx, hLx⟩ := exists_gibbs_limit hc'_coc hr hxy
      have hγx : γx = 1 := gibbs_ratio_eq_of_gluing hc'_coc hr hright hleft hLz hLx
        (Lx' := 0) fun w _ ↦ mul_inv_cancel _
      exact ⟨Lx, fun w hw ↦ eq_of_mul_inv_eq_one (hγx ▸ hLx w hw)⟩
  have hend_only : ∀ (v : ℤ × ℤ) (u₁ u₂ : X),
      (∀ t ∈ z2Box r, (X.restrictShift v u₁).val t = (X.restrictShift v u₂).val t) →
      c' u₁ v = c' u₂ v := fun v u₁ u₂ hagree ↦ by
    obtain ⟨Rv, hRv⟩ := exists_z2Box_eq_of_continuous_discrete (hc'_coc.continuous v)
    let M : ℕ := max Rv (r + max v.1.natAbs v.2.natAbs)
    obtain ⟨u₁', hu₁'g, hu₁'eq⟩ := exists_gibbs_eq_on_z2Box hdense M u₁
    obtain ⟨u₂', hu₂'g, hu₂'eq⟩ := exists_gibbs_eq_on_z2Box hdense M u₂
    obtain ⟨L₁, hL₁⟩ := hc'_stab u₁' hu₁'g; obtain ⟨L₂, hL₂⟩ := hc'_stab u₂' hu₂'g
    obtain ⟨L₃, hL₃⟩ := hphi'_eq (X.restrictShift v u₁') (X.restrictShift v u₂')
      ((equivalence_isGibbsEquiv.trans hu₁'g (equivalence_isGibbsEquiv.symm hu₂'g)).shift v)
      fun t ht ↦ by
        have hvt : v + t ∈ z2Box M := by
          rw [mem_z2Box_iff_max_natAbs] at ht ⊢
          simp only [Prod.fst_add, Prod.snd_add]; dsimp only [M]; omega
        change u₁'.val (v + t) = u₂'.val (v + t)
        rw [hu₁'eq (v + t) hvt, hu₂'eq (v + t) hvt]; exact hagree t ht
    let w : ℤ × ℤ := (((max L₁ (max L₂ L₃) + max v.1.natAbs v.2.natAbs + 1 : ℕ) : ℤ), 0)
    have h1 : c' u₁' (v + w) = c' u₂' (v + w) :=
      (hL₁ (v + w) (by dsimp only [w, Prod.fst_add, Prod.snd_add]; omega)).trans
        (hL₂ (v + w) (by dsimp only [w, Prod.fst_add, Prod.snd_add]; omega)).symm
    rw [hc'_coc.map_add u₁' v w, hc'_coc.map_add u₂' v w, hL₃ w (by dsimp only [w]; omega)] at h1
    rw [← hRv u₁' u₁ fun t ht ↦ hu₁'eq t (z2Box_mono (le_max_left _ _) ht),
      ← hRv u₂' u₂ fun t ht ↦ hu₂'eq t (z2Box_mono (le_max_left _ _) ht)]
    exact mul_right_cancel h1
  refine isTrivialCocycle_of_const_conj (x₀' := x₀') hb_cont hc'_coc fun v x ↦ ?_
  obtain ⟨Rv, hRv⟩ := exists_z2Box_eq_of_continuous_discrete (hc'_coc.continuous v)
  have hcyl := (isTopologicallyMixing_iff_cylinder X).mp hmix
  obtain ⟨F₁, hF₁⟩ := hcyl.2 (z2Box Rv) (z2Box r) x.val x.property x₀ hx₀
  obtain ⟨F₂, hF₂⟩ := hcyl.2 (z2Box Rv) (z2Box r) x₀ hx₀ x₀ hx₀
  obtain ⟨M, hM⟩ := exists_subset_z2Box (F₁ ∪ F₂)
  let w : ℤ × ℤ := (((M + 1 : ℕ) : ℤ), 0)
  have hw_not : w ∉ F₁ ∪ F₂ := fun hmem ↦ by
    have h := mem_z2Box_iff_max_natAbs.mp (hM hmem); dsimp only [w] at h; omega
  obtain ⟨z₁v, hz₁X, hz₁_eq, hz₁_s⟩ := hF₁ w fun h ↦ hw_not (Finset.mem_union_left _ h)
  obtain ⟨z₂v, hz₂X, hz₂_eq, hz₂_s⟩ := hF₂ w fun h ↦ hw_not (Finset.mem_union_right _ h)
  let z₁ : X := ⟨z₁v, hz₁X⟩; let z₂ : X := ⟨z₂v, hz₂X⟩
  have hw_agree : ∀ t ∈ z2Box r,
      (X.restrictShift w z₁).val t = (X.restrictShift w z₂).val t :=
    fun t ht ↦ (hz₁_s t ht).trans (hz₂_s t ht).symm
  have hcw := hend_only w z₁ z₂ hw_agree
  have hcwv : c' (X.restrictShift v z₁) (w - v) = c' (X.restrictShift v z₂) (w - v) :=
    hend_only _ _ _ fun t ht ↦ by
      rw [← X.restrictShift_add, ← X.restrictShift_add, add_sub_cancel]; exact hw_agree t ht
  have hadd₁ := hc'_coc.map_add z₁ v (w - v); have hadd₂ := hc'_coc.map_add z₂ v (w - v)
  rw [add_sub_cancel] at hadd₁ hadd₂
  have heq := hadd₁.symm.trans (hcw.trans hadd₂)
  rw [hcwv] at heq; change c' x v = c' x₀' v; rw [← hRv z₁ x hz₁_eq, ← hRv z₂ x₀' hz₂_eq]
  exact mul_right_cancel heq

end CohomologicalTriviality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Every full shift over a nonempty discrete alphabet and an additive group is topologically
mixing. -/
theorem isTopologicallyMixing_top {A G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Nonempty A] [AddGroup G] : (⊤ : Subshift A G).IsTopologicallyMixing := by
  classical
  rw [isTopologicallyMixing_iff_cylinder]
  refine ⟨⟨fun _ ↦ Classical.arbitrary A, trivial⟩, fun S₁ S₂ x₁ _ x₂ _ ↦
    ⟨Finset.image₂ (· - ·) S₁ S₂, fun g hg ↦
      ⟨fun u ↦ if u ∈ S₁ then x₁ u else x₂ (-g + u), trivial, fun u hu ↦ ite_eq_left hu,
        fun u hu ↦ ?_⟩⟩⟩
  have hnot : g + u ∉ S₁ := fun hmem ↦
    hg (Finset.mem_image₂.mpr ⟨g + u, hmem, u, hu, add_sub_cancel_right g u⟩)
  simp only [shift_apply, ite_eq_right hnot, neg_add_cancel_left]

theorem isTopologicallyMixing_top_z2 {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Nonempty A] : (⊤ : Subshift A (ℤ × ℤ)).IsTopologicallyMixing := isTopologicallyMixing_top

/-- Negative witness: over any infinite additive monoid and `T1` alphabet, the nonempty two-point
constant subshift `{const a, const b}` with `a ≠ b` is not topologically mixing. -/
theorem not_isTopologicallyMixing_twoConstSubshift {A G : Type*} [TopologicalSpace A]
    [T1Space A] [AddMonoid G] [Infinite G] {a b : A} (hab : a ≠ b) :
    ¬ (twoConstSubshift (G := G) a b).IsTopologicallyMixing := by
  intro hmix
  let X := twoConstSubshift (G := G) a b
  let xa : X := ⟨Function.const G a, Or.inl rfl⟩; let xb : X := ⟨Function.const G b, Or.inr rfl⟩
  have hne : xa ≠ xb := fun h ↦ hab (congrFun (congrArg Subtype.val h) 0)
  have hall : ∀ x : X, x = xa ∨ x = xb := fun x ↦ x.property.imp Subtype.ext Subtype.ext
  have hopen : ∀ p q : X, p ≠ q → (∀ x : X, x = p ∨ x = q) → IsOpen ({p} : Set X) :=
    fun p q hpq h ↦ (show ({p} : Set X) = ({q} : Set X)ᶜ by
      ext x; rcases h x with rfl | rfl <;> simp [hpq, hpq.symm]) ▸
      isClosed_singleton.isOpen_compl
  have hfin := hmix.2 {xa} {xb} (hopen xa xb hne hall) (singleton_nonempty xa)
    (hopen xb xa hne.symm fun x ↦ (hall x).symm) (singleton_nonempty xb)
  have huniv :
      {g : G | (({xa} : Set X) ∩ X.restrictShift g ⁻¹' {xb}).Nonempty}ᶜ = univ := by
    ext g; simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true]
    rintro ⟨x, hx1, hx2⟩
    rw [mem_singleton_iff.mp hx1, mem_preimage, show X.restrictShift g xa = xa from Subtype.ext rfl,
      mem_singleton_iff] at hx2
    exact hne hx2
  exact Set.infinite_univ (huniv ▸ hfin)

/-- In any full shift, every Gibbs equivalence class is dense. -/
theorem dense_gibbsClass_top {A G : Type*} [TopologicalSpace A]
    [AddMonoid G] (x₀ : G → A) : Dense ((⊤ : Subshift A G).gibbsClass x₀) := by
  classical
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
  obtain ⟨S, hS⟩ := exists_cylinder_subset_of_isOpen hU hxU
  exact ⟨⟨fun g ↦ if g ∈ S then x.val g else x₀ g, trivial⟩, hS fun _ hu ↦ ite_eq_left hu,
    S.finite_toSet.subset fun _ hg ↦ by_contra fun hgS ↦ hg (ite_eq_right hgS)⟩

/-- The full shift `⊤ : Subshift A (ℤ × ℤ)` satisfies uniform weak strip gluing (`r₀ = 0`). -/
theorem hasUniformWeakStripGluing_top {A : Type*} [TopologicalSpace A] :
    (⊤ : Subshift A (ℤ × ℤ)).HasUniformWeakStripGluing := by
  refine ⟨0, fun r _ x x' hxx' heq ↦ ?_⟩
  let z : (⊤ : Subshift A (ℤ × ℤ)) := ⟨fun u ↦ if 0 ≤ u.1 then x.val u else x'.val u, trivial⟩
  refine ⟨z, (equivalence_isGibbsEquiv.symm hxx').subset fun u hu ↦ ?_,
    fun u hu1 hu2 ↦ ?_, fun u hu1 hu2 ↦ ?_⟩
  · dsimp only [mem_ofPred_eq] at hu ⊢
    by_cases h0 : 0 ≤ u.1
    · exact False.elim (hu (ite_eq_left h0))
    · rwa [show z.val u = x'.val u from ite_eq_right h0] at hu
  · by_cases h0 : 0 ≤ u.1
    · exact ite_eq_left h0
    · exact (show z.val u = x'.val u from ite_eq_right h0).trans
        (heq u (mem_z2Box_iff.mpr ⟨abs_le.mpr ⟨hu1, by omega⟩, hu2⟩)).symm
  · by_cases h0 : 0 ≤ u.1
    · exact (show z.val u = x.val u from ite_eq_left h0).trans
        (heq u (mem_z2Box_iff.mpr ⟨abs_le.mpr ⟨by omega, hu1⟩, hu2⟩))
    · exact ite_eq_right h0

theorem hasWeakStripGluing_top {A : Type*} [TopologicalSpace A] (x₀ : (ℤ × ℤ) → A) :
    (⊤ : Subshift A (ℤ × ℤ)).HasWeakStripGluing x₀ :=
  hasUniformWeakStripGluing_top.hasWeakStripGluing x₀

/-- Positive witness: over a compact discrete inhabited alphabet, `⊤ : Subshift A (ℤ × ℤ)` is
cohomologically trivial. -/
theorem isCohomologicallyTrivial_top_z2 {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [DiscreteTopology A] [Inhabited A] : (⊤ : Subshift A (ℤ × ℤ)).IsCohomologicallyTrivial :=
  (⊤ : Subshift A (ℤ × ℤ)).isCohomologicallyTrivial_of_hasWeakStripGluing_of_periodic
    (x₀ := fun _ ↦ default) trivial (v := (1, 0)) (by decide) rfl
    (dense_gibbsClass_top (fun _ ↦ default)) (hasWeakStripGluing_top (fun _ ↦ default))

private lemma natAbs_le_wordLength_intSymmetricGenSet (z : ℤ) :
    z.natAbs ≤ Group.wordLength Group.intSymmetricGenSet (Multiplicative.ofAdd z) := by
  have hmem : Multiplicative.ofAdd z ∈
      Submonoid.closure (Group.symmUnit Group.intSymmetricGenSet) := by
    rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure,
      SetLike.mem_coe, Group.isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top]
    exact Subgroup.mem_top _
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
  rw [Group.wordLength_def, ← hlen]
  have hbound : ∀ l : List (Multiplicative ℤ),
      (∀ s ∈ l, s ∈ Group.symmUnit Group.intSymmetricGenSet) →
      (Multiplicative.toAdd l.prod).natAbs ≤ l.length := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons s l ih =>
      intro hl
      have hs : (Multiplicative.toAdd s).natAbs ≤ 1 := by
        rcases Group.mem_symmUnit_iff.mp (hl s List.mem_cons_self) with h1 | h2 | rfl
        · rcases Group.mem_intSymmetricGenSet.mp h1 with rfl | rfl <;> simp
        · rcases Group.mem_intSymmetricGenSet.mp h2 with h | h <;>
            (have : s = (s⁻¹)⁻¹ := (inv_inv s).symm; rw [this, h]; simp)
        · simp
      have hl' := ih fun t ht ↦ hl t (List.mem_cons_of_mem s ht)
      rw [List.prod_cons, toAdd_mul, List.length_cons]; omega
  simpa [hw.2] using hbound w hw.1

/-- Negative witness: over a compact discrete alphabet, the nonempty two-point constant subshift
`{const a, const b}` with `a ≠ b` is not cohomologically trivial (detected by the uniform
word-length obstruction on a `Multiplicative ℤ`-valued cocycle). -/
theorem not_isCohomologicallyTrivial_twoConstSubshift {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [DiscreteTopology A] {a b : A} (hab : a ≠ b) :
    ¬ (twoConstSubshift (G := ℤ × ℤ) a b).IsCohomologicallyTrivial := by
  classical
  intro htriv
  let X := twoConstSubshift (G := ℤ × ℤ) a b
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let c : X → (ℤ × ℤ) → Multiplicative ℤ :=
    fun x v ↦ if x.val (0, 0) = a then Multiplicative.ofAdd v.1 else 1
  have hc : X.IsCocycle c := by
    refine ⟨fun v ↦ ?_, fun x v₁ v₂ ↦ ?_⟩
    · have hdisc : Continuous (fun d : A ↦ if d = a then Multiplicative.ofAdd v.1 else 1) :=
        continuous_of_discreteTopology
      have happ : Continuous (fun f : (ℤ × ℤ) → A ↦ f (0, 0)) :=
        continuous_apply ((0, 0) : ℤ × ℤ)
      exact hdisc.comp (happ.comp continuous_subtypeVal)
    · have hfix : (X.restrictShift v₁ x).val (0, 0) = x.val (0, 0) := by
        rcases x.property with hx | hx <;> (rw [coe_restrictShift, hx]; rfl)
      by_cases hxa : x.val (0, 0) = a <;> simp [c, hfix, hxa, ofAdd_add]
  obtain ⟨K, hK⟩ := (htriv (Multiplicative ℤ) c hc).exists_natDist_wordLength_le
    Group.isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top
  let xa : X := ⟨Function.const (ℤ × ℤ) a, Or.inl rfl⟩
  let xb : X := ⟨Function.const (ℤ × ℤ) b, Or.inr rfl⟩
  let v : ℤ × ℤ := (((K + 1 : ℕ) : ℤ), 0)
  have hbound := hK xa xb v
  have hcxa : c xa v = Multiplicative.ofAdd ((K + 1 : ℕ) : ℤ) := ite_eq_left rfl
  have hcxb : c xb v = 1 := ite_eq_right hab.symm
  rw [hcxa, hcxb, Group.wordLength_one, Nat.dist_zero_right] at hbound
  have hge := natAbs_le_wordLength_intSymmetricGenSet ((K + 1 : ℕ) : ℤ)
  simp only [Int.natAbs_natCast] at hge; omega

/-- `[Nontrivial]` separation witnesses: over any nontrivial compact discrete alphabet, there
exist both topologically mixing cohomologically trivial `ℤ × ℤ` subshifts and nonempty
non-mixing, non-cohomologically-trivial `ℤ × ℤ` subshifts. -/
theorem exists_mixing_and_nonmixing_cohomological_witnesses {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [DiscreteTopology A] [Nontrivial A] :
    (∃ X : Subshift A (ℤ × ℤ), X.IsTopologicallyMixing ∧ X.IsCohomologicallyTrivial) ∧
      (∃ X : Subshift A (ℤ × ℤ), (X : Set ((ℤ × ℤ) → A)).Nonempty ∧
        ¬ X.IsTopologicallyMixing ∧ ¬ X.IsCohomologicallyTrivial) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A; let _ : Inhabited A := ⟨a⟩
  exact ⟨⟨⊤, isTopologicallyMixing_top_z2, isCohomologicallyTrivial_top_z2⟩,
    ⟨twoConstSubshift a b, ⟨Function.const _ a, Or.inl rfl⟩,
      not_isTopologicallyMixing_twoConstSubshift hab,
      not_isCohomologicallyTrivial_twoConstSubshift hab⟩⟩

end Witnesses

end Subshift

end SymbolicDynamics.FullShift
