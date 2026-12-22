module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Homotopy.MappingCylinder

import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Topological Mapping Cones and Unreduced Cones

Given a continuous map $f \colon X \to Y$, the mapping cone $\mathrm{C}_f$ is the quotient space
obtained from $\{*\} \amalg (I \times X) \amalg Y$ by identifying $(0, x)$ with the cone apex
$v_f$ and $(1, x)$ with $f(x)$ for every $x \in X$. Specializing $f$ to the identity map
$\mathrm{id}_X \colon X \to X$ produces the unreduced cone $\mathrm{C}X$.

This module constructs $\mathrm{C}_f$ and $\mathrm{C}X$ on canonical `Mathlib` and `TauCeti`
carriers, establishes their universal properties, quotient and closedness criteria, functoriality
in commutative squares, straight-line contractibility of $\mathrm{C}X$ (and consequent vanishing
of reduced singular homology $\widetilde{H}_n(\mathrm{C}X; R)$), and the strong deformation
retraction of the half-open upper cone neighborhood $U_f \subseteq \mathrm{C}_f$ onto $\{v_f\}$.

## Main declarations

- `TauCeti.MappingCone`: the topological mapping cone $\mathrm{C}_f$ of $f \colon X \to Y$, with
  apex `TauCeti.MappingCone.apex`, cylinder coordinate map `TauCeti.MappingCone.mkCyl`, closed
  codomain inclusion `TauCeti.MappingCone.mkBase` (`TauCeti.MappingCone.isClosedEmbedding_mkBase`),
  universal property `TauCeti.MappingCone.lift`, cylinder collapse map
  `TauCeti.MappingCone.fromMappingCylinder`
  (`TauCeti.MappingCone.isQuotientMap_fromMappingCylinder`),
  and commutative-square functoriality `TauCeti.MappingCone.map`.
- `TauCeti.TopologicalCone`: the unreduced cone $\mathrm{C}X = \mathrm{C}_{\mathrm{id}_X}$, with
  apex `TauCeti.TopologicalCone.apex`, coordinate map `TauCeti.TopologicalCone.mkCone`, base
  inclusion `TauCeti.TopologicalCone.inclBase`, functorial map `TauCeti.TopologicalCone.map`,
  straight-line contraction `TauCeti.TopologicalCone.contractHomotopy`, and contractibility instance
  `TauCeti.TopologicalCone.contractibleSpace`.
- `TauCeti.isZero_reducedSingularHomology_topologicalCone`: vanishing of
  $\widetilde{H}_n(\mathrm{C}X; R)$ in all degrees $n \in \mathbb{N}$.
- `TauCeti.MappingCone.upperConeSet`, `TauCeti.MappingCone.isOpen_upperConeSet`,
  `TauCeti.MappingCone.exists_strong_deformation_retraction_upperConeSet`,
  `TauCeti.MappingCone.lowerClosedSet`,
  `TauCeti.MappingCone.isHomeomorph_fromMappingCylinder_compl_lowerClosedSet`: openness and strong
  deformation retraction of the half-open upper cone neighborhood $U_f$ onto $\{v_f\}$, and
  homeomorphism of $\mathrm{M}_f$ with $\mathrm{C}_f$ away from the closed lower cone $Z'_f$.
-/

public section

noncomputable section

namespace TauCeti

open Set Topology unitInterval

universe u v w u' v'

section MappingCone

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

private def coneNormalize (f : C(X, Y)) (a : Unit ⊕ (I × X) ⊕ Y) :
    Unit ⊕ (I × X) ⊕ Y := by
  classical
  exact match a with
  | .inl u => .inl u
  | .inr (.inl p) =>
    if p.1 = 0 then .inl ()
    else if p.1 = 1 then .inr (.inr (f p.2))
    else .inr (.inl p)
  | .inr (.inr y) => .inr (.inr y)

/-- The **mapping cone** $\mathrm{C}_f$ of a continuous map $f \colon X \to Y$, obtained from
$\mathrm{Unit} \amalg (I \times X) \amalg Y$ by identifying $(0, x)$ with the cone apex and
$(1, x)$ with $f(x)$ for all $x \in X$. -/
def MappingCone (f : C(X, Y)) : Type (max u v) :=
  Quotient (Setoid.ker (coneNormalize f))

namespace MappingCone

variable {f : C(X, Y)}

/-- Quotient topology on the mapping cone $\mathrm{C}_f$. -/
@[no_expose] instance instTopologicalSpace : TopologicalSpace (MappingCone f) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (coneNormalize f))))

/-- The distinguished cone apex $v_f \in \mathrm{C}_f$. -/
def apex (f : C(X, Y)) : MappingCone f :=
  Quotient.mk _ (.inl ())

/-- Every mapping cone $\mathrm{C}_f$ is nonempty, witnessed by its apex $v_f$. -/
instance instNonempty : Nonempty (MappingCone f) := ⟨apex f⟩

/-- The point of $\mathrm{C}_f$ represented by a cylinder coordinate $(t, x) \in I \times X$. -/
def mkCyl (f : C(X, Y)) : C(I × X, MappingCone f) :=
  ⟨fun p ↦ Quotient.mk _ (.inr (.inl p)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

/-- The canonical closed embedding $j_f \colon Y \to \mathrm{C}_f$ of the codomain base. -/
def mkBase (f : C(X, Y)) : C(Y, MappingCone f) :=
  ⟨fun y ↦ Quotient.mk _ (.inr (.inr y)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

private lemma mkCyl_eq_apex_iff' {p : I × X} :
    mkCyl f p = apex f ↔ coneNormalize f (.inr (.inl p)) = coneNormalize f (.inl ()) :=
  Quotient.eq (r := Setoid.ker (coneNormalize f))

private lemma mkCyl_eq_mkCyl_iff' {p q : I × X} :
    mkCyl f p = mkCyl f q ↔ coneNormalize f (.inr (.inl p)) = coneNormalize f (.inr (.inl q)) :=
  Quotient.eq (r := Setoid.ker (coneNormalize f))

private lemma mkCyl_eq_mkBase_iff' {p : I × X} {y : Y} :
    mkCyl f p = mkBase f y ↔ coneNormalize f (.inr (.inl p)) = coneNormalize f (.inr (.inr y)) :=
  Quotient.eq (r := Setoid.ker (coneNormalize f))

private lemma mkBase_eq_apex_iff' {y : Y} :
    mkBase f y = apex f ↔ coneNormalize f (.inr (.inr y)) = coneNormalize f (.inl ()) :=
  Quotient.eq (r := Setoid.ker (coneNormalize f))

private lemma mkBase_eq_mkBase_iff' {y z : Y} :
    mkBase f y = mkBase f z ↔ coneNormalize f (.inr (.inr y)) = coneNormalize f (.inr (.inr z)) :=
  Quotient.eq (r := Setoid.ker (coneNormalize f))

/-- At height `0`, the cylinder point `(0, x)` collapses to `apex f`. -/
@[simp, grind =]
lemma mkCyl_zero (x : X) : mkCyl f (0, x) = apex f :=
  mkCyl_eq_apex_iff'.2 (by simp [coneNormalize])

/-- At height `1`, the cylinder point `(1, x)` is identified with `mkBase f (f x)`. -/
@[simp, grind =]
lemma mkCyl_one (x : X) : mkCyl f (1, x) = mkBase f (f x) :=
  mkCyl_eq_mkBase_iff'.2 (by simp [coneNormalize, one_ne_zero])

/-- A cylinder point `mkCyl f (t, x)` equals `apex f` iff `t = 0`. -/
@[simp, grind =]
lemma mkCyl_eq_apex_iff {t : I} {x : X} :
    mkCyl f (t, x) = apex f ↔ t = 0 := by
  rw [mkCyl_eq_apex_iff']
  simp only [coneNormalize]
  split_ifs with h0 h1 <;> simp_all

/-- The apex `apex f` equals `mkCyl f (t, x)` iff `t = 0`. -/
@[simp, grind =]
lemma apex_eq_mkCyl_iff {t : I} {x : X} :
    apex f = mkCyl f (t, x) ↔ t = 0 := by
  rw [eq_comm, mkCyl_eq_apex_iff]

/-- Every base point `mkBase f y` is distinct from the cone apex `apex f`. -/
@[simp]
lemma mkBase_ne_apex (y : Y) : mkBase f y ≠ apex f := by
  intro h
  rw [mkBase_eq_apex_iff'] at h
  simp [coneNormalize] at h

/-- The cone apex `apex f` is distinct from every base point `mkBase f y`. -/
@[simp]
lemma apex_ne_mkBase (y : Y) : apex f ≠ mkBase f y :=
  (mkBase_ne_apex y).symm

/-- Two base points `mkBase f y` and `mkBase f z` coincide iff `y = z`. -/
@[simp, grind =]
lemma mkBase_inj {y z : Y} : mkBase f y = mkBase f z ↔ y = z := by
  rw [mkBase_eq_mkBase_iff']
  simp [coneNormalize]

/-- The codomain base inclusion `mkBase f : Y → MappingCone f` is injective. -/
lemma mkBase_injective : Function.Injective (mkBase f) :=
  fun _ _ h ↦ mkBase_inj.1 h

/-- A cylinder point `mkCyl f (t, x)` equals a base point `mkBase f y` iff `t = 1` and `f x = y`. -/
@[simp, grind =]
lemma mkCyl_eq_mkBase_iff {t : I} {x : X} {y : Y} :
    mkCyl f (t, x) = mkBase f y ↔ t = 1 ∧ f x = y := by
  rw [mkCyl_eq_mkBase_iff']
  simp only [coneNormalize]
  split_ifs with h0 h1 <;> simp_all [zero_ne_one]

/-- A base point `mkBase f y` equals a cylinder point `mkCyl f (t, x)` iff `t = 1` and `f x = y`. -/
@[simp, grind =]
lemma mkBase_eq_mkCyl_iff {t : I} {x : X} {y : Y} :
    mkBase f y = mkCyl f (t, x) ↔ t = 1 ∧ f x = y := by
  rw [eq_comm, mkCyl_eq_mkBase_iff]

/-- Equality criterion for two cylinder points `mkCyl f (s, x)` and `mkCyl f (t, x')`. -/
@[simp, grind =]
lemma mkCyl_eq_mkCyl_iff {s t : I} {x x' : X} :
    mkCyl f (s, x) = mkCyl f (t, x') ↔
      (s = t ∧ x = x') ∨ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1 ∧ f x = f x') := by
  rw [mkCyl_eq_mkCyl_iff']
  simp only [coneNormalize]
  split_ifs with hs0 hs1 ht0 ht1 <;> simp_all [Prod.ext_iff, eq_comm, zero_ne_one]

/-- Induction principle for points of the mapping cone $\mathrm{C}_f$. -/
@[elab_as_elim]
lemma ind {p : MappingCone f → Prop} (hapex : p (apex f))
    (hcyl : ∀ q : I × X, p (mkCyl f q)) (hbase : ∀ y : Y, p (mkBase f y)) (z : MappingCone f) :
    p z := by
  induction z using Quotient.ind with
  | _ a =>
    rcases a with ⟨⟩ | q | y
    · exact hapex
    · exact hcyl q
    · exact hbase y

/-- The mapping cone $\mathrm{C}_f$ is the topological quotient of
$\mathrm{Unit} \oplus (I \times X) \oplus Y$. -/
theorem isQuotientMap_sumElim :
    IsQuotientMap (Sum.elim (fun _ : Unit ↦ apex f) (Sum.elim (⇑(mkCyl f)) (⇑(mkBase f)))) := by
  have h : Sum.elim (fun _ : Unit ↦ apex f) (Sum.elim (⇑(mkCyl f)) (⇑(mkBase f))) =
      Quotient.mk (Setoid.ker (coneNormalize f)) := by
    funext a
    rcases a with ⟨⟩ | q | y <;> rfl
  rw [h]
  exact isQuotientMap_quot_mk

/-- Openness criterion on $\mathrm{C}_f$ via preimages in $I \times X$ and $Y$. -/
theorem isOpen_iff_preimages {S : Set (MappingCone f)} :
    IsOpen S ↔ IsOpen (mkCyl f ⁻¹' S) ∧ IsOpen (mkBase f ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isOpen_preimage, isOpen_sum_iff, isOpen_sum_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨isOpen_discrete _, h1, h2⟩⟩

/-- Closedness criterion on $\mathrm{C}_f$ via preimages in $I \times X$ and $Y$. -/
theorem isClosed_iff_preimages {S : Set (MappingCone f)} :
    IsClosed S ↔ IsClosed (mkCyl f ⁻¹' S) ∧ IsClosed (mkBase f ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isClosed_preimage, isClosed_sum_iff, isClosed_sum_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨isClosed_discrete _, h1, h2⟩⟩

/-- Continuity criterion for maps out of $Z \times \mathrm{C}_f$ when $Z$ is locally compact. -/
theorem continuous_prod_iff {Z W : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    [TopologicalSpace W] {g : Z × MappingCone f → W} :
    Continuous g ↔
      (Continuous fun z : Z ↦ g (z, apex f)) ∧
      (Continuous fun q : Z × (I × X) ↦ g (q.1, mkCyl f q.2)) ∧
      (Continuous fun q : Z × Y ↦ g (q.1, mkBase f q.2)) := by
  refine ⟨fun hg ↦ ⟨hg.comp (by fun_prop), hg.comp (by fun_prop), hg.comp (by fun_prop)⟩,
    fun ⟨hap, hcyl, hbase⟩ ↦ isQuotientMap_sumElim.continuous_lift_prod_right ?_⟩
  rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  refine ⟨hap.comp continuous_fst, ?_⟩
  rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  exact ⟨hcyl, hbase⟩

section Lift

variable {W : Type w} [TopologicalSpace W] {v₀ : W} {g : C(I × X, W)} {k : C(Y, W)}

private lemma sumElim_coneNormalize (hg₀ : ∀ x, g (0, x) = v₀)
    (hg₁ : ∀ x, g (1, x) = k (f x)) (a : Unit ⊕ (I × X) ⊕ Y) :
    Sum.elim (fun _ : Unit ↦ v₀) (Sum.elim (⇑g) (⇑k)) (coneNormalize f a) =
      Sum.elim (fun _ : Unit ↦ v₀) (Sum.elim (⇑g) (⇑k)) a := by
  rcases a with ⟨⟩ | p | y
  · rfl
  · simp only [coneNormalize]
    split_ifs with h0 h1
    · simp [← hg₀ p.2, ← h0]
    · simp [← hg₁ p.2, ← h1]
    · rfl
  · rfl

/-- Universal property of the mapping cone $\mathrm{C}_f$. -/
def lift (v₀ : W) (g : C(I × X, W)) (k : C(Y, W))
    (hg₀ : ∀ x, g (0, x) = v₀) (hg₁ : ∀ x, g (1, x) = k (f x)) :
    C(MappingCone f, W) :=
  ⟨Quotient.lift (Sum.elim (fun _ : Unit ↦ v₀) (Sum.elim (⇑g) (⇑k))) fun a b hab ↦ by
      rw [← sumElim_coneNormalize hg₀ hg₁ a, ← sumElim_coneNormalize hg₀ hg₁ b, hab],
    Continuous.quotient_lift
      (continuous_const.sumElim (g.continuous.sumElim k.continuous)) _⟩

/-- Evaluating `MappingCone.lift` at the cone apex `apex f` returns `v₀`. -/
@[simp, grind =]
lemma lift_apex (hg₀ : ∀ x, g (0, x) = v₀) (hg₁ : ∀ x, g (1, x) = k (f x)) :
    lift v₀ g k hg₀ hg₁ (apex f) = v₀ := (rfl)

/-- Evaluating `MappingCone.lift` at a cylinder point `mkCyl f p` returns `g p`. -/
@[simp, grind =]
lemma lift_mkCyl (hg₀ : ∀ x, g (0, x) = v₀) (hg₁ : ∀ x, g (1, x) = k (f x)) (p : I × X) :
    lift v₀ g k hg₀ hg₁ (mkCyl f p) = g p := (rfl)

/-- Evaluating `MappingCone.lift` at a base point `mkBase f y` returns `k y`. -/
@[simp, grind =]
lemma lift_mkBase (hg₀ : ∀ x, g (0, x) = v₀) (hg₁ : ∀ x, g (1, x) = k (f x)) (y : Y) :
    lift v₀ g k hg₀ hg₁ (mkBase f y) = k y := (rfl)

/-- Extensionality for continuous maps out of $\mathrm{C}_f$. -/
@[ext]
theorem hom_ext {F G : C(MappingCone f, W)} (hapex : F (apex f) = G (apex f))
    (hcyl : ∀ p : I × X, F (mkCyl f p) = G (mkCyl f p))
    (hbase : ∀ y : Y, F (mkBase f y) = G (mkBase f y)) : F = G := by
  refine ContinuousMap.ext fun z ↦ ?_
  induction z using ind with
  | hapex => exact hapex
  | hcyl q => exact hcyl q
  | hbase y => exact hbase y

/-- Uniqueness in the universal property of the mapping cone $\mathrm{C}_f$. -/
theorem lift_unique (hg₀ : ∀ x, g (0, x) = v₀) (hg₁ : ∀ x, g (1, x) = k (f x))
    {F : C(MappingCone f, W)} (hapex : F (apex f) = v₀)
    (hcyl : ∀ p : I × X, F (mkCyl f p) = g p) (hbase : ∀ y : Y, F (mkBase f y) = k y) :
    F = lift v₀ g k hg₀ hg₁ :=
  hom_ext (hapex.trans (lift_apex hg₀ hg₁).symm)
    (fun p ↦ (hcyl p).trans (lift_mkCyl hg₀ hg₁ p).symm)
    (fun y ↦ (hbase y).trans (lift_mkBase hg₀ hg₁ y).symm)

end Lift

/-- The cylinder collapse map $q_f \colon \mathrm{M}_f \to \mathrm{C}_f$ sending the source face
$\{0\} \times X$ to the cone apex $v_f$. -/
def fromMappingCylinder (f : C(X, Y)) : C(MappingCylinder f, MappingCone f) :=
  MappingCylinder.lift (mkCyl f) (mkBase f) mkCyl_one

/-- Definitional expansion of `MappingCone.fromMappingCylinder`. -/
lemma fromMappingCylinder_def (f : C(X, Y)) :
    fromMappingCylinder f = MappingCylinder.lift (mkCyl f) (mkBase f) mkCyl_one := (rfl)

/-- The cylinder collapse map sends a cylinder coordinate `MappingCylinder.mkCyl f p` to
`mkCyl f p`. -/
@[simp, grind =]
lemma fromMappingCylinder_mkCyl (p : I × X) :
    fromMappingCylinder f (MappingCylinder.mkCyl f p) = mkCyl f p :=
  MappingCylinder.lift_mkCyl mkCyl_one p

/-- The cylinder collapse map sends a base point `MappingCylinder.mkBase f y` to `mkBase f y`. -/
@[simp, grind =]
lemma fromMappingCylinder_mkBase (y : Y) :
    fromMappingCylinder f (MappingCylinder.mkBase f y) = mkBase f y :=
  MappingCylinder.lift_mkBase mkCyl_one y

/-- The cylinder collapse map sends every source-face point `MappingCylinder.incl f x` to the cone
apex `apex f`. -/
@[grind =]
lemma fromMappingCylinder_incl (x : X) :
    fromMappingCylinder f (MappingCylinder.incl f x) = apex f := by
  simp [MappingCylinder.incl_apply]

/-- Composing `fromMappingCylinder f` with `MappingCylinder.mkBase f` recovers `mkBase f`. -/
@[simp]
lemma fromMappingCylinder_comp_mkBase :
    (fromMappingCylinder f).comp (MappingCylinder.mkBase f) = mkBase f := by
  ext y
  simp

/-- A point `m` of the mapping cylinder maps to `apex f` under `fromMappingCylinder f` iff `m` lies
in the source face `Set.range (MappingCylinder.incl f)`. -/
lemma fromMappingCylinder_eq_apex_iff {m : MappingCylinder f} :
    fromMappingCylinder f m = apex f ↔ m ∈ Set.range (MappingCylinder.incl f) := by
  induction m using MappingCylinder.ind with
  | cyl q =>
    rcases q with ⟨t, x⟩
    rw [fromMappingCylinder_mkCyl, mkCyl_eq_apex_iff, MappingCylinder.mkCyl_mem_range_incl_iff]
  | base y =>
    rw [fromMappingCylinder_mkBase]
    exact ⟨fun h ↦ absurd h (mkBase_ne_apex y),
      fun h ↦ absurd h (MappingCylinder.mkBase_notMem_range_incl y)⟩

/-- When `X` is nonempty, the cylinder collapse map `fromMappingCylinder f` is surjective. -/
lemma fromMappingCylinder_surjective [Nonempty X] :
    Function.Surjective (fromMappingCylinder f) := by
  intro z
  induction z using ind with
  | hapex =>
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨MappingCylinder.incl f x₀, fromMappingCylinder_incl x₀⟩
  | hcyl q => exact ⟨MappingCylinder.mkCyl f q, fromMappingCylinder_mkCyl q⟩
  | hbase y => exact ⟨MappingCylinder.mkBase f y, fromMappingCylinder_mkBase y⟩

/-- When $X$ is nonempty, $q_f \colon \mathrm{M}_f \to \mathrm{C}_f$ is a topological
quotient map. -/
theorem isQuotientMap_fromMappingCylinder [Nonempty X] :
    IsQuotientMap (fromMappingCylinder f) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨fromMappingCylinder_surjective, fun S ↦ ?_⟩
  refine ⟨fun hS ↦ hS.preimage (fromMappingCylinder f).continuous, fun hS ↦ ?_⟩
  rw [isClosed_iff_preimages]
  have h1 : mkCyl f ⁻¹' S = MappingCylinder.mkCyl f ⁻¹' (fromMappingCylinder f ⁻¹' S) := by
    ext p
    simp
  have h2 : mkBase f ⁻¹' S = MappingCylinder.mkBase f ⁻¹' (fromMappingCylinder f ⁻¹' S) := by
    ext y
    simp
  rw [h1, h2]
  exact ⟨hS.preimage (MappingCylinder.mkCyl f).continuous,
    hS.preimage (MappingCylinder.mkBase f).continuous⟩

/-- The singleton $\{v_f\}$ of the cone apex is closed in $\mathrm{C}_f$. -/
theorem isClosed_singleton_apex : IsClosed ({apex f} : Set (MappingCone f)) := by
  rw [isClosed_iff_preimages]
  refine ⟨?_, ?_⟩
  · have hpre : mkCyl f ⁻¹' ({apex f} : Set (MappingCone f)) = Prod.fst ⁻¹' {(0 : I)} := by
      ext ⟨t, x⟩
      simp
    rw [hpre]
    exact isClosed_singleton.preimage continuous_fst
  · convert isClosed_empty using 1
    ext y
    simp

/-- The codomain inclusion $j_f \colon Y \to \mathrm{C}_f$ is a closed topological embedding. -/
theorem isClosedEmbedding_mkBase : IsClosedEmbedding (mkBase f) := by
  refine .of_continuous_injective_isClosedMap (mkBase f).continuous mkBase_injective
    fun K hK ↦ isClosed_iff_preimages.2 ⟨?_, ?_⟩
  · have hpre : mkCyl f ⁻¹' (mkBase f '' K) =
        Prod.fst ⁻¹' {(1 : I)} ∩ (fun p : I × X ↦ f p.2) ⁻¹' K := by
      ext ⟨t, x⟩
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨ht, rfl⟩ := mkBase_eq_mkCyl_iff.1 hyx
        exact ⟨ht, hy⟩
      · rintro ⟨rfl, hx⟩
        exact ⟨f x, hx, (mkCyl_one x).symm⟩
    rw [hpre]
    exact (isClosed_singleton.preimage continuous_fst).inter
      (hK.preimage (f.continuous.comp continuous_snd))
  · convert hK using 1
    ext y
    simp

/-- Functoriality of the mapping cone on commutative squares $g \circ f = f' \circ h$. -/
def map {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    (f : C(X, Y)) (f' : C(X', Y')) (h : C(X, X')) (g : C(Y, Y'))
    (hcomm : g.comp f = f'.comp h) : C(MappingCone f, MappingCone f') :=
  lift (apex f') ((mkCyl f').comp ((ContinuousMap.id I).prodMap h))
    ((mkBase f').comp g)
    (fun x ↦ by simp)
    (fun x ↦ by
      have hx := DFunLike.congr_fun hcomm x
      simp only [ContinuousMap.comp_apply] at hx
      simp [hx])

/-- Definitional expansion of `MappingCone.map`. -/
lemma map_def {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    (f : C(X, Y)) (f' : C(X', Y')) (h : C(X, X')) (g : C(Y, Y'))
    (hcomm : g.comp f = f'.comp h) :
    map f f' h g hcomm =
      lift (apex f') ((mkCyl f').comp ((ContinuousMap.id I).prodMap h))
        ((mkBase f').comp g) (fun x ↦ by simp)
        (fun x ↦ by
          have hx := DFunLike.congr_fun hcomm x
          simp only [ContinuousMap.comp_apply] at hx
          simp [hx]) := (rfl)

/-- `MappingCone.map` sends `apex f` to `apex f'`. -/
@[simp, grind =]
lemma map_apex {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) :
    map f f' h g hcomm (apex f) = apex f' := (rfl)

/-- `MappingCone.map` acts on a cylinder point `mkCyl f p` by `(p.1, h p.2)`. -/
@[simp, grind =]
lemma map_mkCyl {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (p : I × X) :
    map f f' h g hcomm (mkCyl f p) = mkCyl f' (p.1, h p.2) := (rfl)

/-- `MappingCone.map` acts on a base point `mkBase f y` by `mkBase f' (g y)`. -/
@[simp, grind =]
lemma map_mkBase {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (y : Y) :
    map f f' h g hcomm (mkBase f y) = mkBase f' (g y) := (rfl)

/-- Composing `MappingCone.map` with the base inclusion `mkBase f` equals `(mkBase f').comp g`. -/
@[simp]
lemma map_comp_mkBase {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) :
    (map f f' h g hcomm).comp (mkBase f) = (mkBase f').comp g := by
  ext y
  simp

/-- `MappingCone.map` applied to identity maps is the identity on `MappingCone f`. -/
@[simp]
lemma map_id (f : C(X, Y)) :
    map f f (ContinuousMap.id X) (ContinuousMap.id Y)
        ((ContinuousMap.id_comp f).trans (ContinuousMap.comp_id f).symm) =
      ContinuousMap.id (MappingCone f) :=
  hom_ext (map_apex _) (fun p ↦ by rw [map_mkCyl]; rfl) (fun y ↦ by rw [map_mkBase]; rfl)

/-- Functorial composition law for `MappingCone.map` on pasted commutative squares. -/
@[simp]
lemma map_comp {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    {X'' : Type*} [TopologicalSpace X''] {Y'' : Type*} [TopologicalSpace Y'']
    {f' : C(X', Y')} {f'' : C(X'', Y'')} {h : C(X, X')} {g : C(Y, Y')}
    {h' : C(X', X'')} {g' : C(Y', Y'')}
    (hcomm : g.comp f = f'.comp h) (hcomm' : g'.comp f' = f''.comp h') :
    (map f' f'' h' g' hcomm').comp (map f f' h g hcomm) =
      map f f'' (h'.comp h) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, hcomm, ← ContinuousMap.comp_assoc, hcomm',
          ContinuousMap.comp_assoc]) :=
  hom_ext (by rw [ContinuousMap.comp_apply, map_apex, map_apex, map_apex])
    (fun p ↦ by rw [ContinuousMap.comp_apply, map_mkCyl, map_mkCyl, map_mkCyl]; rfl)
    (fun y ↦ by rw [ContinuousMap.comp_apply, map_mkBase, map_mkBase, map_mkBase]; rfl)

end MappingCone

end MappingCone

section TopologicalCone

/-- The **unreduced cone** $\mathrm{C}X$ of a topological space $X$, defined as the mapping cone of
$\mathrm{id}_X \colon X \to X$ collapsing $\{0\} \times X$ to the apex. -/
abbrev TopologicalCone (X : Type u) [TopologicalSpace X] : Type u :=
  MappingCone (ContinuousMap.id X)

namespace TopologicalCone

section ExplicitX

variable (X : Type u) [TopologicalSpace X]

/-- The cone apex $v_X \in \mathrm{C}X$. -/
def apex : TopologicalCone X :=
  MappingCone.apex (ContinuousMap.id X)

/-- Definitional expansion of `TopologicalCone.apex`. -/
lemma apex_def :
    apex X = MappingCone.apex (ContinuousMap.id X) := (rfl)

/-- The cone coordinate map $I \times X \to \mathrm{C}X$. -/
def mkCone : C(I × X, TopologicalCone X) :=
  MappingCone.mkCyl (ContinuousMap.id X)

/-- Definitional expansion of `TopologicalCone.mkCone`. -/
lemma mkCone_def :
    mkCone X = MappingCone.mkCyl (ContinuousMap.id X) := (rfl)

/-- The closed base inclusion $i_1 \colon X \hookrightarrow \mathrm{C}X$ at height $1$. -/
def inclBase : C(X, TopologicalCone X) :=
  MappingCone.mkBase (ContinuousMap.id X)

/-- Definitional expansion of `TopologicalCone.inclBase`. -/
lemma inclBase_def :
    inclBase X = MappingCone.mkBase (ContinuousMap.id X) := (rfl)

end ExplicitX

variable {X : Type u} [TopologicalSpace X]

/-- At height `0`, the cone coordinate `(0, x)` equals `TopologicalCone.apex X`. -/
@[simp]
lemma mkCone_zero (x : X) : TopologicalCone.mkCone X (0, x) = TopologicalCone.apex X :=
  MappingCone.mkCyl_zero x

/-- At height `1`, the cone coordinate `(1, x)` equals `TopologicalCone.inclBase X x`. -/
@[simp]
lemma mkCone_one (x : X) : mkCone X (1, x) = inclBase X x :=
  MappingCone.mkCyl_one x

/-- The base inclusion $i_1 \colon X \hookrightarrow \mathrm{C}X$ is a closed topological
embedding. -/
theorem isClosedEmbedding_inclBase : IsClosedEmbedding (inclBase X) :=
  MappingCone.isClosedEmbedding_mkBase

/-- Functorial action $\mathrm{C}f \colon \mathrm{C}X \to \mathrm{C}Y$ of a continuous map
$f \colon X \to Y$. -/
def map {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    C(TopologicalCone X, TopologicalCone Y) :=
  MappingCone.map (ContinuousMap.id X) (ContinuousMap.id Y) f f rfl

/-- Definitional expansion of `TopologicalCone.map`. -/
lemma map_def {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    map f = MappingCone.map (ContinuousMap.id X) (ContinuousMap.id Y) f f rfl := (rfl)

/-- `TopologicalCone.map f` sends `apex X` to `apex Y`. -/
@[simp, grind =]
lemma map_apex {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    map f (apex X) = apex Y := (rfl)

/-- `TopologicalCone.map f` acts on a cone coordinate `mkCone X p` by `(p.1, f p.2)`. -/
@[simp]
lemma map_mkCone {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) (p : I × X) :
    map f (mkCone X p) = mkCone Y (p.1, f p.2) := (rfl)

/-- `TopologicalCone.map f` acts on a base point `inclBase X x` by `inclBase Y (f x)`. -/
@[simp]
lemma map_inclBase {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    map f (inclBase X x) = inclBase Y (f x) := (rfl)

/-- `TopologicalCone.map` sends the identity map on `X` to the identity on `TopologicalCone X`. -/
@[simp]
lemma map_id : map (ContinuousMap.id X) = ContinuousMap.id (TopologicalCone X) :=
  MappingCone.map_id (ContinuousMap.id X)

/-- Functorial composition law for `TopologicalCone.map`. -/
@[simp]
lemma map_comp {Y : Type v} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    (TopologicalCone.map g).comp (TopologicalCone.map f) = TopologicalCone.map (g.comp f) :=
  MappingCone.hom_ext
    (by rw [ContinuousMap.comp_apply]; exact (map_apex g).trans (map_apex (g.comp f)).symm)
    (fun p ↦ by
      change map g (map f (mkCone X p)) = map (g.comp f) (mkCone X p)
      rw [map_mkCone, map_mkCone, map_mkCone, ContinuousMap.comp_apply])
    (fun x ↦ by
      change map g (map f (inclBase X x)) = map (g.comp f) (inclBase X x)
      rw [map_inclBase, map_inclBase, map_inclBase, ContinuousMap.comp_apply])

private def contractAt (s : I) : C(TopologicalCone X, TopologicalCone X) :=
  MappingCone.lift (MappingCone.apex (ContinuousMap.id X))
    ⟨fun p ↦ MappingCone.mkCyl (ContinuousMap.id X) (Icc.convexComb p.1 0 s, p.2),
      (MappingCone.mkCyl (ContinuousMap.id X)).continuous.comp
        ((Icc.continuous_convexComb_prod.comp
          (continuous_fst.prodMk
            (continuous_const.prodMk continuous_const))).prodMk continuous_snd)⟩
    ⟨fun x ↦ MappingCone.mkCyl (ContinuousMap.id X) (Icc.convexComb 1 0 s, x),
      (MappingCone.mkCyl (ContinuousMap.id X)).continuous.comp
        (continuous_const.prodMk continuous_id)⟩
    (fun x ↦ by simp)
    (fun x ↦ by simp)

private lemma contractAt_apex (s : I) :
    contractAt s (MappingCone.apex (ContinuousMap.id X)) =
      MappingCone.apex (ContinuousMap.id X) := (rfl)

private lemma contractAt_mkCyl (s : I) (p : I × X) :
    contractAt s (MappingCone.mkCyl (ContinuousMap.id X) p) =
      MappingCone.mkCyl (ContinuousMap.id X) (Icc.convexComb p.1 0 s, p.2) := (rfl)

private lemma contractAt_mkBase (s : I) (x : X) :
    contractAt s (MappingCone.mkBase (ContinuousMap.id X) x) =
      MappingCone.mkCyl (ContinuousMap.id X) (Icc.convexComb 1 0 s, x) := (rfl)

variable (X) in
/-- Straight-line contraction of the unreduced cone $\mathrm{C}X$ onto its apex $v_X$. -/
def contractHomotopy :
    (ContinuousMap.id (TopologicalCone X)).Homotopy
      (ContinuousMap.const (TopologicalCone X) (apex X)) where
  toFun q := contractAt q.1 q.2
  continuous_toFun := by
    rw [MappingCone.continuous_prod_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [contractAt_apex]
      exact continuous_const
    · simp only [contractAt_mkCyl]
      exact (MappingCone.mkCyl (ContinuousMap.id X)).continuous.comp
        ((Icc.continuous_convexComb_prod.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk continuous_fst))).prodMk
          (continuous_snd.comp continuous_snd))
    · simp only [contractAt_mkBase]
      exact (MappingCone.mkCyl (ContinuousMap.id X)).continuous.comp
        ((Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).prodMk
          continuous_snd)
  map_zero_left z := by
    induction z using MappingCone.ind with
    | hapex => rfl
    | hcyl p => simp [contractAt_mkCyl]
    | hbase x => simp [contractAt_mkBase]
  map_one_left z := by
    induction z using MappingCone.ind with
    | hapex => rfl
    | hcyl p => simp [contractAt_mkCyl, apex_def]
    | hbase x => simp [contractAt_mkBase, apex_def]

/-- The straight-line cone contraction fixes `apex X` at every time `s : I`. -/
@[simp, grind =]
lemma contractHomotopy_apex (s : I) :
    contractHomotopy X (s, apex X) = apex X := (rfl)

/-- Action of `contractHomotopy X` on a cone point `mkCone X p` at time `s : I`. -/
@[simp, grind =]
lemma contractHomotopy_mkCone (s : I) (p : I × X) :
    contractHomotopy X (s, mkCone X p) = mkCone X (Icc.convexComb p.1 0 s, p.2) := (rfl)

/-- Action of `contractHomotopy X` on a base point `inclBase X x` at time `s : I`. -/
@[simp, grind =]
lemma contractHomotopy_inclBase (s : I) (x : X) :
    contractHomotopy X (s, inclBase X x) = mkCone X (Icc.convexComb 1 0 s, x) := (rfl)

variable (X) in
/-- Every unreduced cone $\mathrm{C}X$ is contractible. -/
instance contractibleSpace :
    ContractibleSpace (TopologicalCone X) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨apex X, ⟨contractHomotopy X⟩⟩

end TopologicalCone

end TopologicalCone

open CategoryTheory Limits AlgebraicTopology

section ConeHomology

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The reduced singular homology of every unreduced cone $\mathrm{C}X$ vanishes in all degrees. -/
theorem isZero_reducedSingularHomology_topologicalCone (X : Type w) [TopologicalSpace X] (n : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R n).obj (TopCat.of (TopologicalCone X))) :=
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (TopCat.of (TopologicalCone X)) n

end ConeHomology

section UpperCone

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))

/-- The half-open upper cone neighborhood
$U_f = \{v_f\} \cup \{q_f([t, x]) \mid 0 \le t < 1/2,\; x \in X\} \subseteq \mathrm{C}_f$. -/
def MappingCone.upperConeSet : Set (MappingCone f) :=
  {MappingCone.apex f} ∪ {z | ∃ (t : I) (x : X), (t : ℝ) < 1 / 2 ∧ MappingCone.mkCyl f (t, x) = z}

/-- Definitional expansion of `MappingCone.upperConeSet`. -/
lemma MappingCone.upperConeSet_def :
    MappingCone.upperConeSet f =
      {MappingCone.apex f} ∪
        {z | ∃ (t : I) (x : X), (t : ℝ) < 1 / 2 ∧ MappingCone.mkCyl f (t, x) = z} := (rfl)

/-- The cone apex `MappingCone.apex f` belongs to `MappingCone.upperConeSet f`. -/
@[simp]
lemma MappingCone.apex_mem_upperConeSet : MappingCone.apex f ∈ MappingCone.upperConeSet f :=
  Or.inl rfl

/-- No codomain base point `MappingCone.mkBase f y` belongs to `MappingCone.upperConeSet f`. -/
@[simp]
lemma MappingCone.mkBase_notMem_upperConeSet (y : Y) :
    MappingCone.mkBase f y ∉ MappingCone.upperConeSet f := by
  rintro (h | ⟨t, x, ht, htx⟩)
  · exact MappingCone.mkBase_ne_apex y (mem_singleton_iff.1 h)
  · obtain ⟨rfl, -⟩ := MappingCone.mkCyl_eq_mkBase_iff.1 htx
    norm_num at ht

/-- A cylinder point `MappingCone.mkCyl f (t, x)` belongs to `MappingCone.upperConeSet f` iff
`t < 1 / 2`. -/
@[simp]
lemma MappingCone.mkCyl_mem_upperConeSet_iff {t : I} {x : X} :
    MappingCone.mkCyl f (t, x) ∈ MappingCone.upperConeSet f ↔ (t : ℝ) < 1 / 2 := by
  constructor
  · rintro (h | ⟨s, x', hs, hsx⟩)
    · rw [MappingCone.mkCyl_eq_apex_iff.1 (mem_singleton_iff.1 h)]
      norm_num
    · rcases MappingCone.mkCyl_eq_mkCyl_iff.1 hsx with ⟨rfl, -⟩ | ⟨_, rfl⟩ | ⟨rfl, -⟩
      · exact hs
      · norm_num
      · norm_num at hs
  · intro ht
    exact Or.inr ⟨t, x, ht, rfl⟩

/-- The upper cone neighborhood $U_f$ is open in $\mathrm{C}_f$. -/
theorem MappingCone.isOpen_upperConeSet : IsOpen (MappingCone.upperConeSet f) := by
  rw [MappingCone.isOpen_iff_preimages]
  refine ⟨?_, ?_⟩
  · have hpre : MappingCone.mkCyl f ⁻¹' MappingCone.upperConeSet f =
        {p : I × X | (p.1 : ℝ) < 1 / 2} := by
      ext ⟨t, x⟩
      exact MappingCone.mkCyl_mem_upperConeSet_iff f
    rw [hpre]
    exact isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const
  · convert isOpen_empty using 1
    ext y
    simp

private def upperConeHalfCyl (X : Type u) : Set (I × X) :=
  {p | (p.1 : ℝ) < 1 / 2}

variable (X) in
private lemma isOpen_upperConeHalfCyl :
    IsOpen (upperConeHalfCyl X) :=
  isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const

private def upperConeQuotMap : Unit ⊕ upperConeHalfCyl X → MappingCone.upperConeSet f :=
  Sum.elim (fun _ ↦ ⟨MappingCone.apex f, MappingCone.apex_mem_upperConeSet f⟩)
    (fun p ↦ ⟨MappingCone.mkCyl f p.val, (MappingCone.mkCyl_mem_upperConeSet_iff f).2 p.property⟩)

private lemma isQuotientMap_upperConeQuotMap :
    IsQuotientMap (upperConeQuotMap f) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun S ↦ ⟨?_, fun hS ↦ ?_⟩⟩
  · rintro ⟨z, hz⟩
    rcases hz with h | ⟨t, x, ht, rfl⟩
    · rw [mem_singleton_iff] at h
      subst h
      exact ⟨.inl (), rfl⟩
    · exact ⟨.inr ⟨(t, x), ht⟩, rfl⟩
  · intro hS
    refine hS.preimage (continuous_sum_dom.2 ⟨continuous_const, ?_⟩)
    exact ((MappingCone.mkCyl f).continuous.comp continuous_subtypeVal).subtype_mk _
  · rw [← isOpen_compl_iff] at hS ⊢
    rw [← preimage_compl, isOpen_sum_iff] at hS
    obtain ⟨-, hScyl⟩ := hS
    let U : Set (MappingCone f) := Subtype.val '' Sᶜ
    suffices IsOpen U by
      have heq : Subtype.val ⁻¹' U = Sᶜ := preimage_image_eq Sᶜ Subtype.val_injective
      exact heq ▸ this.preimage continuous_subtypeVal
    rw [MappingCone.isOpen_iff_preimages]
    refine ⟨?_, ?_⟩
    · have hsub : MappingCone.mkCyl f ⁻¹' U ⊆ upperConeHalfCyl X := by
        rintro ⟨t, x⟩ ⟨⟨z, hz⟩, -, hzp⟩
        change (z : MappingCone f) = MappingCone.mkCyl f (t, x) at hzp
        rw [hzp] at hz
        exact (MappingCone.mkCyl_mem_upperConeSet_iff f).1 hz
      have hpre : (Subtype.val : upperConeHalfCyl X → I × X) ⁻¹' (MappingCone.mkCyl f ⁻¹' U) =
          Sum.inr ⁻¹' (upperConeQuotMap f ⁻¹' Sᶜ) := by
        ext p
        simp only [mem_preimage, upperConeQuotMap, Sum.elim_inr, U]
        constructor
        · rintro ⟨s, hs, hsp⟩
          have heq_s : s = ⟨MappingCone.mkCyl f p.val,
              (MappingCone.mkCyl_mem_upperConeSet_iff f).2 p.property⟩ :=
            Subtype.ext hsp
          rwa [← heq_s]
        · intro hp
          exact ⟨_, hp, rfl⟩
      have himg : (Subtype.val : upperConeHalfCyl X → I × X) ''
          ((Subtype.val : upperConeHalfCyl X → I × X) ⁻¹' (MappingCone.mkCyl f ⁻¹' U)) =
          MappingCone.mkCyl f ⁻¹' U := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact hq
        · intro hp
          exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
      rw [← himg]
      exact (isOpen_upperConeHalfCyl X).isOpenMap_subtypeVal _ (hpre ▸ hScyl)
    · convert isOpen_empty using 1
      ext y
      simp only [mem_preimage, mem_empty_iff_false, iff_false, U]
      rintro ⟨⟨z, hz⟩, -, rfl⟩
      exact MappingCone.mkBase_notMem_upperConeSet f y hz

private lemma convexComb_zero_lt_half {t s : I} (ht : (t : ℝ) < 1 / 2) :
    (Icc.convexComb t 0 s : ℝ) < 1 / 2 := by
  rw [Icc.coe_convexComb, Icc.coe_zero, mul_zero, add_zero]
  nlinarith [s.property.1, s.property.2, t.property.1]

private def upperConeScaleRaw (s : I) :
    Unit ⊕ upperConeHalfCyl X → MappingCone.upperConeSet f
  | .inl _ => ⟨MappingCone.apex f, MappingCone.apex_mem_upperConeSet f⟩
  | .inr p =>
    ⟨MappingCone.mkCyl f (Icc.convexComb p.val.1 0 s, p.val.2),
      (MappingCone.mkCyl_mem_upperConeSet_iff f).2 (convexComb_zero_lt_half p.property)⟩

private lemma upperConeScaleRaw_congr (s : I) {a b : Unit ⊕ upperConeHalfCyl X}
    (hab : upperConeQuotMap f a = upperConeQuotMap f b) :
    upperConeScaleRaw f s a = upperConeScaleRaw f s b := by
  have hval := congrArg Subtype.val hab
  rcases a with ⟨⟩ | ⟨⟨t₁, x₁⟩, ht₁⟩ <;> rcases b with ⟨⟩ | ⟨⟨t₂, x₂⟩, ht₂⟩
  · rfl
  · simp only [upperConeQuotMap, Sum.elim_inl, Sum.elim_inr,
      MappingCone.apex_eq_mkCyl_iff] at hval
    subst hval
    simp [upperConeScaleRaw]
  · simp only [upperConeQuotMap, Sum.elim_inl, Sum.elim_inr,
      MappingCone.mkCyl_eq_apex_iff] at hval
    subst hval
    simp [upperConeScaleRaw]
  · simp only [upperConeQuotMap, Sum.elim_inr, MappingCone.mkCyl_eq_mkCyl_iff] at hval
    rcases hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · simp [upperConeScaleRaw]
    · change (1 : ℝ) < 1 / 2 at ht₁
      norm_num at ht₁

private def upperConeHomotopyFun (q : I × MappingCone.upperConeSet f) :
    MappingCone.upperConeSet f :=
  upperConeScaleRaw f q.1 (Function.surjInv (isQuotientMap_upperConeQuotMap f).surjective q.2)

private lemma upperConeHomotopyFun_quot (s : I) (a : Unit ⊕ upperConeHalfCyl X) :
    upperConeHomotopyFun f (s, upperConeQuotMap f a) = upperConeScaleRaw f s a :=
  upperConeScaleRaw_congr f s
    (Function.surjInv_eq (isQuotientMap_upperConeQuotMap f).surjective _)

private lemma continuous_upperConeHomotopyFun : Continuous (upperConeHomotopyFun f) := by
  refine (isQuotientMap_upperConeQuotMap f).continuous_lift_prod_right ?_
  have hcongr : (fun q : I × (Unit ⊕ upperConeHalfCyl X) ↦
      upperConeHomotopyFun f (q.1, upperConeQuotMap f q.2)) =
      fun q ↦ upperConeScaleRaw f q.1 q.2 := by
    funext q
    exact upperConeHomotopyFun_quot f q.1 q.2
  rw [hcongr, ← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  refine ⟨continuous_const, ?_⟩
  exact (((MappingCone.mkCyl f).continuous.comp
    ((Icc.continuous_convexComb_prod.comp
      (((continuous_fst.comp continuous_subtypeVal).comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))).prodMk
      ((continuous_snd.comp continuous_subtypeVal).comp continuous_snd)))).subtype_mk _

/-- The half-open upper cone neighborhood $U_f$ strong deformation retracts onto the singleton
$\{v_f\}$ of the cone apex. -/
theorem MappingCone.exists_strong_deformation_retraction_upperConeSet :
    ∃ r : C(MappingCone.upperConeSet f,
        ({⟨MappingCone.apex f, MappingCone.apex_mem_upperConeSet f⟩} :
          Set (MappingCone.upperConeSet f))),
      (∀ x : ({⟨MappingCone.apex f, MappingCone.apex_mem_upperConeSet f⟩} :
          Set (MappingCone.upperConeSet f)), r x.val = x) ∧
      Nonempty ((ContinuousMap.id (MappingCone.upperConeSet f)).HomotopyRel
        ((ContinuousMap.subtypeVal _).comp r)
        ({⟨MappingCone.apex f, MappingCone.apex_mem_upperConeSet f⟩} :
          Set (MappingCone.upperConeSet f))) := by
  refine exists_strong_deformation_retraction_of_homotopy
    (F := upperConeHomotopyFun f) (continuous_upperConeHomotopyFun f) ?_ ?_ ?_
  · intro u
    obtain ⟨a, rfl⟩ := (isQuotientMap_upperConeQuotMap f).surjective u
    rw [upperConeHomotopyFun_quot]
    rcases a with ⟨⟩ | p <;> simp [upperConeScaleRaw, upperConeQuotMap]
  · intro u
    obtain ⟨a, rfl⟩ := (isQuotientMap_upperConeQuotMap f).surjective u
    rw [upperConeHomotopyFun_quot, mem_singleton_iff]
    rcases a with ⟨⟩ | p <;> simp [upperConeScaleRaw]
  · intro s u hu
    rw [mem_singleton_iff] at hu
    subst hu
    exact upperConeHomotopyFun_quot f s (.inl ())


/-- The closed lower cone neighborhood
$Z'_f = \{v_f\} \cup \{q_f([t, x]) \mid 0 \le t \le 1/4,\; x \in X\} \subseteq \mathrm{C}_f$. -/
def MappingCone.lowerClosedSet : Set (MappingCone f) :=
  {MappingCone.apex f} ∪
    {z | ∃ (t : I) (x : X), (t : ℝ) ≤ 1 / 4 ∧ MappingCone.mkCyl f (t, x) = z}

/-- Definitional expansion of `MappingCone.lowerClosedSet`. -/
lemma MappingCone.lowerClosedSet_def :
    MappingCone.lowerClosedSet f =
      {MappingCone.apex f} ∪
        {z | ∃ (t : I) (x : X), (t : ℝ) ≤ 1 / 4 ∧ MappingCone.mkCyl f (t, x) = z} := (rfl)

/-- The cone apex `MappingCone.apex f` belongs to `MappingCone.lowerClosedSet f`. -/
@[simp]
lemma MappingCone.apex_mem_lowerClosedSet : MappingCone.apex f ∈ MappingCone.lowerClosedSet f :=
  Or.inl rfl

/-- No codomain base point `MappingCone.mkBase f y` belongs to `MappingCone.lowerClosedSet f`. -/
@[simp]
lemma MappingCone.mkBase_notMem_lowerClosedSet (y : Y) :
    MappingCone.mkBase f y ∉ MappingCone.lowerClosedSet f := by
  rintro (h | ⟨t, x, ht, htx⟩)
  · exact MappingCone.mkBase_ne_apex y (mem_singleton_iff.1 h)
  · obtain ⟨rfl, -⟩ := MappingCone.mkCyl_eq_mkBase_iff.1 htx
    norm_num at ht

/-- A cylinder point `MappingCone.mkCyl f (t, x)` belongs to `MappingCone.lowerClosedSet f` iff
`t ≤ 1 / 4`. -/
@[simp]
lemma MappingCone.mkCyl_mem_lowerClosedSet_iff {t : I} {x : X} :
    MappingCone.mkCyl f (t, x) ∈ MappingCone.lowerClosedSet f ↔ (t : ℝ) ≤ 1 / 4 := by
  constructor
  · rintro (h | ⟨s, x', hs, hsx⟩)
    · rw [MappingCone.mkCyl_eq_apex_iff.1 (mem_singleton_iff.1 h)]
      norm_num
    · rcases MappingCone.mkCyl_eq_mkCyl_iff.1 hsx with ⟨rfl, -⟩ | ⟨_, rfl⟩ | ⟨rfl, -⟩
      · exact hs
      · norm_num
      · norm_num at hs
  · intro ht
    exact Or.inr ⟨t, x, ht, rfl⟩

/-- The lower cone neighborhood $Z'_f$ is closed in $\mathrm{C}_f$. -/
theorem MappingCone.isClosed_lowerClosedSet : IsClosed (MappingCone.lowerClosedSet f) := by
  rw [MappingCone.isClosed_iff_preimages]
  refine ⟨?_, ?_⟩
  · have hpre : MappingCone.mkCyl f ⁻¹' MappingCone.lowerClosedSet f =
        {p : I × X | (p.1 : ℝ) ≤ 1 / 4} := by
      ext ⟨t, x⟩
      exact MappingCone.mkCyl_mem_lowerClosedSet_iff f
    rw [hpre]
    exact isClosed_le (continuous_subtypeVal.comp continuous_fst) continuous_const
  · convert isClosed_empty using 1
    ext y
    simp

/-- The closed lower cone neighborhood $Z'_f$ lies inside the open upper cone neighborhood $U_f$. -/
theorem MappingCone.lowerClosedSet_subset_upperConeSet :
    MappingCone.lowerClosedSet f ⊆ MappingCone.upperConeSet f := by
  rintro _ (hz | ⟨t, x, ht, rfl⟩)
  · rw [mem_singleton_iff.1 hz]
    exact MappingCone.apex_mem_upperConeSet f
  · exact (MappingCone.mkCyl_mem_upperConeSet_iff f).2 (by linarith)

/-- Away from the closed lower cone $Z'_f$, the cylinder collapse map $q_f$ restricts to a
homeomorphism
$\mathrm{M}_f \setminus q_f^{-1}(Z'_f) \xrightarrow{\sim} \mathrm{C}_f \setminus Z'_f$. -/
theorem MappingCone.isHomeomorph_fromMappingCylinder_compl_lowerClosedSet :
    IsHomeomorph (fun m : ((MappingCone.fromMappingCylinder f ⁻¹'
        MappingCone.lowerClosedSet f)ᶜ : Set (MappingCylinder f)) ↦
      (⟨MappingCone.fromMappingCylinder f m.val, m.property⟩ :
        ((MappingCone.lowerClosedSet f)ᶜ : Set (MappingCone f)))) := by
  let g : ((MappingCone.fromMappingCylinder f ⁻¹'
        MappingCone.lowerClosedSet f)ᶜ : Set (MappingCylinder f)) →
      ((MappingCone.lowerClosedSet f)ᶜ : Set (MappingCone f)) :=
    fun m ↦ ⟨MappingCone.fromMappingCylinder f m.val, m.property⟩
  have hg_cont : Continuous g :=
    ((MappingCone.fromMappingCylinder f).continuous.comp continuous_subtypeVal).subtype_mk _
  have hg_inj : Function.Injective g := by
    rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    apply Subtype.ext
    have hval : MappingCone.fromMappingCylinder f m₁ = MappingCone.fromMappingCylinder f m₂ :=
      congrArg Subtype.val heq
    induction m₁ using MappingCylinder.ind with
    | cyl p₁ =>
      rcases p₁ with ⟨t₁, x₁⟩
      have ht₁ : ¬ (t₁ : ℝ) ≤ 1 / 4 := fun h ↦ hm₁ <| by
        change MappingCone.fromMappingCylinder f (MappingCylinder.mkCyl f (t₁, x₁)) ∈
          MappingCone.lowerClosedSet f
        rw [MappingCone.fromMappingCylinder_mkCyl]
        exact (MappingCone.mkCyl_mem_lowerClosedSet_iff f).2 h
      have ht₁0 : t₁ ≠ 0 := fun h ↦ ht₁ (by rw [h]; norm_num)
      induction m₂ using MappingCylinder.ind with
      | cyl p₂ =>
        rcases p₂ with ⟨t₂, x₂⟩
        simp only [MappingCone.fromMappingCylinder_mkCyl, MappingCone.mkCyl_eq_mkCyl_iff] at hval
        rcases hval with ⟨rfl, rfl⟩ | ⟨h0, -⟩ | ⟨rfl, rfl, hfx⟩
        · rfl
        · exact absurd h0 ht₁0
        · exact MappingCylinder.mkCyl_eq_mkCyl_iff.2 (Or.inr ⟨rfl, rfl, hfx⟩)
      | base y₂ =>
        simp only [MappingCone.fromMappingCylinder_mkCyl, MappingCone.fromMappingCylinder_mkBase,
          MappingCone.mkCyl_eq_mkBase_iff] at hval
        exact MappingCylinder.mkCyl_eq_mkBase_iff.2 hval
    | base y₁ =>
      induction m₂ using MappingCylinder.ind with
      | cyl p₂ =>
        rcases p₂ with ⟨t₂, x₂⟩
        simp only [MappingCone.fromMappingCylinder_mkBase, MappingCone.fromMappingCylinder_mkCyl,
          MappingCone.mkBase_eq_mkCyl_iff] at hval
        exact (MappingCylinder.mkCyl_eq_mkBase_iff.2 hval).symm
      | base y₂ =>
        simp only [MappingCone.fromMappingCylinder_mkBase, MappingCone.mkBase_inj] at hval
        subst hval
        rfl
  have hg_surj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    induction z using MappingCone.ind with
    | hapex => exact (hz (Or.inl rfl)).elim
    | hcyl p =>
      rcases p with ⟨t, x⟩
      have hm : MappingCylinder.mkCyl f (t, x) ∈
          (MappingCone.fromMappingCylinder f ⁻¹' MappingCone.lowerClosedSet f)ᶜ :=
        fun hc ↦ hz (by simpa using hc)
      exact ⟨⟨MappingCylinder.mkCyl f (t, x), hm⟩,
        Subtype.ext (MappingCone.fromMappingCylinder_mkCyl (t, x))⟩
    | hbase y =>
      have hm : MappingCylinder.mkBase f y ∈
          (MappingCone.fromMappingCylinder f ⁻¹' MappingCone.lowerClosedSet f)ᶜ := by
        simp
      exact ⟨⟨MappingCylinder.mkBase f y, hm⟩,
        Subtype.ext (MappingCone.fromMappingCylinder_mkBase y)⟩
  have hg_quot : IsQuotientMap g := by
    rw [isQuotientMap_iff_isClosed]
    refine ⟨hg_surj, fun S ↦ ⟨fun hS ↦ hS.preimage hg_cont, fun hS ↦ ?_⟩⟩
    rw [← isOpen_compl_iff] at hS ⊢
    have hS' : IsOpen (g ⁻¹' Sᶜ) := hS
    let U_cone : Set (MappingCone f) := Subtype.val '' Sᶜ
    suffices IsOpen U_cone by
      have heq : Subtype.val ⁻¹' U_cone = Sᶜ := preimage_image_eq Sᶜ Subtype.val_injective
      exact heq ▸ this.preimage continuous_subtypeVal
    let U_cyl : Set (MappingCylinder f) := Subtype.val '' (g ⁻¹' Sᶜ)
    have hopen_compl : IsOpen ((MappingCone.fromMappingCylinder f ⁻¹'
        MappingCone.lowerClosedSet f)ᶜ) :=
      ((MappingCone.isClosed_lowerClosedSet f).preimage
        (MappingCone.fromMappingCylinder f).continuous).isOpen_compl
    have hU_cyl_open : IsOpen U_cyl := hopen_compl.isOpenMap_subtypeVal _ hS'
    rw [← MappingCylinder.isQuotientMap_sumElim_mkCyl_mkBase.isOpen_preimage,
      isOpen_sum_iff] at hU_cyl_open
    rw [MappingCone.isOpen_iff_preimages]
    have hcyl_eq : MappingCone.mkCyl f ⁻¹' U_cone =
        Sum.inl ⁻¹'
          (Sum.elim ⇑(MappingCylinder.mkCyl f) ⇑(MappingCylinder.mkBase f) ⁻¹' U_cyl) := by
      ext ⟨t, x⟩
      constructor
      · rintro ⟨⟨z, hz⟩, hzS, hzx⟩
        change z = MappingCone.mkCyl f (t, x) at hzx
        have hm : MappingCylinder.mkCyl f (t, x) ∈
            (MappingCone.fromMappingCylinder f ⁻¹' MappingCone.lowerClosedSet f)ᶜ := fun hc ↦ by
          rw [hzx] at hz
          exact hz (by simpa using hc)
        refine ⟨⟨MappingCylinder.mkCyl f (t, x), hm⟩, ?_, rfl⟩
        change g ⟨MappingCylinder.mkCyl f (t, x), hm⟩ ∈ Sᶜ
        have hgeq : g ⟨MappingCylinder.mkCyl f (t, x), hm⟩ = ⟨z, hz⟩ :=
          Subtype.ext ((MappingCone.fromMappingCylinder_mkCyl (t, x)).trans hzx.symm)
        rwa [hgeq]
      · rintro ⟨⟨m, hm⟩, hmS, hmx⟩
        change m = MappingCylinder.mkCyl f (t, x) at hmx
        refine ⟨g ⟨m, hm⟩, hmS, ?_⟩
        change MappingCone.fromMappingCylinder f m = MappingCone.mkCyl f (t, x)
        rw [hmx, MappingCone.fromMappingCylinder_mkCyl]
    have hbase_eq : MappingCone.mkBase f ⁻¹' U_cone =
        Sum.inr ⁻¹'
          (Sum.elim ⇑(MappingCylinder.mkCyl f) ⇑(MappingCylinder.mkBase f) ⁻¹' U_cyl) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzS, hzy⟩
        have hm : MappingCylinder.mkBase f y ∈
            (MappingCone.fromMappingCylinder f ⁻¹' MappingCone.lowerClosedSet f)ᶜ := by simp
        refine ⟨⟨MappingCylinder.mkBase f y, hm⟩, ?_, rfl⟩
        change g ⟨MappingCylinder.mkBase f y, hm⟩ ∈ Sᶜ
        have hgeq : g ⟨MappingCylinder.mkBase f y, hm⟩ = ⟨z, hz⟩ :=
          Subtype.ext ((MappingCone.fromMappingCylinder_mkBase y).trans hzy.symm)
        rwa [hgeq]
      · rintro ⟨⟨m, hm⟩, hmS, hmy⟩
        change m = MappingCylinder.mkBase f y at hmy
        refine ⟨g ⟨m, hm⟩, hmS, ?_⟩
        change MappingCone.fromMappingCylinder f m = MappingCone.mkBase f y
        rw [hmy, MappingCone.fromMappingCylinder_mkBase]
    rw [hcyl_eq, hbase_eq]
    exact hU_cyl_open
  exact isHomeomorph_iff_isQuotientMap_injective.2 ⟨hg_quot, hg_inj⟩

end UpperCone

end TauCeti
