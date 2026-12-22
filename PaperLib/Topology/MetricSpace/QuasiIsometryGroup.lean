module

public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Algebra.Group.Equiv.Basic

import Mathlib.Topology.MetricSpace.Isometry

/-!
# The Quasi-Isometry Group of a Pseudometric Space

Two maps $f, g : X \to Y$ into a pseudometric space are at bounded distance
(`Metric.BoundedDist f g`) if $\sup_{x \in X} \mathrm{dist}(f(x), g(x)) < \infty$. On self-maps of
a pseudometric space $X$, bounded distance is an equivalence relation compatible with composition on
the right unconditionally and on the left along any quasi-isometric embedding, and every bounded
perturbation of a quasi-isometry remains a quasi-isometry. Passing to the quotient of bundled
self-quasi-isometries (`Metric.SelfQuasiIsometry X`) modulo bounded distance produces the
quasi-isometry group $\mathrm{QI}(X)$ (`Metric.QuasiIsometryGroup X`), with group multiplication
induced by function composition $([f] \cdot [g] = [f \circ g])$ and inversion supplied by
quasi-inverses.

We establish the canonical homomorphism `Metric.QuasiIsometryGroup.ofIsometryEquivHom` from the
isometry group $X \simeqᵢ X$, functorial isomorphism invariance
`Metric.QuasiIsometryGroup.mulEquivOfIsQuasiIsometry` under quasi-isometries (so quasi-isometric
spaces have isomorphic quasi-isometry groups), triviality on bounded spaces, and nontriviality
on $\mathbb{R}$ and $\mathbb{Z}$ (including $\mathrm{QI}(\mathbb{Z}) \simeq^*
\mathrm{QI}(\mathbb{R})$).

## Main declarations

- `Metric.BoundedDist`: bounded-distance predicate $\exists C \in \mathbb{R},\, \forall x,\,
  \mathrm{dist}(f(x), g(x)) \le C$, with reflexivity, symmetry, transitivity, composition stability,
  and perturbation invariance (`Metric.IsQuasiIsometricEmbedding.of_boundedDist`,
  `Metric.IsQuasiIsometry.of_boundedDist`).
- `Metric.SelfQuasiIsometry`: bundled self-quasi-isometries of a pseudometric space $X$ with
  `FunLike`, identity, composition, bridges from `IsometryEquiv` and bijective `BiLipschitzWith`
  maps, quasi-inverses, and `boundedDistSetoid`.
- `Metric.QuasiIsometryGroup`: the quotient group $\mathrm{QI}(X)$ of `Metric.SelfQuasiIsometry X`
  modulo bounded distance, equipped with `Group`, quotient constructors/characterizations (`mk`,
  `mk_eq_iff`, `mk_mul_mk`, `mk_eq_one_iff`, `mk_inv_eq_iff`), and `ofIsometryEquivHom`.
- `Metric.QuasiIsometryGroup.mulEquivOfIsQuasiIsometry`,
  `Metric.IsQuasiIsometric.nonempty_quasiIsometryGroup_mulEquiv`: invariance of $\mathrm{QI}(X)$ up
  to group isomorphism under quasi-isometries.
- `Metric.QuasiIsometryGroup.subsingleton_of_boundedSpace`,
  `Metric.QuasiIsometryGroup.realScaleTwo`, `Metric.QuasiIsometryGroup.realNeg`,
  `Metric.QuasiIsometryGroup.nontrivial_real`,
  `Metric.QuasiIsometryGroup.intMulEquivReal`: concrete trivial and nontrivial witnesses.

## References

* Shengkui Ye, Yanxin Zhao, *The group of quasi-isometries of the real line cannot act
  effectively on the line*, arXiv:2202.04911 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped NNReal

namespace Metric

/-! ### Bounded Distance and Stability of Quasi-Isometries -/

section BoundedDist

variable {X Y Z : Type*} [PseudoMetricSpace Y]

/-- Two maps $f, g : X \to Y$ into a pseudometric space are at bounded distance if there exists
$C \in \mathbb{R}$ with $\mathrm{dist}(f(x), g(x)) \le C$ for all $x \in X$. -/
def BoundedDist (f g : X → Y) : Prop :=
  ∃ C : ℝ, ∀ x : X, dist (f x) (g x) ≤ C

/-- Definitional unfolding of `Metric.BoundedDist`. -/
theorem boundedDist_def (f g : X → Y) :
    BoundedDist f g = ∃ C : ℝ, ∀ x : X, dist (f x) (g x) ≤ C :=
  rfl

/-- Logical characterization of `Metric.BoundedDist`. -/
theorem boundedDist_iff {f g : X → Y} :
    BoundedDist f g ↔ ∃ C : ℝ, ∀ x : X, dist (f x) (g x) ≤ C :=
  Iff.rfl

/-- Bounded distance is equivalently witnessed by a nonnegative constant $0 \le C$. -/
theorem boundedDist_iff_exists_nonneg {f g : X → Y} :
    BoundedDist f g ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, dist (f x) (g x) ≤ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩,
    fun ⟨C, _, hC⟩ ↦ ⟨C, hC⟩⟩

/-- Reflexivity of bounded distance. -/
theorem BoundedDist.refl (f : X → Y) : BoundedDist f f :=
  ⟨0, fun x ↦ by simp⟩

/-- Symmetry of bounded distance. -/
theorem BoundedDist.symm {f g : X → Y} (h : BoundedDist f g) : BoundedDist g f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x ↦ by rw [dist_comm]; exact hC x⟩

/-- Transitivity of bounded distance. -/
theorem BoundedDist.trans {f g h : X → Y} (hfg : BoundedDist f g) (hgh : BoundedDist g h) :
    BoundedDist f h := by
  obtain ⟨C₁, hC₁⟩ := hfg
  obtain ⟨C₂, hC₂⟩ := hgh
  exact ⟨C₁ + C₂, fun x ↦ (dist_triangle (f x) (g x) (h x)).trans (add_le_add (hC₁ x) (hC₂ x))⟩

/-- `Metric.BoundedDist` is an equivalence relation on maps $X \to Y$. -/
theorem equivalence_boundedDist : Equivalence (BoundedDist (X := X) (Y := Y)) :=
  ⟨BoundedDist.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Bounded distance is preserved under precomposition by an arbitrary map. -/
theorem BoundedDist.comp_right {f g : X → Y} (hfg : BoundedDist f g) (h : Z → X) :
    BoundedDist (f ∘ h) (g ∘ h) := by
  obtain ⟨C, hC⟩ := hfg
  exact ⟨C, fun z ↦ hC (h z)⟩

/-- Bounded distance is preserved under postcomposition by a quasi-isometric embedding. -/
theorem BoundedDist.comp_left_of_isQuasiIsometricEmbedding [PseudoMetricSpace Z]
    {L C : ℝ} {h : Y → Z} (hh : IsQuasiIsometricEmbedding L C h)
    {f g : X → Y} (hfg : BoundedDist f g) : BoundedDist (h ∘ f) (h ∘ g) := by
  obtain ⟨D, hD⟩ := hfg
  refine ⟨L * D + C, fun x ↦ ?_⟩
  simp only [Function.comp_apply]
  have h1 : dist (h (f x)) (h (g x)) ≤ L * dist (f x) (g x) + C := hh.dist_le (f x) (g x)
  have h2 : L * dist (f x) (g x) ≤ L * D := mul_le_mul_of_nonneg_left (hD x) hh.pos.le
  linarith

/-- Perturbing an $(L, C)$-quasi-isometric embedding by a map within distance $D \ge 0$ produces an
$(L, C + 2D)$-quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.of_dist_le [PseudoMetricSpace X] {L C D : ℝ} {f g : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (hD0 : 0 ≤ D) (hD : ∀ x : X, dist (f x) (g x) ≤ D) :
    IsQuasiIsometricEmbedding L (C + 2 * D) g := by
  refine ⟨hf.one_le, by linarith [hf.nonneg], fun x x' ↦ ?_⟩
  have htri₁ : dist (f x) (f x') ≤ dist (g x) (g x') + 2 * D := by
    have ht := dist_triangle4 (f x) (g x) (g x') (f x')
    have hx' : dist (g x') (f x') ≤ D := by rw [dist_comm]; exact hD x'
    linarith [hD x]
  have htri₂ : dist (g x) (g x') ≤ dist (f x) (f x') + 2 * D := by
    have ht := dist_triangle4 (g x) (f x) (f x') (g x')
    have hx : dist (g x) (f x) ≤ D := by rw [dist_comm]; exact hD x
    linarith [hD x']
  exact ⟨by linarith [hf.le_dist x x'], by linarith [hf.dist_le x x']⟩

/-- Perturbing an $(L, C)$-quasi-isometry by a map within distance $D \ge 0$ produces an
$(L, C + 2D)$-quasi-isometry. -/
theorem IsQuasiIsometry.of_dist_le [PseudoMetricSpace X] {L C D : ℝ} {f g : X → Y}
    (hf : IsQuasiIsometry L C f) (hD0 : 0 ≤ D) (hD : ∀ x : X, dist (f x) (g x) ≤ D) :
    IsQuasiIsometry L (C + 2 * D) g := by
  refine ⟨hf.1.of_dist_le hD0 hD, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  refine ⟨x, ?_⟩
  have ht := dist_triangle (g x) (f x) y
  have hgx : dist (g x) (f x) ≤ D := by rw [dist_comm]; exact hD x
  linarith

/-- Any map at bounded distance from an $(L, C)$-quasi-isometric embedding is an
$(L, C')$-quasi-isometric embedding for some $C' \in \mathbb{R}$. -/
theorem IsQuasiIsometricEmbedding.of_boundedDist [PseudoMetricSpace X] {L C : ℝ} {f g : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (hfg : BoundedDist f g) :
    ∃ C' : ℝ, IsQuasiIsometricEmbedding L C' g := by
  obtain ⟨D, hD0, hD⟩ := boundedDist_iff_exists_nonneg.mp hfg
  exact ⟨C + 2 * D, hf.of_dist_le hD0 hD⟩

/-- Any map at bounded distance from an $(L, C)$-quasi-isometry is an $(L, C')$-quasi-isometry for
some $C' \in \mathbb{R}$. -/
theorem IsQuasiIsometry.of_boundedDist [PseudoMetricSpace X] {L C : ℝ} {f g : X → Y}
    (hf : IsQuasiIsometry L C f) (hfg : BoundedDist f g) :
    ∃ C' : ℝ, IsQuasiIsometry L C' g := by
  obtain ⟨D, hD0, hD⟩ := boundedDist_iff_exists_nonneg.mp hfg
  exact ⟨C + 2 * D, hf.of_dist_le hD0 hD⟩

end BoundedDist

/-! ### Bundled Self-Quasi-Isometries -/

section SelfQuasiIsometry

/-- A bundled self-quasi-isometry of a pseudometric space $X$: a map $f : X \to X$ that is an
$(L, C)$-quasi-isometry for some constants $L, C \in \mathbb{R}$. -/
@[ext]
structure SelfQuasiIsometry (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying self-map of $X$. -/
  toFun : X → X
  /-- Witness that `toFun` is a quasi-isometry for some distortion constants $(L, C)$. -/
  isQuasiIsometry : ∃ L C : ℝ, IsQuasiIsometry L C toFun

namespace SelfQuasiIsometry

variable {X : Type*} [PseudoMetricSpace X]

instance : FunLike (SelfQuasiIsometry X) X X where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercion of a `SelfQuasiIsometry` agrees with `toFun`. -/
@[simp, grind =]
theorem coe_mk (f : X → X) (hf : ∃ L C : ℝ, IsQuasiIsometry L C f) :
    ((⟨f, hf⟩ : SelfQuasiIsometry X) : X → X) = f :=
  rfl

/-- Unfolding of `SelfQuasiIsometry.isQuasiIsometry`. -/
theorem exists_isQuasiIsometry (f : SelfQuasiIsometry X) :
    ∃ L C : ℝ, IsQuasiIsometry L C f :=
  f.isQuasiIsometry

/-- Constructs a `SelfQuasiIsometry` from explicit $(L, C)$-quasi-isometry data. -/
def ofIsQuasiIsometry {L C : ℝ} (f : X → X) (hf : IsQuasiIsometry L C f) :
    SelfQuasiIsometry X :=
  ⟨f, ⟨L, C, hf⟩⟩

/-- Definitional unfolding of `SelfQuasiIsometry.ofIsQuasiIsometry`. -/
theorem ofIsQuasiIsometry_def {L C : ℝ} (f : X → X) (hf : IsQuasiIsometry L C f) :
    ofIsQuasiIsometry f hf = ⟨f, ⟨L, C, hf⟩⟩ :=
  rfl

/-- Pointwise evaluation of `SelfQuasiIsometry.ofIsQuasiIsometry`. -/
@[simp, grind =]
theorem ofIsQuasiIsometry_apply {L C : ℝ} (f : X → X) (hf : IsQuasiIsometry L C f) (x : X) :
    ofIsQuasiIsometry f hf x = f x :=
  rfl

variable (X) in
/-- The identity self-quasi-isometry on $X$. -/
def id : SelfQuasiIsometry X :=
  ofIsQuasiIsometry _ (IsometryEquiv.refl X).isQuasiIsometry

/-- Definitional unfolding of `SelfQuasiIsometry.id`. -/
theorem id_def :
    SelfQuasiIsometry.id X = ofIsQuasiIsometry _ (IsometryEquiv.refl X).isQuasiIsometry :=
  rfl

/-- Pointwise evaluation of `SelfQuasiIsometry.id`. -/
@[simp, grind =]
theorem id_apply (x : X) : SelfQuasiIsometry.id X x = x :=
  rfl

/-- Coercion of `SelfQuasiIsometry.id` to a function is `_root_.id`. -/
@[simp, grind =]
theorem coe_id : (SelfQuasiIsometry.id X : X → X) = _root_.id :=
  rfl

/-- Composition of self-quasi-isometries: `(f.comp g) x = f (g x)`. -/
def comp (f g : SelfQuasiIsometry X) : SelfQuasiIsometry X where
  toFun := f ∘ g
  isQuasiIsometry := by
    obtain ⟨L₁, C₁, hf⟩ := f.isQuasiIsometry
    obtain ⟨L₂, C₂, hg⟩ := g.isQuasiIsometry
    exact ⟨L₂ * L₁, L₁ * C₂ + 2 * C₁, hf.comp hg⟩

/-- Definitional unfolding of `SelfQuasiIsometry.comp`. -/
theorem comp_def (f g : SelfQuasiIsometry X) : (f.comp g : X → X) = f ∘ g :=
  rfl

/-- Pointwise evaluation of `SelfQuasiIsometry.comp`. -/
@[simp, grind =]
theorem comp_apply (f g : SelfQuasiIsometry X) (x : X) : f.comp g x = f (g x) :=
  rfl

/-- Associativity of composition of self-quasi-isometries. -/
theorem comp_assoc (f g h : SelfQuasiIsometry X) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

/-- Left identity law for composition of self-quasi-isometries. -/
@[simp, grind =]
theorem id_comp (f : SelfQuasiIsometry X) : (SelfQuasiIsometry.id X).comp f = f :=
  rfl

/-- Right identity law for composition of self-quasi-isometries. -/
@[simp, grind =]
theorem comp_id (f : SelfQuasiIsometry X) : f.comp (SelfQuasiIsometry.id X) = f :=
  rfl

/-- Views an isometric equivalence $X \simeqᵢ X$ as a `SelfQuasiIsometry X`. -/
def ofIsometryEquiv (e : X ≃ᵢ X) : SelfQuasiIsometry X :=
  ofIsQuasiIsometry e e.isQuasiIsometry

/-- Definitional unfolding of `SelfQuasiIsometry.ofIsometryEquiv`. -/
theorem ofIsometryEquiv_def (e : X ≃ᵢ X) :
    ofIsometryEquiv e = ofIsQuasiIsometry e e.isQuasiIsometry :=
  rfl

/-- Pointwise evaluation of `SelfQuasiIsometry.ofIsometryEquiv`. -/
@[simp, grind =]
theorem ofIsometryEquiv_apply (e : X ≃ᵢ X) (x : X) : ofIsometryEquiv e x = e x :=
  rfl

/-- Views a bijective bi-Lipschitz equivalence $e : X \simeq X$ as a `SelfQuasiIsometry X`. -/
def ofBiLipschitzEquiv {K₁ K₂ : ℝ≥0} (e : X ≃ X) (he : BiLipschitzWith K₁ K₂ e) :
    SelfQuasiIsometry X :=
  ofIsQuasiIsometry e ⟨he.isQuasiIsometricEmbedding, fun y ↦ ⟨e.symm y, by simp⟩⟩

/-- Definitional unfolding of `SelfQuasiIsometry.ofBiLipschitzEquiv`. -/
theorem ofBiLipschitzEquiv_def {K₁ K₂ : ℝ≥0} (e : X ≃ X) (he : BiLipschitzWith K₁ K₂ e) :
    ofBiLipschitzEquiv e he =
      ofIsQuasiIsometry e ⟨he.isQuasiIsometricEmbedding, fun y ↦ ⟨e.symm y, by simp⟩⟩ :=
  rfl

/-- Pointwise evaluation of `SelfQuasiIsometry.ofBiLipschitzEquiv`. -/
@[simp, grind =]
theorem ofBiLipschitzEquiv_apply {K₁ K₂ : ℝ≥0} (e : X ≃ X) (he : BiLipschitzWith K₁ K₂ e)
    (x : X) : ofBiLipschitzEquiv e he x = e x :=
  rfl

/-- Every self-quasi-isometry $f$ admits a self-quasi-isometry quasi-inverse $g$ with
$f \circ g$ and $g \circ f$ at bounded distance from $\mathrm{id}$. -/
theorem exists_quasiInverse (f : SelfQuasiIsometry X) :
    ∃ g : SelfQuasiIsometry X,
      BoundedDist (f.comp g) (SelfQuasiIsometry.id X) ∧
      BoundedDist (g.comp f) (SelfQuasiIsometry.id X) := by
  obtain ⟨L, C, hf⟩ := f.isQuasiIsometry
  obtain ⟨g, hg, hfg, hgf⟩ := hf.exists_quasiInverse
  exact ⟨ofIsQuasiIsometry g hg, ⟨C, hfg⟩, ⟨2 * L * C, hgf⟩⟩

/-- Bounded distance is compatible with composition of self-quasi-isometries on both sides. -/
theorem boundedDist_comp {f₁ f₂ g₁ g₂ : SelfQuasiIsometry X}
    (hf : BoundedDist f₁ f₂) (hg : BoundedDist g₁ g₂) :
    BoundedDist (f₁.comp g₁) (f₂.comp g₂) := by
  obtain ⟨L, C, hf₁⟩ := f₁.isQuasiIsometry
  exact (hg.comp_left_of_isQuasiIsometricEmbedding hf₁.isQuasiIsometricEmbedding).trans
    (hf.comp_right g₂)

variable (X) in
/-- The setoid on `SelfQuasiIsometry X` identifying maps at bounded distance. -/
def boundedDistSetoid : Setoid (SelfQuasiIsometry X) where
  r f g := BoundedDist f g
  iseqv := ⟨fun f ↦ BoundedDist.refl f, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence in `SelfQuasiIsometry.boundedDistSetoid` is `Metric.BoundedDist`. -/
@[simp, grind =]
theorem boundedDistSetoid_iff {f g : SelfQuasiIsometry X} :
    (boundedDistSetoid X).r f g ↔ BoundedDist f g :=
  Iff.rfl

end SelfQuasiIsometry

end SelfQuasiIsometry

/-! ### The Quasi-Isometry Group `QI(X)` -/

section QuasiIsometryGroup

/-- The quasi-isometry group $\mathrm{QI}(X)$ of a pseudometric space $X$: the quotient of
self-quasi-isometries of $X$ modulo bounded distance. -/
def QuasiIsometryGroup (X : Type*) [PseudoMetricSpace X] : Type _ :=
  Quotient (SelfQuasiIsometry.boundedDistSetoid X)

namespace QuasiIsometryGroup

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Quotient projection sending a bundled self-quasi-isometry to its class in $\mathrm{QI}(X)$. -/
def mk (f : SelfQuasiIsometry X) : QuasiIsometryGroup X :=
  Quotient.mk (SelfQuasiIsometry.boundedDistSetoid X) f

/-- Definitional unfolding of `QuasiIsometryGroup.mk`. -/
theorem mk_def (f : SelfQuasiIsometry X) :
    mk f = Quotient.mk (SelfQuasiIsometry.boundedDistSetoid X) f :=
  rfl

/-- Two self-quasi-isometries represent the same element of $\mathrm{QI}(X)$ if and only if they
are at bounded distance. -/
@[simp, grind =]
theorem mk_eq_iff {f g : SelfQuasiIsometry X} : mk f = mk g ↔ BoundedDist f g :=
  Quotient.eq (r := SelfQuasiIsometry.boundedDistSetoid X)

/-- Induction principle on `QuasiIsometryGroup X`. -/
@[elab_as_elim]
theorem ind {motive : QuasiIsometryGroup X → Prop} (h : ∀ f : SelfQuasiIsometry X, motive (mk f))
    (q : QuasiIsometryGroup X) : motive q :=
  Quotient.ind h q

/-- Every element of `QuasiIsometryGroup X` has a representative `SelfQuasiIsometry X`. -/
theorem exists_rep (q : QuasiIsometryGroup X) : ∃ f : SelfQuasiIsometry X, mk f = q :=
  Quotient.exists_rep q

/-- Constructs an element of `QuasiIsometryGroup X` from a bare function and an explicit
`IsQuasiIsometry` witness. -/
def ofIsQuasiIsometry {L C : ℝ} (f : X → X) (hf : IsQuasiIsometry L C f) : QuasiIsometryGroup X :=
  mk (SelfQuasiIsometry.ofIsQuasiIsometry f hf)

/-- Definitional unfolding of `QuasiIsometryGroup.ofIsQuasiIsometry`. -/
theorem ofIsQuasiIsometry_def {L C : ℝ} (f : X → X) (hf : IsQuasiIsometry L C f) :
    ofIsQuasiIsometry f hf = mk (SelfQuasiIsometry.ofIsQuasiIsometry f hf) :=
  rfl

instance : One (QuasiIsometryGroup X) where
  one := mk (SelfQuasiIsometry.id X)

instance : Mul (QuasiIsometryGroup X) where
  mul := Quotient.lift₂ (fun f g ↦ mk (f.comp g)) fun _ _ _ _ hf hg ↦
    mk_eq_iff.mpr (SelfQuasiIsometry.boundedDist_comp hf hg)

noncomputable instance : Inv (QuasiIsometryGroup X) where
  inv q :=
    Quotient.liftOn q
      (fun f ↦ mk (Classical.choose f.exists_quasiInverse))
      (fun f₁ f₂ h₁₂ ↦ by
        have hg₁ := Classical.choose_spec f₁.exists_quasiInverse
        have hg₂ := Classical.choose_spec f₂.exists_quasiInverse
        set g₁ := Classical.choose f₁.exists_quasiInverse
        set g₂ := Classical.choose f₂.exists_quasiInverse
        have h1 : BoundedDist g₁ (g₁.comp (f₂.comp g₂)) :=
          (hg₂.1.symm).comp_left_of_isQuasiIsometricEmbedding
            (Classical.choose_spec
              (Classical.choose_spec g₁.isQuasiIsometry)).isQuasiIsometricEmbedding
        have h2 : BoundedDist (g₁.comp (f₂.comp g₂)) ((g₁.comp f₁).comp g₂) := by
          change BoundedDist ((g₁.comp f₂).comp g₂) ((g₁.comp f₁).comp g₂)
          exact (SelfQuasiIsometry.boundedDist_comp (BoundedDist.refl g₁) h₁₂.symm).comp_right g₂
        have h3 : BoundedDist ((g₁.comp f₁).comp g₂) g₂ := hg₁.2.comp_right g₂
        exact mk_eq_iff.mpr ((h1.trans h2).trans h3))

/-- The identity element of `QuasiIsometryGroup X` is the class of `SelfQuasiIsometry.id X`. -/
theorem one_eq_mk_id : (1 : QuasiIsometryGroup X) = mk (SelfQuasiIsometry.id X) :=
  rfl

/-- Multiplication in `QuasiIsometryGroup X` is induced by function composition
`mk f * mk g = mk (f.comp g)`. -/
@[simp, grind =]
theorem mk_mul_mk (f g : SelfQuasiIsometry X) : mk f * mk g = mk (f.comp g) :=
  rfl

/-- A self-quasi-isometry represents `1 : QuasiIsometryGroup X` iff it is at bounded distance from
`id`. -/
@[simp, grind =]
theorem mk_eq_one_iff {f : SelfQuasiIsometry X} :
    mk f = 1 ↔ BoundedDist (f : X → X) _root_.id :=
  mk_eq_iff

noncomputable instance : Group (QuasiIsometryGroup X) where
  mul_assoc a b c := by
    refine ind (fun f ↦ ?_) a
    refine ind (fun g ↦ ?_) b
    refine ind (fun h ↦ ?_) c
    exact congrArg mk (SelfQuasiIsometry.comp_assoc f g h)
  one_mul a := ind (fun f ↦ congrArg mk (SelfQuasiIsometry.id_comp f)) a
  mul_one a := ind (fun f ↦ congrArg mk (SelfQuasiIsometry.comp_id f)) a
  inv_mul_cancel a := ind (fun f ↦ by
    change mk (Classical.choose f.exists_quasiInverse) * mk f = 1
    rw [mk_mul_mk, one_eq_mk_id, mk_eq_iff]
    exact (Classical.choose_spec f.exists_quasiInverse).2) a

/-- Inverse characterization on representatives: `(mk f)⁻¹ = mk g` iff `f ∘ g` is at bounded
distance from `id`. -/
theorem mk_inv_eq_iff {f g : SelfQuasiIsometry X} :
    (mk f)⁻¹ = mk g ↔ BoundedDist (f.comp g) (SelfQuasiIsometry.id X) := by
  rw [inv_eq_iff_mul_eq_one, mk_mul_mk, one_eq_mk_id, mk_eq_iff]

/-- Natural-number powers in `QuasiIsometryGroup X` are represented by iterates of `f`. -/
theorem mk_pow (f : SelfQuasiIsometry X) (n : ℕ) :
    ∃ g : SelfQuasiIsometry X, (g : X → X) = (f : X → X)^[n] ∧ mk f ^ n = mk g := by
  induction n with
  | zero => exact ⟨SelfQuasiIsometry.id X, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨g, hg_coe, hpow⟩ := ih
    refine ⟨f.comp g, ?_, ?_⟩
    · ext x
      simp [hg_coe, Function.iterate_succ_apply']
    · rw [pow_succ', hpow, mk_mul_mk]

/-- Canonical group homomorphism from isometric equivalences $X \simeqᵢ X$ into
$\mathrm{QI}(X)$. -/
def ofIsometryEquivHom : (X ≃ᵢ X) →* QuasiIsometryGroup X where
  toFun e := mk (SelfQuasiIsometry.ofIsometryEquiv e)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `QuasiIsometryGroup.ofIsometryEquivHom`. -/
theorem ofIsometryEquivHom_def (e : X ≃ᵢ X) :
    ofIsometryEquivHom e = mk (SelfQuasiIsometry.ofIsometryEquiv e) :=
  rfl

/-- Evaluation of `QuasiIsometryGroup.ofIsometryEquivHom`. -/
@[simp, grind =]
theorem ofIsometryEquivHom_apply (e : X ≃ᵢ X) :
    ofIsometryEquivHom e = mk (SelfQuasiIsometry.ofIsometryEquiv e) :=
  rfl

/-! ### Functorial Invariance Under Quasi-Isometries -/

section Functoriality

/-- Conjugating a self-quasi-isometry of $X$ by a quasi-isometry $\varphi : X \to Y$ and a
quasi-inverse $\psi : Y \to X$ yields a self-quasi-isometry of $Y$. -/
def conjSelfQuasiIsometry {L₁ C₁ L₂ C₂ : ℝ} {φ : X → Y} {ψ : Y → X}
    (hφ : IsQuasiIsometry L₁ C₁ φ) (hψ : IsQuasiIsometry L₂ C₂ ψ)
    (f : SelfQuasiIsometry X) : SelfQuasiIsometry Y where
  toFun := φ ∘ f ∘ ψ
  isQuasiIsometry := by
    obtain ⟨Lf, Cf, hf⟩ := f.isQuasiIsometry
    exact ⟨_, _, hφ.comp (hf.comp hψ)⟩

/-- Pointwise evaluation of `conjSelfQuasiIsometry`. -/
@[simp, grind =]
theorem conjSelfQuasiIsometry_apply {L₁ C₁ L₂ C₂ : ℝ} {φ : X → Y} {ψ : Y → X}
    (hφ : IsQuasiIsometry L₁ C₁ φ) (hψ : IsQuasiIsometry L₂ C₂ ψ)
    (f : SelfQuasiIsometry X) (y : Y) :
    conjSelfQuasiIsometry hφ hψ f y = φ (f (ψ y)) :=
  rfl

/-- Given a quasi-isometry $\varphi : X \to Y$ and a quasi-inverse $\psi : Y \to X$ with
$\mathrm{BoundedDist}(\varphi \circ \psi, \mathrm{id})$ and
$\mathrm{BoundedDist}(\psi \circ \varphi, \mathrm{id})$, conjugation induces a group isomorphism
$\mathrm{QI}(X) \simeq^* \mathrm{QI}(Y)$. -/
def mulEquivOfQuasiInverse {L₁ C₁ L₂ C₂ : ℝ} {φ : X → Y} {ψ : Y → X}
    (hφ : IsQuasiIsometry L₁ C₁ φ) (hψ : IsQuasiIsometry L₂ C₂ ψ)
    (hφψ : BoundedDist (φ ∘ ψ) _root_.id) (hψφ : BoundedDist (ψ ∘ φ) _root_.id) :
    QuasiIsometryGroup X ≃* QuasiIsometryGroup Y where
  toFun := Quotient.lift (fun f ↦ mk (conjSelfQuasiIsometry hφ hψ f)) fun f₁ f₂ hf ↦ by
    refine mk_eq_iff.mpr ?_
    exact (hf.comp_right ψ).comp_left_of_isQuasiIsometricEmbedding hφ.isQuasiIsometricEmbedding
  invFun := Quotient.lift (fun g ↦ mk (conjSelfQuasiIsometry hψ hφ g)) fun g₁ g₂ hg ↦ by
    refine mk_eq_iff.mpr ?_
    exact (hg.comp_right φ).comp_left_of_isQuasiIsometricEmbedding hψ.isQuasiIsometricEmbedding
  left_inv q := ind (fun f ↦ by
    change mk (conjSelfQuasiIsometry hψ hφ (conjSelfQuasiIsometry hφ hψ f)) = mk f
    rw [mk_eq_iff]
    obtain ⟨Lf, Cf, hf⟩ := f.isQuasiIsometry
    have h1 : BoundedDist (ψ ∘ φ ∘ f ∘ ψ ∘ φ) (f ∘ ψ ∘ φ) := hψφ.comp_right (f ∘ ψ ∘ φ)
    have h2 : BoundedDist (f ∘ ψ ∘ φ) f :=
      hψφ.comp_left_of_isQuasiIsometricEmbedding hf.isQuasiIsometricEmbedding
    exact h1.trans h2) q
  right_inv q := ind (fun g ↦ by
    change mk (conjSelfQuasiIsometry hφ hψ (conjSelfQuasiIsometry hψ hφ g)) = mk g
    rw [mk_eq_iff]
    obtain ⟨Lg, Cg, hg⟩ := g.isQuasiIsometry
    have h1 : BoundedDist (φ ∘ ψ ∘ g ∘ φ ∘ ψ) (g ∘ φ ∘ ψ) := hφψ.comp_right (g ∘ φ ∘ ψ)
    have h2 : BoundedDist (g ∘ φ ∘ ψ) g :=
      hφψ.comp_left_of_isQuasiIsometricEmbedding hg.isQuasiIsometricEmbedding
    exact h1.trans h2) q
  map_mul' a b := by
    refine ind (fun f ↦ ?_) a
    refine ind (fun g ↦ ?_) b
    change mk (conjSelfQuasiIsometry hφ hψ (f.comp g)) =
      mk (conjSelfQuasiIsometry hφ hψ f) * mk (conjSelfQuasiIsometry hφ hψ g)
    rw [mk_mul_mk, mk_eq_iff]
    obtain ⟨Lf, Cf, hf⟩ := f.isQuasiIsometry
    have h1 : BoundedDist (f ∘ g ∘ ψ) (f ∘ (ψ ∘ φ) ∘ g ∘ ψ) :=
      (hψφ.symm.comp_right (g ∘ ψ)).comp_left_of_isQuasiIsometricEmbedding
        hf.isQuasiIsometricEmbedding
    exact h1.comp_left_of_isQuasiIsometricEmbedding hφ.isQuasiIsometricEmbedding

/-- Action of `mulEquivOfQuasiInverse` on quotient representatives. -/
@[simp, grind =]
theorem mulEquivOfQuasiInverse_mk {L₁ C₁ L₂ C₂ : ℝ} {φ : X → Y} {ψ : Y → X}
    (hφ : IsQuasiIsometry L₁ C₁ φ) (hψ : IsQuasiIsometry L₂ C₂ ψ)
    (hφψ : BoundedDist (φ ∘ ψ) _root_.id) (hψφ : BoundedDist (ψ ∘ φ) _root_.id)
    (f : SelfQuasiIsometry X) :
    mulEquivOfQuasiInverse hφ hψ hφψ hψφ (mk f) = mk (conjSelfQuasiIsometry hφ hψ f) :=
  rfl

/-- Inverse action of `mulEquivOfQuasiInverse` on quotient representatives. -/
@[simp, grind =]
theorem mulEquivOfQuasiInverse_symm_mk {L₁ C₁ L₂ C₂ : ℝ} {φ : X → Y} {ψ : Y → X}
    (hφ : IsQuasiIsometry L₁ C₁ φ) (hψ : IsQuasiIsometry L₂ C₂ ψ)
    (hφψ : BoundedDist (φ ∘ ψ) _root_.id) (hψφ : BoundedDist (ψ ∘ φ) _root_.id)
    (g : SelfQuasiIsometry Y) :
    (mulEquivOfQuasiInverse hφ hψ hφψ hψφ).symm (mk g) = mk (conjSelfQuasiIsometry hψ hφ g) :=
  rfl

/-- Every $(L, C)$-quasi-isometry $\varphi : X \to Y$ induces a group isomorphism
$\mathrm{QI}(X) \simeq^* \mathrm{QI}(Y)$. -/
noncomputable def mulEquivOfIsQuasiIsometry {L C : ℝ} {φ : X → Y}
    (hφ : IsQuasiIsometry L C φ) : QuasiIsometryGroup X ≃* QuasiIsometryGroup Y :=
  mulEquivOfQuasiInverse hφ (Classical.choose_spec hφ.exists_quasiInverse).1
    (boundedDist_iff.mpr ⟨C, (Classical.choose_spec hφ.exists_quasiInverse).2.1⟩)
    (boundedDist_iff.mpr ⟨2 * L * C, (Classical.choose_spec hφ.exists_quasiInverse).2.2⟩)

/-- Characterization of `mulEquivOfIsQuasiIsometry` on representatives: the image of `mk f` is
represented by `φ ∘ f ∘ ψ` for any quasi-inverse `ψ` of `φ`. -/
theorem mulEquivOfIsQuasiIsometry_mk_eq {L C L' C' : ℝ} {φ : X → Y} {ψ : Y → X}
    (hφ : IsQuasiIsometry L C φ) (hψ : IsQuasiIsometry L' C' ψ)
    (hφψ : BoundedDist (φ ∘ ψ) _root_.id) (f : SelfQuasiIsometry X) :
    mulEquivOfIsQuasiIsometry hφ (mk f) = mk (conjSelfQuasiIsometry hφ hψ f) := by
  unfold mulEquivOfIsQuasiIsometry
  rw [mulEquivOfQuasiInverse_mk, mk_eq_iff]
  set ψ₀ := Classical.choose hφ.exists_quasiInverse
  have hψ₀ := Classical.choose_spec hφ.exists_quasiInverse
  have hψ₀_ψ : BoundedDist ψ₀ ψ := by
    have h0 : BoundedDist (φ ∘ ψ₀) _root_.id := ⟨C, hψ₀.2.1⟩
    have h1 : BoundedDist (φ ∘ ψ₀) (φ ∘ ψ) := h0.trans hφψ.symm
    obtain ⟨D, hD⟩ := h1
    refine ⟨L * (D + C), fun y ↦ ?_⟩
    have hlo := hφ.1.le_dist (ψ₀ y) (ψ y)
    have hDy : dist (φ (ψ₀ y)) (φ (ψ y)) ≤ D := hD y
    have hstep : L⁻¹ * dist (ψ₀ y) (ψ y) ≤ D + C := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hφ.1.pos.le
    rwa [mul_inv_cancel_left₀ hφ.1.pos.ne'] at hmul
  obtain ⟨Lf, Cf, hf⟩ := f.isQuasiIsometry
  exact (hψ₀_ψ.comp_left_of_isQuasiIsometricEmbedding
    hf.isQuasiIsometricEmbedding).comp_left_of_isQuasiIsometricEmbedding
    hφ.isQuasiIsometricEmbedding

/-- Quasi-isometric pseudometric spaces have isomorphic quasi-isometry groups. -/
theorem _root_.Metric.IsQuasiIsometric.nonempty_quasiIsometryGroup_mulEquiv
    (h : IsQuasiIsometric X Y) : Nonempty (QuasiIsometryGroup X ≃* QuasiIsometryGroup Y) := by
  obtain ⟨L, C, _, hφ⟩ := h
  exact ⟨mulEquivOfIsQuasiIsometry hφ⟩

end Functoriality

/-! ### Concrete Witnesses -/

section Witnesses

/-- Any bounded pseudometric space has trivial quasi-isometry group. -/
instance subsingleton_of_boundedSpace [BoundedSpace X] : Subsingleton (QuasiIsometryGroup X) where
  allEq a b := by
    refine ind (fun f ↦ ?_) a
    refine ind (fun g ↦ ?_) b
    rw [mk_eq_iff]
    obtain ⟨D, hD⟩ := boundedSpace_iff.mp ‹BoundedSpace X›
    exact ⟨D, fun x ↦ hD (f x) (g x)⟩

/-- Concrete trivial witness: $\mathrm{QI}(\mathrm{Unit})$ is trivial. -/
instance subsingleton_unit : Subsingleton (QuasiIsometryGroup Unit) :=
  subsingleton_of_boundedSpace

/-- Concrete trivial witness: $\mathrm{QI}([0, 1])$ is trivial. -/
theorem subsingleton_Icc_zero_one : Subsingleton (QuasiIsometryGroup (Icc (0 : ℝ) 1)) := by
  have : BoundedSpace (Icc (0 : ℝ) 1) :=
    boundedSpace_iff.mpr ⟨1, fun a b ↦ by
      rw [Subtype.dist_eq]
      simpa only [sub_zero] using Real.dist_le_of_mem_Icc a.property b.property⟩
  exact subsingleton_of_boundedSpace

/-- Every translation $x \mapsto x + a$ of $\mathbb{R}$ represents the identity in
$\mathrm{QI}(\mathbb{R})$. -/
theorem ofIsometryEquivHom_addRight_eq_one (a : ℝ) :
    ofIsometryEquivHom (IsometryEquiv.addRight a) = 1 := by
  rw [ofIsometryEquivHom_apply, mk_eq_one_iff]
  refine ⟨|a|, fun x ↦ ?_⟩
  simp

/-- The scaling self-quasi-isometry $x \mapsto 2x$ of $\mathbb{R}$. -/
noncomputable def realScaleTwoSelf : SelfQuasiIsometry ℝ :=
  SelfQuasiIsometry.ofIsQuasiIsometry (L := 2) (C := 0) (fun x : ℝ ↦ 2 * x)
    ⟨⟨by norm_num, le_rfl, fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        constructor <;> nlinarith [abs_nonneg (x - y)]⟩,
      fun y ↦ ⟨y / 2, by dsimp only; rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), dist_self]⟩⟩

/-- Pointwise evaluation of `realScaleTwoSelf`. -/
@[simp, grind =]
theorem realScaleTwoSelf_apply (x : ℝ) : realScaleTwoSelf x = 2 * x :=
  rfl

/-- The class $[x \mapsto 2x]$ in $\mathrm{QI}(\mathbb{R})$. -/
noncomputable def realScaleTwo : QuasiIsometryGroup ℝ :=
  mk realScaleTwoSelf

/-- Definitional unfolding of `realScaleTwo`. -/
theorem realScaleTwo_def : realScaleTwo = mk realScaleTwoSelf :=
  rfl

/-- The reflection isometry $x \mapsto -x$ of $\mathbb{R}$. -/
def realNegIsometryEquiv : ℝ ≃ᵢ ℝ where
  toEquiv := Equiv.neg ℝ
  isometry_toFun := isometry_neg

/-- Pointwise evaluation of `realNegIsometryEquiv`. -/
@[simp, grind =]
theorem realNegIsometryEquiv_apply (x : ℝ) : realNegIsometryEquiv x = -x :=
  rfl

/-- The reflection class $[x \mapsto -x]$ in $\mathrm{QI}(\mathbb{R})$. -/
def realNeg : QuasiIsometryGroup ℝ :=
  ofIsometryEquivHom realNegIsometryEquiv

/-- Definitional unfolding of `realNeg`. -/
theorem realNeg_def : realNeg = ofIsometryEquivHom realNegIsometryEquiv :=
  rfl

/-- The scaling element $[x \mapsto 2x]$ is nontrivial in $\mathrm{QI}(\mathbb{R})$. -/
theorem realScaleTwo_ne_one : realScaleTwo ≠ 1 := by
  intro h
  rw [realScaleTwo_def, mk_eq_one_iff] at h
  obtain ⟨C, hC⟩ := h
  have h1 : |2 * (|C| + 1) - (|C| + 1)| ≤ C := by
    simpa only [realScaleTwoSelf_apply, _root_.id_eq, Real.dist_eq] using hC (|C| + 1)
  have hpos : 0 < |C| + 1 := by positivity
  rw [show 2 * (|C| + 1) - (|C| + 1) = |C| + 1 by ring, abs_of_pos hpos] at h1
  linarith [le_abs_self C]

/-- The reflection element $[x \mapsto -x]$ is nontrivial in $\mathrm{QI}(\mathbb{R})$. -/
theorem realNeg_ne_one : realNeg ≠ 1 := by
  intro h
  rw [realNeg_def, ofIsometryEquivHom_apply, mk_eq_one_iff] at h
  obtain ⟨C, hC⟩ := h
  have h1 : |-(|C| + 1) - (|C| + 1)| ≤ C := by
    simpa only [SelfQuasiIsometry.ofIsometryEquiv_apply, realNegIsometryEquiv_apply,
      _root_.id_eq, Real.dist_eq] using hC (|C| + 1)
  have hpos : 0 < 2 * (|C| + 1) := by positivity
  rw [show -(|C| + 1) - (|C| + 1) = -(2 * (|C| + 1)) by ring, abs_neg, abs_of_pos hpos] at h1
  linarith [le_abs_self C]

/-- The scaling element $[x \mapsto 2x]$ and the reflection element $[x \mapsto -x]$ are distinct
in $\mathrm{QI}(\mathbb{R})$. -/
theorem realScaleTwo_ne_realNeg : realScaleTwo ≠ realNeg := by
  intro h
  rw [realScaleTwo_def, realNeg_def, ofIsometryEquivHom_apply, mk_eq_iff] at h
  obtain ⟨C, hC⟩ := h
  have h1 : |2 * (|C| + 1) - -(|C| + 1)| ≤ C := by
    simpa only [realScaleTwoSelf_apply, SelfQuasiIsometry.ofIsometryEquiv_apply,
      realNegIsometryEquiv_apply, Real.dist_eq] using hC (|C| + 1)
  have hpos : 0 < 3 * (|C| + 1) := by positivity
  rw [show 2 * (|C| + 1) - -(|C| + 1) = 3 * (|C| + 1) by ring, abs_of_pos hpos] at h1
  linarith [le_abs_self C]

/-- The quasi-isometry group $\mathrm{QI}(\mathbb{R})$ is nontrivial. -/
instance nontrivial_real : Nontrivial (QuasiIsometryGroup ℝ) :=
  ⟨⟨realScaleTwo, 1, realScaleTwo_ne_one⟩⟩

/-- Concrete quasi-isometric invariance witness: $\mathrm{QI}(\mathbb{Z}) \simeq^*
\mathrm{QI}(\mathbb{R})$. -/
noncomputable def intMulEquivReal : QuasiIsometryGroup ℤ ≃* QuasiIsometryGroup ℝ :=
  mulEquivOfIsQuasiIsometry isQuasiIsometry_intCast_real

/-- The quasi-isometry group $\mathrm{QI}(\mathbb{Z})$ is nontrivial. -/
instance nontrivial_int : Nontrivial (QuasiIsometryGroup ℤ) :=
  intMulEquivReal.toEquiv.nontrivial_congr.mpr nontrivial_real

end Witnesses

end QuasiIsometryGroup

end QuasiIsometryGroup

end Metric

end
