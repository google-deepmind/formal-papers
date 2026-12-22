module

public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith

/-!
# Finite Metric Extension Properties and the Rational Urysohn Space

This module formalizes Katětov functions (`Metric.IsKatetov`), strict one-point metric extensions
(`Metric.IsOnePointMetricExt`), Urysohn's finite metric and rational metric extension properties,
the explicit inductive construction of the countable rational Urysohn metric space $\mathbb{U}_0$
(`Metric.RationalUrysohn`), and back-and-forth uniqueness of $\mathbb{U}_0$ up to surjective
isometry.

## Main declarations

- `Metric.IsKatetov`, `Metric.isKatetov_def`, `Metric.isKatetov_iff`, `Metric.IsKatetov.nonneg`,
  `Metric.IsKatetov.abs_sub_le`, `Metric.IsKatetov.dist_le_add`, `Metric.IsKatetov.le_add_dist`:
  Katětov functions on arbitrary pseudometric spaces.
- `Metric.IsRationalMetric`: predicate asserting that all distances in a pseudometric space lie in
  the image of $\mathbb{Q}$ in $\mathbb{R}$.
- `Metric.IsOnePointMetricExt`, `Metric.IsOnePointMetricExt.isKatetov`,
  `Metric.isOnePointMetricExt_iff_pos_and_isKatetov`: strict (positive) one-point metric extensions
  and their equivalence with positive Katětov functions.
- `Metric.HasFiniteMetricExtension`: Urysohn's finite metric extension property `(U)`, together
  with universe-polymorphic elimination `Metric.HasFiniteMetricExtension.exists_isometry_extend`.
- `Metric.HasFiniteRatMetricExtension`: the finite rational metric extension property, together
  with universe-polymorphic elimination `Metric.HasFiniteRatMetricExtension.exists_isometry_extend`.
- `Metric.hasFiniteMetricExtension_of_onePoint`,
  `Metric.hasFiniteRatMetricExtension_of_onePoint`: reduction of finite metric extensions to
  one-point Katětov extensions on finite subsets.
- `Metric.RationalUrysohn`: the countable rational Urysohn metric space $\mathbb{U}_0$ constructed
  on $\mathbb{N}$ by enumerating all finite rational Katětov extension tasks.
- `Metric.RationalUrysohn.isRationalMetric`, `Metric.RationalUrysohn.exists_onePoint_rat_ext`,
  `Metric.RationalUrysohn.exists_katetov_rat_ext`,
  `Metric.RationalUrysohn.hasFiniteRatMetricExtension`: rationality, one-point Katětov extension,
  and finite rational extension properties of $\mathbb{U}_0$.
- `Metric.exists_isometryEquiv_rationalUrysohn`: back-and-forth uniqueness of the countable
  rational Urysohn space $\mathbb{U}_0$ up to surjective isometry.

## References

- P. Urysohn, *Sur un espace métrique universel*, Bull. Sci. Math. (2) **51** (1927), 43–64,
  74–90.
- M. Katětov, *On universal metric spaces*, in *General Topology and its Relations to Modern
  Analysis and Algebra VI* (Prague, 1986), Heldermann, Berlin, 1988, pp. 323–330.
- A. M. Vershik, *The universal Urysohn space, Gromov metric triples and random metrics on the
  natural numbers*, Russian Math. Surveys **53** (1998), no. 5, 921–928.
  DOI: `10.1070/rm1998v053n05abeh000069`.
- M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, Boston,
  2007. DOI: `10.1007/978-0-8176-4583-0`.
- V. Pestov, *Dynamics of Infinite-dimensional Groups*, AMS, 2006.
  DOI: `10.1090/ulect/040`.
* Judyta Bąk, Joanna Garbulińska-Węgrzyn, Michał Popławski, *Topological size of the set of
  universal and ultrahomogeneous retractions on the Urysohn space*, arXiv:2604.05813 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Metric

section RealKatetov

variable {A : Type*} [PseudoMetricSpace A]

/-- A real-valued function `f : A → ℝ` on a pseudometric space `A` is a *Katětov function* if it
satisfies `|f x - f y| ≤ dist x y` and `dist x y ≤ f x + f y` for all `x, y : A`. -/
@[expose]
def IsKatetov (f : A → ℝ) : Prop :=
  (∀ x y : A, |f x - f y| ≤ dist x y) ∧ (∀ x y : A, dist x y ≤ f x + f y)

/-- Equational unfolding of `Metric.IsKatetov`. -/
theorem isKatetov_def (f : A → ℝ) :
    IsKatetov f ↔ (∀ x y : A, |f x - f y| ≤ dist x y) ∧ (∀ x y : A, dist x y ≤ f x + f y) :=
  Iff.rfl

/-- Characterization of `Metric.IsKatetov`. -/
@[simp, grind =]
theorem isKatetov_iff {f : A → ℝ} :
    IsKatetov f ↔ (∀ x y : A, |f x - f y| ≤ dist x y) ∧ (∀ x y : A, dist x y ≤ f x + f y) :=
  Iff.rfl

namespace IsKatetov

variable {f : A → ℝ}

/-- Every Katětov function takes nonnegative values. -/
theorem nonneg (hf : IsKatetov f) (x : A) : 0 ≤ f x := by
  have h := hf.2 x x
  rw [dist_self] at h
  linarith

/-- Non-expansiveness bound `|f x - f y| ≤ dist x y` for a Katětov function. -/
theorem abs_sub_le (hf : IsKatetov f) (x y : A) : |f x - f y| ≤ dist x y :=
  hf.1 x y

/-- Triangle lower bound `dist x y ≤ f x + f y` for a Katětov function. -/
theorem dist_le_add (hf : IsKatetov f) (x y : A) : dist x y ≤ f x + f y :=
  hf.2 x y

/-- Upper difference bound `f x ≤ f y + dist x y` for a Katětov function. -/
theorem le_add_dist (hf : IsKatetov f) (x y : A) : f x ≤ f y + dist x y := by
  linarith [(abs_sub_le_iff.mp (hf.1 x y)).1]

end IsKatetov

end RealKatetov

section ExtensionDefs

/-- A pseudometric space `X` is **rational** (`Metric.IsRationalMetric X`) if every distance
`dist x y` belongs to the image of `ℚ` in `ℝ`. -/
@[expose]
def IsRationalMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ)

lemma isRationalMetric_def (X : Type*) [PseudoMetricSpace X] :
    IsRationalMetric X = ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ) := rfl

@[simp, grind =]
lemma isRationalMetric_iff {X : Type*} [PseudoMetricSpace X] :
    IsRationalMetric X ↔ ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ) := Iff.rfl

/-- A function `f : A → ℝ` on a metric space `A` defines a **strict one-point metric extension**
(a positive Katětov function corresponding to a new point outside `A`) if `0 < f x` for all
`x : A` and `|f x - f y| ≤ dist x y ≤ f x + f y` for all `x, y : A`. -/
@[expose]
def IsOnePointMetricExt {A : Type*} [MetricSpace A] (f : A → ℝ) : Prop :=
  (∀ x : A, 0 < f x) ∧ ∀ x y : A, |f x - f y| ≤ dist x y ∧ dist x y ≤ f x + f y

lemma isOnePointMetricExt_def {A : Type*} [MetricSpace A] (f : A → ℝ) :
    IsOnePointMetricExt f =
      ((∀ x : A, 0 < f x) ∧ ∀ x y : A, |f x - f y| ≤ dist x y ∧ dist x y ≤ f x + f y) := rfl

@[simp, grind =]
lemma isOnePointMetricExt_iff {A : Type*} [MetricSpace A] {f : A → ℝ} :
    IsOnePointMetricExt f ↔
      (∀ x : A, 0 < f x) ∧ ∀ x y : A, |f x - f y| ≤ dist x y ∧ dist x y ≤ f x + f y := Iff.rfl

/-- Every strict one-point metric extension is a Katětov function. -/
theorem IsOnePointMetricExt.isKatetov {A : Type*} [MetricSpace A] {f : A → ℝ}
    (hf : IsOnePointMetricExt f) : IsKatetov f :=
  ⟨fun x y ↦ (hf.2 x y).1, fun x y ↦ (hf.2 x y).2⟩

/-- A function on a metric space defines a strict one-point metric extension if and only if it is
strictly positive and Katětov. -/
theorem isOnePointMetricExt_iff_pos_and_isKatetov {A : Type*} [MetricSpace A] {f : A → ℝ} :
    IsOnePointMetricExt f ↔ (∀ x : A, 0 < f x) ∧ IsKatetov f :=
  ⟨fun hf ↦ ⟨hf.1, hf.isKatetov⟩, fun ⟨hpos, hk⟩ ↦ ⟨hpos, fun x y ↦ ⟨hk.1 x y, hk.2 x y⟩⟩⟩

/-- A metric space `U` has the **finite metric extension property** (`HasFiniteMetricExtension U`,
Urysohn's property `(U)`) if for every finite metric space `X`, every subset `X₀ : Set X`, and
every isometric embedding `f : X₀ → U`, there exists an isometric embedding `g : X → U` extending
`f` on `X₀`. Quantifying `X` over `Type` avoids an auxiliary universe parameter; see
`HasFiniteMetricExtension.exists_isometry_extend` for finite metric spaces in arbitrary
universes. -/
@[expose]
def HasFiniteMetricExtension (U : Type*) [MetricSpace U] : Prop :=
  ∀ (X : Type) [MetricSpace X] [Finite X] (X₀ : Set X) (f : X₀ → U),
    Isometry f → ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x

lemma hasFiniteMetricExtension_def (U : Type*) [MetricSpace U] :
    HasFiniteMetricExtension U =
      ∀ (X : Type) [MetricSpace X] [Finite X] (X₀ : Set X) (f : X₀ → U),
        Isometry f → ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x := rfl

@[simp, grind =]
lemma hasFiniteMetricExtension_iff {U : Type*} [MetricSpace U] :
    HasFiniteMetricExtension U ↔
      ∀ (X : Type) [MetricSpace X] [Finite X] (X₀ : Set X) (f : X₀ → U),
        Isometry f → ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x := Iff.rfl

/-- A metric space `U₀` has the **finite rational metric extension property**
(`HasFiniteRatMetricExtension U₀`) if for every finite rational metric space `X`, every subset
`X₀ : Set X`, and every isometric embedding `f : X₀ → U₀`, there exists an isometric embedding
`g : X → U₀` extending `f` on `X₀`. See `HasFiniteRatMetricExtension.exists_isometry_extend` for
finite rational metric spaces in arbitrary universes. -/
@[expose]
def HasFiniteRatMetricExtension (U₀ : Type*) [MetricSpace U₀] : Prop :=
  ∀ (X : Type) [MetricSpace X] [Finite X], IsRationalMetric X →
    ∀ (X₀ : Set X) (f : X₀ → U₀), Isometry f → ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x

lemma hasFiniteRatMetricExtension_def (U₀ : Type*) [MetricSpace U₀] :
    HasFiniteRatMetricExtension U₀ =
      ∀ (X : Type) [MetricSpace X] [Finite X], IsRationalMetric X →
        ∀ (X₀ : Set X) (f : X₀ → U₀), Isometry f →
          ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x := rfl

@[simp, grind =]
lemma hasFiniteRatMetricExtension_iff {U₀ : Type*} [MetricSpace U₀] :
    HasFiniteRatMetricExtension U₀ ↔
      ∀ (X : Type) [MetricSpace X] [Finite X], IsRationalMetric X →
        ∀ (X₀ : Set X) (f : X₀ → U₀), Isometry f →
          ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x := Iff.rfl

/-- Small `Type 0` proxy copy of `Fin n` carrying the metric pulled back along `e : Fin n ≃ X`,
avoiding any topology or metric diamonds on `Fin n` itself. -/
private structure FinProxy {X : Type*} (n : ℕ) (e : Fin n ≃ X) : Type where
  idx : Fin n

private instance instFiniteFinProxy {X : Type*} (n : ℕ) (e : Fin n ≃ X) :
    Finite (FinProxy n e) :=
  Finite.of_injective (fun p ↦ p.idx) fun a b h ↦ by cases a; cases b; simp_all

private instance instMetricSpaceFinProxy {X : Type*} [MetricSpace X] (n : ℕ) (e : Fin n ≃ X) :
    MetricSpace (FinProxy n e) :=
  MetricSpace.induced (fun p ↦ e p.idx)
    (fun a b h ↦ by cases a; cases b; simpa using e.injective h) inferInstance

/-- Universe-polymorphic elimination for `HasFiniteMetricExtension`: if `U` satisfies `(U)`, then
every isometric embedding from a subset `X₀` of a finite metric space `X : Type*` in any universe
extends to an isometric embedding `X → U`. -/
theorem HasFiniteMetricExtension.exists_isometry_extend {U : Type*} [MetricSpace U]
    (hU : HasFiniteMetricExtension U) (X : Type*) [MetricSpace X] [Finite X]
    (X₀ : Set X) (f : X₀ → U) (hf : Isometry f) :
    ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let Y := FinProxy (Fintype.card X) e
  let Y₀ : Set Y := {y : Y | e y.idx ∈ X₀}
  let f₀ : Y₀ → U := fun y ↦ f ⟨e y.val.idx, y.property⟩
  have hf₀ : Isometry f₀ := by
    rw [isometry_iff_dist_eq]
    intro a b
    exact hf.dist_eq ⟨e a.val.idx, a.property⟩ ⟨e b.val.idx, b.property⟩
  obtain ⟨g₀, hg₀, hagree⟩ := hU Y Y₀ f₀ hf₀
  refine ⟨fun x ↦ g₀ ⟨e.symm x⟩, ?_, fun x ↦ ?_⟩
  · rw [isometry_iff_dist_eq]
    intro a b
    have hd := hg₀.dist_eq ⟨e.symm a⟩ ⟨e.symm b⟩
    change dist (g₀ ⟨e.symm a⟩) (g₀ ⟨e.symm b⟩) = dist (e (e.symm a)) (e (e.symm b)) at hd
    simpa [e.apply_symm_apply] using hd
  · have hx : e (e.symm x.val) ∈ X₀ := by simp [e.apply_symm_apply]
    have ha := hagree ⟨⟨e.symm x.val⟩, hx⟩
    dsimp only [f₀] at ha ⊢
    rw [ha]
    congr 1
    exact Subtype.ext (e.apply_symm_apply x.val)

/-- Universe-polymorphic elimination for `HasFiniteRatMetricExtension`: if `U₀` satisfies the
finite rational metric extension property, then every isometric embedding from a subset `X₀` of a
finite rational metric space `X : Type*` in any universe extends to an isometric embedding
`X → U₀`. -/
theorem HasFiniteRatMetricExtension.exists_isometry_extend {U₀ : Type*} [MetricSpace U₀]
    (hU₀ : HasFiniteRatMetricExtension U₀) (X : Type*) [MetricSpace X] [Finite X]
    (hXrat : IsRationalMetric X) (X₀ : Set X) (f : X₀ → U₀) (hf : Isometry f) :
    ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let Y := FinProxy (Fintype.card X) e
  have hYrat : IsRationalMetric Y := fun a b ↦ hXrat (e a.idx) (e b.idx)
  let Y₀ : Set Y := {y : Y | e y.idx ∈ X₀}
  let f₀ : Y₀ → U₀ := fun y ↦ f ⟨e y.val.idx, y.property⟩
  have hf₀ : Isometry f₀ := by
    rw [isometry_iff_dist_eq]
    intro a b
    exact hf.dist_eq ⟨e a.val.idx, a.property⟩ ⟨e b.val.idx, b.property⟩
  obtain ⟨g₀, hg₀, hagree⟩ := hU₀ Y hYrat Y₀ f₀ hf₀
  refine ⟨fun x ↦ g₀ ⟨e.symm x⟩, ?_, fun x ↦ ?_⟩
  · rw [isometry_iff_dist_eq]
    intro a b
    have hd := hg₀.dist_eq ⟨e.symm a⟩ ⟨e.symm b⟩
    change dist (g₀ ⟨e.symm a⟩) (g₀ ⟨e.symm b⟩) = dist (e (e.symm a)) (e (e.symm b)) at hd
    simpa [e.apply_symm_apply] using hd
  · have hx : e (e.symm x.val) ∈ X₀ := by simp [e.apply_symm_apply]
    have ha := hagree ⟨⟨e.symm x.val⟩, hx⟩
    dsimp only [f₀] at ha ⊢
    rw [ha]
    congr 1
    exact Subtype.ext (e.apply_symm_apply x.val)

/-- The one-point metric extension property on finite subsets implies the full finite metric
extension property by induction on the number of points outside the initial subset. -/
theorem hasFiniteMetricExtension_of_onePoint {U : Type*} [MetricSpace U] [Nonempty U]
    (h1 : ∀ (A : Finset U) (f : A → ℝ), IsOnePointMetricExt f →
      ∃ z : U, ∀ a : A, dist z a = f a) :
    HasFiniteMetricExtension U := by
  classical
  intro X _ _ X₀ f hf
  have : Fintype X := Fintype.ofFinite X
  suffices h : ∀ (S : Finset X) (g : S → U), Isometry g →
      ∃ h' : X → U, Isometry h' ∧ ∀ x : S, h' x = g x by
    let S : Finset X := X₀.toFinset
    let e : S ≃ X₀ :=
      { toFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mp x.property⟩
        invFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mpr x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hg : Isometry (f ∘ e) := by
      rw [isometry_iff_dist_eq]
      intro a b
      exact hf.dist_eq (e a) (e b)
    obtain ⟨h', hh', hagree⟩ := h S (f ∘ e) hg
    exact ⟨h', hh', fun x ↦ hagree (e.symm x)⟩
  intro S
  induction hn : (Finset.univ \ S).card generalizing S with
  | zero =>
    intro g hg
    have hS : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hn
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    refine ⟨fun x ↦ g ⟨x, hS ▸ Finset.mem_univ x⟩, ?_, fun _ ↦ rfl⟩
    rw [isometry_iff_dist_eq]
    intro a b
    exact hg.dist_eq ⟨a, _⟩ ⟨b, _⟩
  | succ k ih =>
    intro g hg
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    let A : Finset U := S.attach.image g
    have h_exists_z : ∃ z : U, ∀ x : S, dist z (g x) = dist b x.val := by
      by_cases hS0 : S = ∅
      · obtain ⟨u₀⟩ := ‹Nonempty U›
        exact ⟨u₀, fun x ↦ absurd (hS0 ▸ x.property) (Finset.notMem_empty x.val)⟩
      · have hg_inj : Function.Injective g := hg.injective
        let invG : A → S := fun a ↦ (Finset.mem_image.mp a.property).choose
        have hinvG : ∀ a : A, g (invG a) = a.val := fun a ↦
          (Finset.mem_image.mp a.property).choose_spec.2
        have hinvG_g : ∀ x : S,
            invG ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩ = x :=
          fun x ↦ hg_inj (hinvG _)
        let φ : A → ℝ := fun a ↦ dist b (invG a).val
        have hφ : IsOnePointMetricExt φ := by
          refine ⟨fun a ↦ dist_pos.mpr fun hEq ↦ hbS (hEq ▸ (invG a).property), fun a₁ a₂ ↦ ?_⟩
          have hd : dist a₁ a₂ = dist (invG a₁).val (invG a₂).val := by
            change dist (a₁ : U) (a₂ : U) = _
            calc dist (a₁ : U) (a₂ : U) = dist (g (invG a₁)) (g (invG a₂)) := by
                  rw [hinvG, hinvG]
              _ = dist (invG a₁) (invG a₂) := hg.dist_eq _ _
              _ = dist (invG a₁).val (invG a₂).val := rfl
          constructor
          · rw [hd]
            dsimp only [φ]
            rw [dist_comm b (invG a₁).val, dist_comm b (invG a₂).val]
            exact abs_dist_sub_le (invG a₁).val (invG a₂).val b
          · rw [hd]
            dsimp only [φ]
            rw [dist_comm b (invG a₁).val]
            exact dist_triangle (invG a₁).val b (invG a₂).val
        obtain ⟨z, hz⟩ := h1 A φ hφ
        refine ⟨z, fun x ↦ ?_⟩
        let a : A := ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
        have hza := hz a
        simpa [a, φ, hinvG_g] using hza
    obtain ⟨z, hz⟩ := h_exists_z
    let S' : Finset X := insert b S
    let g' : S' → U := fun x ↦ if hx : x.val ∈ S then g ⟨x.val, hx⟩ else z
    have hg' : Isometry g' := by
      rw [isometry_iff_dist_eq]
      intro x y
      by_cases hx : x.val ∈ S <;> by_cases hy : y.val ∈ S
      · simp only [g', hx, hy, ↓reduceDIte]
        exact hg.dist_eq ⟨x.val, hx⟩ ⟨y.val, hy⟩
      · have hyb : y.val = b := (Finset.mem_insert.mp y.property).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte]
        change dist (g ⟨x.val, hx⟩) z = dist x.val y.val
        rw [dist_comm (g ⟨x.val, hx⟩) z, hz ⟨x.val, hx⟩, hyb, dist_comm b x.val]
      · have hxb : x.val = b := (Finset.mem_insert.mp x.property).resolve_right hx
        simp only [g', hx, hy, ↓reduceDIte]
        change dist z (g ⟨y.val, hy⟩) = dist x.val y.val
        rw [hz ⟨y.val, hy⟩, hxb]
      · have hxb : x.val = b := (Finset.mem_insert.mp x.property).resolve_right hx
        have hyb : y.val = b := (Finset.mem_insert.mp y.property).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte, dist_self]
        have hEq : x = y := Subtype.ext (hxb.trans hyb.symm)
        rw [hEq, dist_self]
    have hcard : (Finset.univ \ S').card = k := by
      have hsub : Finset.univ \ S' = (Finset.univ \ S).erase b := by
        ext x
        simp [S', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      rw [hsub, Finset.card_erase_of_mem hb, hn, Nat.add_sub_cancel]
    obtain ⟨h', hh', hagree'⟩ := ih S' hcard g' hg'
    refine ⟨h', hh', fun x ↦ ?_⟩
    have hx' : x.val ∈ S' := Finset.mem_insert_of_mem x.property
    have h1' := hagree' ⟨x.val, hx'⟩
    simpa [g', x.property] using h1'

/-- The one-point rational metric extension property on finite subsets implies the full finite
rational metric extension property by induction on the number of added points. -/
theorem hasFiniteRatMetricExtension_of_onePoint {U₀ : Type*} [MetricSpace U₀] [Nonempty U₀]
    (h1 : ∀ (A : Finset U₀) (f : A → ℚ),
      IsOnePointMetricExt (fun a : A ↦ (f a : ℝ)) → ∃ z : U₀, ∀ a : A, dist z a = (f a : ℝ)) :
    HasFiniteRatMetricExtension U₀ := by
  classical
  intro X _ _ hXrat X₀ f hf
  have : Fintype X := Fintype.ofFinite X
  suffices h : ∀ (S : Finset X) (g : S → U₀), Isometry g →
      ∃ h' : X → U₀, Isometry h' ∧ ∀ x : S, h' x = g x by
    let S : Finset X := X₀.toFinset
    let e : S ≃ X₀ :=
      { toFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mp x.property⟩
        invFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mpr x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hg : Isometry (f ∘ e) := by
      rw [isometry_iff_dist_eq]
      intro a b
      exact hf.dist_eq (e a) (e b)
    obtain ⟨h', hh', hagree⟩ := h S (f ∘ e) hg
    exact ⟨h', hh', fun x ↦ hagree (e.symm x)⟩
  intro S
  induction hn : (Finset.univ \ S).card generalizing S with
  | zero =>
    intro g hg
    have hS : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hn
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    refine ⟨fun x ↦ g ⟨x, hS ▸ Finset.mem_univ x⟩, ?_, fun _ ↦ rfl⟩
    rw [isometry_iff_dist_eq]
    intro a b
    exact hg.dist_eq ⟨a, _⟩ ⟨b, _⟩
  | succ k ih =>
    intro g hg
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    let A : Finset U₀ := S.attach.image g
    have h_exists_z : ∃ z : U₀, ∀ x : S, dist z (g x) = dist b x.val := by
      by_cases hS0 : S = ∅
      · obtain ⟨u₀⟩ := ‹Nonempty U₀›
        exact ⟨u₀, fun x ↦ absurd (hS0 ▸ x.property) (Finset.notMem_empty x.val)⟩
      · have hg_inj : Function.Injective g := hg.injective
        let invG : A → S := fun a ↦ (Finset.mem_image.mp a.property).choose
        have hinvG : ∀ a : A, g (invG a) = a.val := fun a ↦
          (Finset.mem_image.mp a.property).choose_spec.2
        have hinvG_g : ∀ x : S,
            invG ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩ = x :=
          fun x ↦ hg_inj (hinvG _)
        let φq : A → ℚ := fun a ↦ (hXrat b (invG a).val).choose
        have hφq : ∀ a : A, (φq a : ℝ) = dist b (invG a).val := fun a ↦
          (hXrat b (invG a).val).choose_spec.symm
        have hφ : IsOnePointMetricExt (fun a : A ↦ (φq a : ℝ)) := by
          refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_⟩
          · dsimp only
            rw [hφq]
            exact dist_pos.mpr fun hEq ↦ hbS (hEq ▸ (invG a).property)
          · dsimp only
            rw [hφq, hφq]
            have hd : dist a₁ a₂ = dist (invG a₁).val (invG a₂).val := by
              change dist (a₁ : U₀) (a₂ : U₀) = _
              calc dist (a₁ : U₀) (a₂ : U₀) = dist (g (invG a₁)) (g (invG a₂)) := by
                    rw [hinvG, hinvG]
                _ = dist (invG a₁) (invG a₂) := hg.dist_eq _ _
                _ = dist (invG a₁).val (invG a₂).val := rfl
            rw [hd]
            exact ⟨by rw [dist_comm b (invG a₁).val, dist_comm b (invG a₂).val]
                      exact abs_dist_sub_le (invG a₁).val (invG a₂).val b,
              by rw [dist_comm b (invG a₁).val]; exact dist_triangle (invG a₁).val b (invG a₂).val⟩
        obtain ⟨z, hz⟩ := h1 A φq hφ
        refine ⟨z, fun x ↦ ?_⟩
        let a : A := ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
        have hza := hz a
        rw [hφq a, hinvG_g x] at hza
        exact hza
    obtain ⟨z, hz⟩ := h_exists_z
    let S' : Finset X := insert b S
    let g' : S' → U₀ := fun x ↦ if hx : x.val ∈ S then g ⟨x.val, hx⟩ else z
    have hg' : Isometry g' := by
      rw [isometry_iff_dist_eq]
      intro x y
      by_cases hx : x.val ∈ S <;> by_cases hy : y.val ∈ S
      · simp only [g', hx, hy, ↓reduceDIte]
        exact hg.dist_eq ⟨x.val, hx⟩ ⟨y.val, hy⟩
      · have hyb : y.val = b := (Finset.mem_insert.mp y.property).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte]
        change dist (g ⟨x.val, hx⟩) z = dist x.val y.val
        rw [dist_comm (g ⟨x.val, hx⟩) z, hz ⟨x.val, hx⟩, hyb, dist_comm b x.val]
      · have hxb : x.val = b := (Finset.mem_insert.mp x.property).resolve_right hx
        simp only [g', hx, hy, ↓reduceDIte]
        change dist z (g ⟨y.val, hy⟩) = dist x.val y.val
        rw [hz ⟨y.val, hy⟩, hxb]
      · have hxb : x.val = b := (Finset.mem_insert.mp x.property).resolve_right hx
        have hyb : y.val = b := (Finset.mem_insert.mp y.property).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte, dist_self]
        have hEq : x = y := Subtype.ext (hxb.trans hyb.symm)
        rw [hEq, dist_self]
    have hcard : (Finset.univ \ S').card = k := by
      have hsub : Finset.univ \ S' = (Finset.univ \ S).erase b := by
        ext x
        simp [S', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      rw [hsub, Finset.card_erase_of_mem hb, hn, Nat.add_sub_cancel]
    obtain ⟨h', hh', hagree'⟩ := ih S' hcard g' hg'
    refine ⟨h', hh', fun x ↦ ?_⟩
    have hx' : x.val ∈ S' := Finset.mem_insert_of_mem x.property
    have h1' := hagree' ⟨x.val, hx'⟩
    simpa [g', x.property] using h1'

end ExtensionDefs

/-! ### Explicit Construction of the Rational Urysohn Space $\mathbb{U}_0$ -/

section RationalUrysohnConstruction

/-- A finite partial rational distance prescription on `{0, ..., n - 1}` is a list of pairs `(i, q)`
with `i : ℕ` and `q : ℚ`. Enumerating all such finite lists along `Nat.unpair` ensures that every
finite list appears at arbitrarily large stages `m`. -/
private abbrev RatTask := List (ℕ × ℚ)

private lemma countable_rat : Countable ℚ :=
  Function.Injective.countable (f := fun q : ℚ ↦ (q.num, q.den)) fun _ _ h ↦
    Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

private lemma countable_ratTask : Countable RatTask := by
  have : Countable ℚ := countable_rat
  infer_instance

private noncomputable def enumRatTask : ℕ → RatTask :=
  (@exists_surjective_nat RatTask ⟨[]⟩ countable_ratTask).choose

private lemma enumRatTask_surjective : Function.Surjective enumRatTask :=
  (@exists_surjective_nat RatTask ⟨[]⟩ countable_ratTask).choose_spec

private noncomputable def taskAt (m : ℕ) : RatTask :=
  enumRatTask (Nat.unpair m).1

private lemma exists_taskAt_gt (t : RatTask) (N : ℕ) :
    ∃ m > N, taskAt m = t := by
  obtain ⟨a, ha⟩ := enumRatTask_surjective t
  let m := Nat.pair a (N + 1)
  refine ⟨m, ?_, ?_⟩
  · have h2 : N + 1 ≤ m := Nat.right_le_pair a (N + 1)
    omega
  · simp [taskAt, m, Nat.unpair_pair, ha]

/-- Validity of a task `t : RatTask` relative to a rational metric `d : Fin n → Fin n → ℚ`:
every `(i, q) ∈ t` has `i < n` and `q > 0`, and for all `(i, q₁), (j, q₂) ∈ t`,
`|q₁ - q₂| ≤ d i j ≤ q₁ + q₂`. -/
private def IsValidTask {n : ℕ} (d : Fin n → Fin n → ℚ) (t : RatTask) : Prop :=
  (∀ p ∈ t, ∃ _ : p.1 < n, 0 < p.2) ∧
  (∀ p₁ ∈ t, ∀ p₂ ∈ t, ∀ (h₁ : p₁.1 < n) (h₂ : p₂.1 < n),
    |p₁.2 - p₂.2| ≤ d ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ ∧ d ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ ≤ p₁.2 + p₂.2)

/-- A finite rational metric on `Fin n` stored as a symmetric zero-diagonal function satisfying the
triangle inequality. -/
private structure FinRatMetric (n : ℕ) where
  d : Fin n → Fin n → ℚ
  nonneg : ∀ i j, 0 ≤ d i j
  eq_zero : ∀ i j, d i j = 0 ↔ i = j
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k

private lemma foldr_min_le_of_mem {α : Type*} [LinearOrder α] {l : List α} {a₀ x : α}
    (hx : x ∈ l) : l.foldr min a₀ ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

private lemma le_foldr_min_iff {α : Type*} [LinearOrder α] {l : List α} {a₀ c : α} :
    c ≤ l.foldr min a₀ ↔ c ≤ a₀ ∧ ∀ x ∈ l, c ≤ x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma foldr_min_mem_of_ne_nil {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ []) :
    l.foldr min (l.head hl) ∈ l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons y ys =>
    have hmem : ∀ (zs : List α) (a : α), a ∈ y :: ys → (∀ z ∈ zs, z ∈ y :: ys) →
        zs.foldr min a ∈ y :: ys := by
      intro zs
      induction zs with
      | nil => intro a ha _; exact ha
      | cons z zs ih =>
        intro a ha hzs
        simp only [List.foldr_cons]
        rcases min_choice z (zs.foldr min a) with h | h <;> rw [h]
        · exact hzs z (List.mem_cons_self ..)
        · exact ih a ha (fun w hw ↦ hzs w (List.mem_cons_of_mem z hw))
    exact hmem (y :: ys) y (List.mem_cons_self ..) (fun _ h ↦ h)

/-- One-point rational Katětov extension adding vertex `n` to a `FinRatMetric n` via `t`. -/
private noncomputable def extendOnePoint {n : ℕ} (M : FinRatMetric n) (t : RatTask) :
    FinRatMetric (n + 1) := by
  classical
  let f : Fin n → ℚ := fun j ↦
    if hvalid : IsValidTask M.d t ∧ t ≠ [] then
      let vals : List ℚ := t.attach.map fun p ↦
        p.val.2 + M.d ⟨p.val.1, (hvalid.1.1 p.val p.property).1⟩ j
      vals.foldr min (vals.head (by simp [vals, hvalid.2]))
    else if hn : 0 < n then
      1 + Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun a ↦
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b
    else 1
  have hf_pos : ∀ j : Fin n, 0 < f j := by
    intro j
    dsimp only [f]
    split_ifs with hvalid hn
    · set vals : List ℚ := t.attach.map fun p ↦
        p.val.2 + M.d ⟨p.val.1, (hvalid.1.1 p.val p.property).1⟩ j
      have hne : vals ≠ [] := by simp [vals, hvalid.2]
      have hmem := foldr_min_mem_of_ne_nil hne
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨p, hp⟩, _, heq⟩
      have hpos : 0 < p.2 := (hvalid.1.1 p hp).2
      have hnn : 0 ≤ M.d ⟨p.1, (hvalid.1.1 p hp).1⟩ j := M.nonneg _ _
      change 0 < vals.foldr min (vals.head hne)
      rw [← heq]
      linarith
    · have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b) := by
        have h0 := Finset.le_sup' (f := fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b)
          (Finset.mem_univ ⟨0, hn⟩)
        have h1 := Finset.le_sup' (f := fun b ↦ M.d ⟨0, hn⟩ b) (Finset.mem_univ ⟨0, hn⟩)
        exact le_trans (M.nonneg _ _) (le_trans h1 h0)
      linarith
    · norm_num
  have hf_tri1 : ∀ i j : Fin n, f i ≤ f j + M.d j i := by
    intro i j
    dsimp only [f]
    split_ifs with hvalid hn
    · set valsj : List ℚ := t.attach.map fun p ↦
        p.val.2 + M.d ⟨p.val.1, (hvalid.1.1 p.val p.property).1⟩ j
      set valsi : List ℚ := t.attach.map fun p ↦
        p.val.2 + M.d ⟨p.val.1, (hvalid.1.1 p.val p.property).1⟩ i
      have hnej : valsj ≠ [] := by simp [valsj, hvalid.2]
      have hnei : valsi ≠ [] := by simp [valsi, hvalid.2]
      have hmem := foldr_min_mem_of_ne_nil hnej
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨p, hp⟩, _, heq⟩
      have hi_mem : p.2 + M.d ⟨p.1, (hvalid.1.1 p hp).1⟩ i ∈ valsi :=
        List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
      have hle := foldr_min_le_of_mem (a₀ := valsi.head hnei) hi_mem
      have htr := M.triangle ⟨p.1, (hvalid.1.1 p hp).1⟩ j i
      change valsi.foldr min (valsi.head hnei) ≤ valsj.foldr min (valsj.head hnej) + M.d j i
      rw [← heq]
      linarith
    · linarith [M.nonneg j i]
    · linarith [M.nonneg j i]
  have hf_tri2 : ∀ i j : Fin n, M.d i j ≤ f i + f j := by
    intro i j
    dsimp only [f]
    split_ifs with hvalid hn
    · set valsi : List ℚ := t.attach.map fun p ↦
        p.val.2 + M.d ⟨p.val.1, (hvalid.1.1 p.val p.property).1⟩ i
      set valsj : List ℚ := t.attach.map fun p ↦
        p.val.2 + M.d ⟨p.val.1, (hvalid.1.1 p.val p.property).1⟩ j
      have hnei : valsi ≠ [] := by simp [valsi, hvalid.2]
      have hnej : valsj ≠ [] := by simp [valsj, hvalid.2]
      rcases List.mem_map.mp (foldr_min_mem_of_ne_nil hnei) with ⟨⟨p₁, hp₁⟩, _, heq₁⟩
      rcases List.mem_map.mp (foldr_min_mem_of_ne_nil hnej) with ⟨⟨p₂, hp₂⟩, _, heq₂⟩
      have h12 := (hvalid.1.2 p₁ hp₁ p₂ hp₂ (hvalid.1.1 p₁ hp₁).1 (hvalid.1.1 p₂ hp₂).1).2
      have ht1 := M.triangle i ⟨p₁.1, (hvalid.1.1 p₁ hp₁).1⟩ j
      have ht2 := M.triangle ⟨p₁.1, (hvalid.1.1 p₁ hp₁).1⟩ ⟨p₂.1, (hvalid.1.1 p₂ hp₂).1⟩ j
      have hsym := M.symm i ⟨p₁.1, (hvalid.1.1 p₁ hp₁).1⟩
      change M.d i j ≤ valsi.foldr min (valsi.head hnei) + valsj.foldr min (valsj.head hnej)
      rw [← heq₁, ← heq₂]
      linarith
    · have hle : M.d i j ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b) := by
        have h0 := Finset.le_sup' (f := fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b) (Finset.mem_univ i)
        have h1 := Finset.le_sup' (f := fun b ↦ M.d i b) (Finset.mem_univ j)
        exact le_trans h1 h0
      have hnn := M.nonneg i j
      linarith
    · exact absurd i.isLt (by omega)
  refine
    { d := fun i j ↦
        if hi : i.val < n then
          if hj : j.val < n then M.d ⟨i.val, hi⟩ ⟨j.val, hj⟩ else f ⟨i.val, hi⟩
        else
          if hj : j.val < n then f ⟨j.val, hj⟩ else 0
      nonneg := ?_
      eq_zero := ?_
      symm := ?_
      triangle := ?_ }
  · intro i j
    split_ifs with hi hj hj
    · exact M.nonneg _ _
    · exact (hf_pos _).le
    · exact (hf_pos _).le
    · exact le_rfl
  · intro i j
    split_ifs with hi hj hj
    · rw [M.eq_zero]
      exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
        fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    · constructor
      · intro h; linarith [hf_pos ⟨i.val, hi⟩]
      · intro h; exact (hj (h ▸ hi)).elim
    · constructor
      · intro h; linarith [hf_pos ⟨j.val, hj⟩]
      · intro h; exact (hi (h.symm ▸ hj)).elim
    · simp only [true_iff]
      exact Fin.ext (by omega)
  · intro i j
    split_ifs with hi hj hj <;> try rfl
    exact M.symm _ _
  · intro i j k
    split_ifs with hi hk hj hj hk hj hj
    · exact M.triangle _ _ _
    · exact hf_tri2 _ _
    · have h1 := hf_tri1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      rw [M.symm] at h1
      linarith
    · linarith
    · exact hf_tri1 _ _
    · linarith
    · linarith [hf_pos ⟨j.val, hj⟩]
    · linarith

private lemma extendOnePoint_old {n : ℕ} (M : FinRatMetric n) (t : RatTask)
    (i j : Fin n) :
    (extendOnePoint M t).d i.castSucc j.castSucc = M.d i j := by
  simp [extendOnePoint, i.isLt, j.isLt]

private lemma extendOnePoint_new_of_valid {n : ℕ} (M : FinRatMetric n) (t : RatTask)
    (hvalid : IsValidTask M.d t) (p : ℕ × ℚ) (hp : p ∈ t) :
    (extendOnePoint M t).d (Fin.last n) ⟨p.1, Nat.lt_succ_of_lt (hvalid.1 p hp).1⟩ = p.2 := by
  classical
  have hne : t ≠ [] := List.ne_nil_of_mem hp
  have hpi : p.1 < n := (hvalid.1 p hp).1
  have hv : IsValidTask M.d t ∧ t ≠ [] := ⟨hvalid, hne⟩
  have hlast : ¬ (Fin.last n : Fin (n + 1)).val < n := by simp
  dsimp only [extendOnePoint]
  rw [dite_eq_right_of_eq_false (eq_false hlast), dite_eq_left_of_eq_true (eq_true hpi),
    dite_eq_left_of_eq_true (eq_true hv)]
  set vals : List ℚ := t.attach.map fun q ↦
    q.val.2 + M.d ⟨q.val.1, (hvalid.1 q.val q.property).1⟩ ⟨p.1, hpi⟩
  have hvals_ne : vals ≠ [] := by simp [vals, hne]
  apply le_antisymm
  · have hmem : p.2 + M.d ⟨p.1, hpi⟩ ⟨p.1, hpi⟩ ∈ vals :=
      List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
    have hle := foldr_min_le_of_mem (a₀ := vals.head hvals_ne) hmem
    have hzero : M.d ⟨p.1, hpi⟩ ⟨p.1, hpi⟩ = 0 := (M.eq_zero _ _).mpr rfl
    linarith
  · rw [le_foldr_min_iff]
    have hall : ∀ x ∈ vals, p.2 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨⟨q, hq⟩, _, rfl⟩
      have habs := (hvalid.2 p hp q hq hpi (hvalid.1 q hq).1).1
      rw [abs_le, M.symm] at habs
      linarith
    exact ⟨hall _ (List.head_mem hvals_ne), hall⟩

private noncomputable def urysohnStage : (n : ℕ) → FinRatMetric n
  | 0 =>
    { d := fun i _ ↦ Fin.elim0 i
      nonneg := fun i _ ↦ Fin.elim0 i
      eq_zero := fun i _ ↦ Fin.elim0 i
      symm := fun i _ ↦ Fin.elim0 i
      triangle := fun i _ _ ↦ Fin.elim0 i }
  | n + 1 => extendOnePoint (urysohnStage n) (taskAt n)

private lemma urysohnStage_eq_of_le {m n : ℕ} (hmn : m ≤ n) (i j : Fin m) :
    (urysohnStage n).d ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ⟨j.val,
      Nat.lt_of_lt_of_le j.isLt hmn⟩ =
      (urysohnStage m).d i j := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep := extendOnePoint_old (urysohnStage k) (taskAt k)
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩
    exact hstep.trans ih

private noncomputable def urysohnRatDist (i j : ℕ) : ℚ :=
  let N := max i j + 1
  (urysohnStage N).d ⟨i, by omega⟩ ⟨j, by omega⟩

private lemma urysohnRatDist_eq_stage {N i j : ℕ} (hi : i < N) (hj : j < N) :
    urysohnRatDist i j = (urysohnStage N).d ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hle : max i j + 1 ≤ N := by omega
  exact (urysohnStage_eq_of_le hle ⟨i, by omega⟩ ⟨j, by omega⟩).symm

/-- The countable **rational Urysohn space** $\mathbb{U}_0$, constructed on `ℕ` with an explicit
rational metric obtained by iterating all finite rational Katětov one-point extensions. -/
structure RationalUrysohn : Type where
  /-- Underlying natural-number index of a point in the rational Urysohn space. -/
  idx : ℕ
  deriving DecidableEq

namespace RationalUrysohn

/-- Extensionality for points of `RationalUrysohn`. -/
@[ext]
lemma ext {x y : RationalUrysohn} (h : x.idx = y.idx) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Canonical bijection between `RationalUrysohn` and `ℕ`. -/
@[expose]
def equivNat : RationalUrysohn ≃ ℕ where
  toFun x := x.idx
  invFun n := ⟨n⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivNat_apply (x : RationalUrysohn) : equivNat x = x.idx := rfl

@[simp, grind =]
lemma equivNat_symm_apply (n : ℕ) : equivNat.symm n = ⟨n⟩ := rfl

/-- `RationalUrysohn` is countable. -/
instance instCountable : Countable RationalUrysohn :=
  Function.Injective.countable equivNat.injective

/-- `RationalUrysohn` is nonempty, witnessed by index `0`. -/
instance instNonempty : Nonempty RationalUrysohn := ⟨⟨0⟩⟩

/-- `RationalUrysohn` is infinite. -/
instance instInfinite : Infinite RationalUrysohn :=
  Infinite.of_surjective equivNat equivNat.surjective

/-- Explicit rational distance between two points of `RationalUrysohn`. -/
noncomputable def ratDist (x y : RationalUrysohn) : ℚ :=
  urysohnRatDist x.idx y.idx

private lemma ratDist_eq (x y : RationalUrysohn) : ratDist x y = urysohnRatDist x.idx y.idx := rfl

/-- Metric space structure on `RationalUrysohn` induced by `ratDist`. -/
noncomputable instance instMetricSpace : MetricSpace RationalUrysohn where
  dist x y := (ratDist x y : ℝ)
  dist_self x := by
    rw [ratDist_eq, urysohnRatDist_eq_stage (N := x.idx + 1) (by omega) (by omega),
      ((urysohnStage (x.idx + 1)).eq_zero _ _).mpr rfl]
    simp
  dist_comm x y := by
    congr 1
    rw [ratDist_eq, ratDist_eq,
      urysohnRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega),
      urysohnRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega)]
    exact (urysohnStage _).symm _ _
  dist_triangle x y z := by
    rw [ratDist_eq, ratDist_eq, ratDist_eq]
    exact_mod_cast (by
      let N := max (max x.idx y.idx) z.idx + 1
      rw [urysohnRatDist_eq_stage (N := N) (by omega) (by omega),
        urysohnRatDist_eq_stage (N := N) (by omega) (by omega),
        urysohnRatDist_eq_stage (N := N) (by omega) (by omega)]
      exact (urysohnStage N).triangle _ _ _)
  eq_of_dist_eq_zero {x y} h := by
    rw [ratDist_eq] at h
    have hq : urysohnRatDist x.idx y.idx = 0 := by exact_mod_cast h
    rw [urysohnRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega),
      (urysohnStage _).eq_zero] at hq
    exact ext (congrArg Fin.val hq)

/-- Real distance in `RationalUrysohn` equals the coerced rational distance `ratDist`. -/
lemma dist_eq_ratDist (x y : RationalUrysohn) : dist x y = (ratDist x y : ℝ) := rfl

/-- Rational distance from a point of `RationalUrysohn` to itself is zero. -/
theorem ratDist_self (x : RationalUrysohn) : ratDist x x = 0 := by
  exact_mod_cast (show (ratDist x x : ℝ) = 0 from dist_self x)

/-- Symmetry of `ratDist` on `RationalUrysohn`. -/
theorem ratDist_comm (x y : RationalUrysohn) : ratDist x y = ratDist y x := by
  exact_mod_cast (show (ratDist x y : ℝ) = (ratDist y x : ℝ) from dist_comm x y)

/-- Triangle inequality for `ratDist` on `RationalUrysohn`. -/
theorem ratDist_triangle (x y z : RationalUrysohn) :
    ratDist x z ≤ ratDist x y + ratDist y z := by
  exact_mod_cast (show (ratDist x z : ℝ) ≤ (ratDist x y : ℝ) + (ratDist y z : ℝ) from
    dist_triangle x y z)

/-- Vanishing `ratDist` implies equality in `RationalUrysohn`. -/
theorem eq_of_ratDist_eq_zero {x y : RationalUrysohn} (h : ratDist x y = 0) : x = y :=
  eq_of_dist_eq_zero (by rw [dist_eq_ratDist, h, Rat.cast_zero])

/-- Nonnegativity of `ratDist` on `RationalUrysohn`. -/
theorem ratDist_nonneg (x y : RationalUrysohn) : 0 ≤ ratDist x y := by
  exact_mod_cast (show (0 : ℝ) ≤ (ratDist x y : ℝ) from dist_nonneg (x := x) (y := y))

/-- All distances in `RationalUrysohn` are rational. -/
theorem isRationalMetric : IsRationalMetric RationalUrysohn :=
  fun x y ↦ ⟨ratDist x y, rfl⟩

/-- `RationalUrysohn` satisfies the one-point rational Katětov extension property. -/
theorem exists_onePoint_rat_ext (A : Finset RationalUrysohn) (f : A → ℚ)
    (hf : IsOnePointMetricExt (fun a : A ↦ (f a : ℝ))) :
    ∃ z : RationalUrysohn, ∀ a : A, dist z a = (f a : ℝ) := by
  classical
  let t : RatTask := A.attach.toList.map fun a ↦ (a.val.idx, f a)
  let N : ℕ := A.sup (fun x : RationalUrysohn ↦ x.idx) + 1
  obtain ⟨m, hmN, hmt⟩ := exists_taskAt_gt t N
  have hvalid : IsValidTask (urysohnStage m).d t := by
    constructor
    · intro p hp
      rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
      have haN : a.val.idx < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : RationalUrysohn ↦ x.idx) a.property)
      refine ⟨lt_trans haN hmN, ?_⟩
      have hpos : (0 : ℝ) < (f a : ℝ) := hf.1 a
      exact_mod_cast hpos
    · intro p₁ hp₁ p₂ hp₂ h₁ h₂
      rcases List.mem_map.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨a₂, _, rfl⟩
      have hd : ((urysohnStage m).d ⟨a₁.val.idx, h₁⟩ ⟨a₂.val.idx, h₂⟩ : ℝ) = dist a₁ a₂ := by
        change _ = dist a₁.val a₂.val
        rw [dist_eq_ratDist, ratDist_eq, urysohnRatDist_eq_stage h₁ h₂]
      have h12 := hf.2 a₁ a₂
      constructor
      · exact_mod_cast (show |(f a₁ : ℝ) - (f a₂ : ℝ)| ≤
            ((urysohnStage m).d ⟨a₁.val.idx, h₁⟩ ⟨a₂.val.idx, h₂⟩ : ℝ) by rw [hd]; exact h12.1)
      · exact_mod_cast (show ((urysohnStage m).d ⟨a₁.val.idx, h₁⟩ ⟨a₂.val.idx, h₂⟩ : ℝ) ≤
            (f a₁ : ℝ) + (f a₂ : ℝ) by rw [hd]; exact h12.2)
  refine ⟨⟨m⟩, fun a ↦ ?_⟩
  have hpa : (a.val.idx, f a) ∈ t :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
  have haN : a.val.idx < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun x : RationalUrysohn ↦ x.idx) a.property)
  have ham : a.val.idx < m := lt_trans haN hmN
  rw [dist_eq_ratDist, ratDist_eq,
    urysohnRatDist_eq_stage (N := m + 1) (Nat.lt_succ_self m) (Nat.lt_succ_of_lt ham)]
  change ((extendOnePoint (urysohnStage m) (taskAt m)).d (Fin.last m)
    ⟨a.val.idx, Nat.lt_succ_of_lt ham⟩ : ℝ) = (f a : ℝ)
  rw [hmt]
  exact_mod_cast extendOnePoint_new_of_valid (urysohnStage m) t hvalid (a.val.idx, f a) hpa

/-- Non-strict rational one-point Katětov extension property in `RationalUrysohn`: every rational
function `g : RationalUrysohn → ℚ` satisfying the Katětov inequalities on a finite subset `S`
(possibly vanishing at some point of `S`) is realized as exact rational distances
`ratDist u s = g s` for all `s ∈ S`. -/
theorem exists_katetov_rat_ext (S : Finset RationalUrysohn) (g : RationalUrysohn → ℚ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ ratDist x y ∧ ratDist x y ≤ g x + g y) :
    ∃ u : RationalUrysohn, ∀ s ∈ S, ratDist u s = g s := by
  classical
  by_cases h0 : ∃ s₀ ∈ S, g s₀ = 0
  · obtain ⟨s₀, hs₀, hgs₀⟩ := h0
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have h1 : |g s - g s₀| ≤ ratDist s s₀ := (hg s hs s₀ hs₀).1
    have h2 : ratDist s s₀ ≤ g s + g s₀ := (hg s hs s₀ hs₀).2
    have hnn : 0 ≤ g s := by
      have hss := (hg s hs s hs).2
      rw [ratDist_self] at hss
      linarith
    rw [hgs₀, sub_zero, abs_of_nonneg hnn] at h1
    rw [hgs₀, add_zero] at h2
    rw [ratDist_comm]
    exact le_antisymm h2 h1
  · push Not at h0
    have hpos : ∀ a : S, (0 : ℝ) < (g a.val : ℝ) := by
      intro a
      have hss := (hg a.val a.property a.val a.property).2
      rw [ratDist_self] at hss
      have hnn : (0 : ℚ) ≤ g a.val := by linarith
      have hlt : (0 : ℚ) < g a.val := lt_of_le_of_ne hnn (Ne.symm (h0 a.val a.property))
      exact_mod_cast hlt
    have hf : IsOnePointMetricExt (fun a : S ↦ (g a.val : ℝ)) := by
      refine ⟨hpos, fun a b ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hg a.val a.property b.val b.property
      change |(g a.val : ℝ) - (g b.val : ℝ)| ≤ dist a.val b.val ∧
        dist a.val b.val ≤ (g a.val : ℝ) + (g b.val : ℝ)
      rw [dist_eq_ratDist]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    obtain ⟨u, hu⟩ := exists_onePoint_rat_ext S (fun a ↦ g a.val) hf
    refine ⟨u, fun s hs ↦ ?_⟩
    have h := hu ⟨s, hs⟩
    rw [dist_eq_ratDist] at h
    exact_mod_cast h

/-- `RationalUrysohn` satisfies the finite rational metric extension property. -/
theorem hasFiniteRatMetricExtension : HasFiniteRatMetricExtension RationalUrysohn :=
  hasFiniteRatMetricExtension_of_onePoint exists_onePoint_rat_ext

end RationalUrysohn

end RationalUrysohnConstruction

/-! ### Back-and-Forth Uniqueness of the Countable Rational Urysohn Space -/

section RationalUrysohnUniqueness

/-- A finite partial isometric embedding from `S : Finset X` into `RationalUrysohn`. -/
private abbrev RatPartialIso (X : Type*) [MetricSpace X] :=
  Σ (S : Finset X), {φ : S → RationalUrysohn // Isometry φ}

/-- Forward step of discrete back-and-forth: adjoin `x : X` to the domain of a finite partial
isometry from a rational metric space `X` into `RationalUrysohn`. -/
private lemma extendRatPartialIsoFwd {X : Type*} [MetricSpace X] (hXrat : IsRationalMetric X)
    (st : RatPartialIso X) (x : X) :
    ∃ st' : RatPartialIso X, st.1 ⊆ st'.1 ∧ x ∈ st'.1 ∧
      ∀ (a : st.1) (ha : a.val ∈ st'.1), st'.2.val ⟨a.val, ha⟩ = st.2.val a := by
  classical
  by_cases hx : x ∈ st.1
  · exact ⟨st, Finset.Subset.rfl, hx, fun _ _ ↦ rfl⟩
  · let S' : Finset X := insert x st.1
    obtain ⟨g, hg, hagr⟩ :=
      RationalUrysohn.hasFiniteRatMetricExtension.exists_isometry_extend S'
        (fun a b ↦ hXrat a.val b.val) {a : S' | a.val ∈ st.1} (fun a ↦ st.2.val ⟨a.val,
          a.property⟩) (by
          rw [isometry_iff_dist_eq]
          intro a b
          exact st.2.property.dist_eq ⟨a.val, a.property⟩ ⟨b.val, b.property⟩)
    refine ⟨⟨S', ⟨g, hg⟩⟩, Finset.subset_insert x st.1, Finset.mem_insert_self x st.1, ?_⟩
    intro a ha
    exact hagr ⟨⟨a.val, ha⟩, a.property⟩

/-- Backward step of discrete back-and-forth: adjoin `y : RationalUrysohn` to the range of a finite
partial isometry from `X` when `X` satisfies `HasFiniteRatMetricExtension`. -/
private lemma extendRatPartialIsoBwd {X : Type*} [MetricSpace X]
    (hX : HasFiniteRatMetricExtension X) (st : RatPartialIso X) (y : RationalUrysohn) :
    ∃ st' : RatPartialIso X, st.1 ⊆ st'.1 ∧ (∃ a : st'.1, st'.2.val a = y) ∧
      ∀ (a : st.1) (ha : a.val ∈ st'.1), st'.2.val ⟨a.val, ha⟩ = st.2.val a := by
  classical
  let T : Finset RationalUrysohn := st.1.attach.image st.2.val
  let invMap : T → X := fun b ↦ (Finset.mem_image.mp b.property).choose.val
  have hinv_apply : ∀ b : T, st.2.val (Finset.mem_image.mp b.property).choose = b.val := fun b ↦
    (Finset.mem_image.mp b.property).choose_spec.2
  have hinv_iso : Isometry invMap := by
    rw [isometry_iff_dist_eq]
    intro b₁ b₂
    have h :=
      st.2.property.dist_eq (Finset.mem_image.mp b₁.property).choose
      (Finset.mem_image.mp b₂.property).choose
    rw [hinv_apply b₁, hinv_apply b₂] at h
    exact h.symm
  by_cases hy : y ∈ T
  · exact ⟨st, Finset.Subset.rfl, ⟨(Finset.mem_image.mp hy).choose, hinv_apply ⟨y, hy⟩⟩,
      fun _ _ ↦ rfl⟩
  · let Y : Finset RationalUrysohn := insert y T
    obtain ⟨g, hg, hagr⟩ := hX.exists_isometry_extend Y
      (fun a b ↦ RationalUrysohn.isRationalMetric a.val b.val) {b : Y | b.val ∈ T}
      (fun b ↦ invMap ⟨b.val, b.property⟩) (by
        rw [isometry_iff_dist_eq]
        intro b₁ b₂
        exact hinv_iso.dist_eq ⟨b₁.val, b₁.property⟩ ⟨b₂.val, b₂.property⟩)
    let x₀ : X := g ⟨y, Finset.mem_insert_self y T⟩
    have hg_mem : ∀ (a : st.1) (haT : st.2.val a ∈ T),
        g ⟨st.2.val a, Finset.mem_insert_of_mem haT⟩ = a.val := by
      intro a haT
      have ha := hagr ⟨⟨st.2.val a, Finset.mem_insert_of_mem haT⟩, haT⟩
      change g ⟨st.2.val a, Finset.mem_insert_of_mem haT⟩ = invMap ⟨st.2.val a, haT⟩ at ha
      rw [ha]
      exact congrArg Subtype.val (st.2.property.injective (hinv_apply ⟨st.2.val a, haT⟩))
    have hx₀_not : x₀ ∉ st.1 := by
      intro hx₀
      have hy_mem : st.2.val ⟨x₀, hx₀⟩ ∈ T :=
        Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, rfl⟩
      have hEq := hg.injective (hg_mem ⟨x₀, hx₀⟩ hy_mem)
      have hval : st.2.val ⟨x₀, hx₀⟩ = y := congrArg Subtype.val hEq
      exact hy (hval ▸ hy_mem)
    let S' : Finset X := insert x₀ st.1
    let φ' : S' → RationalUrysohn := fun a ↦ if ha : a.val ∈ st.1 then st.2.val ⟨a.val, ha⟩ else y
    have hφ'_iso : Isometry φ' := by
      rw [isometry_iff_dist_eq]
      intro a₁ a₂
      by_cases h1 : a₁.val ∈ st.1 <;> by_cases h2 : a₂.val ∈ st.1
      · simp only [φ', h1, h2, ↓reduceDIte]
        exact st.2.property.dist_eq ⟨a₁.val, h1⟩ ⟨a₂.val, h2⟩
      · have ha₂ : a₂.val = x₀ := (Finset.mem_insert.mp a₂.property).resolve_right h2
        simp only [φ', h1, h2, ↓reduceDIte]
        have hmem1 : st.2.val ⟨a₁.val, h1⟩ ∈ T :=
          Finset.mem_image.mpr ⟨⟨a₁.val, h1⟩, Finset.mem_attach _ _, rfl⟩
        have hdg := hg.dist_eq ⟨st.2.val ⟨a₁.val, h1⟩, Finset.mem_insert_of_mem hmem1⟩
          ⟨y, Finset.mem_insert_self y T⟩
        rw [hg_mem ⟨a₁.val, h1⟩ hmem1] at hdg
        change _ = dist a₁.val a₂.val
        rw [ha₂]
        exact hdg.symm
      · have ha₁ : a₁.val = x₀ := (Finset.mem_insert.mp a₁.property).resolve_right h1
        simp only [φ', h1, h2, ↓reduceDIte]
        have hmem2 : st.2.val ⟨a₂.val, h2⟩ ∈ T :=
          Finset.mem_image.mpr ⟨⟨a₂.val, h2⟩, Finset.mem_attach _ _, rfl⟩
        have hdg := hg.dist_eq ⟨y, Finset.mem_insert_self y T⟩
          ⟨st.2.val ⟨a₂.val, h2⟩, Finset.mem_insert_of_mem hmem2⟩
        rw [hg_mem ⟨a₂.val, h2⟩ hmem2] at hdg
        change _ = dist a₁.val a₂.val
        rw [ha₁]
        exact hdg.symm
      · have ha₁ : a₁.val = x₀ := (Finset.mem_insert.mp a₁.property).resolve_right h1
        have ha₂ : a₂.val = x₀ := (Finset.mem_insert.mp a₂.property).resolve_right h2
        simp only [φ', h1, h2, ↓reduceDIte, dist_self]
        have hEq : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
        simp [hEq]
    refine ⟨⟨S', ⟨φ', hφ'_iso⟩⟩, Finset.subset_insert x₀ st.1,
      ⟨⟨x₀, Finset.mem_insert_self x₀ st.1⟩, by simp [φ', hx₀_not]⟩, ?_⟩
    intro a _
    simp [φ', a.property]

/-- **Uniqueness of the countable rational Urysohn space $\mathbb{U}_0$**: any countable nonempty
rational metric space `X` (in any universe) satisfying the finite rational metric extension
property (`HasFiniteRatMetricExtension X`) is isometrically isomorphic to `RationalUrysohn`. -/
theorem exists_isometryEquiv_rationalUrysohn (X : Type*) [MetricSpace X] [Countable X]
    [Nonempty X] (hXrat : IsRationalMetric X) (hX : HasFiniteRatMetricExtension X) :
    Nonempty (X ≃ᵢ RationalUrysohn) := by
  classical
  obtain ⟨sX, hsX⟩ := exists_surjective_nat X
  let sU : ℕ → RationalUrysohn := fun n ↦ ⟨n⟩
  have step_both : ∀ (st : RatPartialIso X) (n : ℕ),
      ∃ st' : RatPartialIso X, st.1 ⊆ st'.1 ∧ sX n ∈ st'.1 ∧
        (∃ a : st'.1, st'.2.val a = sU n) ∧
        ∀ (a : st.1) (ha : a.val ∈ st'.1), st'.2.val ⟨a.val, ha⟩ = st.2.val a := by
    intro st n
    obtain ⟨st1, hsub1, he1, hagr1⟩ := extendRatPartialIsoFwd hXrat st (sX n)
    obtain ⟨st2, hsub2, he2, hagr2⟩ := extendRatPartialIsoBwd hX st1 (sU n)
    refine ⟨st2, hsub1.trans hsub2, hsub2 he1, he2, fun a ha ↦ ?_⟩
    rw [hagr2 ⟨a.val, hsub1 a.property⟩ ha, hagr1 a (hsub1 a.property)]
  let init : RatPartialIso X :=
    ⟨∅, ⟨fun a ↦ (Finset.notMem_empty _ a.property).elim, by
      rw [isometry_iff_dist_eq]
      intro a
      exact (Finset.notMem_empty _ a.property).elim⟩⟩
  let chain : ℕ → RatPartialIso X := Nat.rec init (fun n st ↦ (step_both st n).choose)
  have hsub : ∀ n, (chain n).1 ⊆ (chain (n + 1)).1 := fun n ↦ (step_both (chain n) n).choose_spec.1
  have hdom : ∀ n, sX n ∈ (chain (n + 1)).1 := fun n ↦ (step_both (chain n) n).choose_spec.2.1
  have hran : ∀ n, ∃ a : (chain (n + 1)).1, (chain (n + 1)).2.val a = sU n :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.2.1
  have hagr : ∀ (n : ℕ) (a : (chain n).1) (ha : a.val ∈ (chain (n + 1)).1),
      (chain (n + 1)).2.val ⟨a.val, ha⟩ = (chain n).2.val a :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.2.2
  have hmono : ∀ {m n : ℕ}, m ≤ n → (chain m).1 ⊆ (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih => exact ih.trans (hsub k)
  have hagr_le : ∀ {m n : ℕ}, m ≤ n → ∀ (a : (chain m).1) (ha : a.val ∈ (chain n).1),
      (chain n).2.val ⟨a.val, ha⟩ = (chain m).2.val a := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih => intro a ha; rw [hagr k ⟨a.val, hmono hmk a.property⟩ ha,
      ih a (hmono hmk a.property)]
  have hcov : ∀ x : X, ∃ n : ℕ, x ∈ (chain n).1 := fun x ↦
    let ⟨n, hn⟩ := hsX x
    ⟨n + 1, hn ▸ hdom n⟩
  let I_fun : X → RationalUrysohn := fun x ↦
    (chain (hcov x).choose).2.val ⟨x, (hcov x).choose_spec⟩
  have hI_eq : ∀ (n : ℕ) (a : (chain n).1), I_fun a.val = (chain n).2.val a := by
    intro n a
    dsimp only [I_fun]
    set m := (hcov a.val).choose
    have hm : a.val ∈ (chain m).1 := (hcov a.val).choose_spec
    rcases le_total m n with hmn | hnm
    · exact (hagr_le hmn ⟨a.val, hm⟩ a.property).symm
    · exact hagr_le hnm a hm
  have hI_iso : Isometry I_fun := by
    rw [isometry_iff_dist_eq]
    intro x y
    obtain ⟨m, hm⟩ := hcov x
    obtain ⟨n, hn⟩ := hcov y
    let k := max m n
    have hxk : x ∈ (chain k).1 := hmono (le_max_left m n) hm
    have hyk : y ∈ (chain k).1 := hmono (le_max_right m n) hn
    rw [hI_eq k ⟨x, hxk⟩, hI_eq k ⟨y, hyk⟩]
    exact (chain k).2.property.dist_eq ⟨x, hxk⟩ ⟨y, hyk⟩
  have hI_surj : Function.Surjective I_fun := by
    intro u
    obtain ⟨a, ha⟩ := hran u.idx
    refine ⟨a.val, ?_⟩
    rw [hI_eq (u.idx + 1) a, ha]
  exact ⟨⟨Equiv.ofBijective I_fun ⟨hI_iso.injective, hI_surj⟩, hI_iso⟩⟩

end RationalUrysohnUniqueness

end Metric
