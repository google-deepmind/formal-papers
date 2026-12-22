module

public import PaperLib.GroupTheory.Amenable.DiscreteMean
public import PaperLib.GroupTheory.Amenable.MonoidSemidirect
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import PaperLib.GroupTheory.Amenable.ArensDayMazur
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Compactness.Compact

/-!
# Day's Fixed-Point Theorem Without Local Convexity, Permanence, and Topological Monoids

This module develops left-invariant discrete means and left amenability of semigroups and monoids
(`Semigroup.IsLeftInvariantMean`, `Semigroup.IsLeftAmenable`), Day's fixed-point and Reiter `ℓ¹`
equivalence in Hausdorff real topological vector spaces without local convexity, Frey's one-sided
Følner property (`Semigroup.IsLeftAmenable.exists_finset_card_image_sdiff_lt`), commutative
amenability, Markov–Kakutani without local convexity, the right-absorbing power criterion, quotient
and monoid semidirect permanence (`Monoid.SemidirectRight`, `Monoid.SemidirectLeft`), left-zero and
disjoint-range non-amenability, and topological amenability (`Monoid.IsTopologicallyAmenable`). All
results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Semigroup.IsLeftInvariantMean`, `Semigroup.IsLeftAmenable`, `Semigroup.IsConvexCombMap`,
  `Semigroup.IsConvexCombAction`, `Semigroup.IsAmbientAffineAction`, `Monoid.IsConvexCombAction`,
  `Monoid.IsAmbientAffineAction`, `Monoid.IsTopologicallyAmenable`.
* `Semigroup.exists_fixedPoint_of_reiter`, `Semigroup.day_tfae`, `Monoid.day_tfae`,
  `Semigroup.IsLeftAmenable.exists_finset_card_image_sdiff_lt`,
  `Semigroup.isLeftAmenable_of_commSemigroup`, `Semigroup.exists_common_fixedPoint_commuting`,
  `Monoid.isLeftAmenable_of_rightAbsorbing_pow`, `Monoid.isLeftAmenable_semidirectRight`,
  `Monoid.isLeftAmenable_semidirectLeft_of_surjective`.

## References

* Tom Hutchcroft, Nicolas Monod, Omer Tamuz, *A fixed-point theorem for face maps, or
  deletion-tolerant random finite sets*, arXiv:2505.21484 (2025) (source licensed under CC BY
  4.0).
-/

public section
open Filter Function Set Topology Finset
open scoped lp ENNReal NNReal
universe u v w
/-! ### 1. Left-invariant discrete means and semigroup amenability -/

namespace Semigroup
/-- A discrete mean `m` on `S` is **left-invariant** if `m.map (s * ·) = m` for every `s : S`. -/
def IsLeftInvariantMean {S : Type u} [Mul S] (m : lp.DiscreteMean S) : Prop :=
  ∀ s : S, m.map (s * ·) = m

theorem isLeftInvariantMean_def {S : Type u} [Mul S] (m : lp.DiscreteMean S) :
    IsLeftInvariantMean m = ∀ s : S, m.map (s * ·) = m := (rfl)

@[simp, grind =] theorem isLeftInvariantMean_iff {S : Type u} [Mul S] {m : lp.DiscreteMean S} :
    IsLeftInvariantMean m ↔ ∀ s : S, m.map (s * ·) = m := Iff.rfl

theorem IsLeftInvariantMean.setMeasure_preimage_mul_left {S : Type u} [Mul S]
    {m : lp.DiscreteMean S} (hm : IsLeftInvariantMean m) (s : S) (A : Set S) :
    m.setMeasure ((s * ·) ⁻¹' A) = m.setMeasure A := by
  rw [← lp.DiscreteMean.setMeasure_map, hm s]

/-- A semigroup `S` is **left-amenable** if it admits a left-invariant discrete mean. -/
def IsLeftAmenable (S : Type u) [Semigroup S] : Prop :=
  ∃ m : lp.DiscreteMean S, IsLeftInvariantMean m

theorem isLeftAmenable_def (S : Type u) [Semigroup S] :
    IsLeftAmenable S = ∃ m : lp.DiscreteMean S, IsLeftInvariantMean m := (rfl)

@[simp, grind =] theorem isLeftAmenable_iff (S : Type u) [Semigroup S] :
    IsLeftAmenable S ↔ ∃ m : lp.DiscreteMean S, IsLeftInvariantMean m := Iff.rfl

theorem IsLeftAmenable.nonempty {S : Type u} [Semigroup S] (hS : IsLeftAmenable S) :
    Nonempty S := let ⟨m, _⟩ := hS; lp.DiscreteMean.nonempty_iff.1 ⟨m⟩

/-- Surjective multiplicative homomorphisms preserve left amenability of semigroups. -/
theorem IsLeftAmenable.of_surjective {S : Type u} {Q : Type v} [Semigroup S] [Semigroup Q]
    (hS : IsLeftAmenable S) (f : S →ₙ* Q) (hf : Surjective f) : IsLeftAmenable Q := by
  obtain ⟨m, hm⟩ := hS; refine ⟨m.map f, fun q ↦ ?_⟩; obtain ⟨s, rfl⟩ := hf q
  have hcomp : (f s * ·) ∘ f = f ∘ (s * ·) := funext fun t ↦ (map_mul f s t).symm
  rw [lp.DiscreteMean.map_comp, hcomp, ← lp.DiscreteMean.map_comp, hm s]

theorem IsLeftAmenable.congr {S : Type u} {Q : Type v} [Semigroup S] [Semigroup Q] (e : S ≃* Q) :
    IsLeftAmenable S ↔ IsLeftAmenable Q :=
  ⟨fun h ↦ h.of_surjective e.toMulHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMulHom e.symm.surjective⟩

/-! ### 2. Convex-combination maps, convex-combination actions, and ambient affine actions -/

section ConvexMaps
variable {V : Type v} [AddCommGroup V] [Module ℝ V] {K : Set V}
/-- A self-map `g : K → K` of a convex subset `K ⊆ V` preserves convex combinations. -/
def IsConvexCombMap (hK : Convex ℝ K) (g : K → K) : Prop :=
  ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    (g ⟨a • (x : V) + b • (y : V), hK x.property y.property ha hb hab⟩ : V) =
      a • (g x : V) + b • (g y : V)

theorem isConvexCombMap_def (hK : Convex ℝ K) (g : K → K) :
    IsConvexCombMap hK g = ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (g ⟨a • (x : V) + b • (y : V), hK x.property y.property ha hb hab⟩ : V) =
        a • (g x : V) + b • (g y : V) := (rfl)

@[simp, grind =] theorem isConvexCombMap_iff {hK : Convex ℝ K} {g : K → K} :
    IsConvexCombMap hK g ↔ ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (g ⟨a • (x : V) + b • (y : V), hK x.property y.property ha hb hab⟩ : V) =
        a • (g x : V) + b • (g y : V) := Iff.rfl

theorem IsConvexCombMap.id (hK : Convex ℝ K) : IsConvexCombMap hK (fun x : K ↦ x) :=
  fun _ _ _ _ _ _ _ ↦ rfl

theorem IsConvexCombMap.comp {hK : Convex ℝ K} {g₁ g₂ : K → K} (hg₁ : IsConvexCombMap hK g₁)
    (hg₂ : IsConvexCombMap hK g₂) : IsConvexCombMap hK (g₁ ∘ g₂) := fun x y a b ha hb hab ↦ by
  have hsub : g₂ ⟨a • (x : V) + b • (y : V), hK x.property y.property ha hb hab⟩ =
      ⟨a • (g₂ x : V) + b • (g₂ y : V), hK (g₂ x).property (g₂ y).property ha hb hab⟩ :=
    Subtype.ext (hg₂ x y a b ha hb hab)
  simpa only [Function.comp_apply, hsub] using hg₁ (g₂ x) (g₂ y) a b ha hb hab

theorem finsupp_sum_smul_mem {ι : Type*} (hK : Convex ℝ K) {p : ι →₀ ℝ} (hp0 : 0 ≤ p)
    (hp1 : p.sum (fun _ w ↦ w) = 1) (z : ι → K) : p.sum (fun i w ↦ w • (z i : V)) ∈ K :=
  hK.sum_mem (fun i _ ↦ hp0 i) hp1 (fun i _ ↦ (z i).property)

private theorem isConvexCombMap_finset_sum {ι : Type*} {hK : Convex ℝ K} {g : K → K}
    (hg : IsConvexCombMap hK g) :
    ∀ (E : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ E, 0 ≤ w i) (hw1 : ∑ i ∈ E, w i = 1) (z : ι → K),
      (g ⟨∑ i ∈ E, w i • (z i : V), hK.sum_mem hw0 hw1 (fun i _ ↦ (z i).property)⟩ : V) =
        ∑ i ∈ E, w i • (g (z i) : V) := by
  classical intro E; induction E using Finset.induction_on with
  | empty => intro _ _ hw1 _; simp at hw1
  | insert i₀ s hi₀ ih =>
    intro w hw0 hw1 z; have hw1' : w i₀ + ∑ i ∈ s, w i = 1 := by rwa [Finset.sum_insert hi₀] at hw1
    have ha : 0 ≤ w i₀ := hw0 i₀ (Finset.mem_insert_self i₀ s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
    let b := ∑ i ∈ s, w i; have hb : 0 ≤ b := Finset.sum_nonneg hws; by_cases hb0 : b = 0
    · have hwz : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).1 hb0
      have ha1 : w i₀ = 1 := by change w i₀ + b = 1 at hw1'; linarith
      have hsum_z : ∑ i ∈ insert i₀ s, w i • (z i : V) = (z i₀ : V) := by
        rw [Finset.sum_insert hi₀, ha1, one_smul,
          Finset.sum_eq_zero (fun i hi ↦ by simp [hwz i hi]), add_zero]
      have hsub : (⟨∑ i ∈ insert i₀ s, w i • (z i : V),
          hK.sum_mem hw0 hw1 (fun i _ ↦ (z i).property)⟩ : K) = z i₀ := Subtype.ext hsum_z
      rw [hsub, Finset.sum_insert hi₀, ha1, one_smul,
        Finset.sum_eq_zero (fun i hi ↦ by simp [hwz i hi]), add_zero]
    · let w' : ι → ℝ := fun i ↦ b⁻¹ * w i
      have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ mul_nonneg (inv_nonneg.2 hb) (hws i hi)
      have hw'1 : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.mul_sum]; exact inv_mul_cancel₀ hb0
      let y : K := ⟨∑ i ∈ s, w' i • (z i : V), hK.sum_mem hw'0 hw'1 (fun i _ ↦ (z i).property)⟩
      have hdecomp : ∑ i ∈ insert i₀ s, w i • (z i : V) = w i₀ • (z i₀ : V) + b • (y : V) := by
        rw [Finset.sum_insert hi₀]; congr 1
        simp only [y, Finset.smul_sum, w', smul_smul, mul_inv_cancel_left₀ hb0]
      have hsub : (⟨∑ i ∈ insert i₀ s, w i • (z i : V),
          hK.sum_mem hw0 hw1 (fun i _ ↦ (z i).property)⟩ : K) =
          ⟨w i₀ • (z i₀ : V) + b • (y : V),
            hK (z i₀).property y.property ha hb hw1'⟩ := Subtype.ext hdecomp
      rw [hsub, hg (z i₀) y (w i₀) b ha hb hw1', ih w' hw'0 hw'1 z, Finset.sum_insert hi₀]
      congr 1; simp only [Finset.smul_sum, w', smul_smul, mul_inv_cancel_left₀ hb0]

/-- Convex-combination-preserving self-maps preserve finitely supported probability combinations. -/
theorem IsConvexCombMap.map_finsupp_sum {ι : Type*} {hK : Convex ℝ K} {g : K → K}
    (hg : IsConvexCombMap hK g) {p : ι →₀ ℝ} (hp0 : 0 ≤ p) (hp1 : p.sum (fun _ w ↦ w) = 1)
    (z : ι → K) : (g ⟨p.sum (fun i w ↦ w • (z i : V)), finsupp_sum_smul_mem hK hp0 hp1 z⟩ : V) =
      p.sum (fun i w ↦ w • (g (z i) : V)) :=
  isConvexCombMap_finset_sum hg p.support p (fun i _ ↦ hp0 i) hp1 z
end ConvexMaps

section SemigroupActions
variable {S : Type u} [Semigroup S] {V : Type v} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] {K : Set V}
/-- Separately continuous convex-combination-preserving left semigroup action of `S` on `K`. -/
def IsConvexCombAction (hK : Convex ℝ K) (act : S → K → K) : Prop :=
  (∀ (s₁ s₂ : S) (x : K), act (s₁ * s₂) x = act s₁ (act s₂ x)) ∧
    (∀ s : S, Continuous (act s)) ∧ (∀ s : S, IsConvexCombMap hK (act s))

theorem isConvexCombAction_def (hK : Convex ℝ K) (act : S → K → K) :
    IsConvexCombAction hK act = ((∀ (s₁ s₂ : S) (x : K), act (s₁ * s₂) x = act s₁ (act s₂ x)) ∧
      (∀ s : S, Continuous (act s)) ∧ (∀ s : S, IsConvexCombMap hK (act s))) := (rfl)

@[simp, grind =] theorem isConvexCombAction_iff {hK : Convex ℝ K} {act : S → K → K} :
    IsConvexCombAction hK act ↔ (∀ (s₁ s₂ : S) (x : K), act (s₁ * s₂) x = act s₁ (act s₂ x)) ∧
      (∀ s : S, Continuous (act s)) ∧ (∀ s : S, IsConvexCombMap hK (act s)) := Iff.rfl

theorem IsConvexCombAction.map_mul {hK : Convex ℝ K} {act : S → K → K}
    (hact : IsConvexCombAction hK act) (s₁ s₂ : S) (x : K) :
    act (s₁ * s₂) x = act s₁ (act s₂ x) := hact.1 s₁ s₂ x

theorem IsConvexCombAction.continuous {hK : Convex ℝ K} {act : S → K → K}
    (hact : IsConvexCombAction hK act) (s : S) : Continuous (act s) := hact.2.1 s

theorem IsConvexCombAction.isConvexCombMap {hK : Convex ℝ K} {act : S → K → K}
    (hact : IsConvexCombAction hK act) (s : S) : IsConvexCombMap hK (act s) := hact.2.2 s

/-- Ambient continuous affine left semigroup action of `S` on `V` preserving `K ⊆ V`. -/
def IsAmbientAffineAction (K : Set V) (A : S → V →ᵃ[ℝ] V) : Prop :=
  (∀ (s₁ s₂ : S) (v : V), A (s₁ * s₂) v = A s₁ (A s₂ v)) ∧
    (∀ s : S, Continuous (A s)) ∧ (∀ s : S, MapsTo (A s) K K)

theorem isAmbientAffineAction_def (K : Set V) (A : S → V →ᵃ[ℝ] V) :
    IsAmbientAffineAction K A = ((∀ (s₁ s₂ : S) (v : V), A (s₁ * s₂) v = A s₁ (A s₂ v)) ∧
      (∀ s : S, Continuous (A s)) ∧ (∀ s : S, MapsTo (A s) K K)) := (rfl)

@[simp, grind =] theorem isAmbientAffineAction_iff {A : S → V →ᵃ[ℝ] V} :
    IsAmbientAffineAction K A ↔ (∀ (s₁ s₂ : S) (v : V), A (s₁ * s₂) v = A s₁ (A s₂ v)) ∧
      (∀ s : S, Continuous (A s)) ∧ (∀ s : S, MapsTo (A s) K K) := Iff.rfl

theorem IsAmbientAffineAction.map_mul {A : S → V →ᵃ[ℝ] V} (hA : IsAmbientAffineAction K A)
    (s₁ s₂ : S) (v : V) : A (s₁ * s₂) v = A s₁ (A s₂ v) := hA.1 s₁ s₂ v

theorem IsAmbientAffineAction.continuous {A : S → V →ᵃ[ℝ] V} (hA : IsAmbientAffineAction K A)
    (s : S) : Continuous (A s) := hA.2.1 s

theorem IsAmbientAffineAction.mapsTo {A : S → V →ᵃ[ℝ] V} (hA : IsAmbientAffineAction K A)
    (s : S) : MapsTo (A s) K K := hA.2.2 s

theorem IsAmbientAffineAction.restrict (hK : Convex ℝ K) {A : S → V →ᵃ[ℝ] V}
    (hA : IsAmbientAffineAction K A) :
    IsConvexCombAction hK (fun s (x : K) ↦ ⟨A s x.val, hA.mapsTo s x.property⟩) := by
  refine ⟨fun s₁ s₂ x ↦ Subtype.ext (hA.map_mul s₁ s₂ x.val),
    fun s ↦ ((hA.continuous s).comp continuous_subtypeVal).subtype_mk _,
    fun s x y a b _ _ hab ↦ ?_⟩; have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have hline : a • (x : V) + b • (y : V) = AffineMap.lineMap (y : V) (x : V) a := by
    rw [hb_eq, AffineMap.lineMap_apply_module, add_comm]
  change A s (a • (x : V) + b • (y : V)) = a • A s x + b • A s y
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hb_eq, add_comm]
end SemigroupActions
end Semigroup

namespace Monoid
section MonoidActions
variable {M : Type u} [Monoid M] {V : Type v} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] {K : Set V}
/-- Separately continuous convex-combination-preserving unital left monoid action on `K`. -/
def IsConvexCombAction (hK : Convex ℝ K) (act : M → K → K) : Prop :=
  Semigroup.IsConvexCombAction hK act ∧ act 1 = id

theorem isConvexCombAction_def (hK : Convex ℝ K) (act : M → K → K) :
    IsConvexCombAction hK act = (Semigroup.IsConvexCombAction hK act ∧ act 1 = id) := (rfl)

@[simp, grind =] theorem isConvexCombAction_iff {hK : Convex ℝ K} {act : M → K → K} :
    IsConvexCombAction hK act ↔ Semigroup.IsConvexCombAction hK act ∧ act 1 = id := Iff.rfl

theorem IsConvexCombAction.toSemigroup {hK : Convex ℝ K} {act : M → K → K}
    (hact : IsConvexCombAction hK act) : Semigroup.IsConvexCombAction hK act := hact.1

theorem IsConvexCombAction.map_one {hK : Convex ℝ K} {act : M → K → K}
    (hact : IsConvexCombAction hK act) : act 1 = id := hact.2

theorem IsConvexCombAction.one_apply {hK : Convex ℝ K} {act : M → K → K}
    (hact : IsConvexCombAction hK act) (x : K) : act 1 x = x := congrFun hact.2 x

/-- Ambient continuous affine unital left monoid action of `M` on `V` preserving `K ⊆ V`. -/
def IsAmbientAffineAction (K : Set V) (A : M → V →ᵃ[ℝ] V) : Prop :=
  Semigroup.IsAmbientAffineAction K A ∧ A 1 = AffineMap.id ℝ V

theorem isAmbientAffineAction_def (K : Set V) (A : M → V →ᵃ[ℝ] V) :
    IsAmbientAffineAction K A = (Semigroup.IsAmbientAffineAction K A ∧ A 1 = AffineMap.id ℝ V) :=
  (rfl)

@[simp, grind =] theorem isAmbientAffineAction_iff {A : M → V →ᵃ[ℝ] V} :
    IsAmbientAffineAction K A ↔ Semigroup.IsAmbientAffineAction K A ∧ A 1 = AffineMap.id ℝ V :=
  Iff.rfl

theorem IsAmbientAffineAction.toSemigroup {A : M → V →ᵃ[ℝ] V} (hA : IsAmbientAffineAction K A) :
    Semigroup.IsAmbientAffineAction K A := hA.1

theorem IsAmbientAffineAction.map_one {A : M → V →ᵃ[ℝ] V} (hA : IsAmbientAffineAction K A) :
    A 1 = AffineMap.id ℝ V := hA.2

theorem IsAmbientAffineAction.one_apply {A : M → V →ᵃ[ℝ] V} (hA : IsAmbientAffineAction K A)
    (v : V) : A 1 v = v := by rw [hA.2, AffineMap.id_apply]

theorem IsAmbientAffineAction.restrict (hK : Convex ℝ K) {A : M → V →ᵃ[ℝ] V}
    (hA : IsAmbientAffineAction K A) :
    IsConvexCombAction hK (fun m (x : K) ↦ ⟨A m x.val, hA.toSemigroup.mapsTo m x.property⟩) :=
  ⟨hA.toSemigroup.restrict hK, funext fun x ↦ Subtype.ext (hA.one_apply x.val)⟩
end MonoidActions
end Monoid

/-! ### 3. Day's fixed-point and Reiter equivalence theorem without local convexity -/

namespace Semigroup
section DayFixedPoint
theorem IsLeftAmenable.exists_finsupp_mul_left_l1_lt {S : Type u} [Semigroup S]
    (hS : IsLeftAmenable S) (F : Finset S) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : S →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
      ∀ s ∈ F, ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t| < ε :=
  let ⟨m, hm⟩ := hS; m.exists_finsupp_map_l1_lt F (fun s t ↦ s * t) (fun s _ ↦ hm s) hε

private theorem exists_delta_smul_mem_of_isCompact {V : Type v} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {D : Set V} (hD : IsCompact D) {U : Set V}
    (hU : U ∈ 𝓝 (0 : V)) : ∃ δ > 0, ∀ (t : ℝ), |t| < δ → ∀ z ∈ D, t • z ∈ U := by
  refine IsCompact.induction_on (p := fun S ↦ ∃ δ > 0, ∀ (t : ℝ), |t| < δ → ∀ z ∈ S, t • z ∈ U)
    hD ⟨1, zero_lt_one, by simp⟩
    (fun _ _ hsub ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t ht z hz ↦ h t ht z (hsub hz)⟩)
    (fun _ _ ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩ ↦ ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht z hz ↦
      hz.elim (h₁ t (lt_min_iff.1 ht).1 z) (h₂ t (lt_min_iff.1 ht).2 z)⟩) fun z _ ↦ ?_
  have hmem : (fun p : ℝ × V ↦ p.1 • p.2) ⁻¹' U ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 z := by
    rw [← nhds_prod_eq]
    exact continuous_smul.continuousAt.preimage_mem_nhds (by simpa only [zero_smul] using hU)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hA
  exact ⟨D ∩ B, inter_mem_nhdsWithin D hB, δ, hδ, fun t ht w hw ↦ @hAB (t, w)
    ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht), hw.2⟩⟩

private theorem convexCombAction_sub_mem_smul_diff {S : Type u} [Semigroup S] {V : Type v}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V} (hKconv : Convex ℝ K)
    {act : S → K → K} (hact : IsConvexCombAction hKconv act) (x₀ : K)
    {p : S →₀ ℝ} (hp0 : 0 ≤ p) (hp1 : p.sum (fun _ w ↦ w) = 1) (s : S) :
    ∃ yPos ∈ K, ∃ yNeg ∈ K, (act s ⟨p.sum (fun u w ↦ w • (act u x₀ : V)),
        finsupp_sum_smul_mem hKconv hp0 hp1 (fun u ↦ act u x₀)⟩ : V) -
      p.sum (fun u w ↦ w • (act u x₀ : V)) =
      ((2 : ℝ)⁻¹ * ∑ t ∈ (p.mapDomain (s * ·) - p).support,
        |(p.mapDomain (s * ·) - p) t|) • (yPos - yNeg) := by
  classical let z : S → K := fun u ↦ act u x₀; let c : S →₀ ℝ := p.mapDomain (s * ·) - p
  have hpush : (act s ⟨p.sum (fun u w ↦ w • (z u : V)),
      finsupp_sum_smul_mem hKconv hp0 hp1 z⟩ : V) =
      (p.mapDomain (s * ·)).sum (fun t w ↦ w • (z t : V)) := by
    rw [(hact.isConvexCombMap s).map_finsupp_sum hp0 hp1 z]; symm
    rw [Finsupp.sum_mapDomain_index (fun t ↦ zero_smul ℝ (z t : V))
      (fun t w₁ w₂ ↦ add_smul w₁ w₂ (z t : V))]
    exact Finsupp.sum_congr fun u _ ↦ by simp only [z, hact.map_mul]
  have hsub_eq : (p.mapDomain (s * ·)).sum (fun t w ↦ w • (z t : V)) -
      p.sum (fun u w ↦ w • (z u : V)) = c.sum (fun t w ↦ w • (z t : V)) :=
    (Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _)).symm
  have hc_sum : ∑ t ∈ c.support, c t = 0 := by
    change c.sum (fun _ w ↦ w) = 0; rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl),
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hp1, sub_self]
  let wPos : S → ℝ := fun t ↦ max (c t) 0; let wNeg : S → ℝ := fun t ↦ max (-c t) 0
  have hw_sub (t : S) : wPos t - wNeg t = c t := by
    simp only [wPos, wNeg, max_def]; split_ifs <;> linarith
  have hw_add (t : S) : wPos t + wNeg t = |c t| := by
    simp only [wPos, wNeg, abs_eq_max_neg, max_def]; split_ifs <;> linarith
  have hsum_eq : ∑ t ∈ c.support, wPos t = ∑ t ∈ c.support, wNeg t := by
    have h0 : ∑ t ∈ c.support, (wPos t - wNeg t) = 0 := by simpa only [hw_sub] using hc_sum
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at h0
  have hsum_add : ∑ t ∈ c.support, wPos t + ∑ t ∈ c.support, wNeg t = ∑ t ∈ c.support, |c t| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ hw_add t
  let lam : ℝ := (2 : ℝ)⁻¹ * ∑ t ∈ c.support, |c t|
  have hlam_eq : lam = (2 : ℝ)⁻¹ * ∑ t ∈ c.support, |c t| := rfl
  have hlamPos : ∑ t ∈ c.support, wPos t = lam := by linarith
  have hlamNeg : ∑ t ∈ c.support, wNeg t = lam := by linarith
  by_cases hlam0 : lam = 0
  · have hsum_abs : ∑ t ∈ c.support, |c t| = 0 := by linarith
    have hc0 (t : S) (ht : t ∈ c.support) : c t = 0 :=
      abs_eq_zero.1 <| (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1 hsum_abs t ht
    refine ⟨x₀.val, x₀.property, x₀.val, x₀.property, ?_⟩; rw [hpush, hsub_eq]
    change ∑ t ∈ c.support, c t • (z t : V) = lam • ((x₀ : V) - (x₀ : V))
    rw [hlam0, zero_smul, Finset.sum_eq_zero (fun t ht ↦ by simp [hc0 t ht])]
  · have hlam_nn : 0 ≤ lam := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let yPos : V := ∑ t ∈ c.support, (lam⁻¹ * wPos t) • (z t : V)
    let yNeg : V := ∑ t ∈ c.support, (lam⁻¹ * wNeg t) • (z t : V)
    refine ⟨yPos, hKconv.sum_mem (fun _ _ ↦ mul_nonneg (inv_nonneg.2 hlam_nn) (le_max_right _ _))
        (by rw [← Finset.mul_sum, hlamPos, inv_mul_cancel₀ hlam0]) (fun t _ ↦ (z t).property),
      yNeg, hKconv.sum_mem (fun _ _ ↦ mul_nonneg (inv_nonneg.2 hlam_nn) (le_max_right _ _))
        (by rw [← Finset.mul_sum, hlamNeg, inv_mul_cancel₀ hlam0]) (fun t _ ↦ (z t).property), ?_⟩
    rw [hpush, hsub_eq]; change ∑ t ∈ c.support, c t • (z t : V) = lam • (yPos - yNeg)
    rw [smul_sub]; simp only [yPos, yNeg, Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hlam0,
      ← Finset.sum_sub_distrib, ← sub_smul, hw_sub]
section Forward
variable {S : Type u} [Semigroup S] {V : Type v} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {K : Set V}
/-- **Reiter-to-Fixed-Point Theorem without local convexity** (`S : Type u`, `V : Type v`). -/
theorem exists_fixedPoint_of_reiter (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) {act : S → K → K} (hact : IsConvexCombAction hKconv act)
    (hReiter : ∀ (F : Finset S) (ε : ℝ), 0 < ε → ∃ p : S →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
      ∀ s ∈ F, ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t| < ε) :
    ∃ x : K, ∀ s : S, act s x = x := by
  classical let x₀ : K := ⟨hKne.some, hKne.some_mem⟩
  let chosen (q : Finset S × ℕ) :=
    hReiter q.1 (1 / ((q.2 : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos q.2))
  let net (q : Finset S × ℕ) : K := ⟨(chosen q).choose.sum (fun u w ↦ w • (act u x₀ : V)),
    finsupp_sum_smul_mem hKconv (chosen q).choose_spec.1 (chosen q).choose_spec.2.1 (act · x₀)⟩
  have hD : IsCompact ((fun r : V × V ↦ r.1 - r.2) '' (K ×ˢ K)) :=
    (hKcomp.prod hKcomp).image continuous_sub
  let l : Filter (Finset S × ℕ) := (atTop : Filter (Finset S)) ×ˢ (atTop : Filter ℕ)
  have htend (s : S) :
      Tendsto (fun q : Finset S × ℕ ↦ (act s (net q) : V) - (net q : V)) l (𝓝 0) := by
    rw [tendsto_nhds]; intro U hU h0U
    obtain ⟨δ, hδ, hδU⟩ := exists_delta_smul_mem_of_isCompact hD (hU.mem_nhds h0U)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos two_pos hδ)
    refine Filter.mem_prod_iff.2
      ⟨Set.Ici {s}, Filter.mem_atTop {s}, Set.Ici N, Filter.mem_atTop N, fun q hq ↦ ?_⟩
    let p := (chosen q).choose
    have hle : 1 / ((q.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos N) (by gcongr; exact hq.2)
    have hlt := (chosen q).choose_spec.2.2 s (hq.1 (Finset.mem_singleton_self s))
    obtain ⟨yPos, hyPos, yNeg, hyNeg, hdecomp⟩ := convexCombAction_sub_mem_smul_diff hKconv hact x₀
      (chosen q).choose_spec.1 (chosen q).choose_spec.2.1 s
    change (act s (net q) : V) - (net q : V) ∈ U; rw [hdecomp]
    let lam : ℝ :=
      (2 : ℝ)⁻¹ * ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t|
    have hlam_eq : lam =
        (2 : ℝ)⁻¹ * ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t| := rfl
    have hlam_nn : 0 ≤ lam := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact hδU lam (by rw [abs_of_nonneg hlam_nn]; linarith) (yPos - yNeg)
      ⟨(yPos, yNeg), ⟨hyPos, hyNeg⟩, rfl⟩
  have hKuniv : IsCompact (Set.univ : Set K) := (isCompact_iff_compactSpace.1 hKcomp).isCompact_univ
  have hl : l.NeBot := Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
  obtain ⟨xStar, -, hxStar⟩ := @IsCompact.exists_mapClusterPt _ _ _ _ hKuniv l hl net (by simp)
  refine ⟨xStar, fun s ↦ ?_⟩; have hφ : Continuous (fun y : K ↦ (act s y : V) - (y : V)) :=
    (continuous_subtypeVal.comp (hact.continuous s)).sub continuous_subtypeVal
  exact Subtype.ext (sub_eq_zero.1 (eq_of_nhds_neBot
    (ClusterPt.mono (MapClusterPt.continuousAt_comp hφ.continuousAt hxStar) (htend s)).neBot))

theorem IsLeftAmenable.exists_fixedPoint_convexCombAction (hS : IsLeftAmenable S)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {act : S → K → K}
    (hact : IsConvexCombAction hKconv act) : ∃ x : K, ∀ s : S, act s x = x :=
  exists_fixedPoint_of_reiter hKne hKcomp hKconv hact fun F _ hε ↦
    hS.exists_finsupp_mul_left_l1_lt F hε

theorem IsLeftAmenable.exists_fixedPoint_ambientAffineAction (hS : IsLeftAmenable S)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {A : S → V →ᵃ[ℝ] V}
    (hA : IsAmbientAffineAction K A) : ∃ x ∈ K, ∀ s : S, A s x = x :=
  let ⟨x, hx⟩ := hS.exists_fixedPoint_convexCombAction hKne hKcomp hKconv (hA.restrict hKconv)
  ⟨x.val, x.property, fun s ↦ congrArg Subtype.val (hx s)⟩
end Forward
private noncomputable def compRightInftyCLM {X : Type u} (g : X → X) : ℓ^∞(X, ℝ) →L[ℝ] ℓ^∞(X, ℝ) :=
  { toFun := lp.compRightInfty g, map_add' := lp.compRightInfty_add g,
    map_smul' := lp.compRightInfty_smul g,
    cont := (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
      simpa only [dist_eq_norm, ← lp.compRightInfty_sub, NNReal.coe_one, one_mul] using
        lp.norm_compRightInfty_le g (f₁ - f₂)).continuous }

private noncomputable def weakDualPullback {X : Type u} (g : X → X) :
    WeakDual ℝ ℓ^∞(X, ℝ) →ᵃ[ℝ] WeakDual ℝ ℓ^∞(X, ℝ) :=
  ({ toFun := fun φ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (compRightInftyCLM g))
     map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [compRightInftyCLM]
     map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [compRightInftyCLM] } :
    WeakDual ℝ ℓ^∞(X, ℝ) →ₗ[ℝ] WeakDual ℝ ℓ^∞(X, ℝ)).toAffineMap

private theorem weakDualPullback_apply_apply {X : Type u} (g : X → X)
    (φ : WeakDual ℝ ℓ^∞(X, ℝ)) (f : ℓ^∞(X, ℝ)) :
    weakDualPullback g φ f = φ (lp.compRightInfty g f) := by
  simp [weakDualPullback, compRightInftyCLM]

private theorem continuous_weakDualPullback {X : Type u} (g : X → X) :
    Continuous (weakDualPullback g) :=
  WeakBilin.continuous_of_continuous_eval (B := topDualPairing ℝ ℓ^∞(X, ℝ)) fun f ↦
    (funext fun a ↦ weakDualPullback_apply_apply g a f) ▸
      WeakDual.continuous_eval continuous_id (lp.compRightInfty g f)

private theorem mapsTo_weakDualPullback_range {X : Type u} (g : X → X) :
    MapsTo (weakDualPullback g)
      (Set.range (lp.DiscreteMean.toWeakDual : lp.DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)))
      (Set.range (lp.DiscreteMean.toWeakDual : lp.DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ))) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m.map g, DFunLike.ext _ _ fun f ↦ by simp [weakDualPullback_apply_apply]⟩

private theorem convex_range_toWeakDual {X : Type u} :
    Convex ℝ (Set.range (lp.DiscreteMean.toWeakDual : lp.DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ))) :=
  fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ by
    rw [lp.DiscreteMean.mem_range_toWeakDual_iff] at hφ₁ hφ₂ ⊢
    refine ⟨fun f hf ↦ add_nonneg (mul_nonneg ha (hφ₁.1 f hf)) (mul_nonneg hb (hφ₂.1 f hf)), ?_⟩
    change a * φ₁ 1 + b * φ₂ 1 = 1; rw [hφ₁.2, hφ₂.2, mul_one, mul_one, hab]

/-- **Day's Fixed-Point and Reiter Equivalence Theorem** for nonempty semigroups (`List.TFAE`). -/
theorem day_tfae {S : Type u} [Semigroup S] [Nonempty S] : List.TFAE
    [∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K →
        ∀ (hKconv : Convex ℝ K) (act : S → K → K), IsConvexCombAction hKconv act →
        ∃ x : K, ∀ s : S, act s x = x,
     ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K → Convex ℝ K →
        ∀ (A : S → V →ᵃ[ℝ] V), IsAmbientAffineAction K A → ∃ x ∈ K, ∀ s : S, A s x = x,
     IsLeftAmenable S,
     ∀ (F : Finset S) (ε : ℝ), 0 < ε → ∃ p : S →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
        ∀ s ∈ F, ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t| < ε] := by
  tfae_have 1 → 2 := fun h₁ V _ _ _ _ _ _ K hKne hKcomp hKconv A hA ↦
    let ⟨x, hx⟩ := h₁ V K hKne hKcomp hKconv _ (hA.restrict hKconv)
    ⟨x.val, x.property, fun s ↦ congrArg Subtype.val (hx s)⟩
  tfae_have 2 → 3 := by
    intro h₂; let K : Set (WeakDual ℝ ℓ^∞(S, ℝ)) := Set.range lp.DiscreteMean.toWeakDual
    have hA : IsAmbientAffineAction K (fun s : S ↦ weakDualPullback (s * ·)) :=
      ⟨fun s₁ s₂ φ ↦ DFunLike.ext _ _ fun f ↦ by
        simp only [weakDualPullback_apply_apply]; congr 1; ext t; simp [mul_assoc],
       fun _ ↦ continuous_weakDualPullback _, fun _ ↦ mapsTo_weakDualPullback_range _⟩
    obtain ⟨φ, ⟨m, rfl⟩, hfix⟩ := h₂ (WeakDual ℝ ℓ^∞(S, ℝ)) K
      ⟨(lp.DiscreteMean.eval (Classical.arbitrary S)).toWeakDual, _, rfl⟩
      lp.DiscreteMean.isCompact_range_toWeakDual convex_range_toWeakDual _ hA
    refine ⟨m, fun s ↦ lp.DiscreteMean.toWeakDual_injective (DFunLike.ext _ _ fun f ↦ ?_)⟩
    simpa [weakDualPullback_apply_apply] using DFunLike.congr_fun (hfix s) f
  tfae_have 3 → 4 := fun hS F _ hε ↦ hS.exists_finsupp_mul_left_l1_lt F hε
  tfae_have 4 → 1 := fun h₄ _ _ _ _ _ _ _ _ hKne hKcomp hKconv _ hact ↦
    exists_fixedPoint_of_reiter hKne hKcomp hKconv hact h₄
  tfae_finish

theorem isLeftAmenable_iff_forall_convexCombAction_fixedPoint {S : Type u} [Semigroup S]
    [Nonempty S] : IsLeftAmenable S ↔ ∀ (V : Type u) [AddCommGroup V] [Module ℝ V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (K : Set V),
      K.Nonempty → IsCompact K → ∀ (hKconv : Convex ℝ K) (act : S → K → K),
      IsConvexCombAction hKconv act → ∃ x : K, ∀ s : S, act s x = x := (day_tfae (S := S)).out 3 1

theorem isLeftAmenable_iff_forall_ambientAffineAction_fixedPoint {S : Type u} [Semigroup S]
    [Nonempty S] : IsLeftAmenable S ↔ ∀ (V : Type u) [AddCommGroup V] [Module ℝ V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (K : Set V),
      K.Nonempty → IsCompact K → Convex ℝ K → ∀ (A : S → V →ᵃ[ℝ] V),
      IsAmbientAffineAction K A → ∃ x ∈ K, ∀ s : S, A s x = x := (day_tfae (S := S)).out 3 2

theorem isLeftAmenable_iff_reiter {S : Type u} [Semigroup S] :
    IsLeftAmenable S ↔ ∀ (F : Finset S) (ε : ℝ), 0 < ε → ∃ p : S →₀ ℝ, 0 ≤ p ∧
      p.sum (fun _ w ↦ w) = 1 ∧
      ∀ s ∈ F, ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t| < ε := by
  by_cases hne : Nonempty S
  · exact (day_tfae (S := S)).out 3 4
  · rw [not_nonempty_iff] at hne
    refine ⟨fun hS ↦ False.elim (hne.false hS.nonempty.some), fun hR ↦ ?_⟩
    obtain ⟨p, -, hp1, -⟩ := hR ∅ 1 zero_lt_one; simp [Subsingleton.elim p 0] at hp1

private theorem sum_ite_lt_sub_eq : ∀ {k : ℕ} (u : Fin (k + 1) → ℝ) (r : Fin (k + 1)),
    ∑ j : Fin k, (if j.val < r.val then u j.succ - u j.castSucc else 0) = u r - u 0
  | 0, u, r => by rw [Fin.eq_zero r]; simp
  | k + 1, u, r => by
    rw [Fin.sum_univ_castSucc, Fin.succ_last]
    let u' : Fin (k + 1) → ℝ := fun i ↦ u i.castSucc
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
    · have hsum : ∑ i : Fin k, (if i.castSucc.val < (Fin.last (k + 1)).val then
          u i.castSucc.succ - u i.castSucc.castSucc else 0) =
          ∑ i : Fin k, (if i.val < (Fin.last k).val then u' i.succ - u' i.castSucc else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [Fin.val_castSucc, Fin.val_last, i.isLt, Nat.lt_succ_of_lt i.isLt,
            Fin.succ_castSucc, ↓reduceIte, u']
      rw [hsum, sum_ite_lt_sub_eq u' (Fin.last k)]
      simp only [Fin.val_last, Nat.lt_succ_self, ↓reduceIte, u', Fin.castSucc_zero]
      linarith
    · have hsum : ∑ i : Fin k, (if i.castSucc.val < r₀.castSucc.val then
          u i.castSucc.succ - u i.castSucc.castSucc else 0) =
          ∑ i : Fin k, (if i.val < r₀.val then u' i.succ - u' i.castSucc else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_castSucc, Fin.succ_castSucc, u']
      have hnot : ¬ (Fin.last k).val < r₀.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [hsum, sum_ite_lt_sub_eq u' r₀, ite_eq_right_iff.2 fun h ↦ absurd h hnot]
      simp [u']

/-- **Frey's one-sided Følner property** for left-amenable semigroups: for every finite subset
`S₀ : Finset S` and every `ε > 0`, there exists a finite nonempty subset `A : Finset S` such that
`|(s A) \ A| < ε |A|` for all `s ∈ S₀`. -/
theorem IsLeftAmenable.exists_finset_card_image_sdiff_lt {S : Type u} [Semigroup S]
    [DecidableEq S] (hS : IsLeftAmenable S) (S₀ : Finset S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset S, A.Nonempty ∧
      ∀ s ∈ S₀, ((A.image (s * ·) \ A).card : ℝ) < ε * (A.card : ℝ) := by
  classical
  have sum_ite_sub_le_abs_sub : ∀ {m : ℕ} {u : Fin (m + 1) → ℝ}, Monotone u → ∀ a b : ℝ,
      ∑ j : Fin m, (if a ≤ u j.castSucc ∧ u j.succ ≤ b then u j.succ - u j.castSucc else 0) ≤
        |b - a| := by
    intro m; induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro u hu a b; rw [Fin.sum_univ_castSucc, Fin.succ_last]
      let u' : Fin (m + 1) → ℝ := fun i ↦ u i.castSucc
      have hu' : Monotone u' := fun _ _ h ↦ hu (Fin.castSucc_le_castSucc_iff.2 h)
      by_cases hlast : a ≤ u (Fin.last m).castSucc ∧ u (Fin.last (m + 1)) ≤ b
      · let c : ℝ := u (Fin.last m).castSucc
        have hc_le_b : c ≤ b := le_trans (hu (Fin.le_last _)) hlast.2
        have hsum : ∑ i : Fin m, (if a ≤ u i.castSucc.castSucc ∧ u i.castSucc.succ ≤ b then
            u i.castSucc.succ - u i.castSucc.castSucc else 0) =
            ∑ i : Fin m, (if a ≤ u' i.castSucc ∧ u' i.succ ≤ c then u' i.succ - u' i.castSucc
              else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hic : u' i.succ ≤ c := hu (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i.succ))
            have hib : u' i.succ ≤ b := le_trans hic hc_le_b
            simp only [Fin.succ_castSucc, u', hic, hib, and_true]
        rw [hsum, ite_eq_left_iff.2 fun h ↦ absurd hlast h]
        have hih := ih hu' a c
        rw [abs_of_nonneg (sub_nonneg.2 hlast.1)] at hih
        linarith [hlast.2, le_abs_self (b - a)]
      · have hsum : ∑ i : Fin m, (if a ≤ u i.castSucc.castSucc ∧ u i.castSucc.succ ≤ b then
            u i.castSucc.succ - u i.castSucc.castSucc else 0) =
            ∑ i : Fin m, (if a ≤ u' i.castSucc ∧ u' i.succ ≤ b then u' i.succ - u' i.castSucc
              else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.succ_castSucc, u']
        rw [hsum, ite_eq_right_iff.2 fun h ↦ absurd h hlast, add_zero]
        exact ih hu' a b
  have _ : Nonempty S := hS.nonempty
  rcases S₀.eq_empty_or_nonempty with rfl | hS₀
  · exact ⟨{Classical.arbitrary S}, Finset.singleton_nonempty _, by simp⟩
  have hcard_pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.2 hS₀.card_pos
  obtain ⟨p, hp0, hp1, hp_l1⟩ := hS.exists_finsupp_mul_left_l1_lt S₀ (div_pos hε hcard_pos)
  let V : Finset ℝ := insert 0 (p.support.image p)
  let k : ℕ := (p.support.image p).card
  have hV : V.card = k + 1 := Finset.card_insert_of_notMem fun h0 ↦ by
    obtain ⟨x, hx, hpx⟩ := Finset.mem_image.1 h0; exact (Finsupp.mem_support_iff.1 hx) hpx
  let v : Fin (k + 1) ↪o ℝ := V.orderEmbOfFin hV
  have hv_mem (i : Fin (k + 1)) : v i ∈ V := Finset.orderEmbOfFin_mem V hV i
  have hv_surj {y : ℝ} (hy : y ∈ V) : ∃ i : Fin (k + 1), v i = y := by
    have hy' : y ∈ Set.range v := by rw [Finset.range_orderEmbOfFin V hV]; exact Finset.mem_coe.2 hy
    exact hy'
  have hV_nn {y : ℝ} (hy : y ∈ V) : 0 ≤ y := by
    rcases Finset.mem_insert.1 hy with rfl | himg
    · exact le_rfl
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 himg; exact hp0 x
  have hv0 : v 0 = 0 := by
    obtain ⟨i, hi⟩ := hv_surj (Finset.mem_insert_self 0 _)
    exact le_antisymm (hi ▸ v.monotone (Fin.zero_le i)) (hV_nn (hv_mem 0))
  have hp_mem_V (x : S) : p x ∈ V := by
    by_cases hx : x ∈ p.support
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hx)
    · rw [Finsupp.notMem_support_iff.1 hx]; exact Finset.mem_insert_self 0 _
  let w (j : Fin k) : ℝ := v j.succ - v j.castSucc
  have hw_pos (j : Fin k) : 0 < w j := sub_pos.2 (v.strictMono Fin.castSucc_lt_succ)
  let A (j : Fin k) : Finset S := p.support.filter (fun x ↦ v j.succ ≤ p x)
  have hA_ne (j : Fin k) : (A j).Nonempty := by
    have hj_pos : 0 < v j.succ := hv0 ▸ v.strictMono (Fin.succ_pos j)
    rcases Finset.mem_insert.1 (hv_mem j.succ) with h0 | himg
    · linarith
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.1 himg
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hpx.symm.le⟩⟩
  have hsum_A : ∑ j : Fin k, w j * ((A j).card : ℝ) = 1 := by
    have hcard (j : Fin k) : w j * ((A j).card : ℝ) =
        ∑ x ∈ p.support, (if v j.succ ≤ p x then w j else 0) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    simp_rw [hcard]; rw [Finset.sum_comm]
    have hx_sum : ∀ x ∈ p.support,
        ∑ j : Fin k, (if v j.succ ≤ p x then w j else 0) = p x := fun x _ ↦ by
      obtain ⟨r, hr⟩ := hv_surj (hp_mem_V x)
      have hiff (j : Fin k) : v j.succ ≤ p x ↔ j.val < r.val := by
        rw [← hr, v.le_iff_le, Fin.le_iff_val_le_val, Fin.val_succ]; omega
      simp_rw [hiff]
      simpa only [w, hr, hv0, sub_zero] using sum_ite_lt_sub_eq v r
    rw [Finset.sum_congr rfl hx_sum]; exact hp1
  have hs_lt : ∀ s ∈ S₀,
      ∑ j : Fin k, w j * (((A j).image (s * ·) \ A j).card : ℝ) < ε / (S₀.card : ℝ) := by
    intro s hs; let q : S →₀ ℝ := p.mapDomain (s * ·)
    have hsub (j : Fin k) : (A j).image (s * ·) \ A j ⊆
        (q - p).support.filter (fun z ↦ p z ≤ v j.castSucc ∧ v j.succ ≤ q z) := by
      intro z hz; obtain ⟨hz_img, hz_notMem⟩ := Finset.mem_sdiff.1 hz
      obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.1 hz_img
      obtain ⟨hy_supp, hy_le⟩ := Finset.mem_filter.1 hyA
      have hq_ge : v j.succ ≤ q (s * y) := le_trans hy_le <| by
        dsimp only [q]; rw [Finsupp.mapDomain_apply_eq_sum]
        exact Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_filter.2 ⟨hy_supp, rfl⟩)
      have hp_lt : p (s * y) < v j.succ := lt_of_not_ge fun hge ↦ hz_notMem <|
        Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2
          (ne_of_gt (lt_of_lt_of_le (hv0 ▸ v.strictMono (Fin.succ_pos j)) hge)), hge⟩
      obtain ⟨i, hi⟩ := hv_surj (hp_mem_V (s * y))
      have hi_lt : i < j.succ := v.lt_iff_lt.1 (hi.symm ▸ hp_lt)
      have hp_le : p (s * y) ≤ v j.castSucc :=
        hi ▸ v.monotone (Fin.le_iff_val_le_val.2 (by
          simp only [Fin.val_castSucc]; exact Nat.lt_succ_iff.1 hi_lt))
      exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by
        simp only [FunLike.coe_sub, Pi.sub_apply]; linarith), hp_le, hq_ge⟩
    have hj_le (j : Fin k) : w j * (((A j).image (s * ·) \ A j).card : ℝ) ≤
        ∑ z ∈ (q - p).support, (if p z ≤ v j.castSucc ∧ v j.succ ≤ q z then w j else 0) := by
      calc w j * (((A j).image (s * ·) \ A j).card : ℝ)
          ≤ w j * (((q - p).support.filter
              (fun z ↦ p z ≤ v j.castSucc ∧ v j.succ ≤ q z)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card (hsub j))) (hw_pos j).le
        _ = ∑ z ∈ (q - p).support,
              (if p z ≤ v j.castSucc ∧ v j.succ ≤ q z then w j else 0) := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
    refine lt_of_le_of_lt ((Finset.sum_le_sum fun j _ ↦ hj_le j).trans ?_) (hp_l1 s hs)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    simpa only [w, FunLike.coe_sub, Pi.sub_apply] using
      sum_ite_sub_le_abs_sub v.monotone (p z) (q z)
  let total (j : Fin k) : ℝ := ∑ s ∈ S₀, (((A j).image (s * ·) \ A j).card : ℝ)
  have hsum_total_lt :
      ∑ j : Fin k, w j * total j < ∑ j : Fin k, w j * (ε * ((A j).card : ℝ)) := by
    have hlhs : ∑ j : Fin k, w j * total j =
        ∑ s ∈ S₀, ∑ j : Fin k, w j * (((A j).image (s * ·) \ A j).card : ℝ) := by
      simp only [total, Finset.mul_sum]; exact Finset.sum_comm
    have hrhs : ∑ j : Fin k, w j * (ε * ((A j).card : ℝ)) = ε := by
      calc ∑ j : Fin k, w j * (ε * ((A j).card : ℝ))
          = ε * ∑ j : Fin k, w j * ((A j).card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ε := by rw [hsum_A, mul_one]
    rw [hlhs, hrhs]
    refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty hS₀ hs_lt) ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hex : ∃ j : Fin k, total j < ε * ((A j).card : ℝ) := by
    by_contra! hge
    exact not_le_of_gt hsum_total_lt
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hge j) (hw_pos j).le)
  obtain ⟨j, hj⟩ := hex
  refine ⟨A j, hA_ne j, fun s hs ↦ lt_of_le_of_lt ?_ hj⟩
  exact Finset.single_le_sum (f := fun x ↦ (((A j).image (x * ·) \ A j).card : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) hs
end DayFixedPoint
end Semigroup
namespace Monoid
section DayFixedPoint
section Forward
variable {M : Type u} [Monoid M] {V : Type v} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {K : Set V}
theorem exists_fixedPoint_convexCombAction (hM : Semigroup.IsLeftAmenable M) (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {act : M → K → K}
    (hact : IsConvexCombAction hKconv act) : ∃ x : K, ∀ m : M, act m x = x :=
  hM.exists_fixedPoint_convexCombAction hKne hKcomp hKconv hact.toSemigroup

theorem exists_fixedPoint_ambientAffineAction (hM : Semigroup.IsLeftAmenable M) (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {A : M → V →ᵃ[ℝ] V}
    (hA : IsAmbientAffineAction K A) : ∃ x ∈ K, ∀ m : M, A m x = x :=
  hM.exists_fixedPoint_ambientAffineAction hKne hKcomp hKconv hA.toSemigroup
end Forward
private theorem weakDualSmulAction {M : Type u} {X : Type v} [Monoid M] [MulAction M X] :
    IsAmbientAffineAction
      (Set.range (lp.DiscreteMean.toWeakDual : lp.DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)))
      (fun m : M ↦ Semigroup.weakDualPullback (m • ·)) :=
  ⟨⟨fun m₁ m₂ φ ↦ DFunLike.ext _ _ fun f ↦ by
      simp only [Semigroup.weakDualPullback_apply_apply]; congr 1; ext x; simp [mul_smul],
    fun _ ↦ Semigroup.continuous_weakDualPullback _,
    fun _ ↦ Semigroup.mapsTo_weakDualPullback_range _⟩,
   AffineMap.ext fun φ ↦ DFunLike.ext _ _ fun f ↦ by
     simp only [Semigroup.weakDualPullback_apply_apply, AffineMap.id_apply]; congr 1; ext x; simp⟩

/-- **Day's Fixed-Point and Reiter Equivalence Theorem** for monoids and unital actions. -/
theorem day_tfae {M : Type u} [Monoid M] : List.TFAE
    [∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K →
        ∀ (hKconv : Convex ℝ K) (act : M → K → K), IsConvexCombAction hKconv act →
        ∃ x : K, ∀ m : M, act m x = x,
     ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K → Convex ℝ K →
        ∀ (A : M → V →ᵃ[ℝ] V), IsAmbientAffineAction K A → ∃ x ∈ K, ∀ m : M, A m x = x,
     Semigroup.IsLeftAmenable M,
     ∀ (F : Finset M) (ε : ℝ), 0 < ε → ∃ p : M →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
        ∀ m ∈ F, ∑ t ∈ (p.mapDomain (m * ·) - p).support, |(p.mapDomain (m * ·) - p) t| < ε] := by
  tfae_have 1 → 2 := fun h₁ V _ _ _ _ _ _ K hKne hKcomp hKconv A hA ↦
    let ⟨x, hx⟩ := h₁ V K hKne hKcomp hKconv _ (hA.restrict hKconv)
    ⟨x.val, x.property, fun m ↦ congrArg Subtype.val (hx m)⟩
  tfae_have 2 → 3 := by
    intro h₂; let K : Set (WeakDual ℝ ℓ^∞(M, ℝ)) := Set.range lp.DiscreteMean.toWeakDual
    obtain ⟨φ, ⟨μ, rfl⟩, hfix⟩ := h₂ (WeakDual ℝ ℓ^∞(M, ℝ)) K
      ⟨(lp.DiscreteMean.eval (1 : M)).toWeakDual, _, rfl⟩
      lp.DiscreteMean.isCompact_range_toWeakDual Semigroup.convex_range_toWeakDual _
      (weakDualSmulAction (M := M) (X := M))
    refine ⟨μ, fun m ↦ lp.DiscreteMean.toWeakDual_injective (DFunLike.ext _ _ fun f ↦ ?_)⟩
    simpa [Semigroup.weakDualPullback_apply_apply, smul_eq_mul] using
      DFunLike.congr_fun (hfix m) f
  tfae_have 3 → 4 := fun hM F _ hε ↦ hM.exists_finsupp_mul_left_l1_lt F hε
  tfae_have 4 → 1 := fun h₄ _ _ _ _ _ _ _ _ hKne hKcomp hKconv _ hact ↦
    Semigroup.exists_fixedPoint_of_reiter hKne hKcomp hKconv hact.toSemigroup h₄
  tfae_finish

theorem isLeftAmenable_iff_forall_convexCombAction_fixedPoint {M : Type u} [Monoid M] :
    Semigroup.IsLeftAmenable M ↔ ∀ (V : Type u) [AddCommGroup V] [Module ℝ V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (K : Set V),
      K.Nonempty → IsCompact K → ∀ (hKconv : Convex ℝ K) (act : M → K → K),
      IsConvexCombAction hKconv act → ∃ x : K, ∀ m : M, act m x = x := (day_tfae (M := M)).out 3 1

theorem isLeftAmenable_iff_forall_ambientAffineAction_fixedPoint {M : Type u} [Monoid M] :
    Semigroup.IsLeftAmenable M ↔ ∀ (V : Type u) [AddCommGroup V] [Module ℝ V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (K : Set V),
      K.Nonempty → IsCompact K → Convex ℝ K → ∀ (A : M → V →ᵃ[ℝ] V),
      IsAmbientAffineAction K A → ∃ x ∈ K, ∀ m : M, A m x = x := (day_tfae (M := M)).out 3 2

theorem isLeftAmenable_iff_reiter {M : Type u} [Monoid M] :
    Semigroup.IsLeftAmenable M ↔ ∀ (F : Finset M) (ε : ℝ), 0 < ε → ∃ p : M →₀ ℝ, 0 ≤ p ∧
      p.sum (fun _ w ↦ w) = 1 ∧
      ∀ m ∈ F, ∑ t ∈ (p.mapDomain (m * ·) - p).support, |(p.mapDomain (m * ·) - p) t| < ε :=
  (day_tfae (M := M)).out 3 4
end DayFixedPoint
end Monoid

/-! ### 4. Commutative semigroups, Markov–Kakutani, and right-absorbing power criterion -/

namespace Semigroup
section MarkovKakutani
/-- Every nonempty commutative semigroup is left-amenable (via iterated Cesàro averages). -/
theorem isLeftAmenable_of_commSemigroup {S : Type u} [CommSemigroup S] [Nonempty S] :
    IsLeftAmenable S := by
  classical
  have hfin : ∀ F : Finset S, ∃ m : lp.DiscreteMean S, ∀ s ∈ F, m.map (s * ·) = m := by
    intro F; induction F using Finset.induction_on with
    | empty => exact ⟨lp.DiscreteMean.eval (Classical.arbitrary S), by simp⟩
    | insert s F' _ ih =>
      obtain ⟨m₀, hm₀⟩ := ih
      let hne (N : ℕ) : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      let ms (N : ℕ) := lp.DiscreteMean.finsetAvg (hne N) fun r ↦ m₀.map ((s * ·)^[r])
      have hcomm_mul (t : S) : Function.Commute (t * ·) (s * ·) := fun x ↦ by
        dsimp; rw [← mul_assoc, mul_comm t s, mul_assoc]
      have hF' (N : ℕ) {t : S} (ht : t ∈ F') : (ms N).map (t * ·) = ms N := by
        ext f; dsimp only [ms]; rw [lp.DiscreteMean.map_apply, lp.DiscreteMean.finsetAvg_apply,
          lp.DiscreteMean.finsetAvg_apply]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : (m₀.map ((s * ·)^[r])).map (t * ·) = m₀.map ((s * ·)^[r]) := by
          rw [lp.DiscreteMean.map_comp, ((hcomm_mul t).iterate_right r).comp_eq,
            ← lp.DiscreteMean.map_comp, hm₀ t ht]
        rw [← lp.DiscreteMean.map_apply]; exact DFunLike.congr_fun hr f
      have htend_s (f : ℓ^∞(S, ℝ)) :
          Tendsto (fun N : ℕ ↦ (ms N).map (s * ·) f - (ms N).map id f) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun N : ℕ ↦ (2 * ‖f‖) * ((N : ℝ) + 1)⁻¹) (fun N ↦ ?_) ?_
        · have htele : (ms N).map (s * ·) f - (ms N).map id f =
              ((N : ℝ) + 1)⁻¹ * (m₀.map ((s * ·)^[N + 1]) f - m₀ f) := by
            rw [lp.DiscreteMean.map_id, lp.DiscreteMean.map_apply]; dsimp only [ms]
            rw [lp.DiscreteMean.finsetAvg_apply, lp.DiscreteMean.finsetAvg_apply,
              Finset.card_range, Nat.cast_add, Nat.cast_one, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; have hstep (r : ℕ) : m₀.map ((s * ·)^[r]) (lp.compRightInfty (s * ·) f) =
                m₀.map ((s * ·)^[r + 1]) f := by
              rw [← lp.DiscreteMean.map_apply, lp.DiscreteMean.map_comp, Function.iterate_succ']
            simpa only [hstep, Function.iterate_zero, lp.DiscreteMean.map_id] using
              Finset.sum_range_sub (fun r ↦ m₀.map ((s * ·)^[r]) f) (N + 1)
          rw [htele, Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (N : ℝ) + 1)), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (by positivity))
          linarith [abs_sub ((m₀.map ((s * ·)^[N + 1])) f) (m₀ f),
            (m₀.map ((s * ·)^[N + 1])).abs_apply_le_norm f, m₀.abs_apply_le_norm f]
        · simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      obtain ⟨mStar, -, hmStar⟩ := lp.DiscreteMean.exists_mapClusterPt_map_eq
        (l := (atTop : Filter ℕ)) (ms := ms)
        (g := fun i : {t : S // t ∈ insert s F'} ↦ (i.val * ·)) (h := fun _ ↦ id) fun i f ↦ by
          rcases Finset.mem_insert.1 i.property with hts | hiF'
          · rw [hts]; exact htend_s f
          · simp only [hF' _ hiF', lp.DiscreteMean.map_id, sub_self]; exact tendsto_const_nhds
      exact ⟨mStar, fun t ht ↦ by simpa only [lp.DiscreteMean.map_id] using hmStar ⟨t, ht⟩⟩
  obtain ⟨m, -, hm⟩ := lp.DiscreteMean.exists_mapClusterPt_map_eq
    (l := (atTop : Filter (Finset S))) (ms := fun F ↦ (hfin F).choose)
    (g := fun s : S ↦ (s * ·)) (h := fun _ ↦ id) fun s f ↦ tendsto_nhds_of_eventually_eq <| by
      filter_upwards [Filter.eventually_ge_atTop ({s} : Finset S)] with F hF
      rw [(hfin F).choose_spec s (hF (Finset.mem_singleton_self s)),
        lp.DiscreteMean.map_id, sub_self]
  exact ⟨m, fun s ↦ by simpa only [lp.DiscreteMean.map_id] using hm s⟩
variable {V : Type v} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {K : Set V}
/-- **Markov–Kakutani Fixed-Point Theorem without local convexity** for commuting families. -/
theorem exists_common_fixedPoint_commuting (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (ℱ : Set (K → K)) (hcomm : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f ∘ g = g ∘ f)
    (hcont : ∀ f ∈ ℱ, Continuous f) (hconv : ∀ f ∈ ℱ, IsConvexCombMap hKconv f) :
    ∃ x : K, ∀ f ∈ ℱ, f x = x := by
  let C : Submonoid (Function.End K) :=
    { carrier := {f | Continuous f ∧ IsConvexCombMap hKconv f}
      one_mem' := ⟨continuous_id, IsConvexCombMap.id hKconv⟩
      mul_mem' := fun hf hg ↦ ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩ }
  let ℱ' : Set (Function.End K) := ℱ; let M : Submonoid (Function.End K) := Submonoid.closure ℱ'
  have hMC : M ≤ C := Submonoid.closure_le.2 fun f hf ↦ ⟨hcont f hf, hconv f hf⟩
  have hcomm_gen (f : Function.End K) (hf : f ∈ ℱ') (y : Function.End K) (hy : y ∈ M) :
      f * y = y * f := by
    induction hy using Submonoid.closure_induction with
    | mem g hg => exact hcomm f hf g hg | one => simp
    | mul _ _ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  have hcomm_M : ∀ a b : M, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩; refine Subtype.ext ?_; change a * b = b * a
    induction ha using Submonoid.closure_induction with
    | mem f hf => exact hcomm_gen f hf b hb | one => simp
    | mul _ _ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
  let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := hcomm_M }
  have hact : IsConvexCombAction hKconv (fun (m : M) (x : K) ↦ m.val x) :=
    ⟨fun _ _ _ ↦ rfl, fun m ↦ (hMC m.property).1, fun m ↦ (hMC m.property).2⟩
  obtain ⟨xStar, hxStar⟩ := (isLeftAmenable_of_commSemigroup
    (S := M)).exists_fixedPoint_convexCombAction hKne hKcomp hKconv hact
  exact ⟨xStar, fun f hf ↦ hxStar ⟨f, Submonoid.subset_closure hf⟩⟩

theorem exists_fixedPoint_isConvexCombMap (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) {T : K → K} (hcont : Continuous T) (hconv : IsConvexCombMap hKconv T) :
    ∃ x : K, T x = x :=
  let ⟨xStar, hxStar⟩ := exists_common_fixedPoint_commuting hKne hKcomp hKconv {T}
    (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hcont) (by rintro _ rfl; exact hconv)
  ⟨xStar, hxStar T rfl⟩
end MarkovKakutani
end Semigroup
namespace Monoid
section MarkovKakutaniAndRightAbsorbing
theorem isLeftAmenable_of_commMonoid {M : Type u} [CommMonoid M] : Semigroup.IsLeftAmenable M :=
  Semigroup.isLeftAmenable_of_commSemigroup

/-- **Right-absorbing power fixed-point propagation** in any `MulAction M X`. -/
theorem fixedPoint_of_rightAbsorbing_pow {M : Type u} [Monoid M] {X : Type v} [MulAction M X]
    {t₀ : M} (ht₀ : ∀ m : M, ∃ a b : ℕ, m * t₀ ^ a = t₀ ^ b) {x : X} (hx : t₀ • x = x)
    (m : M) : m • x = x := by
  have hpow (n : ℕ) : (t₀ ^ n) • x = x := by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, ih, hx]
  obtain ⟨a, b, hab⟩ := ht₀ m; calc m • x = m • ((t₀ ^ a) • x) := by rw [hpow a]
    _ = x := by rw [← mul_smul, hab, hpow b]

/-- **Right-absorbing power amenability criterion** for monoids. -/
theorem isLeftAmenable_of_rightAbsorbing_pow {M : Type u} [Monoid M]
    (h : ∃ t₀ : M, ∀ m : M, ∃ a b : ℕ, m * t₀ ^ a = t₀ ^ b) : Semigroup.IsLeftAmenable M := by
  rw [isLeftAmenable_iff_forall_convexCombAction_fixedPoint]
  intro V _ _ _ _ _ _ K hKne hKcomp hKconv act hact; obtain ⟨t₀, ht₀⟩ := h
  obtain ⟨xStar, hxStar⟩ := Semigroup.exists_fixedPoint_isConvexCombMap hKne hKcomp hKconv
    (hact.toSemigroup.continuous t₀) (hact.toSemigroup.isConvexCombMap t₀)
  let inst : MulAction M K :=
    { smul := act, one_smul := hact.one_apply, mul_smul := hact.toSemigroup.map_mul }
  exact ⟨xStar, fun m ↦ @fixedPoint_of_rightAbsorbing_pow M _ K inst t₀ ht₀ xStar hxStar m⟩
end MarkovKakutaniAndRightAbsorbing
/-! ### 5. Monoid semidirect permanence and non-amenability criteria -/
section SemidirectAndNonAmenability
private theorem isLeftAmenable_of_semiconj_factors {A : Type u} {B : Type v} {M : Type w}
    [Monoid A] [Monoid B] [Monoid M] (hA : Semigroup.IsLeftAmenable A)
    (hB : Semigroup.IsLeftAmenable B) (iA : A →* M) (iB : B →* M)
    (hconj : ∀ (b : B) (a : A), ∃ a' : A, iA a * iB b = iB b * iA a')
    (hgen : ∀ m : M, (∃ (a : A) (b : B), m = iA a * iB b) ∨
      (∃ (b : B) (a : A), m = iB b * iA a)) : Semigroup.IsLeftAmenable M := by
  rw [isLeftAmenable_iff_forall_convexCombAction_fixedPoint]
  intro V _ _ _ _ _ _ K hKne hKcomp hKconv act hact
  have hactS := hact.toSemigroup; let actA : A → K → K := fun a x ↦ act (iA a) x
  have hactA : Semigroup.IsConvexCombAction hKconv actA :=
    ⟨fun a₁ a₂ x ↦ by simp only [actA, map_mul, hactS.map_mul],
      fun a ↦ hactS.continuous (iA a), fun a ↦ hactS.isConvexCombMap (iA a)⟩
  let FixA : Set K := ⋂ a : A, {x : K | actA a x = x}; let KA : Set V := Subtype.val '' FixA
  have hKA_sub : KA ⊆ K := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hKAne : KA.Nonempty := let ⟨x₀, hx₀⟩ :=
    hA.exists_fixedPoint_convexCombAction hKne hKcomp hKconv hactA
    ⟨x₀.val, x₀, Set.mem_iInter.2 hx₀, rfl⟩
  have hKAcomp : IsCompact KA := by
    have _ : CompactSpace K := isCompact_iff_compactSpace.1 hKcomp
    exact (isClosed_iInter fun a ↦
      isClosed_eq (hactA.continuous a) continuous_id).isCompact.image continuous_subtypeVal
  have hKAconv : Convex ℝ KA := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p q hp hq hpq
    refine ⟨⟨p • (x : V) + q • (y : V), hKconv x.property y.property hp hq hpq⟩,
      Set.mem_iInter.2 fun a ↦ Subtype.ext ?_, rfl⟩
    simpa only [congrArg Subtype.val (Set.mem_iInter.1 hx a),
      congrArg Subtype.val (Set.mem_iInter.1 hy a)] using
      (hactA.isConvexCombMap a) x y p q hp hq hpq
  have hmem_FixA {y : K} (hy : (y : V) ∈ KA) : y ∈ FixA := by
    rcases hy with ⟨y', hy', hval⟩; rwa [Subtype.ext hval.symm]
  have hmapsB (b : B) (y : KA) : (act (iB b) ⟨y.val, hKA_sub y.property⟩ : V) ∈ KA := by
    let yK : K := ⟨y.val, hKA_sub y.property⟩
    refine ⟨act (iB b) yK, Set.mem_iInter.2 fun a ↦ ?_, rfl⟩; obtain ⟨a', ha'⟩ := hconj b a
    calc actA a (act (iB b) yK) = act (iA a * iB b) yK := (hactS.map_mul _ _ _).symm
      _ = act (iB b) (actA a' yK) := by rw [ha', hactS.map_mul]
      _ = act (iB b) yK := by rw [Set.mem_iInter.1 (hmem_FixA (y := yK) y.property) a']
  let actB : B → KA → KA := fun b y ↦ ⟨(act (iB b) ⟨y.val, hKA_sub y.property⟩ : V), hmapsB b y⟩
  have hactB : Semigroup.IsConvexCombAction hKAconv actB :=
    ⟨fun b₁ b₂ y ↦ Subtype.ext <| by
      change (act (iB (b₁ * b₂)) ⟨y.val, hKA_sub y.property⟩ : V) = _; rw [map_mul, hactS.map_mul],
     fun b ↦ (continuous_subtypeVal.comp ((hactS.continuous (iB b)).comp
       (continuous_subtypeVal.subtype_mk fun z : KA ↦ hKA_sub z.property))).subtype_mk _,
     fun b x y p q hp hq hpq ↦
       (hactS.isConvexCombMap (iB b)) ⟨x.val, hKA_sub x.property⟩
         ⟨y.val, hKA_sub y.property⟩ p q hp hq hpq⟩
  obtain ⟨yStar, hyStar⟩ := hB.exists_fixedPoint_convexCombAction hKAne hKAcomp hKAconv hactB
  let xStar : K := ⟨yStar.val, hKA_sub yStar.property⟩
  have hxA : ∀ a : A, act (iA a) xStar = xStar := Set.mem_iInter.1 (hmem_FixA yStar.property)
  have hxB (b : B) : act (iB b) xStar = xStar :=
    Subtype.ext (by simpa only [actB, xStar] using congrArg Subtype.val (hyStar b))
  refine ⟨xStar, fun m ↦ ?_⟩; rcases hgen m with ⟨a, b, rfl⟩ | ⟨b, a, rfl⟩
  · rw [hactS.map_mul, hxB b, hxA a]
  · rw [hactS.map_mul, hxA a, hxB b]

/-- **Right semidirect product permanence** (`Monoid.SemidirectRight`, unconditional). -/
theorem isLeftAmenable_semidirectRight {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (ψ : Sᵐᵒᵖ →* Monoid.End T) (hS : Semigroup.IsLeftAmenable S)
    (hT : Semigroup.IsLeftAmenable T) : Semigroup.IsLeftAmenable (Monoid.SemidirectRight ψ) :=
  isLeftAmenable_of_semiconj_factors hT hS
    (Monoid.SemidirectRight.inr (ψ := ψ)) (Monoid.SemidirectRight.inl (ψ := ψ))
    (fun s t ↦ ⟨ψ (MulOpposite.op s) t, Monoid.SemidirectRight.inr_mul_inl t s⟩)
    (fun x ↦ Or.inr ⟨x.left, x.right, (Monoid.SemidirectRight.inl_left_mul_inr_right x).symm⟩)

/-- **Left semidirect product permanence** (`Monoid.SemidirectLeft` by surjective endomorphisms). -/
theorem isLeftAmenable_semidirectLeft_of_surjective {T : Type u} {S : Type v} [Monoid T]
    [Monoid S] (φ : S →* Monoid.End T) (hφ : ∀ s : S, Surjective (φ s))
    (hT : Semigroup.IsLeftAmenable T) (hS : Semigroup.IsLeftAmenable S) :
    Semigroup.IsLeftAmenable (Monoid.SemidirectLeft φ) :=
  isLeftAmenable_of_semiconj_factors hT hS
    (Monoid.SemidirectLeft.inl (φ := φ)) (Monoid.SemidirectLeft.inr (φ := φ))
    (fun s t ↦ let ⟨t', ht'⟩ := hφ s t; ⟨t', ht' ▸ (Monoid.SemidirectLeft.inr_mul_inl s t').symm⟩)
    (fun x ↦ Or.inl ⟨x.left, x.right, (Monoid.SemidirectLeft.inl_left_mul_inr_right x).symm⟩)

theorem isLeftAmenable_prod {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (hS : Semigroup.IsLeftAmenable S) (hT : Semigroup.IsLeftAmenable T) :
    Semigroup.IsLeftAmenable (S × T) :=
  (Semigroup.IsLeftAmenable.congr (Monoid.SemidirectRight.mulEquivProd (S := S) (T := T))).1
    (isLeftAmenable_semidirectRight 1 hS hT)
end SemidirectAndNonAmenability
end Monoid
namespace Semigroup
/-- **Left-zero pair non-amenability criterion**. -/
theorem not_isLeftAmenable_of_leftZero_pair {S : Type u} [Semigroup S] {e₁ e₂ : S}
    (hne : e₁ ≠ e₂) (he₁ : ∀ x : S, e₁ * x = e₁) (he₂ : ∀ x : S, e₂ * x = e₂) :
    ¬ IsLeftAmenable S := by
  rintro ⟨m, hm⟩; have hpre₁ : (e₁ * ·) ⁻¹' ({e₁} : Set S) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by simp [he₁ x]
  have hpre₂ : (e₂ * ·) ⁻¹' ({e₁} : Set S) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ hne.symm (by simpa [he₂ x] using hx)
  have h1 : m.setMeasure {e₁} = 1 := by
    rw [← hm.setMeasure_preimage_mul_left e₁ {e₁}, hpre₁, lp.DiscreteMean.setMeasure_univ]
  have h0 : m.setMeasure {e₁} = 0 := by
    rw [← hm.setMeasure_preimage_mul_left e₂ {e₁}, hpre₂, lp.DiscreteMean.setMeasure_empty]
  linarith
end Semigroup

namespace Monoid
theorem exists_invariant_discreteMean_of_isLeftAmenable {M : Type u} {X : Type v} [Monoid M]
    [Nonempty X] [MulAction M X] (hM : Semigroup.IsLeftAmenable M) :
    ∃ μ : lp.DiscreteMean X, ∀ m : M, μ.map (m • ·) = μ := by
  let K : Set (WeakDual ℝ ℓ^∞(X, ℝ)) := Set.range lp.DiscreteMean.toWeakDual
  obtain ⟨φ, ⟨μ, rfl⟩, hfix⟩ := exists_fixedPoint_ambientAffineAction (K := K) hM
    ⟨(lp.DiscreteMean.eval (Classical.arbitrary X)).toWeakDual, _, rfl⟩
    lp.DiscreteMean.isCompact_range_toWeakDual Semigroup.convex_range_toWeakDual
    (weakDualSmulAction (M := M) (X := X))
  refine ⟨μ, fun m ↦ lp.DiscreteMean.toWeakDual_injective (DFunLike.ext _ _ fun f ↦ ?_)⟩
  simpa [Semigroup.weakDualPullback_apply_apply] using DFunLike.congr_fun (hfix m) f

/-- **Disjoint-range non-amenability criterion** via pushforward on `lp.DiscreteMean X`. -/
theorem not_isLeftAmenable_of_disjoint_smul_range {M : Type u} {X : Type v} [Monoid M]
    [Nonempty X] [MulAction M X]
    (h : ∃ u v : M, Disjoint (Set.range (u • · : X → X)) (Set.range (v • · : X → X))) :
    ¬ Semigroup.IsLeftAmenable M := by
  intro hM; obtain ⟨u, v, hdisj⟩ := h
  obtain ⟨μ, hμ⟩ := exists_invariant_discreteMean_of_isLeftAmenable (X := X) hM
  have hmeas (w : M) : μ.setMeasure (Set.range (w • · : X → X)) = 1 := by
    have hpre : (w • ·) ⁻¹' Set.range (w • · : X → X) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ ⟨x, rfl⟩
    rw [← hμ w, lp.DiscreteMean.setMeasure_map, hpre, lp.DiscreteMean.setMeasure_univ]
  have hunion : μ.setMeasure (Set.range (u • · : X → X) ∪ Set.range (v • · : X → X)) = 2 := by
    rw [μ.setMeasure_union_disjoint hdisj, hmeas u, hmeas v]; norm_num
  linarith [μ.setMeasure_le_one (Set.range (u • · : X → X) ∪ Set.range (v • · : X → X))]

/-! ### 6. Topological amenability of topological monoids -/
section TopologicalAmenability
/-- A topological monoid `M` is **topologically amenable** if every jointly continuous unital
convex-combination action on a nonempty compact convex `K ⊆ V` (`V : Type u`) has a fixed point. -/
def IsTopologicallyAmenable (M : Type u) [Monoid M] [TopologicalSpace M] : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K →
    ∀ (hKconv : Convex ℝ K) (act : M → K → K), IsConvexCombAction hKconv act →
    Continuous (fun p : M × K ↦ act p.1 p.2) → ∃ x : K, ∀ m : M, act m x = x

theorem isTopologicallyAmenable_def (M : Type u) [Monoid M] [TopologicalSpace M] :
    IsTopologicallyAmenable M = ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty →
      IsCompact K → ∀ (hKconv : Convex ℝ K) (act : M → K → K), IsConvexCombAction hKconv act →
      Continuous (fun p : M × K ↦ act p.1 p.2) → ∃ x : K, ∀ m : M, act m x = x := (rfl)

theorem isTopologicallyAmenable_iff (M : Type u) [Monoid M] [TopologicalSpace M] :
    IsTopologicallyAmenable M ↔ ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty →
      IsCompact K → ∀ (hKconv : Convex ℝ K) (act : M → K → K), IsConvexCombAction hKconv act →
      Continuous (fun p : M × K ↦ act p.1 p.2) → ∃ x : K, ∀ m : M, act m x = x := Iff.rfl

theorem IsTopologicallyAmenable.of_isLeftAmenable {M : Type u} [Monoid M] [TopologicalSpace M]
    (hM : Semigroup.IsLeftAmenable M) : IsTopologicallyAmenable M :=
  fun _ _ _ _ _ _ _ _ hKne hKcomp hKconv _ hact _ ↦
    exists_fixedPoint_convexCombAction hM hKne hKcomp hKconv hact

theorem isTopologicallyAmenable_iff_isLeftAmenable {M : Type u} [Monoid M] [TopologicalSpace M]
    [DiscreteTopology M] : IsTopologicallyAmenable M ↔ Semigroup.IsLeftAmenable M := by
  refine ⟨fun htop ↦ ?_, IsTopologicallyAmenable.of_isLeftAmenable⟩
  rw [isLeftAmenable_iff_forall_convexCombAction_fixedPoint]
  intro V _ _ _ _ _ _ K hKne hKcomp hKconv act hact
  refine htop V K hKne hKcomp hKconv act hact (continuous_iff_continuousAt.2 fun ⟨m, x⟩ W hW ↦ ?_)
  rw [nhds_prod_eq]
  refine Filter.mem_prod_iff.2 ⟨{m}, (isOpen_discrete ({m} : Set M)).mem_nhds rfl, act m ⁻¹' W,
    (hact.toSemigroup.continuous m).continuousAt.preimage_mem_nhds hW, fun ⟨_, _⟩ ⟨rfl, h⟩ ↦ h⟩

private theorem fixedPoint_of_denseRange {M₁ : Type u} {M₂ : Type v} {K : Type*}
    [TopologicalSpace M₂] [TopologicalSpace K] [T2Space K] {act : M₂ → K → K}
    (hj : Continuous (fun p : M₂ × K ↦ act p.1 p.2)) {f : M₁ → M₂} (hf : DenseRange f)
    {xStar : K} (hx : ∀ m₁ : M₁, act (f m₁) xStar = xStar) (m₂ : M₂) : act m₂ xStar = xStar := by
  have hZ : IsClosed {m : M₂ | act m xStar = xStar} :=
    isClosed_eq (hj.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hsub : Set.range f ⊆ {m : M₂ | act m xStar = xStar} := by rintro _ ⟨m₁, rfl⟩; exact hx m₁
  exact Set.eq_univ_iff_forall.1
    (Set.eq_univ_of_univ_subset (hf.closure_eq ▸ closure_minimal hsub hZ)) m₂

/-- **Dense-range transfer of topological amenability** along continuous monoid homomorphisms. -/
theorem IsTopologicallyAmenable.of_continuous_denseRange {M₁ M₂ : Type u}
    [Monoid M₁] [TopologicalSpace M₁] [Monoid M₂] [TopologicalSpace M₂]
    (hM₁ : IsTopologicallyAmenable M₁) {f : M₁ →* M₂} (hf_cont : Continuous f)
    (hf_dense : DenseRange f) : IsTopologicallyAmenable M₂ := by
  intro V _ _ _ _ _ _ K hKne hKcomp hKconv act hact hj
  let act₁ : M₁ → K → K := fun m₁ x ↦ act (f m₁) x
  have hact₁ : IsConvexCombAction hKconv act₁ :=
    ⟨⟨fun a b x ↦ by simp only [act₁, map_mul, hact.toSemigroup.map_mul],
      fun a ↦ hact.toSemigroup.continuous (f a),
      fun a ↦ hact.toSemigroup.isConvexCombMap (f a)⟩, by simp only [act₁, map_one, hact.map_one]⟩
  obtain ⟨xStar, hxStar⟩ := hM₁ V K hKne hKcomp hKconv act₁ hact₁
    (hj.comp (hf_cont.prodMap continuous_id))
  exact ⟨xStar, fixedPoint_of_denseRange hj hf_dense hxStar⟩

/-- **Dense-range transfer from abstractly left-amenable monoids** (no continuity needed on `f`). -/
theorem IsTopologicallyAmenable.of_isLeftAmenable_denseRange {M₁ : Type u} {M₂ : Type v}
    [Monoid M₁] [Monoid M₂] [TopologicalSpace M₂] (hM₁ : Semigroup.IsLeftAmenable M₁)
    {f : M₁ →* M₂} (hf_dense : DenseRange f) : IsTopologicallyAmenable M₂ := by
  intro V _ _ _ _ _ _ K hKne hKcomp hKconv act hact hj
  have hact₁ : Semigroup.IsConvexCombAction hKconv (fun m₁ : M₁ ↦ act (f m₁)) :=
    ⟨fun a b x ↦ by simp only [map_mul, hact.toSemigroup.map_mul],
      fun a ↦ hact.toSemigroup.continuous (f a), fun a ↦ hact.toSemigroup.isConvexCombMap (f a)⟩
  obtain ⟨xStar, hxStar⟩ := hM₁.exists_fixedPoint_convexCombAction hKne hKcomp hKconv hact₁
  exact ⟨xStar, fixedPoint_of_denseRange hj hf_dense hxStar⟩
end TopologicalAmenability
end Monoid

/-! ### 7. Concrete nontrivial positive and negative witnesses -/
namespace Semigroup
theorem isLeftAmenable_rightZeroSemigroup {α : Type u} [Nonempty α] :
    IsLeftAmenable (RightZeroSemigroup α) :=
  ⟨lp.DiscreteMean.eval ⟨Classical.arbitrary α⟩, fun s ↦ by
    rw [lp.DiscreteMean.map_eval, RightZeroSemigroup.mul_eq]⟩

theorem not_isLeftAmenable_leftZeroSemigroup {α : Type u} [Nontrivial α] :
    ¬ IsLeftAmenable (LeftZeroSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  not_isLeftAmenable_of_leftZero_pair (e₁ := (⟨a⟩ : LeftZeroSemigroup α)) (e₂ := ⟨b⟩)
    (fun h ↦ hab (congrArg LeftZeroSemigroup.val h)) (fun _ ↦ rfl) (fun _ ↦ rfl)
end Semigroup
namespace Monoid
theorem isLeftAmenable_multiplicative_nat :
    Nontrivial (Multiplicative ℕ) ∧ Semigroup.IsLeftAmenable (Multiplicative ℕ) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, isLeftAmenable_of_commMonoid⟩

theorem not_isLeftAmenable_withOne_leftZeroSemigroup {α : Type u} [Nontrivial α] :
    ¬ Semigroup.IsLeftAmenable (WithOne (Semigroup.LeftZeroSemigroup α)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α; let W := WithOne (Semigroup.LeftZeroSemigroup α)
  have hleft (c : α) (x : W) : ((⟨c⟩ : Semigroup.LeftZeroSemigroup α) : W) * x =
      ((⟨c⟩ : Semigroup.LeftZeroSemigroup α) : W) := by
    induction x using WithOne.recOneCoe with
    | one => exact mul_one _
    | coe _ => rw [← WithOne.coe_mul, Semigroup.LeftZeroSemigroup.mul_eq]
  exact Semigroup.not_isLeftAmenable_of_leftZero_pair
    (e₁ := ((⟨a⟩ : Semigroup.LeftZeroSemigroup α) : W))
    (e₂ := ((⟨b⟩ : Semigroup.LeftZeroSemigroup α) : W))
    (fun h ↦ hab (congrArg Semigroup.LeftZeroSemigroup.val (WithOne.coe_inj.1 h)))
    (hleft a) (hleft b)

theorem not_isLeftAmenable_freeMonoid {α : Type u} [Nontrivial α] :
    ¬ Semigroup.IsLeftAmenable (FreeMonoid α) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine not_isLeftAmenable_of_disjoint_smul_range (X := FreeMonoid α)
    ⟨FreeMonoid.of a, FreeMonoid.of b, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw⟩; have hlist := congrArg FreeMonoid.toList hw
  simp only [smul_eq_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at hlist; exact hab hlist.1.symm
end Monoid
