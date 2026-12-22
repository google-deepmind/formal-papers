module

public import PaperLib.CategoryTheory.Enriched.QuantaleEnriched
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Cocomplete Quantale-Enriched Categories, Continuity, Adjoint Functor Theorem, and Isbell

This module develops weighted colimits and limits, completeness and cocompleteness, enriched
continuity and cocontinuity, the `V`-enriched Adjoint Functor Theorem, and the Isbell completion
over a commutative unital quantale `V`.

## Main declarations

* `CategoryTheory.QuantaleEnriched.IsWeightedColimit`,
  `CategoryTheory.QuantaleEnriched.IsWeightedLimit`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedTensor`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedCotensor`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedSup`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedInf`
* `CategoryTheory.QuantaleEnriched.IsEnrichedCocomplete`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedComplete`,
  `CategoryTheory.QuantaleEnriched.isEnrichedCocomplete_iff_isEnrichedComplete`,
  `CategoryTheory.QuantaleEnriched.isWeightedColimit_iff_discrete`,
  `CategoryTheory.QuantaleEnriched.isWeightedLimit_iff_discrete`,
  `CategoryTheory.QuantaleEnriched.completeLatticeOfEnrichedCocomplete`,
  `CategoryTheory.QuantaleEnriched.supV`, `CategoryTheory.QuantaleEnriched.infV`,
  `CategoryTheory.QuantaleEnriched.tensorV`, `CategoryTheory.QuantaleEnriched.cotensorV`,
  `CategoryTheory.QuantaleEnriched.isEnrichedCocomplete_iff_completeLattice_tensors_cotensors`,
  `CategoryTheory.QuantaleEnriched.instIsEnrichedCocompleteSelf`,
  `CategoryTheory.QuantaleEnriched.instIsEnrichedCocompleteEnrichedFunctorSelf`
* `CategoryTheory.QuantaleEnriched.IsEnrichedCocontinuous`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedContinuous`,
  `CategoryTheory.QuantaleEnriched.isEnrichedContinuous_iff_exists_left_adjoint`,
  `CategoryTheory.QuantaleEnriched.isEnrichedCocontinuous_iff_exists_right_adjoint`
* `CategoryTheory.QuantaleEnriched.IsbellCompletion`,
  `CategoryTheory.QuantaleEnriched.isbellReflector`,
  `CategoryTheory.QuantaleEnriched.isbellIncl`,
  `CategoryTheory.QuantaleEnriched.isbellEmbed`

## References

* Adriana Balan, Alexander Kurz, *An equational approach to enriched distributivity*,
  arXiv:2112.13290 (2021) (source licensed under CC BY 4.0).
-/

public section

universe v u u₁ u₂ u₃

namespace CategoryTheory.QuantaleEnriched

open CategoryTheory Opposite
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

section WeightedColimitsAndLimits

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- A `V`-enriched weighted colimit of `f : K → A` weighted by `φ : Kᵒᵖ → V` is an object
`c : A` satisfying `(c ⟶[V] a) = ⨅ k : K, φ(k) ⇨ᵣ (f k ⟶[V] a)` for all `a : A`. -/
def IsWeightedColimit {K : Type u₁} [EnrichedCategory V K] {A : Type u₂} [EnrichedCategory V A]
    (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) (c : A) : Prop :=
  ∀ a : A, (c ⟶[V] a) = ⨅ k : K, φ.obj (op k) ⇨ᵣ (f.obj k ⟶[V] a)

/-- Unfolding characterization of `IsWeightedColimit`. -/
lemma isWeightedColimit_iff {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) (c : A) :
    IsWeightedColimit φ f c ↔ ∀ a : A, (c ⟶[V] a) = ⨅ k : K, φ.obj (op k) ⇨ᵣ (f.obj k ⟶[V] a) :=
  Iff.rfl

/-- Functor-hom characterization `(c ⟶[V] a) = (φ ⟶[V] A(f -, a))` of a weighted colimit. -/
theorem isWeightedColimit_iff_natTransObj {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) (c : A) :
    IsWeightedColimit φ f c ↔
      ∀ a : A, (c ⟶[V] a) =
        (φ ⟶[V] mkDownset V (fun k ↦ f.obj k ⟶[V] a) fun k₁ k₂ ↦
          (mul_le_mul_left (eHom_le_map f k₁ k₂) _).trans
            (eHom_mul_eHom_le V (f.obj k₁) (f.obj k₂) a)) := by
  refine forall_congr' fun a ↦ ?_
  rw [downset_hom_eq_iInf]
  simp only [mkDownset_obj]

/-- Weighted colimits in a skeletal `V`-category are unique. -/
theorem IsWeightedColimit.unique {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (hA : Skeletal (ForgetEnrichment V A)) {φ : EnrichedFunctor V Kᵒᵖ V}
    {f : EnrichedFunctor V K A} {c₁ c₂ : A} (h₁ : IsWeightedColimit φ f c₁)
    (h₂ : IsWeightedColimit φ f c₂) : c₁ = c₂ := by
  rw [skeletal_forgetEnrichment_iff] at hA
  refine hA c₁ c₂ ?_ ?_
  · rw [h₁ c₂, ← h₂ c₂]; exact one_le_eHom_self V c₂
  · rw [h₂ c₁, ← h₁ c₁]; exact one_le_eHom_self V c₁

/-- A `V`-enriched weighted limit of `G : K → A` weighted by `w : K → V` is an object `l : A`
satisfying `(a ⟶[V] l) = ⨅ k : K, w k ⇨ᵣ (a ⟶[V] G k)` for all `a : A`. -/
def IsWeightedLimit {K : Type u₁} [EnrichedCategory V K] {A : Type u₂} [EnrichedCategory V A]
    (w : EnrichedFunctor V K V) (G : EnrichedFunctor V K A) (l : A) : Prop :=
  ∀ a : A, (a ⟶[V] l) = ⨅ k : K, w.obj k ⇨ᵣ (a ⟶[V] G.obj k)

/-- Unfolding characterization of `IsWeightedLimit`. -/
lemma isWeightedLimit_iff {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (w : EnrichedFunctor V K V) (G : EnrichedFunctor V K A) (l : A) :
    IsWeightedLimit w G l ↔ ∀ a : A, (a ⟶[V] l) = ⨅ k : K, w.obj k ⇨ᵣ (a ⟶[V] G.obj k) :=
  Iff.rfl

/-- Weighted limits in a skeletal `V`-category are unique. -/
theorem IsWeightedLimit.unique {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (hA : Skeletal (ForgetEnrichment V A)) {w : EnrichedFunctor V K V}
    {G : EnrichedFunctor V K A} {l₁ l₂ : A} (h₁ : IsWeightedLimit w G l₁)
    (h₂ : IsWeightedLimit w G l₂) : l₁ = l₂ := by
  rw [skeletal_forgetEnrichment_iff] at hA
  refine hA l₁ l₂ ?_ ?_
  · rw [h₂ l₁, ← h₁ l₁]; exact one_le_eHom_self V l₁
  · rw [h₁ l₂, ← h₂ l₂]; exact one_le_eHom_self V l₂

variable (V) in
/-- View an arbitrary function `f : K → V` as a `V`-downset on `DiscreteV K`. -/
noncomputable def discreteDownset {K : Type u₁} (f : K → V) : Downset V (DiscreteV K) :=
  mkDownset V (fun x ↦ f x.of) fun x y ↦ by
    by_cases h : x = y
    · subst h; simp
    · simp [h]

@[simp]
lemma discreteDownset_obj {K : Type u₁} (f : K → V) (x : (DiscreteV K)ᵒᵖ) :
    (discreteDownset V f).obj x = f x.unop.of := by
  rw [discreteDownset, mkDownset_obj]

/-- **Discrete-weight reduction for colimits**: `c` is a weighted colimit of `(φ, f)` over `K`
iff it is the weighted colimit of the underlying maps over `DiscreteV K`. -/
theorem isWeightedColimit_iff_discrete {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) (c : A) :
    IsWeightedColimit φ f c ↔
      IsWeightedColimit (discreteDownset V fun k ↦ φ.obj (op k))
        (discreteToFunctor (V := V) f.obj) c := by
  refine forall_congr' fun a ↦ ?_
  rw [← (DiscreteV.equiv K).symm.iInf_comp
    (g := fun x : DiscreteV K ↦
      (discreteDownset V fun k ↦ φ.obj (op k)).obj (op x) ⇨ᵣ
        ((discreteToFunctor (V := V) f.obj).obj x ⟶[V] a))]
  simp only [discreteDownset_obj, discreteToFunctor_obj, DiscreteV.equiv_symm_apply]

/-- **Discrete-weight reduction for limits**: `l` is a weighted limit of `(w, G)` over `K` iff it
is the weighted limit of the underlying maps over `DiscreteV K`. -/
theorem isWeightedLimit_iff_discrete {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] (w : EnrichedFunctor V K V) (G : EnrichedFunctor V K A) (l : A) :
    IsWeightedLimit w G l ↔
      IsWeightedLimit (discreteToFunctor (V := V) w.obj)
        (discreteToFunctor (V := V) G.obj) l := by
  refine forall_congr' fun a ↦ ?_
  rw [← (DiscreteV.equiv K).symm.iInf_comp
    (g := fun x : DiscreteV K ↦
      (discreteToFunctor (V := V) w.obj).obj x ⇨ᵣ
        (a ⟶[V] (discreteToFunctor (V := V) G.obj).obj x))]
  simp only [discreteToFunctor_obj, DiscreteV.equiv_symm_apply]

/-- A conical colimit (weight constantly `1`) is a least upper bound in `inducedPreorder V A`. -/
theorem IsWeightedColimit.conical_isLUB {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] {φ : EnrichedFunctor V Kᵒᵖ V} (hφ : ∀ k : K, φ.obj (op k) = 1)
    {f : EnrichedFunctor V K A} {c : A} (hc : IsWeightedColimit φ f c) :
    @IsLUB A (inducedPreorder V A).toLE (Set.range f.obj) c := by
  let _ := inducedPreorder V A
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have h := hc c
    have hle : 1 ≤ (c ⟶[V] c) := one_le_eHom_self V c
    rw [h] at hle
    exact (le_iInf_iff.mp hle k).trans_eq (by rw [hφ k, Quantale.one_rightMulResiduation])
  · intro b hb
    change 1 ≤ (c ⟶[V] b)
    rw [hc b, le_iInf_iff]
    intro k
    rw [hφ k, Quantale.one_rightMulResiduation]
    exact hb ⟨k, rfl⟩

/-- A conical limit (weight constantly `1`) is a greatest lower bound in `inducedPreorder V A`. -/
theorem IsWeightedLimit.conical_isGLB {K : Type u₁} [EnrichedCategory V K] {A : Type u₂}
    [EnrichedCategory V A] {w : EnrichedFunctor V K V} (hw : ∀ k : K, w.obj k = 1)
    {G : EnrichedFunctor V K A} {l : A} (hl : IsWeightedLimit w G l) :
    @IsGLB A (inducedPreorder V A).toLE (Set.range G.obj) l := by
  let _ := inducedPreorder V A
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have h := hl l
    have hle : 1 ≤ (l ⟶[V] l) := one_le_eHom_self V l
    rw [h] at hle
    exact (le_iInf_iff.mp hle k).trans_eq (by rw [hw k, Quantale.one_rightMulResiduation])
  · intro b hb
    change 1 ≤ (b ⟶[V] l)
    rw [hl b, le_iInf_iff]
    intro k
    rw [hw k, Quantale.one_rightMulResiduation]
    exact hb ⟨k, rfl⟩

variable (V) in
/-- Enriched tensor (copower) `v * a` characterized by `(ta ⟶[V] b) = v ⇨ᵣ (a ⟶[V] b)`. -/
def IsEnrichedTensor {A : Type u} [EnrichedCategory V A] (v : V) (a ta : A) : Prop :=
  ∀ b : A, (ta ⟶[V] b) = v ⇨ᵣ (a ⟶[V] b)

lemma isEnrichedTensor_iff {A : Type u} [EnrichedCategory V A] (v : V) (a ta : A) :
    IsEnrichedTensor V v a ta ↔ ∀ b : A, (ta ⟶[V] b) = v ⇨ᵣ (a ⟶[V] b) := Iff.rfl

variable (V) in
/-- Enriched cotensor (power) `v ▷ a` characterized by `(b ⟶[V] ca) = v ⇨ᵣ (b ⟶[V] a)`. -/
def IsEnrichedCotensor {A : Type u} [EnrichedCategory V A] (v : V) (a ca : A) : Prop :=
  ∀ b : A, (b ⟶[V] ca) = v ⇨ᵣ (b ⟶[V] a)

lemma isEnrichedCotensor_iff {A : Type u} [EnrichedCategory V A] (v : V) (a ca : A) :
    IsEnrichedCotensor V v a ca ↔ ∀ b : A, (b ⟶[V] ca) = v ⇨ᵣ (b ⟶[V] a) := Iff.rfl

variable (V) in
/-- Enriched supremum `sup_A φ` of a downset `φ : Downset V A`, i.e., `colim_φ id_A`. -/
def IsEnrichedSup {A : Type u} [EnrichedCategory V A] (φ : Downset V A) (s : A) : Prop :=
  IsWeightedColimit φ (EnrichedFunctor.id V A) s

/-- Characterization of `IsEnrichedSup V φ s` via Yoneda hom-objects. -/
theorem isEnrichedSup_iff {A : Type u} [EnrichedCategory V A] (φ : Downset V A) (s : A) :
    IsEnrichedSup V φ s ↔ ∀ a : A, (s ⟶[V] a) = (φ ⟶[V] (yonedaV V A).obj a) := by
  refine forall_congr' fun a ↦ ?_
  rw [downset_hom_eq_iInf]
  simp only [yonedaV_obj_obj, EnrichedFunctor.id_obj]

/-- Enriched suprema in a skeletal `V`-category are unique. -/
theorem IsEnrichedSup.unique {A : Type u} [EnrichedCategory V A]
    (hA : Skeletal (ForgetEnrichment V A)) {φ : Downset V A} {s₁ s₂ : A}
    (h₁ : IsEnrichedSup V φ s₁) (h₂ : IsEnrichedSup V φ s₂) : s₁ = s₂ :=
  IsWeightedColimit.unique hA h₁ h₂

variable (V) in
/-- Enriched infimum `inf_A ψ` of an upset `ψ : Upset V A`, characterized by
`(a ⟶[V] t) = ⨅ b : A, ψ(b) ⇨ᵣ (a ⟶[V] b)`. -/
def IsEnrichedInf {A : Type u} [EnrichedCategory V A] (ψ : Upset V A) (t : A) : Prop :=
  IsWeightedLimit ψ.unop (EnrichedFunctor.id V A) t

/-- Characterization of `IsEnrichedInf V ψ t` via co-Yoneda hom-objects. -/
theorem isEnrichedInf_iff {A : Type u} [EnrichedCategory V A] (ψ : Upset V A) (t : A) :
    IsEnrichedInf V ψ t ↔ ∀ a : A, (a ⟶[V] t) = ((coYonedaV V A).obj a ⟶[V] ψ) := by
  refine forall_congr' fun a ↦ ?_
  rw [upset_hom_eq_iInf]
  simp only [coYonedaV_obj_unop_obj, EnrichedFunctor.id_obj]

/-- Enriched infima in a skeletal `V`-category are unique. -/
theorem IsEnrichedInf.unique {A : Type u} [EnrichedCategory V A]
    (hA : Skeletal (ForgetEnrichment V A)) {ψ : Upset V A} {t₁ t₂ : A}
    (h₁ : IsEnrichedInf V ψ t₁) (h₂ : IsEnrichedInf V ψ t₂) : t₁ = t₂ :=
  IsWeightedLimit.unique hA h₁ h₂

/-- An enriched tensor `v * a` equals `sup_A (v * (· ⟶[V] a))`. -/
theorem isEnrichedTensor_iff_isEnrichedSup {A : Type u} [EnrichedCategory V A] (v : V) (a ta : A) :
    IsEnrichedTensor V v a ta ↔
      IsEnrichedSup V
        (mkDownset V (fun b ↦ v * (b ⟶[V] a)) fun b₁ b₂ ↦ by
          rw [mul_left_comm]
          exact mul_le_mul_right (eHom_mul_eHom_le V b₁ b₂ a) _)
        ta := by
  rw [isEnrichedTensor_iff, isEnrichedSup_iff]
  refine forall_congr' fun c ↦ ?_
  rw [downset_hom_eq_iInf]
  simp only [mkDownset_obj, yonedaV_obj_obj]
  have h : (⨅ b : A, (v * (b ⟶[V] a)) ⇨ᵣ (b ⟶[V] c)) = v ⇨ᵣ (a ⟶[V] c) := by
    calc
      (⨅ b : A, (v * (b ⟶[V] a)) ⇨ᵣ (b ⟶[V] c))
          = ⨅ b : A, v ⇨ᵣ ((b ⟶[V] a) ⇨ᵣ (b ⟶[V] c)) := by
            refine iInf_congr fun b ↦ ?_
            rw [mul_comm v (b ⟶[V] a)]
            exact (Quantale.rightMulResiduation_rightMulResiduation v (b ⟶[V] a) (b ⟶[V] c)).symm
      _ = v ⇨ᵣ ⨅ b : A, (b ⟶[V] a) ⇨ᵣ (b ⟶[V] c) := (rightMulResiduation_iInf v _).symm
      _ = v ⇨ᵣ (a ⟶[V] c) := by
          congr 1
          apply le_antisymm
          · calc
              (⨅ b : A, (b ⟶[V] a) ⇨ᵣ (b ⟶[V] c)) ≤ (a ⟶[V] a) ⇨ᵣ (a ⟶[V] c) := iInf_le _ a
              _ ≤ 1 ⇨ᵣ (a ⟶[V] c) := rightMulResiduation_mono_left (one_le_eHom_self V a) _
              _ = (a ⟶[V] c) := Quantale.one_rightMulResiduation _
          · refine le_iInf fun b ↦ ?_
            rw [Quantale.le_rightMulResiduation_iff]
            exact eHom_mul_eHom_le V b a c
  rw [h]

end WeightedColimitsAndLimits

section CocompleteAndComplete

variable (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- A `V`-category `A` is *cocomplete* if every downset `φ : Downset V A` admits an enriched
supremum `sup_A φ`. -/
class IsEnrichedCocomplete (A : Type u) [EnrichedCategory V A] : Prop where
  /-- Every `V`-downset has an enriched supremum. -/
  exists_isEnrichedSup : ∀ φ : Downset V A, ∃ s : A, IsEnrichedSup V φ s

/-- A `V`-category `A` is *complete* if every upset `ψ : Upset V A` admits an enriched infimum
`inf_A ψ`. -/
class IsEnrichedComplete (A : Type u) [EnrichedCategory V A] : Prop where
  /-- Every `V`-upset has an enriched infimum. -/
  exists_isEnrichedInf : ∀ ψ : Upset V A, ∃ t : A, IsEnrichedInf V ψ t

variable {V}

/-- A cocomplete `V`-category admits weighted colimits for arbitrary diagram domains `K` in any
universe. -/
theorem IsEnrichedCocomplete.exists_isWeightedColimit {A : Type u} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] {K : Type u₁} [EnrichedCategory V K]
    (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) :
    ∃ c : A, IsWeightedColimit φ f c := by
  obtain ⟨c, hc⟩ := IsEnrichedCocomplete.exists_isEnrichedSup ((downsetMap f).obj φ)
  refine ⟨c, fun b ↦ ?_⟩
  rw [hc b]
  calc
    (⨅ a : A, ((downsetMap f).obj φ).obj (op a) ⇨ᵣ (a ⟶[V] b))
        = ⨅ a : A, (⨆ k : K, (a ⟶[V] f.obj k) * φ.obj (op k)) ⇨ᵣ (a ⟶[V] b) := by
          simp_rw [downsetMap_obj_obj]
    _ = ⨅ a : A, ⨅ k : K, ((a ⟶[V] f.obj k) * φ.obj (op k)) ⇨ᵣ (a ⟶[V] b) := by
        simp_rw [iSup_rightMulResiduation]
    _ = ⨅ k : K, φ.obj (op k) ⇨ᵣ (⨅ a : A, (a ⟶[V] f.obj k) ⇨ᵣ (a ⟶[V] b)) := by
        rw [iInf_comm]
        refine iInf_congr fun k ↦ ?_
        rw [rightMulResiduation_iInf]
        exact iInf_congr fun a ↦ (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = ⨅ k : K, φ.obj (op k) ⇨ᵣ (f.obj k ⟶[V] b) := by
        refine iInf_congr fun k ↦ congrArg (φ.obj (op k) ⇨ᵣ ·) ?_
        apply le_antisymm
        · calc
            (⨅ a : A, (a ⟶[V] f.obj k) ⇨ᵣ (a ⟶[V] b))
                ≤ (f.obj k ⟶[V] f.obj k) ⇨ᵣ (f.obj k ⟶[V] b) := iInf_le _ (f.obj k)
            _ ≤ 1 ⇨ᵣ (f.obj k ⟶[V] b) :=
                rightMulResiduation_mono_left (one_le_eHom_self V (f.obj k)) _
            _ = (f.obj k ⟶[V] b) := Quantale.one_rightMulResiduation _
        · refine le_iInf fun a ↦ ?_
          rw [Quantale.le_rightMulResiduation_iff]
          exact eHom_mul_eHom_le V a (f.obj k) b

/-- A complete `V`-category admits weighted limits for arbitrary diagram domains `K` in any
universe. -/
theorem IsEnrichedComplete.exists_isWeightedLimit {A : Type u} [EnrichedCategory V A]
    [IsEnrichedComplete V A] {K : Type u₁} [EnrichedCategory V K]
    (w : EnrichedFunctor V K V) (G : EnrichedFunctor V K A) :
    ∃ l : A, IsWeightedLimit w G l := by
  let ψ : Upset V A := mkUpset V (fun a ↦ ⨆ k : K, (G.obj k ⟶[V] a) * w.obj k) fun a₁ a₂ ↦ by
    rw [Quantale.mul_iSup_distrib]
    refine iSup_le fun k ↦ le_iSup_of_le k ?_
    rw [← mul_assoc, mul_comm (a₁ ⟶[V] a₂) (G.obj k ⟶[V] a₁)]
    exact mul_le_mul_left (eHom_mul_eHom_le V (G.obj k) a₁ a₂) _
  obtain ⟨l, hl⟩ := IsEnrichedComplete.exists_isEnrichedInf ψ
  refine ⟨l, fun b ↦ ?_⟩
  rw [hl b]
  calc
    (⨅ a : A, ψ.unop.obj a ⇨ᵣ (b ⟶[V] a))
        = ⨅ a : A, (⨆ k : K, (G.obj k ⟶[V] a) * w.obj k) ⇨ᵣ (b ⟶[V] a) := by
          simp_rw [ψ, mkUpset_unop_obj]
    _ = ⨅ a : A, ⨅ k : K, ((G.obj k ⟶[V] a) * w.obj k) ⇨ᵣ (b ⟶[V] a) := by
        simp_rw [iSup_rightMulResiduation]
    _ = ⨅ k : K, w.obj k ⇨ᵣ (⨅ a : A, (G.obj k ⟶[V] a) ⇨ᵣ (b ⟶[V] a)) := by
        rw [iInf_comm]
        refine iInf_congr fun k ↦ ?_
        rw [rightMulResiduation_iInf]
        exact iInf_congr fun a ↦ (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = ⨅ k : K, w.obj k ⇨ᵣ (b ⟶[V] G.obj k) := by
        refine iInf_congr fun k ↦ congrArg (w.obj k ⇨ᵣ ·) ?_
        apply le_antisymm
        · calc
            (⨅ a : A, (G.obj k ⟶[V] a) ⇨ᵣ (b ⟶[V] a))
                ≤ (G.obj k ⟶[V] G.obj k) ⇨ᵣ (b ⟶[V] G.obj k) := iInf_le _ (G.obj k)
            _ ≤ 1 ⇨ᵣ (b ⟶[V] G.obj k) :=
                rightMulResiduation_mono_left (one_le_eHom_self V (G.obj k)) _
            _ = (b ⟶[V] G.obj k) := Quantale.one_rightMulResiduation _
        · refine le_iInf fun a ↦ ?_
          rw [Quantale.le_rightMulResiduation_iff, mul_comm]
          exact eHom_mul_eHom_le V b (G.obj k) a

/-- A `V`-category is complete if and only if it is cocomplete (via the Isbell adjunction). -/
theorem isEnrichedCocomplete_iff_isEnrichedComplete (A : Type u) [EnrichedCategory V A] :
    IsEnrichedCocomplete V A ↔ IsEnrichedComplete V A := by
  constructor
  · intro _
    refine ⟨fun ψ ↦ ?_⟩
    let φ : Downset V A := (isbellLower V A).obj ψ
    obtain ⟨t, ht⟩ := IsEnrichedCocomplete.exists_isEnrichedSup φ
    simp only [IsEnrichedSup, IsWeightedColimit, EnrichedFunctor.id_obj] at ht
    refine ⟨t, fun a ↦ ?_⟩
    apply le_antisymm
    · refine le_iInf fun x ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      have hx : ψ.unop.obj x ≤ (t ⟶[V] x) := by
        rw [ht x, le_iInf_iff]
        intro b
        rw [Quantale.le_rightMulResiduation_iff, mul_comm, ← Quantale.le_rightMulResiduation_iff]
        have hmem : φ.obj (op b) ≤ ψ.unop.obj x ⇨ᵣ (b ⟶[V] x) := by
          dsimp [φ]
          rw [isbellLower_obj_obj]
          exact iInf_le _ x
        exact hmem
      calc
        ψ.unop.obj x * (a ⟶[V] t) ≤ (t ⟶[V] x) * (a ⟶[V] t) := mul_le_mul_left hx _
        _ = (a ⟶[V] t) * (t ⟶[V] x) := mul_comm _ _
        _ ≤ (a ⟶[V] x) := eHom_mul_eHom_le V a t x
    · have h1 : 1 ≤ (t ⟶[V] t) := one_le_eHom_self V t
      rw [ht t, le_iInf_iff] at h1
      have ha := one_le_rightMulResiduation_iff.mp (h1 a)
      dsimp [φ] at ha
      rw [isbellLower_obj_obj] at ha
      exact ha
  · intro _
    refine ⟨fun φ ↦ ?_⟩
    let ψ : Upset V A := (isbellUpper V A).obj φ
    obtain ⟨s, hs⟩ := IsEnrichedComplete.exists_isEnrichedInf ψ
    simp only [IsEnrichedInf, IsWeightedLimit, EnrichedFunctor.id_obj] at hs
    refine ⟨s, fun a ↦ ?_⟩
    apply le_antisymm
    · refine le_iInf fun x ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      have hx : φ.obj (op x) ≤ (x ⟶[V] s) := by
        rw [hs x, le_iInf_iff]
        intro b
        rw [Quantale.le_rightMulResiduation_iff, mul_comm, ← Quantale.le_rightMulResiduation_iff]
        have hmem : ψ.unop.obj b ≤ φ.obj (op x) ⇨ᵣ (x ⟶[V] b) := by
          dsimp [ψ]
          rw [isbellUpper_obj_unop_obj]
          exact iInf_le _ x
        exact hmem
      calc
        φ.obj (op x) * (s ⟶[V] a) ≤ (x ⟶[V] s) * (s ⟶[V] a) := mul_le_mul_left hx _
        _ ≤ (x ⟶[V] a) := eHom_mul_eHom_le V x s a
    · have h1 : 1 ≤ (s ⟶[V] s) := one_le_eHom_self V s
      rw [hs s, le_iInf_iff] at h1
      have ha := one_le_rightMulResiduation_iff.mp (h1 a)
      dsimp [ψ] at ha
      rw [isbellUpper_obj_unop_obj] at ha
      exact ha

/-- Every cocomplete `V`-category is complete. -/
instance instIsEnrichedCompleteOfIsEnrichedCocomplete {A : Type u} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] : IsEnrichedComplete V A :=
  (isEnrichedCocomplete_iff_isEnrichedComplete A).mp inferInstance

end CocompleteAndComplete

section SkeletalCocomplete

/-- Chosen supremum map `sup_A : Downset V A → A` on a cocomplete `V`-category. -/
noncomputable def supV (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] :
    EnrichedFunctor V (Downset V A) A :=
  let obj : Downset V A → A :=
    fun φ ↦ Classical.choose (IsEnrichedCocomplete.exists_isEnrichedSup φ)
  have spec : ∀ φ : Downset V A, IsEnrichedSup V φ (obj φ) :=
    fun φ ↦ Classical.choose_spec (IsEnrichedCocomplete.exists_isEnrichedSup φ)
  enrichedFunctorMk obj fun φ ψ ↦ by
    rw [(spec φ) (obj ψ), le_iInf_iff]
    intro a
    rw [Quantale.le_rightMulResiduation_iff]
    have h1 : 1 ≤ (obj ψ ⟶[V] obj ψ) := one_le_eHom_self V (obj ψ)
    rw [(spec ψ) (obj ψ), le_iInf_iff] at h1
    have hψa : ψ.obj (op a) ≤ (a ⟶[V] obj ψ) := one_le_rightMulResiduation_iff.mp (h1 a)
    have hφψ : (φ ⟶[V] ψ) ≤ φ.obj (op a) ⇨ᵣ ψ.obj (op a) := by
      rw [downset_hom_eq_iInf]; exact iInf_le _ a
    calc
      φ.obj (op a) * (φ ⟶[V] ψ) ≤ φ.obj (op a) * (φ.obj (op a) ⇨ᵣ ψ.obj (op a)) :=
        mul_le_mul_right hφψ _
      _ ≤ ψ.obj (op a) := mul_rightMulResiduation_le _ _
      _ ≤ (a ⟶[V] obj ψ) := hψa

/-- Specification of `supV`: `(supV V A).obj φ` is an enriched supremum of `φ`. -/
lemma supV_spec (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] (φ : Downset V A) :
    IsEnrichedSup V φ ((supV V A).obj φ) :=
  Classical.choose_spec (IsEnrichedCocomplete.exists_isEnrichedSup φ)

/-- The supremum functor `sup_A : Downset V A → A` is left `V`-adjoint to `yonedaV V A`. -/
theorem supV_adj_yonedaV (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] :
    IsEnrichedAdjunction (supV V A) (yonedaV V A) := by
  rw [isEnrichedAdjunction_iff]
  intro φ a
  exact (isEnrichedSup_iff φ ((supV V A).obj φ)).mp (supV_spec V A φ) a

/-- Evaluating `sup_A` on a representable downset `y_A a` recovers `a` in a skeletal `V`-category.
-/
@[simp]
theorem supV_yonedaV (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (a : A) :
    (supV V A).obj ((yonedaV V A).obj a) = a := by
  have hadj := (isEnrichedAdjunction_iff V (supV V A) (yonedaV V A)).mp (supV_adj_yonedaV V A)
  rw [skeletal_forgetEnrichment_iff] at hA
  apply hA
  · rw [hadj ((yonedaV V A).obj a) a]
    exact one_le_eHom_self V ((yonedaV V A).obj a)
  · have h1 : 1 ≤ ((supV V A).obj ((yonedaV V A).obj a) ⟶[V]
        (supV V A).obj ((yonedaV V A).obj a)) := one_le_eHom_self V _
    rw [hadj, yonedaV_hom_yonedaV_eq] at h1
    exact h1

/-- Chosen infimum functor `inf_A : Upset V A → A` on a cocomplete `V`-category. -/
noncomputable def infV (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] :
    EnrichedFunctor V (Upset V A) A :=
  have _ : IsEnrichedComplete V A :=
    (isEnrichedCocomplete_iff_isEnrichedComplete A).mp inferInstance
  let obj : Upset V A → A :=
    fun ψ ↦ Classical.choose (IsEnrichedComplete.exists_isEnrichedInf ψ)
  have spec : ∀ ψ : Upset V A, IsEnrichedInf V ψ (obj ψ) :=
    fun ψ ↦ Classical.choose_spec (IsEnrichedComplete.exists_isEnrichedInf ψ)
  enrichedFunctorMk obj fun ψ₁ ψ₂ ↦ by
    rw [(spec ψ₂) (obj ψ₁), le_iInf_iff]
    intro b
    rw [Quantale.le_rightMulResiduation_iff]
    have h1 : 1 ≤ (obj ψ₁ ⟶[V] obj ψ₁) := one_le_eHom_self V (obj ψ₁)
    rw [(spec ψ₁) (obj ψ₁), le_iInf_iff] at h1
    have hψb : ψ₁.unop.obj b ≤ (obj ψ₁ ⟶[V] b) := one_le_rightMulResiduation_iff.mp (h1 b)
    have hψ12 : (ψ₁ ⟶[V] ψ₂) ≤ ψ₂.unop.obj b ⇨ᵣ ψ₁.unop.obj b := by
      rw [upset_hom_eq_iInf]; exact iInf_le _ b
    calc
      ψ₂.unop.obj b * (ψ₁ ⟶[V] ψ₂)
          ≤ ψ₂.unop.obj b * (ψ₂.unop.obj b ⇨ᵣ ψ₁.unop.obj b) := mul_le_mul_right hψ12 _
      _ ≤ ψ₁.unop.obj b := mul_rightMulResiduation_le _ _
      _ ≤ (obj ψ₁ ⟶[V] b) := hψb

/-- Specification of `infV`: `(infV V A).obj ψ` is an enriched infimum of `ψ`. -/
lemma infV_spec (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] (ψ : Upset V A) :
    IsEnrichedInf V ψ ((infV V A).obj ψ) :=
  Classical.choose_spec
    (@IsEnrichedComplete.exists_isEnrichedInf V _ _ _ A _
      ((isEnrichedCocomplete_iff_isEnrichedComplete A).mp inferInstance) ψ)

/-- The contravariant Yoneda embedding `y'_A : A → Upset V A` is left `V`-adjoint to `inf_A`. -/
theorem coYonedaV_adj_infV (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] :
    IsEnrichedAdjunction (coYonedaV V A) (infV V A) := by
  rw [isEnrichedAdjunction_iff]
  intro a ψ
  exact ((isEnrichedInf_iff ψ ((infV V A).obj ψ)).mp (infV_spec V A ψ) a).symm

/-- Evaluating `inf_A` on a representable upset `y'_A a` recovers `a` in a skeletal `V`-category.
-/
@[simp]
theorem infV_coYonedaV (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (a : A) :
    (infV V A).obj ((coYonedaV V A).obj a) = a := by
  have hadj := (isEnrichedAdjunction_iff V (coYonedaV V A) (infV V A)).mp (coYonedaV_adj_infV V A)
  rw [skeletal_forgetEnrichment_iff] at hA
  apply hA
  · let t := (infV V A).obj ((coYonedaV V A).obj a)
    have h1 : 1 ≤ (t ⟶[V] t) := one_le_eHom_self V t
    rw [← hadj, upset_hom_eq_iInf, le_iInf_iff] at h1
    have ha := h1 a
    simp only [coYonedaV_obj_unop_obj] at ha
    exact (one_le_eHom_self V a).trans (one_le_rightMulResiduation_iff.mp ha)
  · rw [← hadj a ((coYonedaV V A).obj a)]
    exact one_le_eHom_self V ((coYonedaV V A).obj a)

/-- Underlying `PartialOrder` on a skeletal `V`-category, extending `inducedPreorder V A`. -/
@[expose, instance_reducible]
def partialOrderOfSkeletal (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] (hA : Skeletal (ForgetEnrichment V A)) :
    PartialOrder A where
  __ := inducedPreorder V A
  le_antisymm a b hab hba := (skeletal_forgetEnrichment_iff A).mp hA a b hab hba

/-- Canonical `CompleteLattice` structure on any skeletal cocomplete `V`-category `A`, whose order
coincides with `inducedPreorder V A`. -/
@[expose, instance_reducible]
noncomputable def completeLatticeOfEnrichedCocomplete (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (A : Type u) [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) : CompleteLattice A :=
  let _ := Classical.propDecidable
  let po : PartialOrder A := partialOrderOfSkeletal V A hA
  let sSupFn : Set A → A := fun S ↦
    (supV V A).obj (downClosure V (fun a ↦ if a ∈ S then (1 : V) else ⊥))
  let hsSup : ∀ (S : Set A) (b : A), po.le (sSupFn S) b ↔ ∀ a ∈ S, po.le a b := by
    intro S b
    change 1 ≤ (sSupFn S ⟶[V] b) ↔ ∀ a ∈ S, 1 ≤ (a ⟶[V] b)
    rw [supV_spec V A _ b, le_iInf_iff]
    simp only [downClosure_obj, EnrichedFunctor.id_obj]
    constructor
    · intro h a ha
      have hxa := one_le_rightMulResiduation_iff.mp (h a)
      calc
        (1 : V) = 1 * 1 := (one_mul 1).symm
        _ ≤ 1 * (a ⟶[V] a) := mul_le_mul_right (one_le_eHom_self V a) 1
        _ ≤ ⨆ x : A, (if x ∈ S then (1 : V) else ⊥) * (a ⟶[V] x) :=
            le_iSup_of_le a (by simp [ha])
        _ ≤ (a ⟶[V] b) := hxa
    · intro h x
      rw [one_le_rightMulResiduation_iff]
      refine iSup_le fun a ↦ ?_
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceIte, one_mul]
        calc
          (x ⟶[V] a) = (x ⟶[V] a) * 1 := (mul_one _).symm
          _ ≤ (x ⟶[V] a) * (a ⟶[V] b) := mul_le_mul_right (h a ha) _
          _ ≤ (x ⟶[V] b) := eHom_mul_eHom_le V x a b
      · simp [ha]
  let sInfFn : Set A → A := fun S ↦ sSupFn {x : A | ∀ a ∈ S, po.le x a}
  { __ := po
    sup := fun a b ↦ sSupFn {a, b}
    le_sup_left := fun a b ↦ (hsSup {a, b} (sSupFn {a, b})).mp (po.le_refl _) a (Or.inl rfl)
    le_sup_right := fun a b ↦ (hsSup {a, b} (sSupFn {a, b})).mp (po.le_refl _) b (Or.inr rfl)
    sup_le := fun a b c hac hbc ↦ (hsSup {a, b} c).mpr fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    inf := fun a b ↦ sInfFn {a, b}
    inf_le_left := fun a b ↦ (hsSup _ a).mpr (fun _ hx ↦ hx a (Or.inl rfl))
    inf_le_right := fun a b ↦ (hsSup _ b).mpr (fun _ hx ↦ hx b (Or.inr rfl))
    le_inf := fun a b c hab hac ↦
      (hsSup _ (sInfFn {b, c})).mp (po.le_refl _) a fun x hx ↦ by
        rcases hx with rfl | rfl <;> assumption
    top := sSupFn Set.univ
    le_top := fun a ↦ (hsSup Set.univ _).mp (po.le_refl _) a (Set.mem_univ a)
    bot := sSupFn ∅
    bot_le := fun a ↦ (hsSup ∅ a).mpr fun _ hx ↦ False.elim hx
    sSup := sSupFn
    isLUB_sSup := fun S ↦
      ⟨fun a ha ↦ (hsSup S _).mp (po.le_refl _) a ha, fun _ hb ↦ (hsSup S _).mpr hb⟩
    sInf := sInfFn
    isGLB_sInf := fun S ↦
      ⟨fun a ha ↦ (hsSup _ a).mpr fun _ hx ↦ hx a ha,
        fun a ha ↦ (hsSup _ _).mp (po.le_refl _) a ha⟩ }

/-- Order relation in `completeLatticeOfEnrichedCocomplete V A hA` is `1 ≤ (a ⟶[V] b)`. -/
@[simp]
lemma completeLatticeOfEnrichedCocomplete_le_iff (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (a b : A) :
    @LE.le A (completeLatticeOfEnrichedCocomplete V A hA).toLE a b ↔ 1 ≤ (a ⟶[V] b) := Iff.rfl

section TensorCotensorFormulas

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

variable (V) in
/-- Canonical enriched tensor `v * a` in a cocomplete `V`-category `A`, constructed as
`sup_A (v * (· ⟶[V] a))`. -/
noncomputable def tensorV (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a : A) : A :=
  (supV V A).obj
    (mkDownset V (fun b ↦ v * (b ⟶[V] a)) fun b₁ b₂ ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_right (eHom_mul_eHom_le V b₁ b₂ a) _)

/-- `tensorV V A v a` is an enriched tensor of `v` and `a`. -/
theorem isEnrichedTensor_tensorV (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a : A) : IsEnrichedTensor V v a (tensorV V A v a) :=
  (isEnrichedTensor_iff_isEnrichedSup v a (tensorV V A v a)).mpr (supV_spec V A _)

/-- Hom characterization `(tensorV V A v a ⟶[V] b) = v ⇨ᵣ (a ⟶[V] b)`. -/
@[simp]
theorem tensorV_hom_eq (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a b : A) : (tensorV V A v a ⟶[V] b) = v ⇨ᵣ (a ⟶[V] b) :=
  isEnrichedTensor_tensorV A v a b

variable (V) in
/-- Characterization of an enriched cotensor `v ▷ a` as `inf_A (v * (a ⟶[V] ·))`. -/
theorem isEnrichedCotensor_iff_isEnrichedInf {A : Type u} [EnrichedCategory V A]
    (v : V) (a ca : A) :
    IsEnrichedCotensor V v a ca ↔
      IsEnrichedInf V
        (mkUpset V (fun b ↦ v * (a ⟶[V] b)) fun b₁ b₂ ↦ by
          rw [mul_left_comm]
          exact mul_le_mul_right (by rw [mul_comm]; exact eHom_mul_eHom_le V a b₁ b₂) _)
        ca := by
  rw [isEnrichedCotensor_iff, isEnrichedInf_iff]
  refine forall_congr' fun c ↦ ?_
  rw [upset_hom_eq_iInf]
  simp only [mkUpset_unop_obj, coYonedaV_obj_unop_obj]
  have h : (⨅ b : A, (v * (a ⟶[V] b)) ⇨ᵣ (c ⟶[V] b)) = v ⇨ᵣ (c ⟶[V] a) := by
    calc
      (⨅ b : A, (v * (a ⟶[V] b)) ⇨ᵣ (c ⟶[V] b))
          = ⨅ b : A, v ⇨ᵣ ((a ⟶[V] b) ⇨ᵣ (c ⟶[V] b)) := by
            refine iInf_congr fun b ↦ ?_
            rw [mul_comm v (a ⟶[V] b)]
            exact (Quantale.rightMulResiduation_rightMulResiduation v (a ⟶[V] b) (c ⟶[V] b)).symm
      _ = v ⇨ᵣ ⨅ b : A, (a ⟶[V] b) ⇨ᵣ (c ⟶[V] b) := (rightMulResiduation_iInf v _).symm
      _ = v ⇨ᵣ (c ⟶[V] a) := by
          congr 1
          apply le_antisymm
          · calc
              (⨅ b : A, (a ⟶[V] b) ⇨ᵣ (c ⟶[V] b)) ≤ (a ⟶[V] a) ⇨ᵣ (c ⟶[V] a) := iInf_le _ a
              _ ≤ 1 ⇨ᵣ (c ⟶[V] a) := rightMulResiduation_mono_left (one_le_eHom_self V a) _
              _ = (c ⟶[V] a) := Quantale.one_rightMulResiduation _
          · refine le_iInf fun b ↦ ?_
            rw [Quantale.le_rightMulResiduation_iff, mul_comm]
            exact eHom_mul_eHom_le V c a b
  rw [h]

variable (V) in
/-- Canonical enriched cotensor `v ▷ a` in a cocomplete `V`-category `A`, constructed as
`inf_A (v * (a ⟶[V] ·))`. -/
noncomputable def cotensorV (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a : A) : A :=
  (infV V A).obj
    (mkUpset V (fun b ↦ v * (a ⟶[V] b)) fun b₁ b₂ ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_right (by rw [mul_comm]; exact eHom_mul_eHom_le V a b₁ b₂) _)

/-- `cotensorV V A v a` is an enriched cotensor of `v` and `a`. -/
theorem isEnrichedCotensor_cotensorV (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a : A) : IsEnrichedCotensor V v a (cotensorV V A v a) :=
  (isEnrichedCotensor_iff_isEnrichedInf V v a (cotensorV V A v a)).mpr (infV_spec V A _)

/-- Hom characterization `(b ⟶[V] cotensorV V A v a) = v ⇨ᵣ (b ⟶[V] a)`. -/
@[simp]
theorem hom_cotensorV_eq (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a b : A) : (b ⟶[V] cotensorV V A v a) = v ⇨ᵣ (b ⟶[V] a) :=
  isEnrichedCotensor_cotensorV A v a b

/-- Adjunction equivalence `1 ≤ (tensorV V A v a ⟶[V] b) ↔ 1 ≤ (a ⟶[V] cotensorV V A v b)`. -/
theorem tensorV_le_iff_le_cotensorV {A : Type u} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (v : V) (a b : A) : 1 ≤ (tensorV V A v a ⟶[V] b) ↔ 1 ≤ (a ⟶[V] cotensorV V A v b) := by
  rw [tensorV_hom_eq, hom_cotensorV_eq]

/-- Formula for `sup_A φ` as `⨆ a, φ(a) * a` in a skeletal cocomplete `V`-category. -/
theorem supV_eq_iSup_tensorV (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (φ : Downset V A) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    (supV V A).obj φ = ⨆ a : A, tensorV V A (φ.obj (op a)) a := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  refine (skeletal_forgetEnrichment_iff A).mp hA _ _ ?_ ?_
  · rw [supV_spec V A φ, le_iInf_iff]
    intro a
    rw [Quantale.le_rightMulResiduation_iff, mul_one, ← one_le_rightMulResiduation_iff,
      ← tensorV_hom_eq]
    exact le_iSup (fun x ↦ tensorV V A (φ.obj (op x)) x) a
  · change iSup _ ≤ (supV V A).obj φ
    refine iSup_le fun a ↦ ?_
    change 1 ≤ (tensorV V A (φ.obj (op a)) a ⟶[V] (supV V A).obj φ)
    rw [tensorV_hom_eq, one_le_rightMulResiduation_iff]
    have h1 : 1 ≤ ((supV V A).obj φ ⟶[V] (supV V A).obj φ) := one_le_eHom_self V _
    rw [supV_spec V A φ, le_iInf_iff] at h1
    exact one_le_rightMulResiduation_iff.mp (h1 a)

/-- Formula for weighted limits as `⨅ k, w(k) ▷ G(k)` in a skeletal cocomplete `V`-category. -/
theorem isWeightedLimit_iff_eq_iInf_cotensorV {A : Type u} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {K : Type u₁}
    [EnrichedCategory V K] (w : EnrichedFunctor V K V) (G : EnrichedFunctor V K A) (l : A) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    IsWeightedLimit w G l ↔ l = ⨅ k : K, cotensorV V A (w.obj k) (G.obj k) := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  have hInf : IsWeightedLimit w G (⨅ k : K, cotensorV V A (w.obj k) (G.obj k)) := by
    intro a
    apply le_antisymm
    · refine le_iInf fun k ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      have hle : (⨅ j : K, cotensorV V A (w.obj j) (G.obj j)) ≤
          cotensorV V A (w.obj k) (G.obj k) := iInf_le _ k
      have hk : 1 ≤ ((⨅ j : K, cotensorV V A (w.obj j) (G.obj j)) ⟶[V]
          cotensorV V A (w.obj k) (G.obj k)) := hle
      calc
        w.obj k * (a ⟶[V] ⨅ j : K, cotensorV V A (w.obj j) (G.obj j))
            ≤ w.obj k * ((a ⟶[V] ⨅ j : K, cotensorV V A (w.obj j) (G.obj j)) * 1) := by
              rw [mul_one]
        _ ≤ w.obj k * ((a ⟶[V] ⨅ j : K, cotensorV V A (w.obj j) (G.obj j)) *
              ((⨅ j : K, cotensorV V A (w.obj j) (G.obj j)) ⟶[V]
                cotensorV V A (w.obj k) (G.obj k))) :=
            mul_le_mul_right (mul_le_mul_right hk _) _
        _ ≤ w.obj k * (a ⟶[V] cotensorV V A (w.obj k) (G.obj k)) :=
            mul_le_mul_right (eHom_mul_eHom_le V _ _ _) _
        _ = w.obj k * (w.obj k ⇨ᵣ (a ⟶[V] G.obj k)) := by rw [hom_cotensorV_eq]
        _ ≤ (a ⟶[V] G.obj k) := mul_rightMulResiduation_le _ _
    · set rhs := ⨅ k : K, w.obj k ⇨ᵣ (a ⟶[V] G.obj k)
      set infObj := ⨅ j : K, cotensorV V A (w.obj j) (G.obj j)
      have h1 : 1 ≤ rhs ⇨ᵣ (a ⟶[V] infObj) := by
        rw [one_le_rightMulResiduation_iff]
        have hta : 1 ≤ (tensorV V A rhs a ⟶[V] infObj) := by
          change tensorV V A rhs a ≤ infObj
          refine le_iInf fun k ↦ ?_
          change 1 ≤ (tensorV V A rhs a ⟶[V] cotensorV V A (w.obj k) (G.obj k))
          rw [tensorV_hom_eq, hom_cotensorV_eq, one_le_rightMulResiduation_iff,
            Quantale.le_rightMulResiduation_iff]
          have hrk : rhs ≤ w.obj k ⇨ᵣ (a ⟶[V] G.obj k) := iInf_le _ k
          calc
            w.obj k * rhs ≤ w.obj k * (w.obj k ⇨ᵣ (a ⟶[V] G.obj k)) := mul_le_mul_right hrk _
            _ ≤ (a ⟶[V] G.obj k) := mul_rightMulResiduation_le _ _
        rw [tensorV_hom_eq] at hta
        exact one_le_rightMulResiduation_iff.mp hta
      exact one_le_rightMulResiduation_iff.mp h1
  exact ⟨fun hl ↦ hl.unique hA hInf, fun h ↦ h ▸ hInf⟩

/-- In a complete lattice compatible with `1 ≤ (a ⟶[V] b)` having all cotensors, lattice joins
compute enriched conical colimits: `(sSup S ⟶[V] b) = ⨅ a ∈ S, (a ⟶[V] b)`. -/
theorem completeLattice_eHom_sSup_eq_iInf {A : Type u} [EnrichedCategory V A] [CompleteLattice A]
    (hord : ∀ a b : A, a ≤ b ↔ 1 ≤ (a ⟶[V] b))
    (hcot : ∀ (v : V) (a : A), ∃ ca : A, IsEnrichedCotensor V v a ca) (S : Set A) (b : A) :
    (sSup S ⟶[V] b) = ⨅ a ∈ S, (a ⟶[V] b) := by
  refine eq_of_forall_le_iff fun v ↦ ?_
  obtain ⟨vb, hvb⟩ := hcot v b
  have hmem : ∀ x : A, v ≤ (x ⟶[V] b) ↔ x ≤ vb := fun x ↦ by
    rw [← one_le_rightMulResiduation_iff, ← hvb x, ← hord]
  simp_rw [le_iInf_iff, hmem]
  exact sSup_le_iff

/-- In a complete lattice compatible with `1 ≤ (a ⟶[V] b)` having all tensors, lattice meets
compute enriched conical limits: `(b ⟶[V] sInf S) = ⨅ a ∈ S, (b ⟶[V] a)`. -/
theorem completeLattice_eHom_sInf_eq_iInf {A : Type u} [EnrichedCategory V A] [CompleteLattice A]
    (hord : ∀ a b : A, a ≤ b ↔ 1 ≤ (a ⟶[V] b))
    (hten : ∀ (v : V) (a : A), ∃ ta : A, IsEnrichedTensor V v a ta) (S : Set A) (b : A) :
    (b ⟶[V] sInf S) = ⨅ a ∈ S, (b ⟶[V] a) := by
  refine eq_of_forall_le_iff fun v ↦ ?_
  obtain ⟨vb, hvb⟩ := hten v b
  have hmem : ∀ x : A, v ≤ (b ⟶[V] x) ↔ vb ≤ x := fun x ↦ by
    rw [← one_le_rightMulResiduation_iff, ← hvb x, ← hord]
  simp_rw [le_iInf_iff, hmem]
  exact le_sInf_iff

/-- A skeletal `V`-category `A` is cocomplete iff its induced order supports a `CompleteLattice`
structure together with all enriched tensors and cotensors. -/
theorem isEnrichedCocomplete_iff_completeLattice_tensors_cotensors (A : Type u)
    [EnrichedCategory V A] (hA : Skeletal (ForgetEnrichment V A)) :
    IsEnrichedCocomplete V A ↔
      ∃ (_ : CompleteLattice A), (∀ a b : A, a ≤ b ↔ 1 ≤ (a ⟶[V] b)) ∧
        (∀ (v : V) (a : A), ∃ ta : A, IsEnrichedTensor V v a ta) ∧
        (∀ (v : V) (a : A), ∃ ca : A, IsEnrichedCotensor V v a ca) := by
  constructor
  · intro _
    exact ⟨completeLatticeOfEnrichedCocomplete V A hA, fun _ _ ↦ Iff.rfl,
      fun v a ↦ ⟨tensorV V A v a, isEnrichedTensor_tensorV A v a⟩,
      fun v a ↦ ⟨cotensorV V A v a, isEnrichedCotensor_cotensorV A v a⟩⟩
  · rintro ⟨cl, hord, hten, hcot⟩
    refine ⟨fun φ ↦ ?_⟩
    choose ten hten_spec using hten
    refine ⟨⨆ a : A, ten (φ.obj (op a)) a, fun b ↦ ?_⟩
    simp only [EnrichedFunctor.id_obj]
    rw [iSup, completeLattice_eHom_sSup_eq_iInf hord hcot]
    apply le_antisymm
    · refine le_iInf fun a ↦ ?_
      rw [← hten_spec (φ.obj (op a)) a b]
      exact (iInf_le _ (ten (φ.obj (op a)) a)).trans (iInf_le _ ⟨a, rfl⟩)
    · refine le_iInf₂ ?_
      rintro _ ⟨a, rfl⟩
      rw [hten_spec]
      exact iInf_le _ a

end TensorCotensorFormulas

end SkeletalCocomplete

section StandardCocompleteInstances

open CategoryTheory Opposite
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Every commutative unital quantale `V` is cocomplete as an enriched category over itself. -/
instance instIsEnrichedCocompleteSelf :
    @IsEnrichedCocomplete V _ _ _ V (MonoidalClosed.enrichedCategorySelf V) := by
  let _ := MonoidalClosed.enrichedCategorySelf V
  refine ⟨fun φ ↦ ⟨⨆ v : V, φ.obj (op v) * v, fun w ↦ ?_⟩⟩
  simp only [EnrichedFunctor.id_obj, self_hom_eq_rightMulResiduation, iSup_rightMulResiduation]
  refine iInf_congr fun v ↦ ?_
  rw [mul_comm (φ.obj (op v)) v, Quantale.rightMulResiduation_rightMulResiduation]

/-- For any `V`-category `K`, the functor category `EnrichedFunctor V K V` (in particular
`Downset V A` and `V^K`) is `V`-cocomplete. -/
instance instIsEnrichedCocompleteEnrichedFunctorSelf {K : Type u} [EnrichedCategory V K] :
    IsEnrichedCocomplete V (EnrichedFunctor V K V) := by
  refine ⟨fun Φ ↦ ?_⟩
  refine ⟨enrichedFunctorMk (fun k ↦ ⨆ F : EnrichedFunctor V K V, Φ.obj (op F) * F.obj k)
    fun k₁ k₂ ↦ ?_, fun G ↦ ?_⟩
  · rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm,
      Quantale.mul_iSup_distrib]
    refine iSup_le fun F ↦ le_iSup_of_le F ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have hF := eHom_le_map F k₁ k₂
    rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm] at hF
    exact hF
  · simp only [EnrichedFunctor.id_obj, enrichedFunctor_hom_eq_iInf, enrichedFunctorMk_obj,
      self_hom_eq_rightMulResiduation, iSup_rightMulResiduation]
    rw [iInf_comm]
    refine iInf_congr fun F ↦ ?_
    rw [rightMulResiduation_iInf]
    refine iInf_congr fun k ↦ ?_
    rw [mul_comm (Φ.obj (op F)) (F.obj k), Quantale.rightMulResiduation_rightMulResiduation]

end StandardCocompleteInstances

section ContinuityAndAdjoints

open CategoryTheory Opposite
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- A `V`-functor `F : A → B` is *cocontinuous* if it preserves all enriched suprema `sup_A φ`
(equivalently, all weighted colimits in arbitrary universes). -/
def IsEnrichedCocontinuous {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (F : EnrichedFunctor V A B) : Prop :=
  ∀ (φ : Downset V A) (c : A), IsEnrichedSup V φ c → IsWeightedColimit φ F (F.obj c)

/-- A `V`-functor `G : A → B` is *continuous* if it preserves all enriched infima `inf_A ψ`
(equivalently, all weighted limits in arbitrary universes). -/
def IsEnrichedContinuous {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (G : EnrichedFunctor V A B) : Prop :=
  ∀ (ψ : Upset V A) (l : A), IsEnrichedInf V ψ l → IsWeightedLimit ψ.unop G (G.obj l)

lemma isEnrichedCocontinuous_iff {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (F : EnrichedFunctor V A B) :
    IsEnrichedCocontinuous F ↔
      ∀ (φ : Downset V A) (c : A), IsEnrichedSup V φ c → IsWeightedColimit φ F (F.obj c) :=
  Iff.rfl

lemma isEnrichedContinuous_iff {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (G : EnrichedFunctor V A B) :
    IsEnrichedContinuous G ↔
      ∀ (ψ : Upset V A) (l : A), IsEnrichedInf V ψ l → IsWeightedLimit ψ.unop G (G.obj l) :=
  Iff.rfl

private lemma iInf_eHom_rightMulResiduation_fun {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] (F : EnrichedFunctor V A B) (a₀ : A) (b : B) :
    (⨅ x : A, (x ⟶[V] a₀) ⇨ᵣ (F.obj x ⟶[V] b)) = (F.obj a₀ ⟶[V] b) := by
  apply le_antisymm
  · calc
      (⨅ x : A, (x ⟶[V] a₀) ⇨ᵣ (F.obj x ⟶[V] b))
          ≤ (a₀ ⟶[V] a₀) ⇨ᵣ (F.obj a₀ ⟶[V] b) := iInf_le _ a₀
      _ ≤ 1 ⇨ᵣ (F.obj a₀ ⟶[V] b) := rightMulResiduation_mono_left (one_le_eHom_self V a₀) _
      _ = (F.obj a₀ ⟶[V] b) := Quantale.one_rightMulResiduation _
  · refine le_iInf fun x ↦ ?_
    rw [Quantale.le_rightMulResiduation_iff]
    exact (mul_le_mul_left (eHom_le_map F x a₀) _).trans (eHom_mul_eHom_le V _ _ _)

private lemma iInf_fun_eHom_rightMulResiduation {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] (G : EnrichedFunctor V A B) (a₀ : A) (b : B) :
    (⨅ x : A, (a₀ ⟶[V] x) ⇨ᵣ (b ⟶[V] G.obj x)) = (b ⟶[V] G.obj a₀) := by
  apply le_antisymm
  · calc
      (⨅ x : A, (a₀ ⟶[V] x) ⇨ᵣ (b ⟶[V] G.obj x))
          ≤ (a₀ ⟶[V] a₀) ⇨ᵣ (b ⟶[V] G.obj a₀) := iInf_le _ a₀
      _ ≤ 1 ⇨ᵣ (b ⟶[V] G.obj a₀) := rightMulResiduation_mono_left (one_le_eHom_self V a₀) _
      _ = (b ⟶[V] G.obj a₀) := Quantale.one_rightMulResiduation _
  · refine le_iInf fun x ↦ ?_
    rw [Quantale.le_rightMulResiduation_iff, mul_comm]
    exact (mul_le_mul_right (eHom_le_map G a₀ x) _).trans (eHom_mul_eHom_le V _ _ _)

private lemma iInf_downsetMap_rightMulResiduation {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] {K : Type u₃} [EnrichedCategory V K]
    (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) (G : EnrichedFunctor V A B)
    (b : B) :
    (⨅ x : A, ((downsetMap f).obj φ).obj (op x) ⇨ᵣ (G.obj x ⟶[V] b)) =
      ⨅ k : K, φ.obj (op k) ⇨ᵣ (G.obj (f.obj k) ⟶[V] b) := by
  simp only [downsetMap_obj_obj, iSup_rightMulResiduation]
  rw [iInf_comm]
  refine iInf_congr fun k ↦ ?_
  calc
    (⨅ x : A, ((x ⟶[V] f.obj k) * φ.obj (op k)) ⇨ᵣ (G.obj x ⟶[V] b))
        = ⨅ x : A, φ.obj (op k) ⇨ᵣ ((x ⟶[V] f.obj k) ⇨ᵣ (G.obj x ⟶[V] b)) :=
          iInf_congr fun x ↦ (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = φ.obj (op k) ⇨ᵣ ⨅ x : A, (x ⟶[V] f.obj k) ⇨ᵣ (G.obj x ⟶[V] b) :=
        (rightMulResiduation_iInf _ _).symm
    _ = φ.obj (op k) ⇨ᵣ (G.obj (f.obj k) ⟶[V] b) := by
        rw [iInf_eHom_rightMulResiduation_fun]

/-- An enriched cocontinuous `V`-functor preserves all weighted colimits indexed over arbitrary
domains `K : Type u₃` in any universe. -/
theorem IsEnrichedCocontinuous.preserves_isWeightedColimit {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] {F : EnrichedFunctor V A B}
    (hF : IsEnrichedCocontinuous F) {K : Type u₃} [EnrichedCategory V K]
    (φ : EnrichedFunctor V Kᵒᵖ V) (f : EnrichedFunctor V K A) (c : A)
    (hc : IsWeightedColimit φ f c) : IsWeightedColimit φ (f.comp V F) (F.obj c) := by
  have hSup : IsEnrichedSup V ((downsetMap f).obj φ) c := fun a ↦ by
    rw [hc a, iInf_downsetMap_rightMulResiduation φ f (EnrichedFunctor.id V A) a]
    rfl
  intro b
  rw [hF _ c hSup b, iInf_downsetMap_rightMulResiduation φ f F b]
  rfl

/-- Equivalence between `IsEnrichedCocontinuous F` and preservation of all weighted colimits
indexed by categories in `Type u₁`. -/
theorem isEnrichedCocontinuous_iff_all {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (F : EnrichedFunctor V A B) :
    IsEnrichedCocontinuous F ↔
      ∀ {K : Type u₁} [EnrichedCategory V K] (φ : EnrichedFunctor V Kᵒᵖ V)
        (f : EnrichedFunctor V K A) (c : A),
        IsWeightedColimit φ f c → IsWeightedColimit φ (f.comp V F) (F.obj c) := by
  refine ⟨fun hF _ _ φ f c hc ↦ hF.preserves_isWeightedColimit φ f c hc, fun h φ c hc ↦ ?_⟩
  have h1 := h φ (EnrichedFunctor.id V A) c hc
  rwa [show (EnrichedFunctor.id V A).comp V F = F from enrichedFunctor_ext_obj fun _ ↦ rfl] at h1

private lemma iInf_upset_weightedLimit_eq {A : Type u₁} [EnrichedCategory V A]
    {K : Type u₃} [EnrichedCategory V K] (w : EnrichedFunctor V K V) (f : EnrichedFunctor V K A)
    {C : Type u₂} [EnrichedCategory V C] (H : EnrichedFunctor V A C) (b : C) :
    (⨅ x : A, (⨆ k : K, (f.obj k ⟶[V] x) * w.obj k) ⇨ᵣ (b ⟶[V] H.obj x)) =
      ⨅ k : K, w.obj k ⇨ᵣ (b ⟶[V] H.obj (f.obj k)) := by
  simp only [iSup_rightMulResiduation]
  rw [iInf_comm]
  refine iInf_congr fun k ↦ ?_
  calc
    (⨅ x : A, ((f.obj k ⟶[V] x) * w.obj k) ⇨ᵣ (b ⟶[V] H.obj x))
        = ⨅ x : A, w.obj k ⇨ᵣ ((f.obj k ⟶[V] x) ⇨ᵣ (b ⟶[V] H.obj x)) :=
          iInf_congr fun x ↦ (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = w.obj k ⇨ᵣ ⨅ x : A, (f.obj k ⟶[V] x) ⇨ᵣ (b ⟶[V] H.obj x) :=
        (rightMulResiduation_iInf _ _).symm
    _ = w.obj k ⇨ᵣ (b ⟶[V] H.obj (f.obj k)) := by
        rw [iInf_fun_eHom_rightMulResiduation]

/-- An enriched continuous `V`-functor preserves all weighted limits indexed over arbitrary
domains `K : Type u₃` in any universe. -/
theorem IsEnrichedContinuous.preserves_isWeightedLimit {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] {G : EnrichedFunctor V A B}
    (hG : IsEnrichedContinuous G) {K : Type u₃} [EnrichedCategory V K]
    (w : EnrichedFunctor V K V) (f : EnrichedFunctor V K A) (l : A)
    (hl : IsWeightedLimit w f l) : IsWeightedLimit w (f.comp V G) (G.obj l) := by
  let ψ : Upset V A := mkUpset V (fun a ↦ ⨆ k : K, (f.obj k ⟶[V] a) * w.obj k) fun a₁ a₂ ↦ by
    rw [Quantale.mul_iSup_distrib]
    refine iSup_le fun k ↦ le_iSup_of_le k ?_
    rw [← mul_assoc, mul_comm (a₁ ⟶[V] a₂) (f.obj k ⟶[V] a₁)]
    exact mul_le_mul_left (eHom_mul_eHom_le V (f.obj k) a₁ a₂) _
  have hInf : IsEnrichedInf V ψ l := fun a ↦ by
    have heq := iInf_upset_weightedLimit_eq w f (EnrichedFunctor.id V A) a
    simp only [EnrichedFunctor.id_obj] at heq
    simp only [ψ, mkUpset_unop_obj, EnrichedFunctor.id_obj]
    exact (hl a).trans heq.symm
  intro b
  have h1 := hG ψ l hInf b
  simp only [ψ, mkUpset_unop_obj] at h1
  rw [h1, iInf_upset_weightedLimit_eq]
  rfl

/-- Equivalence between `IsEnrichedContinuous G` and preservation of all weighted limits indexed
by categories in `Type u₁`. -/
theorem isEnrichedContinuous_iff_all {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (G : EnrichedFunctor V A B) :
    IsEnrichedContinuous G ↔
      ∀ {K : Type u₁} [EnrichedCategory V K] (w : EnrichedFunctor V K V)
        (f : EnrichedFunctor V K A) (l : A),
        IsWeightedLimit w f l → IsWeightedLimit w (f.comp V G) (G.obj l) := by
  refine ⟨fun hG _ _ w f l hl ↦ hG.preserves_isWeightedLimit w f l hl, fun h ψ l hl ↦ ?_⟩
  have h1 := h ψ.unop (EnrichedFunctor.id V A) l hl
  rwa [show (EnrichedFunctor.id V A).comp V G = G from enrichedFunctor_ext_obj fun _ ↦ rfl] at h1

theorem IsEnrichedCocontinuous.id (A : Type u) [EnrichedCategory V A] :
    IsEnrichedCocontinuous (EnrichedFunctor.id V A) := fun _ _ hc ↦ hc

theorem IsEnrichedContinuous.id (A : Type u) [EnrichedCategory V A] :
    IsEnrichedContinuous (EnrichedFunctor.id V A) := fun _ _ hl ↦ hl

theorem IsEnrichedCocontinuous.comp {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] {C : Type u₃} [EnrichedCategory V C] {F : EnrichedFunctor V A B}
    {G : EnrichedFunctor V B C} (hF : IsEnrichedCocontinuous F) (hG : IsEnrichedCocontinuous G) :
    IsEnrichedCocontinuous (F.comp V G) := fun φ c hc ↦ by
  simpa using hG.preserves_isWeightedColimit φ F (F.obj c) (hF φ c hc)

theorem IsEnrichedContinuous.comp {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] {C : Type u₃} [EnrichedCategory V C] {F : EnrichedFunctor V A B}
    {G : EnrichedFunctor V B C} (hF : IsEnrichedContinuous F) (hG : IsEnrichedContinuous G) :
    IsEnrichedContinuous (F.comp V G) := fun ψ l hl ↦ by
  simpa using hG.preserves_isWeightedLimit ψ.unop F (F.obj l) (hF ψ l hl)

/-- Left `V`-adjoints are cocontinuous. -/
theorem IsEnrichedAdjunction.isEnrichedCocontinuous {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] {L : EnrichedFunctor V A B} {R : EnrichedFunctor V B A}
    (hadj : IsEnrichedAdjunction L R) : IsEnrichedCocontinuous L := by
  have h := (isEnrichedAdjunction_iff V L R).mp hadj
  intro φ c hc b
  rw [h c b, hc (R.obj b)]
  refine iInf_congr fun a ↦ ?_
  rw [EnrichedFunctor.id_obj, h a b]

/-- Right `V`-adjoints are continuous. -/
theorem IsEnrichedAdjunction.isEnrichedContinuous {A : Type u₁} [EnrichedCategory V A]
    {B : Type u₂} [EnrichedCategory V B] {L : EnrichedFunctor V A B} {R : EnrichedFunctor V B A}
    (hadj : IsEnrichedAdjunction L R) : IsEnrichedContinuous R := by
  have h := (isEnrichedAdjunction_iff V L R).mp hadj
  intro ψ l hl a
  rw [← h a l, hl (L.obj a)]
  refine iInf_congr fun b ↦ ?_
  rw [EnrichedFunctor.id_obj, h a b]

/-- **`V`-Adjoint Functor Theorem (cocompleteness / cocontinuity)**: a `V`-functor `F : A → B` out
of a cocomplete `V`-category is cocontinuous if and only if it admits a right `V`-adjoint. -/
theorem isEnrichedCocontinuous_iff_exists_right_adjoint {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] {B : Type u₂} [EnrichedCategory V B] (F : EnrichedFunctor V A B) :
    IsEnrichedCocontinuous F ↔ ∃ R : EnrichedFunctor V B A, IsEnrichedAdjunction F R := by
  refine ⟨fun hF ↦ ?_, fun ⟨_, hadj⟩ ↦ hadj.isEnrichedCocontinuous⟩
  let ψ : B → Downset V A := fun b ↦
    mkDownset V (fun a ↦ F.obj a ⟶[V] b) fun a₁ a₂ ↦
      (mul_le_mul_left (eHom_le_map F a₁ a₂) _).trans (eHom_mul_eHom_le V _ _ _)
  let R : EnrichedFunctor V B A :=
    enrichedFunctorMk (fun b ↦ (supV V A).obj (ψ b)) fun b₁ b₂ ↦ by
      rw [supV_spec V A (ψ b₁) ((supV V A).obj (ψ b₂)), le_iInf_iff]
      intro a
      rw [Quantale.le_rightMulResiduation_iff]
      have h1 : 1 ≤ ((supV V A).obj (ψ b₂) ⟶[V] (supV V A).obj (ψ b₂)) := one_le_eHom_self V _
      rw [supV_spec V A (ψ b₂), le_iInf_iff] at h1
      have ha := one_le_rightMulResiduation_iff.mp (h1 a)
      simp only [ψ, mkDownset_obj, EnrichedFunctor.id_obj] at ha ⊢
      exact (eHom_mul_eHom_le V (F.obj a) b₁ b₂).trans ha
  refine ⟨R, ?_⟩
  rw [isEnrichedAdjunction_iff_unit_counit]
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have h1 : 1 ≤ (R.obj (F.obj a) ⟶[V] R.obj (F.obj a)) := one_le_eHom_self V _
    dsimp only [R, enrichedFunctorMk_obj] at h1 ⊢
    rw [supV_spec V A (ψ (F.obj a)), le_iInf_iff] at h1
    have ha := one_le_rightMulResiduation_iff.mp (h1 a)
    simp only [ψ, mkDownset_obj, EnrichedFunctor.id_obj] at ha
    exact (one_le_eHom_self V (F.obj a)).trans ha
  · rw [hF (ψ b) (R.obj b) (supV_spec V A (ψ b)) b, le_iInf_iff]
    intro a
    simp only [ψ, mkDownset_obj]
    exact rightMulResiduation_self _

/-- **`V`-Adjoint Functor Theorem (completeness / continuity)**: a `V`-functor `G : A → B` out of
a cocomplete (equivalently complete) `V`-category is continuous if and only if it admits a left
`V`-adjoint. -/
theorem isEnrichedContinuous_iff_exists_left_adjoint {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] {B : Type u₂} [EnrichedCategory V B] (G : EnrichedFunctor V A B) :
    IsEnrichedContinuous G ↔ ∃ L : EnrichedFunctor V B A, IsEnrichedAdjunction L G := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, hadj⟩ ↦ hadj.isEnrichedContinuous⟩
  let χ : B → Upset V A := fun b ↦
    mkUpset V (fun a ↦ b ⟶[V] G.obj a) fun a₁ a₂ ↦ by
      rw [mul_comm]
      exact (mul_le_mul_right (eHom_le_map G a₁ a₂) _).trans (eHom_mul_eHom_le V _ _ _)
  let L : EnrichedFunctor V B A :=
    enrichedFunctorMk (fun b ↦ (infV V A).obj (χ b)) fun b₁ b₂ ↦ by
      rw [infV_spec V A (χ b₂) ((infV V A).obj (χ b₁)), le_iInf_iff]
      intro a
      rw [Quantale.le_rightMulResiduation_iff]
      have h1 : 1 ≤ ((infV V A).obj (χ b₁) ⟶[V] (infV V A).obj (χ b₁)) := one_le_eHom_self V _
      rw [infV_spec V A (χ b₁), le_iInf_iff] at h1
      have ha := one_le_rightMulResiduation_iff.mp (h1 a)
      simp only [χ, mkUpset_unop_obj, EnrichedFunctor.id_obj] at ha ⊢
      rw [mul_comm]
      exact (eHom_mul_eHom_le V b₁ b₂ (G.obj a)).trans ha
  refine ⟨L, ?_⟩
  rw [isEnrichedAdjunction_iff_unit_counit]
  refine ⟨fun b ↦ ?_, fun a ↦ ?_⟩
  · rw [hG (χ b) (L.obj b) (infV_spec V A (χ b)) b, le_iInf_iff]
    intro a
    simp only [χ, mkUpset_unop_obj]
    exact rightMulResiduation_self _
  · have h1 : 1 ≤ (L.obj (G.obj a) ⟶[V] L.obj (G.obj a)) := one_le_eHom_self V _
    dsimp only [L, enrichedFunctorMk_obj] at h1 ⊢
    rw [infV_spec V A (χ (G.obj a)), le_iInf_iff] at h1
    have ha := one_le_rightMulResiduation_iff.mp (h1 a)
    simp only [χ, mkUpset_unop_obj, EnrichedFunctor.id_obj] at ha
    exact (one_le_eHom_self V (G.obj a)).trans ha

/-- A cocontinuous `V`-functor between skeletal cocomplete `V`-categories commutes with `supV`. -/
theorem IsEnrichedCocontinuous.map_supV {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] {B : Type u₂} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) {F : EnrichedFunctor V A B}
    (hF : IsEnrichedCocontinuous F) (φ : Downset V A) :
    F.obj ((supV V A).obj φ) = (supV V B).obj ((downsetMap F).obj φ) := by
  have h1 : IsWeightedColimit φ F (F.obj ((supV V A).obj φ)) :=
    hF φ ((supV V A).obj φ) (supV_spec V A φ)
  have h2 : IsWeightedColimit φ F ((supV V B).obj ((downsetMap F).obj φ)) := fun b ↦ by
    rw [supV_spec V B ((downsetMap F).obj φ) b,
      iInf_downsetMap_rightMulResiduation φ F (EnrichedFunctor.id V B) b]
    rfl
  exact h1.unique hB h2

/-- A cocontinuous `V`-functor between skeletal cocomplete `V`-categories preserves `tensorV`. -/
theorem IsEnrichedCocontinuous.map_tensorV {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] {B : Type u₂} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) {F : EnrichedFunctor V A B}
    (hF : IsEnrichedCocontinuous F) (v : V) (a : A) :
    F.obj (tensorV V A v a) = tensorV V B v (F.obj a) := by
  obtain ⟨R, hadj⟩ := (isEnrichedCocontinuous_iff_exists_right_adjoint F).mp hF
  have h := (isEnrichedAdjunction_iff V F R).mp hadj
  have h1 : IsEnrichedTensor V v (F.obj a) (F.obj (tensorV V A v a)) := fun b ↦ by
    rw [h (tensorV V A v a) b, tensorV_hom_eq, h a b]
  have h2 := isEnrichedTensor_tensorV B v (F.obj a)
  rw [skeletal_forgetEnrichment_iff] at hB
  apply hB
  · rw [h1 (tensorV V B v (F.obj a)), ← h2 (tensorV V B v (F.obj a))]
    exact one_le_eHom_self V _
  · rw [h2 (F.obj (tensorV V A v a)), ← h1 (F.obj (tensorV V A v a))]
    exact one_le_eHom_self V _

/-- A continuous `V`-functor between skeletal cocomplete `V`-categories preserves `cotensorV`. -/
theorem IsEnrichedContinuous.map_cotensorV {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] {B : Type u₂} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) {G : EnrichedFunctor V A B}
    (hG : IsEnrichedContinuous G) (v : V) (a : A) :
    G.obj (cotensorV V A v a) = cotensorV V B v (G.obj a) := by
  obtain ⟨L, hadj⟩ := (isEnrichedContinuous_iff_exists_left_adjoint G).mp hG
  have h := (isEnrichedAdjunction_iff V L G).mp hadj
  have h1 : IsEnrichedCotensor V v (G.obj a) (G.obj (cotensorV V A v a)) := fun b ↦ by
    rw [← h b (cotensorV V A v a), hom_cotensorV_eq, h b a]
  have h2 := isEnrichedCotensor_cotensorV B v (G.obj a)
  rw [skeletal_forgetEnrichment_iff] at hB
  apply hB
  · rw [h2 (G.obj (cotensorV V A v a)), ← h1 (G.obj (cotensorV V A v a))]
    exact one_le_eHom_self V _
  · rw [h1 (cotensorV V B v (G.obj a)), ← h2 (cotensorV V B v (G.obj a))]
    exact one_le_eHom_self V _

/-- A cocontinuous `V`-functor between skeletal cocomplete `V`-categories preserves `sSup`. -/
theorem IsEnrichedCocontinuous.map_sSup {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {F : EnrichedFunctor V A B} (hF : IsEnrichedCocontinuous F) (S : Set A) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    let _ := completeLatticeOfEnrichedCocomplete V B hB
    F.obj (sSup S) = sSup (F.obj '' S) := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  obtain ⟨R, hadj⟩ := (isEnrichedCocontinuous_iff_exists_right_adjoint F).mp hF
  have h := (isEnrichedAdjunction_iff V F R).mp hadj
  refine le_antisymm ?_ ?_
  · change 1 ≤ (F.obj (sSup S) ⟶[V] sSup (F.obj '' S))
    rw [h]
    change sSup S ≤ R.obj (sSup (F.obj '' S))
    refine sSup_le fun a ha ↦ ?_
    change 1 ≤ (a ⟶[V] R.obj (sSup (F.obj '' S)))
    rw [← h]
    change F.obj a ≤ sSup (F.obj '' S)
    exact le_sSup ⟨a, ha, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    have hle : a ≤ sSup S := le_sSup ha
    change 1 ≤ (a ⟶[V] sSup S) at hle
    exact hle.trans (eHom_le_map F a (sSup S))

/-- A continuous `V`-functor between skeletal cocomplete `V`-categories preserves `sInf`. -/
theorem IsEnrichedContinuous.map_sInf {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {G : EnrichedFunctor V A B} (hG : IsEnrichedContinuous G) (S : Set A) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    let _ := completeLatticeOfEnrichedCocomplete V B hB
    G.obj (sInf S) = sInf (G.obj '' S) := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  obtain ⟨L, hadj⟩ := (isEnrichedContinuous_iff_exists_left_adjoint G).mp hG
  have h := (isEnrichedAdjunction_iff V L G).mp hadj
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    have hle : sInf S ≤ a := sInf_le ha
    change 1 ≤ (sInf S ⟶[V] a) at hle
    exact hle.trans (eHom_le_map G (sInf S) a)
  · change 1 ≤ (sInf (G.obj '' S) ⟶[V] G.obj (sInf S))
    rw [← h]
    change L.obj (sInf (G.obj '' S)) ≤ sInf S
    refine le_sInf fun a ha ↦ ?_
    change 1 ≤ (L.obj (sInf (G.obj '' S)) ⟶[V] a)
    rw [h]
    change sInf (G.obj '' S) ≤ G.obj a
    exact sInf_le ⟨a, ha, rfl⟩

/-- Conversely, preserving `sSup` and `tensorV` implies `IsEnrichedCocontinuous`. -/
theorem isEnrichedCocontinuous_of_preserves_sSup_tensorV {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {F : EnrichedFunctor V A B}
    (hs : let _ := completeLatticeOfEnrichedCocomplete V A hA
      let _ := completeLatticeOfEnrichedCocomplete V B hB
      ∀ S : Set A, F.obj (sSup S) = sSup (F.obj '' S))
    (ht : ∀ (v : V) (a : A), F.obj (tensorV V A v a) = tensorV V B v (F.obj a)) :
    IsEnrichedCocontinuous F := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  intro φ c hc b
  have hce : c = (supV V A).obj φ := hc.unique hA (supV_spec V A φ)
  rw [hce, supV_eq_iSup_tensorV A hA φ, iSup, hs]
  have hhom := completeLattice_eHom_sSup_eq_iInf (V := V) (A := B) (fun _ _ ↦ Iff.rfl)
    (fun w x ↦ ⟨cotensorV V B w x, isEnrichedCotensor_cotensorV B w x⟩)
  rw [hhom]
  apply le_antisymm
  · refine le_iInf fun a ↦ ?_
    rw [← tensorV_hom_eq B (φ.obj (op a)) (F.obj a) b, ← ht]
    exact iInf₂_le (F.obj (tensorV V A (φ.obj (op a)) a)) ⟨_, ⟨a, rfl⟩, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [ht, tensorV_hom_eq]
    exact iInf_le _ a

/-- Conversely, preserving `sInf` and `cotensorV` implies `IsEnrichedContinuous`. -/
theorem isEnrichedContinuous_of_preserves_sInf_cotensorV {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {G : EnrichedFunctor V A B}
    (hi : let _ := completeLatticeOfEnrichedCocomplete V A hA
      let _ := completeLatticeOfEnrichedCocomplete V B hB
      ∀ S : Set A, G.obj (sInf S) = sInf (G.obj '' S))
    (hc : ∀ (v : V) (a : A), G.obj (cotensorV V A v a) = cotensorV V B v (G.obj a)) :
    IsEnrichedContinuous G := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  intro ψ l hl b
  have hle : l = ⨅ a : A, cotensorV V A (ψ.unop.obj a) a :=
    (isWeightedLimit_iff_eq_iInf_cotensorV (A := A) hA ψ.unop (EnrichedFunctor.id V A) l).mp hl
  rw [hle, iInf, hi]
  have hhom := completeLattice_eHom_sInf_eq_iInf (V := V) (A := B) (fun _ _ ↦ Iff.rfl)
    (fun w x ↦ ⟨tensorV V B w x, isEnrichedTensor_tensorV B w x⟩)
  rw [hhom]
  apply le_antisymm
  · refine le_iInf fun a ↦ ?_
    rw [← hom_cotensorV_eq B (ψ.unop.obj a) (G.obj a) b, ← hc]
    exact (iInf_le _ (G.obj (cotensorV V A (ψ.unop.obj a) a))).trans (iInf_le _ ⟨_, ⟨a, rfl⟩, rfl⟩)
  · refine le_iInf₂ ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [hc, hom_cotensorV_eq]
    exact iInf_le _ a

end ContinuityAndAdjoints

section IsbellCompletionSection

open CategoryTheory Opposite
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

variable (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- The **Isbell completion** (MacNeille / tight-span completion) of a `V`-category `A`,
consisting of the fixed points `↓(↑φ) = φ` of the Isbell adjunction in `Downset V A`. -/
@[ext]
structure IsbellCompletion (A : Type u) [EnrichedCategory V A] : Type (max v u) where
  /-- Underlying `V`-downset on `A`. -/
  val : Downset V A
  /-- Fixed-point property `↓(↑val) = val`. -/
  fixed : (isbellLower V A).obj ((isbellUpper V A).obj val) = val

/-- `V`-enriched category structure on `IsbellCompletion V A` as a full subcategory of
`Downset V A`. -/
@[expose, instance_reducible]
noncomputable def instEnrichedCategoryIsbellCompletion (A : Type u) [EnrichedCategory V A] :
    EnrichedCategory V (IsbellCompletion V A) :=
  ofQuantaleHom (fun x y : IsbellCompletion V A ↦ (x.val ⟶[V] y.val))
    (fun x ↦ one_le_eHom_self V x.val)
    (fun x y z ↦ eHom_mul_eHom_le V x.val y.val z.val)

attribute [scoped instance] instEnrichedCategoryIsbellCompletion

@[simp]
lemma isbellCompletion_hom {A : Type u} [EnrichedCategory V A] (x y : IsbellCompletion V A) :
    (x ⟶[V] y) = (x.val ⟶[V] y.val) := by rfl

/-- `IsbellCompletion V A` is skeletal. -/
theorem skeletal_forgetEnrichment_isbellCompletion (A : Type u) [EnrichedCategory V A] :
    Skeletal (ForgetEnrichment V (IsbellCompletion V A)) := by
  rw [skeletal_forgetEnrichment_iff]
  intro x y hxy hyx
  exact IsbellCompletion.ext ((skeletal_forgetEnrichment_iff (Downset V A)).mp
    (skeletal_forgetEnrichment_enrichedFunctor (V := V) skeletal_forgetEnrichment_self)
      x.val y.val hxy hyx)

private lemma isbellUpper_isbellLower_isbellUpper {A : Type u} [EnrichedCategory V A]
    (φ : Downset V A) :
    (isbellUpper V A).obj ((isbellLower V A).obj ((isbellUpper V A).obj φ)) =
      (isbellUpper V A).obj φ := by
  have h := (isEnrichedAdjunction_iff_unit_counit V (isbellUpper V A) (isbellLower V A)).mp
    (isbellAdjunction V A)
  refine (skeletal_forgetEnrichment_iff (Upset V A)).mp
    (skeletal_forgetEnrichment_op
      (skeletal_forgetEnrichment_enrichedFunctor (V := V) skeletal_forgetEnrichment_self)) _ _ ?_ ?_
  · exact h.2 ((isbellUpper V A).obj φ)
  · exact (h.1 φ).trans (eHom_le_map (isbellUpper V A) _ _)

/-- Full inclusion `IsbellCompletion V A ↪ Downset V A`. -/
noncomputable def isbellIncl (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V (IsbellCompletion V A) (Downset V A) :=
  enrichedFunctorMk IsbellCompletion.val fun _ _ ↦ le_rfl

@[simp]
lemma isbellIncl_obj {A : Type u} [EnrichedCategory V A] (x : IsbellCompletion V A) :
    (isbellIncl V A).obj x = x.val := by rfl

/-- Isbell closure / reflector `Downset V A → IsbellCompletion V A`, `φ ↦ ↓(↑φ)`. -/
noncomputable def isbellReflector (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V (Downset V A) (IsbellCompletion V A) :=
  enrichedFunctorMk
    (fun φ ↦ ⟨(isbellLower V A).obj ((isbellUpper V A).obj φ),
      congrArg (isbellLower V A).obj (isbellUpper_isbellLower_isbellUpper V φ)⟩)
    fun φ ψ ↦ (eHom_le_map (isbellUpper V A) φ ψ).trans (eHom_le_map (isbellLower V A) _ _)

@[simp]
lemma isbellReflector_obj_val {A : Type u} [EnrichedCategory V A] (φ : Downset V A) :
    ((isbellReflector V A).obj φ).val = (isbellLower V A).obj ((isbellUpper V A).obj φ) := by rfl

/-- The reflector `isbellReflector V A` is left `V`-adjoint to `isbellIncl V A`. -/
theorem isbellReflector_adj_isbellIncl (A : Type u) [EnrichedCategory V A] :
    IsEnrichedAdjunction (isbellReflector V A) (isbellIncl V A) := by
  rw [isEnrichedAdjunction_iff_unit_counit]
  have h := (isEnrichedAdjunction_iff_unit_counit V (isbellUpper V A) (isbellLower V A)).mp
    (isbellAdjunction V A)
  refine ⟨fun φ ↦ h.1 φ, fun x ↦ ?_⟩
  change 1 ≤ (((isbellReflector V A).obj x.val).val ⟶[V] x.val)
  rw [isbellReflector_obj_val, x.fixed]
  exact one_le_eHom_self V x.val

/-- `IsbellCompletion V A` is cocomplete (and hence complete). -/
instance instIsEnrichedCocompleteIsbellCompletion (A : Type u) [EnrichedCategory V A] :
    IsEnrichedCocomplete V (IsbellCompletion V A) := by
  refine ⟨fun Φ ↦ ?_⟩
  let s : Downset V A := (supV V (Downset V A)).obj ((downsetMap (isbellIncl V A)).obj Φ)
  have hadj := (isEnrichedAdjunction_iff V (isbellReflector V A) (isbellIncl V A)).mp
    (isbellReflector_adj_isbellIncl V A)
  refine ⟨(isbellReflector V A).obj s, fun y ↦ ?_⟩
  rw [hadj s y, isbellIncl_obj, supV_spec V (Downset V A) _ y.val,
    iInf_downsetMap_rightMulResiduation Φ (isbellIncl V A)
      (EnrichedFunctor.id V (Downset V A)) y.val]
  rfl

/-- Yoneda embedding `A → IsbellCompletion V A`, factoring `yonedaV V A` through fixed points. -/
noncomputable def isbellEmbed (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V A (IsbellCompletion V A) :=
  enrichedFunctorMk
    (fun a ↦ ⟨(yonedaV V A).obj a, by simp⟩)
    fun a₁ a₂ ↦ eHom_le_map (yonedaV V A) a₁ a₂

@[simp]
lemma isbellEmbed_obj_val {A : Type u} [EnrichedCategory V A] (a : A) :
    ((isbellEmbed V A).obj a).val = (yonedaV V A).obj a := by rfl

/-- `isbellEmbed V A` is fully faithful:
`(isbellEmbed V A a ⟶[V] isbellEmbed V A b) = (a ⟶[V] b)`. -/
theorem isbellEmbed_hom {A : Type u} [EnrichedCategory V A] (a b : A) :
    ((isbellEmbed V A).obj a ⟶[V] (isbellEmbed V A).obj b) = (a ⟶[V] b) := by
  rw [isbellCompletion_hom, isbellEmbed_obj_val, isbellEmbed_obj_val, yonedaV_hom_yonedaV_eq]

/-- `isbellEmbed V A` is cocontinuous. -/
theorem isbellEmbed_isEnrichedCocontinuous (A : Type u) [EnrichedCategory V A] :
    IsEnrichedCocontinuous (isbellEmbed V A) := by
  intro φ c hc y
  simp only [isbellCompletion_hom, isbellEmbed_obj_val, yonedaV_hom_eq]
  have hy : ∀ x : A, y.val.obj (op x) =
      ⨅ b : A, ((isbellUpper V A).obj y.val).unop.obj b ⇨ᵣ (x ⟶[V] b) := fun x ↦ by
    conv_lhs => rw [← y.fixed]
    rw [isbellLower_obj_obj]
  calc
    y.val.obj (op c) = ⨅ b : A, ((isbellUpper V A).obj y.val).unop.obj b ⇨ᵣ (c ⟶[V] b) := hy c
    _ = ⨅ b : A, ((isbellUpper V A).obj y.val).unop.obj b ⇨ᵣ
          ⨅ a : A, φ.obj (op a) ⇨ᵣ (a ⟶[V] b) :=
        iInf_congr fun b ↦ by rw [hc b]; simp_rw [EnrichedFunctor.id_obj]
    _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ
          ⨅ b : A, ((isbellUpper V A).obj y.val).unop.obj b ⇨ᵣ (a ⟶[V] b) := by
        simp_rw [rightMulResiduation_iInf]
        rw [iInf_comm]
        refine iInf_congr fun a ↦ iInf_congr fun b ↦ ?_
        rw [Quantale.rightMulResiduation_rightMulResiduation,
          Quantale.rightMulResiduation_rightMulResiduation, mul_comm]
    _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ y.val.obj (op a) := by simp_rw [← hy]

/-- `isbellEmbed V A` is continuous. -/
theorem isbellEmbed_isEnrichedContinuous (A : Type u) [EnrichedCategory V A] :
    IsEnrichedContinuous (isbellEmbed V A) := by
  intro χ l hl x
  have hadj := (isEnrichedAdjunction_iff V (isbellUpper V A) (isbellLower V A)).mp
    (isbellAdjunction V A)
  have hx : ∀ a : A, (x.val ⟶[V] (yonedaV V A).obj a) =
      ((isbellUpper V A).obj x.val).unop.obj a := fun a ↦ by
    rw [← isbellLower_coYonedaV V A a, ← hadj x.val ((coYonedaV V A).obj a), upset_hom_eq_iInf]
    apply le_antisymm
    · calc
        (⨅ z : A, ((coYonedaV V A).obj a).unop.obj z ⇨ᵣ ((isbellUpper V A).obj x.val).unop.obj z)
            ≤ (a ⟶[V] a) ⇨ᵣ ((isbellUpper V A).obj x.val).unop.obj a := by
              simpa only [coYonedaV_obj_unop_obj] using iInf_le _ a
        _ ≤ 1 ⇨ᵣ ((isbellUpper V A).obj x.val).unop.obj a :=
            rightMulResiduation_mono_left (one_le_eHom_self V a) _
        _ = ((isbellUpper V A).obj x.val).unop.obj a := Quantale.one_rightMulResiduation _
    · refine le_iInf fun z ↦ ?_
      rw [coYonedaV_obj_unop_obj, Quantale.le_rightMulResiduation_iff]
      exact upset_map_le ((isbellUpper V A).obj x.val) a z
  simp only [isbellCompletion_hom, isbellEmbed_obj_val]
  calc
    (x.val ⟶[V] (yonedaV V A).obj l)
        = ⨅ z : A, x.val.obj (op z) ⇨ᵣ (z ⟶[V] l) := by rw [hx l, isbellUpper_obj_unop_obj]
    _ = ⨅ z : A, x.val.obj (op z) ⇨ᵣ ⨅ b : A, χ.unop.obj b ⇨ᵣ (z ⟶[V] b) :=
        iInf_congr fun z ↦ by rw [hl z]; simp_rw [EnrichedFunctor.id_obj]
    _ = ⨅ b : A, χ.unop.obj b ⇨ᵣ ⨅ z : A, x.val.obj (op z) ⇨ᵣ (z ⟶[V] b) := by
        simp_rw [rightMulResiduation_iInf]
        rw [iInf_comm]
        refine iInf_congr fun b ↦ iInf_congr fun z ↦ ?_
        rw [Quantale.rightMulResiduation_rightMulResiduation,
          Quantale.rightMulResiduation_rightMulResiduation, mul_comm]
    _ = ⨅ b : A, χ.unop.obj b ⇨ᵣ (x.val ⟶[V] (yonedaV V A).obj b) := by
        simp_rw [← isbellUpper_obj_unop_obj, ← hx]

end IsbellCompletionSection

end CategoryTheory.QuantaleEnriched
