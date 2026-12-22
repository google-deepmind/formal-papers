module

public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Baire-Modulo-Meager Banach Lattice and Gleason Representation

This module constructs the Baire-modulo-meager Banach lattice on a topological measurable space and
establishes its isometric lattice equivalence with continuous functions on the Gleason cover:

1. **Bounded Borel functions and residual quotient**: `BoundedBorelFun X`, the quotient
   `BaireModMeager X := Quotient (BoundedBorelFun.residualSetoid X)` under equality modulo meager
   sets (`=ᵇ`), its vector lattice structure, and completeness under the essential supremum norm
   modulo meager sets.
2. **Continuous embedding and Gleason representation**: the isometric embedding
   `BaireModMeager.ofContinuousMap`, the isometric unital lattice equivalence
   `BaireModMeager.equivContinuousMapGleason : BaireModMeager X ≃ₗᵢ[ℝ] C(GleasonCover X, ℝ)`,
   and its intertwining with `TopologicalSpace.gleasonCoverMap`.
3. **Category-preserving functoriality**: `TopologicalSpace.IsCategoryPreserving`, automatic
   category preservation for `IsIrreducibleMap` and homeomorphisms, contractive pullbacks
   `BaireModMeager.comap`, and homeomorphism transport `BaireModMeager.mapHomeomorph`.

## Main declarations

- `BoundedBorelFun`, `BoundedBorelFun.residualSetoid`, `BaireModMeager`,
  `BaireModMeager.ofContinuousMap`, `BaireModMeager.toContinuousGleasonLI`,
  `BaireModMeager.equivContinuousMapGleason`,
  `BaireModMeager.equivContinuousMapGleason_ofContinuousMap`
- `TopologicalSpace.IsCategoryPreserving`, `TopologicalSpace.IsIrreducibleMap.isCategoryPreserving`,
  `BaireModMeager.comap`, `BaireModMeager.mapHomeomorph`,
  `BaireModMeager.equivContinuousMapGleason_mapHomeomorph`
-/

@[expose] public section

open Filter Function Order Set Topology

/-! ### 3. Baire-Modulo-Meager Banach Lattice and Gleason Representation -/

private theorem separatesPointsStrongly_of_submodule_one {α : Type*} [TopologicalSpace α]
    (S : Submodule ℝ C(α, ℝ)) (hone : (1 : C(α, ℝ)) ∈ S)
    (hsep : ∀ ⦃x y : α⦄, x ≠ y → ∃ f ∈ S, f x ≠ f y) :
    (S : Set C(α, ℝ)).SeparatesPointsStrongly := by
  intro v x y
  by_cases hxy : x = y
  · subst hxy; exact ⟨v x • (1 : C(α, ℝ)), S.smul_mem (v x) hone, by simp, by simp⟩
  · obtain ⟨f, hfS, hfne⟩ := hsep hxy
    have hsub : f x - f y ≠ 0 := sub_ne_zero.mpr hfne
    let g : C(α, ℝ) := ((v x - v y) / (f x - f y)) • (f - f y • (1 : C(α, ℝ))) + v y • 1
    have hgS : g ∈ S := S.add_mem
      (S.smul_mem _ (S.sub_mem hfS (S.smul_mem _ hone))) (S.smul_mem _ hone)
    exact ⟨g, hgS, by simp [g, div_mul_cancel₀ _ hsub], by simp [g]⟩

private lemma measurableSet_Iic_of_tendsto_real {X : Type*} [MeasurableSpace X] (s : ℕ → X → ℝ)
    (g : X → ℝ) (hs : ∀ N, Measurable (s N))
    (ht : ∀ x, Tendsto (fun N ↦ s N x) atTop (𝓝 (g x))) (r : ℝ) :
    MeasurableSet {x | g x ≤ r} := by
  have heq : {x | g x ≤ r} =
      ⋂ m : ℕ, ⋃ K : ℕ, ⋂ (N : ℕ) (_ : K ≤ N), {x | s N x ≤ r + 1 / ((m : ℝ) + 1)} := by
    ext x; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hgx m ↦ ?_, fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    · have hlt : g x < r + 1 / ((m : ℝ) + 1) :=
        lt_of_le_of_lt hgx (lt_add_of_pos_right r (one_div_pos.mpr (Nat.cast_add_one_pos m)))
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((ht x).eventually (gt_mem_nhds hlt))
      exact ⟨K, fun N hN ↦ (hK N hN).le⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨K, hK⟩ := h m
      have hle : g x ≤ r + 1 / ((m : ℝ) + 1) :=
        le_of_tendsto (ht x) (eventually_atTop.mpr ⟨K, hK⟩)
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun K ↦
    MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun _ ↦ (hs N) isClosed_Iic.measurableSet

private lemma measurable_of_tendsto_real {X : Type*} [MeasurableSpace X] (s : ℕ → X → ℝ)
    (g : X → ℝ) (hs : ∀ N, Measurable (s N))
    (ht : ∀ x, Tendsto (fun N ↦ s N x) atTop (𝓝 (g x))) : Measurable g := by
  have hgen : @Measurable X ℝ _
      (MeasurableSpace.generateFrom {u : Set ℝ | ∃ a : ℝ, u = Ioi a ∨ u = Iio a}) g := by
    refine measurable_generateFrom fun u hu ↦ ?_
    rcases hu with ⟨a, rfl | rfl⟩
    · have hcompl : g ⁻¹' Ioi a = {x | g x ≤ a}ᶜ := by ext x; simp [not_le]
      rw [hcompl]
      exact (measurableSet_Iic_of_tendsto_real s g hs ht a).compl
    · have hcompl : g ⁻¹' Iio a = {x | -g x ≤ -a}ᶜ := by ext x; simp [not_le]
      rw [hcompl]
      exact (measurableSet_Iic_of_tendsto_real (fun N x ↦ -s N x) (fun x ↦ -g x)
        (fun N ↦ (hs N).neg) (fun x ↦ (ht x).neg) (-a)).compl
  rwa [← borel_eq_generateFrom_of_subbasis OrderTopology.topology_eq_generate_intervals,
    ← BorelSpace.measurable_eq (α := ℝ)] at hgen

/-- Bundled bounded real-valued measurable functions on a measurable space `X`. -/
@[ext]
structure BoundedBorelFun (X : Type*) [MeasurableSpace X] where
  /-- Underlying function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Measurability of `toFun`. -/
  measurable' : Measurable toFun
  /-- Uniform boundedness of `toFun` on `X`. -/
  bounded' : ∃ C : ℝ, ∀ x : X, |toFun x| ≤ C

namespace BoundedBorelFun

section Ops

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

instance instFunLike : FunLike (BoundedBorelFun X) X ℝ where
  coe := toFun
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[ext] lemma ext_apply {f g : BoundedBorelFun X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma coe_mk (f : X → ℝ) (hm hb) : ((⟨f, hm, hb⟩ : BoundedBorelFun X) : X → ℝ) = f := rfl

lemma measurable (f : BoundedBorelFun X) : Measurable (f : X → ℝ) := f.measurable'

lemma bounded (f : BoundedBorelFun X) : ∃ C : ℝ, ∀ x : X, |f x| ≤ C := f.bounded'

instance instZero : Zero (BoundedBorelFun X) := ⟨⟨0, measurable_const, 0, fun _ ↦ by simp⟩⟩

instance instOne : One (BoundedBorelFun X) := ⟨⟨1, measurable_const, 1, fun _ ↦ by simp⟩⟩

instance instAdd : Add (BoundedBorelFun X) where
  add f g := ⟨f + g, f.measurable.add g.measurable,
    let ⟨Cf, hCf⟩ := f.bounded; let ⟨Cg, hCg⟩ := g.bounded
    ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩⟩

instance instNeg : Neg (BoundedBorelFun X) where
  neg f := ⟨-f, f.measurable.neg,
    let ⟨Cf, hCf⟩ := f.bounded; ⟨Cf, fun x ↦ by simpa using hCf x⟩⟩

instance instSub : Sub (BoundedBorelFun X) where
  sub f g := ⟨f - g, f.measurable.sub g.measurable,
    let ⟨Cf, hCf⟩ := f.bounded; let ⟨Cg, hCg⟩ := g.bounded
    ⟨Cf + Cg, fun x ↦ (abs_sub _ _).trans (add_le_add (hCf x) (hCg x))⟩⟩

instance instSMulReal : SMul ℝ (BoundedBorelFun X) where
  smul c f := ⟨c • (f : X → ℝ), f.measurable.const_smul c,
    let ⟨Cf, hCf⟩ := f.bounded
    ⟨|c| * max Cf 0, fun x ↦ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left ((hCf x).trans (le_max_left _ _))
        (abs_nonneg c)⟩⟩

instance instMax : Max (BoundedBorelFun X) where
  max f g := ⟨fun x ↦ max (f x) (g x),
    continuous_max.measurable.comp (f.measurable.prodMk g.measurable),
    let ⟨Cf, hCf⟩ := f.bounded; let ⟨Cg, hCg⟩ := g.bounded
    ⟨max Cf Cg, fun x ↦ abs_max_le_max_abs_abs.trans (max_le_max (hCf x) (hCg x))⟩⟩

instance instMin : Min (BoundedBorelFun X) where
  min f g := ⟨fun x ↦ min (f x) (g x),
    continuous_min.measurable.comp (f.measurable.prodMk g.measurable),
    let ⟨Cf, hCf⟩ := f.bounded; let ⟨Cg, hCg⟩ := g.bounded
    ⟨max Cf Cg, fun x ↦ abs_min_le_max_abs_abs.trans (max_le_max (hCf x) (hCg x))⟩⟩

@[simp] lemma zero_apply (x : X) : (0 : BoundedBorelFun X) x = 0 := rfl

@[simp] lemma one_apply (x : X) : (1 : BoundedBorelFun X) x = 1 := rfl

@[simp] lemma add_apply (f g : BoundedBorelFun X) (x : X) : (f + g) x = f x + g x := rfl

@[simp] lemma neg_apply (f : BoundedBorelFun X) (x : X) : (-f) x = -f x := rfl

@[simp] lemma sub_apply (f g : BoundedBorelFun X) (x : X) : (f - g) x = f x - g x := rfl

@[simp] lemma smul_apply (c : ℝ) (f : BoundedBorelFun X) (x : X) : (c • f) x = c * f x := rfl

@[simp] lemma sup_apply (f g : BoundedBorelFun X) (x : X) : (f ⊔ g) x = max (f x) (g x) := rfl

@[simp] lemma inf_apply (f g : BoundedBorelFun X) (x : X) : (f ⊓ g) x = min (f x) (g x) := rfl

instance instAddCommGroup : AddCommGroup (BoundedBorelFun X) where
  add_assoc _ _ _ := ext_apply fun _ ↦ add_assoc _ _ _
  zero_add _ := ext_apply fun _ ↦ zero_add _
  add_zero _ := ext_apply fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_apply fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext_apply fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext_apply fun _ ↦ sub_eq_add_neg _ _

instance instModuleReal : Module ℝ (BoundedBorelFun X) where
  one_smul _ := ext_apply fun _ ↦ one_mul _
  mul_smul _ _ _ := ext_apply fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext_apply fun _ ↦ mul_zero _
  smul_add _ _ _ := ext_apply fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext_apply fun _ ↦ add_mul _ _ _
  zero_smul _ := ext_apply fun _ ↦ zero_mul _

instance instDistribLattice : DistribLattice (BoundedBorelFun X) where
  le f g := ∀ x, f x ≤ g x
  sup := max
  inf := min
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext_apply fun x ↦ le_antisymm (h₁ x) (h₂ x)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ x := max_le (h₁ x) (h₂ x)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)
  le_sup_inf _ _ _ _ := le_sup_inf

/-- Pullback of a `BoundedBorelFun` along a measurable map. -/
def comap {f : X → Y} (hf : Measurable f) (g : BoundedBorelFun Y) : BoundedBorelFun X :=
  ⟨g ∘ f, g.measurable.comp hf, let ⟨C, hC⟩ := g.bounded; ⟨C, fun x ↦ hC (f x)⟩⟩

@[simp] lemma comap_apply {f : X → Y} (hf : Measurable f) (g : BoundedBorelFun Y) (x : X) :
    comap hf g x = g (f x) := rfl

/-- Indicator of a measurable set `s` as an element of `BoundedBorelFun X`. -/
noncomputable def indicatorOne {s : Set X} (hs : MeasurableSet s) : BoundedBorelFun X :=
  ⟨s.indicator 1, measurable_const.indicator hs, ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩⟩

@[simp] lemma indicatorOne_apply {s : Set X} (hs : MeasurableSet s) (x : X) :
    indicatorOne hs x = s.indicator 1 x := rfl

end Ops

/-- Equivalence relation of equality modulo meager sets (`=ᵇ`) on `BoundedBorelFun X`. -/
def residualSetoid (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :
    Setoid (BoundedBorelFun X) where
  r f g := (f : X → ℝ) =ᵇ (g : X → ℝ)
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end BoundedBorelFun

/-- The **Baire-modulo-meager algebra** $B(X) = \mathcal{B}_b(X) / \mathcal{M}(X)$, defined as the
quotient of `BoundedBorelFun X` by eventual equality modulo meager sets (`=ᵇ`). -/
def BaireModMeager (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Type _ :=
  Quotient (BoundedBorelFun.residualSetoid X)

namespace BaireModMeager

section NormedLattice

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Quotient projection `BoundedBorelFun X → BaireModMeager X`. -/
def mk (f : BoundedBorelFun X) : BaireModMeager X :=
  Quotient.mk (BoundedBorelFun.residualSetoid X) f

@[elab_as_elim]
protected lemma ind {motive : BaireModMeager X → Prop} (h : ∀ f, motive (mk f))
    (u : BaireModMeager X) : motive u := Quotient.ind h u

@[elab_as_elim]
protected lemma ind₂ {motive : BaireModMeager X → BaireModMeager X → Prop}
    (h : ∀ f g, motive (mk f) (mk g)) (u v : BaireModMeager X) : motive u v :=
  Quotient.ind₂ h u v

@[elab_as_elim]
protected lemma ind₃ {motive : BaireModMeager X → BaireModMeager X → BaireModMeager X → Prop}
    (h : ∀ f g w, motive (mk f) (mk g) (mk w)) (u v w : BaireModMeager X) : motive u v w :=
  Quotient.ind (motive := fun u ↦ motive u v w) (fun f ↦ Quotient.ind₂ (h f) v w) u

@[simp, grind =]
theorem mk_eq_mk {f g : BoundedBorelFun X} :
    mk f = mk g ↔ (f : X → ℝ) =ᵇ (g : X → ℝ) := Quotient.eq

instance instZero : Zero (BaireModMeager X) := ⟨mk 0⟩

instance instOne : One (BaireModMeager X) := ⟨mk 1⟩

instance instAdd : Add (BaireModMeager X) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ hf _ _ hg ↦ hf.add hg⟩

instance instNeg : Neg (BaireModMeager X) :=
  ⟨Quotient.map (- ·) fun _ _ hf ↦ hf.neg⟩

instance instSub : Sub (BaireModMeager X) :=
  ⟨Quotient.map₂ (· - ·) fun _ _ hf _ _ hg ↦ hf.sub hg⟩

instance instSMulReal : SMul ℝ (BaireModMeager X) :=
  ⟨fun c ↦ Quotient.map (c • ·) fun _ _ hf ↦ hf.const_smul c⟩

instance instMax : Max (BaireModMeager X) :=
  ⟨Quotient.map₂ (· ⊔ ·) fun _ _ hf _ _ hg ↦ by
    filter_upwards [hf, hg] with _ hx hy; simp [hx, hy]⟩

instance instMin : Min (BaireModMeager X) :=
  ⟨Quotient.map₂ (· ⊓ ·) fun _ _ hf _ _ hg ↦ by
    filter_upwards [hf, hg] with _ hx hy; simp [hx, hy]⟩

@[simp] lemma mk_zero : mk (0 : BoundedBorelFun X) = 0 := rfl

@[simp] lemma mk_one : mk (1 : BoundedBorelFun X) = 1 := rfl

@[simp] lemma mk_add (f g : BoundedBorelFun X) : mk (f + g) = mk f + mk g := rfl

@[simp] lemma mk_neg (f : BoundedBorelFun X) : mk (-f) = -mk f := rfl

@[simp] lemma mk_sub (f g : BoundedBorelFun X) : mk (f - g) = mk f - mk g := rfl

@[simp] lemma mk_smul (c : ℝ) (f : BoundedBorelFun X) : mk (c • f) = c • mk f := rfl

@[simp] lemma mk_sup (f g : BoundedBorelFun X) : mk (f ⊔ g) = mk f ⊔ mk g := rfl

@[simp] lemma mk_inf (f g : BoundedBorelFun X) : mk (f ⊓ g) = mk f ⊓ mk g := rfl

instance instAddCommGroup : AddCommGroup (BaireModMeager X) where
  add_assoc := BaireModMeager.ind₃ fun a b c ↦ congrArg mk (add_assoc a b c)
  zero_add := BaireModMeager.ind fun a ↦ congrArg mk (zero_add a)
  add_zero := BaireModMeager.ind fun a ↦ congrArg mk (add_zero a)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := BaireModMeager.ind fun a ↦ congrArg mk (neg_add_cancel a)
  add_comm := BaireModMeager.ind₂ fun a b ↦ congrArg mk (add_comm a b)
  sub_eq_add_neg := BaireModMeager.ind₂ fun a b ↦ congrArg mk (sub_eq_add_neg a b)

instance instModuleReal : Module ℝ (BaireModMeager X) where
  one_smul := BaireModMeager.ind fun a ↦ congrArg mk (one_smul ℝ a)
  mul_smul c d := BaireModMeager.ind fun a ↦ congrArg mk (mul_smul c d a)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c := BaireModMeager.ind₂ fun a b ↦ congrArg mk (smul_add c a b)
  add_smul c d := BaireModMeager.ind fun a ↦ congrArg mk (add_smul c d a)
  zero_smul := BaireModMeager.ind fun a ↦ congrArg mk (zero_smul ℝ a)

instance instDistribLattice : DistribLattice (BaireModMeager X) where
  le := Quotient.lift₂ (fun f g : BoundedBorelFun X ↦ ∀ᵇ x, f x ≤ g x) fun _ _ _ _ hf hg ↦
    propext ⟨fun h ↦ by filter_upwards [h, hf, hg] with _ hle h₁ h₂; linarith,
      fun h ↦ by filter_upwards [h, hf, hg] with _ hle h₁ h₂; linarith⟩
  sup := max
  inf := min
  le_refl := BaireModMeager.ind fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl
  le_trans := BaireModMeager.ind₃ fun _ _ _ h₁ h₂ ↦ by
    filter_upwards [h₁, h₂] with _ hab hbc using hab.trans hbc
  le_antisymm := BaireModMeager.ind₂ fun _ _ h₁ h₂ ↦ mk_eq_mk.mpr <| by
    filter_upwards [h₁, h₂] with _ hab hba using le_antisymm hab hba
  le_sup_left := BaireModMeager.ind₂ fun _ _ ↦ Eventually.of_forall fun _ ↦ le_max_left _ _
  le_sup_right := BaireModMeager.ind₂ fun _ _ ↦ Eventually.of_forall fun _ ↦ le_max_right _ _
  sup_le := BaireModMeager.ind₃ fun _ _ _ h₁ h₂ ↦ by
    filter_upwards [h₁, h₂] with _ hac hbc using max_le hac hbc
  inf_le_left := BaireModMeager.ind₂ fun _ _ ↦ Eventually.of_forall fun _ ↦ min_le_left _ _
  inf_le_right := BaireModMeager.ind₂ fun _ _ ↦ Eventually.of_forall fun _ ↦ min_le_right _ _
  le_inf := BaireModMeager.ind₃ fun _ _ _ h₁ h₂ ↦ by
    filter_upwards [h₁, h₂] with _ hab hac using le_min hab hac
  le_sup_inf := BaireModMeager.ind₃ fun _ _ _ ↦ Eventually.of_forall fun _ ↦ le_sup_inf

@[simp] lemma mk_le_mk {f g : BoundedBorelFun X} : mk f ≤ mk g ↔ ∀ᵇ x, f x ≤ g x := Iff.rfl

/-- Set of non-negative residual upper bounds of `|f|`. -/
def admSet (f : BoundedBorelFun X) : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ᵇ x, |f x| ≤ r}

private lemma bddBelow_admSet (f : BoundedBorelFun X) : BddBelow (admSet f) := ⟨0, fun _ hr ↦ hr.1⟩

private lemma nonempty_admSet (f : BoundedBorelFun X) : (admSet f).Nonempty := by
  obtain ⟨C, hC⟩ := f.bounded
  exact ⟨max C 0, le_max_right _ _, Eventually.of_forall fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- Essential supremum seminorm of `f : BoundedBorelFun X` modulo meager sets. -/
noncomputable def essSupNorm (f : BoundedBorelFun X) : ℝ := sInf (admSet f)

lemma essSupNorm_mem (f : BoundedBorelFun X) : essSupNorm f ∈ admSet f := by
  refine ⟨le_csInf (nonempty_admSet f) fun _ hr ↦ hr.1, ?_⟩
  have hn : ∀ n : ℕ, ∀ᵇ x, |f x| ≤ essSupNorm f + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (nonempty_admSet f)
      (lt_add_of_pos_right (essSupNorm f) (one_div_pos.mpr (Nat.cast_add_one_pos n)))
    filter_upwards [hr.2] with x hx using hx.trans hrlt.le
  filter_upwards [eventually_countable_forall.mpr hn] with x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hnε⟩ := exists_nat_one_div_lt hε
  linarith [hx n]

lemma essSupNorm_congr {f g : BoundedBorelFun X} (h : (f : X → ℝ) =ᵇ g) :
    essSupNorm f = essSupNorm g := by
  have heq : admSet f = admSet g := by
    ext r; refine and_congr_right fun _ ↦ ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
    · filter_upwards [hf, h] with _ hx hfg; rwa [← hfg]
    · filter_upwards [hg, h] with _ hx hfg; rwa [hfg]
  simp [essSupNorm, heq]

/-- Essential supremum norm modulo meager sets on `BaireModMeager X`:
$\|[f]\| = \inf \{r \ge 0 \mid \forall^b x,\, |f(x)| \le r\}$. -/
noncomputable instance instNorm : Norm (BaireModMeager X) where
  norm := Quotient.lift essSupNorm fun _ _ ↦ essSupNorm_congr

theorem norm_mk (f : BoundedBorelFun X) :
    ‖mk f‖ = sInf {r : ℝ | 0 ≤ r ∧ ∀ᵇ x, |f x| ≤ r} := rfl

theorem norm_mk_le_iff {f : BoundedBorelFun X} {r : ℝ} (hr : 0 ≤ r) :
    ‖mk f‖ ≤ r ↔ ∀ᵇ x, |f x| ≤ r :=
  ⟨fun h ↦ by filter_upwards [(essSupNorm_mem f).2] with _ hx using hx.trans h,
    fun h ↦ csInf_le (bddBelow_admSet f) ⟨hr, h⟩⟩

theorem eventually_abs_le_norm_mk (f : BoundedBorelFun X) : ∀ᵇ x, |f x| ≤ ‖mk f‖ :=
  (essSupNorm_mem f).2

private lemma norm_smul_mk_le (c : ℝ) (f : BoundedBorelFun X) :
    ‖mk (c • f)‖ ≤ |c| * ‖mk f‖ :=
  (norm_mk_le_iff (mul_nonneg (abs_nonneg c) (essSupNorm_mem f).1)).mpr <| by
    filter_upwards [eventually_abs_le_norm_mk f] with _ hx
    rw [BoundedBorelFun.smul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)

lemma normedSpaceCore : NormedSpace.Core ℝ (BaireModMeager X) where
  norm_nonneg := BaireModMeager.ind fun f ↦ (essSupNorm_mem f).1
  norm_eq_zero_iff := BaireModMeager.ind fun f ↦ ⟨fun h ↦ mk_eq_mk.mpr <| by
      filter_upwards [eventually_abs_le_norm_mk f] with _ hx using abs_nonpos_iff.mp (h ▸ hx),
    fun h ↦ le_antisymm ((norm_mk_le_iff le_rfl).mpr <| by
      filter_upwards [mk_eq_mk.mp h] with _ hx; simp [hx]) (essSupNorm_mem f).1⟩
  norm_smul c := BaireModMeager.ind fun f ↦ by
    rw [Real.norm_eq_abs, ← mk_smul]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, abs_zero, zero_mul]
      exact le_antisymm ((norm_mk_le_iff le_rfl).mpr (Eventually.of_forall fun _ ↦ by simp))
        (essSupNorm_mem 0).1
    · refine le_antisymm (norm_smul_mk_le c f) ?_
      have hinv := norm_smul_mk_le c⁻¹ (c • f)
      rw [inv_smul_smul₀ hc, abs_inv] at hinv
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv
  norm_triangle := BaireModMeager.ind₂ fun f g ↦
    (norm_mk_le_iff (add_nonneg (essSupNorm_mem f).1 (essSupNorm_mem g).1)).mpr <| by
      filter_upwards [eventually_abs_le_norm_mk f, eventually_abs_le_norm_mk g] with _ hxf hxg
      exact (abs_add_le _ _).trans (add_le_add hxf hxg)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BaireModMeager X) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (BaireModMeager X) :=
  NormedSpace.ofCore normedSpaceCore

/-- `BaireModMeager X` is a Banach space under the essential supremum norm modulo meager sets. -/
instance instCompleteSpace : CompleteSpace (BaireModMeager X) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    (fun _ ↦ by positivity) fun u hu ↦ ?_
  let f : ℕ → BoundedBorelFun X := fun n ↦ Quotient.out (u n)
  have huf : ∀ n, mk (f n) = u n := fun n ↦ Quotient.out_eq (u n)
  have hstep : ∀ n : ℕ, ∀ᵇ x, |f n x - f (n + 1) x| ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    refine (norm_mk_le_iff (f := f n - f (n + 1)) (by positivity)).mp ?_
    rw [mk_sub, huf, huf, ← dist_eq_norm]
    exact (hu n n (n + 1) le_rfl (Nat.le_succ n)).le
  let G : Set X := ⋂ n : ℕ, {x : X | |f n x - f (n + 1) x| ≤ (1 / 2 : ℝ) ^ n}
  have hGm : MeasurableSet G := MeasurableSet.iInter fun n ↦
    (continuous_abs.measurable.comp ((f n).measurable.sub (f (n + 1)).measurable))
      isClosed_Iic.measurableSet
  have hGres : G ∈ residual X := countable_iInter_mem.mpr hstep
  let d : ℕ → X → ℝ := fun k ↦ G.indicator fun x ↦ f (k + 1) x - f k x
  have hdm : ∀ k, Measurable (d k) := fun k ↦
    ((f (k + 1)).measurable.sub (f k).measurable).indicator hGm
  have hdb : ∀ k x, |d k x| ≤ (1 / 2 : ℝ) ^ k := fun k x ↦ by
    by_cases hx : x ∈ G
    · simpa [d, hx, abs_sub_comm] using (mem_iInter.mp hx k : |f k x - f (k + 1) x| ≤ _)
    · simp [d, hx]
  have habs : ∀ x, Summable fun k ↦ |d k x| := fun x ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hdb · x) summable_geometric_two
  have hsum : ∀ x, Summable fun k ↦ d k x := fun x ↦
    Summable.of_norm_bounded summable_geometric_two fun k ↦ by
      simpa only [Real.norm_eq_abs] using hdb k x
  let g₀ : X → ℝ := fun x ↦ G.indicator (f 0) x + ∑' k : ℕ, d k x
  have hg₀m : Measurable g₀ := ((f 0).measurable.indicator hGm).add <|
    measurable_of_tendsto_real (fun N x ↦ ∑ k ∈ Finset.range N, d k x) (fun x ↦ ∑' k : ℕ, d k x)
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hdm k)
      (fun x ↦ (hsum x).hasSum.tendsto_sum_nat)
  obtain ⟨C₀, hC₀⟩ := (f 0).bounded
  have hg₀b : ∃ C : ℝ, ∀ x, |g₀ x| ≤ C := ⟨max C₀ 0 + ∑' k : ℕ, (1 / 2 : ℝ) ^ k, fun x ↦ by
    have h₁ : |G.indicator (f 0) x| ≤ max C₀ 0 := by
      by_cases hx : x ∈ G
      · rw [Set.indicator_of_mem hx]; exact (hC₀ x).trans (le_max_left _ _)
      · simp [hx]
    have h₂ : |∑' k : ℕ, d k x| ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
      calc |∑' k : ℕ, d k x|
          = ‖∑' k : ℕ, d k x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖d k x‖ :=
            norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habs x)
        _ = ∑' k : ℕ, |d k x| := by simp_rw [Real.norm_eq_abs]
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
            Summable.tsum_le_tsum (hdb · x) (habs x) summable_geometric_two
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)⟩
  let g : BoundedBorelFun X := ⟨g₀, hg₀m, hg₀b⟩
  refine ⟨mk g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← huf n, dist_comm, dist_eq_norm, ← mk_sub]
  have htail : 2 * (1 / 2 : ℝ) ^ n < ε := by
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    linarith
  refine lt_of_le_of_lt ((norm_mk_le_iff (by positivity)).mpr ?_) htail
  filter_upwards [hGres] with x hxG
  have htend : Tendsto (fun m : ℕ ↦ f m x) atTop (𝓝 (g x)) := by
    have hd : ∀ k, d k x = f (k + 1) x - f k x := fun k ↦ Set.indicator_of_mem hxG _
    have htel : ∀ m : ℕ, f 0 x + ∑ k ∈ Finset.range m, d k x = f m x := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih, hd m, add_sub_cancel]
    have hg_eq : g x = f 0 x + ∑' k : ℕ, d k x := by simp [g, g₀, hxG]
    rw [hg_eq]
    simpa only [htel] using (tendsto_const_nhds (x := f 0 x)).add (hsum x).hasSum.tendsto_sum_nat
  refine le_of_tendsto (htend.sub_const (f n x)).abs (eventually_atTop.mpr ⟨n, fun m hmn ↦ ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  have htel : f (n + k) x - f n x = ∑ j ∈ Finset.range k, (f (n + j + 1) x - f (n + j) x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]; ring
  rw [htel]
  calc |∑ j ∈ Finset.range k, (f (n + j + 1) x - f (n + j) x)|
      ≤ ∑ j ∈ Finset.range k, |f (n + j + 1) x - f (n + j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + j) := Finset.sum_le_sum fun j _ ↦ by
        simpa [abs_sub_comm] using (mem_iInter.mp hxG (n + j) : |f (n + j) x - _| ≤ _)
    _ = (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
        simp_rw [pow_add, ← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left (by
        rw [geom_sum_eq (by norm_num), show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith) (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ n := mul_comm _ _

end NormedLattice

section ContinuousEmbeddingAndGleason

open TopologicalSpace

/-- Bounded Borel representative of a continuous function `f : C(X, ℝ)` on a compact space `X`. -/
def _root_.ContinuousMap.toBoundedBorelFun {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : C(X, ℝ)) : BoundedBorelFun X :=
  ⟨f, f.continuous.measurable, ⟨‖f‖, fun x ↦ f.norm_coe_le_norm x⟩⟩

/-- Canonical isometric linear embedding `C(X, ℝ) →ₗᵢ[ℝ] BaireModMeager X` sending `f` to its
equivalence class modulo meager sets. -/
noncomputable def ofContinuousMap (X : Type*) [TopologicalSpace X] [CompactSpace X] [BaireSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : C(X, ℝ) →ₗᵢ[ℝ] BaireModMeager X where
  toFun f := mk f.toBoundedBorelFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm
    ((norm_mk_le_iff (norm_nonneg f)).mpr (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x))
    ((ContinuousMap.norm_le f (essSupNorm_mem f.toBoundedBorelFun).1).mpr fun x ↦ by
      by_contra hlt
      exact not_isMeagre_of_isOpen (isOpen_lt continuous_const f.continuous.norm)
        ⟨x, not_le.mp hlt⟩
        (Filter.mem_of_superset (eventually_abs_le_norm_mk f.toBoundedBorelFun)
          fun _ hy hyO ↦ not_lt_of_ge hy hyO))

section OfContinuousSimp
variable (X : Type*) [TopologicalSpace X] [CompactSpace X] [BaireSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

lemma ofContinuousMap_apply (f : C(X, ℝ)) :
    ofContinuousMap X f = mk f.toBoundedBorelFun := rfl

@[simp] lemma ofContinuousMap_one : ofContinuousMap X 1 = 1 := rfl

@[simp] lemma ofContinuousMap_sup (f g : C(X, ℝ)) :
    ofContinuousMap X (f ⊔ g) = ofContinuousMap X f ⊔ ofContinuousMap X g := rfl

@[simp] lemma ofContinuousMap_inf (f g : C(X, ℝ)) :
    ofContinuousMap X (f ⊓ g) = ofContinuousMap X f ⊓ ofContinuousMap X g := rfl
end OfContinuousSimp

section EvalAux

variable {X : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Regular-open representative of `f ⁻¹' Iic r = {x | f x ≤ r}`. -/
noncomputable def sublevelRO (f : BoundedBorelFun X) (r : ℝ) : RegularOpen X :=
  (f.measurable (isClosed_Iic (a := r)).measurableSet).baireMeasurableSet.regularOpenRep

omit [BaireSpace X] in
lemma sublevelRO_residualEq (f : BoundedBorelFun X) (r : ℝ) :
    ({x : X | f x ≤ r} : Set X) =ᵇ (sublevelRO f r : Set X) :=
  (f.measurable (isClosed_Iic (a := r)).measurableSet).baireMeasurableSet.residualEq_regularOpenRep

lemma sublevelRO_congr {f g : BoundedBorelFun X} (h : (f : X → ℝ) =ᵇ g) (r : ℝ) :
    sublevelRO f r = sublevelRO g r := by
  refine BaireMeasurableSet.regularOpenRep_congr _ _ ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [h] with _ hx; simp [hx]

lemma sublevelRO_mono (f : BoundedBorelFun X) : Monotone (sublevelRO f) := fun r₁ r₂ hr ↦ by
  rw [← RegularOpen.coe_eventuallySubset_iff_le]
  filter_upwards [(sublevelRO_residualEq f r₁).symm, sublevelRO_residualEq f r₂] with _ hx₁ hx₂ hx
  exact hx₂.mp ((hx₁.mp hx).trans hr)

lemma nonempty_cutSet (f : BoundedBorelFun X) (p : GleasonCover X) :
    {r : ℝ | sublevelRO f r ∈ p}.Nonempty := by
  obtain ⟨C, hC⟩ := f.bounded
  have htop : sublevelRO f C = ⊤ := by
    rw [sublevelRO, BaireMeasurableSet.regularOpenRep_eq_iff, RegularOpen.coe_top]
    exact Filter.eventuallyEqSet_univ.mpr
      (Eventually.of_forall fun x ↦ (le_abs_self _).trans (hC x))
  exact ⟨C, by simp [htop]⟩

lemma bddBelow_cutSet (f : BoundedBorelFun X) (p : GleasonCover X) :
    BddBelow {r : ℝ | sublevelRO f r ∈ p} := by
  obtain ⟨C, hC⟩ := f.bounded
  refine ⟨-C, fun r hr ↦ ?_⟩
  by_contra hnot
  have hlt := not_le.mp hnot
  have hbot : sublevelRO f r = ⊥ := by
    rw [sublevelRO, BaireMeasurableSet.regularOpenRep_eq_iff, RegularOpen.coe_bot]
    refine EventuallyEqSet.of_eq (eq_empty_iff_forall_notMem.mpr fun x (hx : f x ≤ r) ↦ ?_)
    linarith [neg_le_of_abs_le (hC x)]
  exact p.bot_notMem (hbot ▸ hr)

/-- Spectral evaluation of `f : BoundedBorelFun X` at `p : GleasonCover X`. -/
noncomputable def evalGleasonAux (f : BoundedBorelFun X) (p : GleasonCover X) : ℝ :=
  sInf {r : ℝ | sublevelRO f r ∈ p}

lemma evalGleasonAux_mem_Icc_of_mem {f : BoundedBorelFun X} {p : GleasonCover X}
    {U : RegularOpen X} (hUp : U ∈ p) {a b : ℝ}
    (hab : ∀ᵇ x, x ∈ U → a ≤ f x ∧ f x ≤ b) :
    a ≤ evalGleasonAux f p ∧ evalGleasonAux f p ≤ b := by
  refine ⟨le_csInf (nonempty_cutSet f p) fun r hr ↦ ?_, csInf_le (bddBelow_cutSet f p) ?_⟩
  · have hinf_mem : U ⊓ sublevelRO f r ∈ p := p.toPFilter.inf_mem hUp hr
    have hne : ((U ⊓ sublevelRO f r : RegularOpen X) : Set X).Nonempty :=
      RegularOpen.coe_nonempty.mpr fun hbot ↦ p.bot_notMem (hbot ▸ hinf_mem)
    have hres : ∀ᵇ x, (x ∈ U → a ≤ f x ∧ f x ≤ b) ∧ (x ∈ sublevelRO f r → f x ≤ r) := by
      filter_upwards [hab, (sublevelRO_residualEq f r).symm] with _ hx₁ hx₂ using ⟨hx₁, hx₂.mp⟩
    have hnot : ¬ ((U ⊓ sublevelRO f r : RegularOpen X) : Set X) ⊆
        {x : X | ¬ ((x ∈ U → a ≤ f x ∧ f x ≤ b) ∧ (x ∈ sublevelRO f r → f x ≤ r))} := fun hsub ↦
      not_isMeagre_of_isOpen (U ⊓ sublevelRO f r).isOpen hne
        (Filter.mem_of_superset hres fun _ hx hxU ↦ hsub hxU hx)
    obtain ⟨x, hxU, hxP⟩ := Set.not_subset.mp hnot
    dsimp at hxP; rw [not_not] at hxP
    exact (hxP.1 hxU.1).1.trans (hxP.2 hxU.2)
  · refine p.mem_of_le (RegularOpen.coe_eventuallySubset_iff_le.mp ?_) hUp
    filter_upwards [hab, sublevelRO_residualEq f b] with _ hx₁ hx₂ hxU using hx₂.mp (hx₁ hxU).2

lemma exists_mem_osc_le (f : BoundedBorelFun X) (p : GleasonCover X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : RegularOpen X, U ∈ p ∧ ∀ᵇ x, x ∈ U → |f x - evalGleasonAux f p| ≤ ε := by
  let L := evalGleasonAux f p
  have hhi : sublevelRO f (L + ε) ∈ p := by
    obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (nonempty_cutSet f p) (lt_add_of_pos_right L hε)
    exact p.mem_of_le (sublevelRO_mono f hrlt.le) hr
  have hlo : (sublevelRO f (L - ε))ᶜ ∈ p := (p.mem_or_compl_mem _).resolve_left fun hmem ↦
    not_le_of_gt (sub_lt_self L hε) (csInf_le (bddBelow_cutSet f p) hmem)
  refine ⟨sublevelRO f (L + ε) ⊓ (sublevelRO f (L - ε))ᶜ, p.toPFilter.inf_mem hhi hlo, ?_⟩
  filter_upwards [(sublevelRO_residualEq f (L + ε)).symm,
    RegularOpen.coe_compl_residualEq (sublevelRO f (L - ε)),
    (sublevelRO_residualEq f (L - ε)).symm.compl] with x hx₁ hx₂ hx₃ hxU
  have h₁ : f x ≤ L + ε := hx₁.mp hxU.1
  have h₂ : ¬ f x ≤ L - ε := hx₃.mp (hx₂.mp hxU.2)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma evalGleasonAux_eq_of_forall_pos {f : BoundedBorelFun X} {p : GleasonCover X} {L : ℝ}
    (h : ∀ ε > 0, ∃ U : RegularOpen X, U ∈ p ∧ ∀ᵇ x, x ∈ U → |f x - L| ≤ ε) :
    evalGleasonAux f p = L := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨U, hUp, hU⟩ := h ε hε
    refine (evalGleasonAux_mem_Icc_of_mem (f := f) hUp (a := L - ε) (b := L + ε) ?_).2
    filter_upwards [hU] with _ hx hxU
    exact ⟨by linarith [(abs_sub_le_iff.mp (hx hxU)).2],
      by linarith [(abs_sub_le_iff.mp (hx hxU)).1]⟩
  · obtain ⟨U, hUp, hU⟩ := h ε hε
    have hlow := (evalGleasonAux_mem_Icc_of_mem (f := f) hUp (a := L - ε) (b := L + ε) <| by
      filter_upwards [hU] with _ hx hxU
      exact ⟨by linarith [(abs_sub_le_iff.mp (hx hxU)).2],
        by linarith [(abs_sub_le_iff.mp (hx hxU)).1]⟩).1
    linarith

/-- Continuous function on `GleasonCover X` represented by `f : BoundedBorelFun X`. -/
noncomputable def toContinuousGleasonAux (f : BoundedBorelFun X) : C(GleasonCover X, ℝ) where
  toFun := evalGleasonAux f
  continuous_toFun := continuous_iff_continuousAt.mpr fun p ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      obtain ⟨U, hUp, hU⟩ := exists_mem_osc_le f p (half_pos hε)
      refine Filter.mem_of_superset
        ((StoneSpectrum.isOpen_basicSet U).mem_nhds (StoneSpectrum.mem_basicSet.mpr hUp))
        fun q hq ↦ ?_
      have hb := evalGleasonAux_mem_Icc_of_mem (f := f) (p := q)
        (StoneSpectrum.mem_basicSet.mp hq)
        (a := evalGleasonAux f p - ε / 2) (b := evalGleasonAux f p + ε / 2) <| by
          filter_upwards [hU] with _ hx hxU
          exact ⟨by linarith [(abs_sub_le_iff.mp (hx hxU)).2],
            by linarith [(abs_sub_le_iff.mp (hx hxU)).1]⟩
      change dist (evalGleasonAux f q) (evalGleasonAux f p) < ε
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩)
        (half_lt_self hε)

lemma toContinuousGleasonAux_indicatorOne (V : RegularOpen X) (p : GleasonCover X) :
    toContinuousGleasonAux (BoundedBorelFun.indicatorOne V.isOpen.measurableSet) p =
      (StoneSpectrum.basicSet V).indicator 1 p := by
  change evalGleasonAux (BoundedBorelFun.indicatorOne V.isOpen.measurableSet) p = _
  by_cases hVp : V ∈ p
  · rw [Set.indicator_of_mem (StoneSpectrum.mem_basicSet.mpr hVp), Pi.one_apply]
    exact evalGleasonAux_eq_of_forall_pos fun ε hε ↦
      ⟨V, hVp, Eventually.of_forall fun _ hx ↦ by simp [hx, hε.le]⟩
  · rw [Set.indicator_of_notMem (mt StoneSpectrum.mem_basicSet.mp hVp)]
    have hVcp : Vᶜ ∈ p := (p.mem_or_compl_mem V).resolve_left hVp
    refine evalGleasonAux_eq_of_forall_pos fun ε hε ↦ ⟨Vᶜ, hVcp, Eventually.of_forall fun x hx ↦ ?_⟩
    have hxnot : x ∉ (V : Set X) := fun hxV ↦
      (RegularOpen.coe_compl V ▸ hx : x ∈ (closure (V : Set X))ᶜ) (subset_closure hxV)
    simp [hxnot, hε.le]

end EvalAux

/-- Linear isometry `BaireModMeager X →ₗᵢ[ℝ] C(GleasonCover X, ℝ)` prior to upgrading to an
equivalence. -/
noncomputable def toContinuousGleasonLI (X : Type*) [TopologicalSpace X] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] : BaireModMeager X →ₗᵢ[ℝ] C(GleasonCover X, ℝ) where
  toFun := Quotient.lift toContinuousGleasonAux fun f g hfg ↦ by
    ext p; exact congrArg sInf (Set.ext fun r ↦ by simp only [mem_ofPred_eq, sublevelRO_congr hfg])
  map_add' := BaireModMeager.ind₂ fun f g ↦ by
    ext p; refine evalGleasonAux_eq_of_forall_pos (f := f + g) fun ε hε ↦ ?_
    obtain ⟨Uf, hUf, hf⟩ := exists_mem_osc_le f p (half_pos hε)
    obtain ⟨Ug, hUg, hg⟩ := exists_mem_osc_le g p (half_pos hε)
    refine ⟨Uf ⊓ Ug, p.toPFilter.inf_mem hUf hUg, ?_⟩
    filter_upwards [hf, hg] with x hxf hxg hxU
    calc |(f + g) x - (evalGleasonAux f p + evalGleasonAux g p)|
        = |(f x - evalGleasonAux f p) + (g x - evalGleasonAux g p)| := by
            simp only [BoundedBorelFun.add_apply]; ring_nf
      _ ≤ |f x - evalGleasonAux f p| + |g x - evalGleasonAux g p| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hxf hxU.1) (hxg hxU.2)
      _ = ε := add_halves ε
  map_smul' c := BaireModMeager.ind fun f ↦ by
    ext p
    by_cases hc : c = 0
    · subst hc; simp only [zero_smul, RingHom.id_apply, zero_apply]
      change evalGleasonAux 0 p = 0
      exact evalGleasonAux_eq_of_forall_pos (f := 0) (L := 0) fun ε hε ↦
        ⟨⊤, p.top_mem, Eventually.of_forall fun _ _ ↦ by simpa using hε.le⟩
    · simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
      refine evalGleasonAux_eq_of_forall_pos (f := c • f)
        (L := c * evalGleasonAux f p) fun ε hε ↦ ?_
      obtain ⟨U, hUp, hU⟩ := exists_mem_osc_le f p (div_pos hε (abs_pos.mpr hc))
      refine ⟨U, hUp, ?_⟩
      filter_upwards [hU] with x hx hxU
      calc |(c • f) x - c * evalGleasonAux f p|
          = |c| * |f x - evalGleasonAux f p| := by
              simp only [BoundedBorelFun.smul_apply, ← mul_sub, abs_mul]
        _ ≤ |c| * (ε / |c|) := mul_le_mul_of_nonneg_left (hx hxU) (abs_nonneg c)
        _ = ε := mul_div_cancel₀ ε (abs_ne_zero.mpr hc)
  norm_map' := BaireModMeager.ind fun f ↦ le_antisymm
    ((ContinuousMap.norm_le _ (essSupNorm_mem f).1).mpr fun (p : GleasonCover X) ↦ abs_le.mpr <|
      evalGleasonAux_mem_Icc_of_mem (f := f) (p := p) (U := ⊤) p.top_mem
        (a := -‖mk f‖) (b := ‖mk f‖) <| by
          filter_upwards [eventually_abs_le_norm_mk f] with _ hx _ using abs_le.mp hx)
    (by
      by_contra hnot_le
      obtain ⟨r, hr₁, hr₂⟩ := exists_between (not_le.mp hnot_le)
      change ‖toContinuousGleasonAux f‖ < r at hr₁
      have hr0 : 0 ≤ r := (norm_nonneg _).trans hr₁.le
      have hnot : ¬ ∀ᵇ x, |f x| ≤ r := fun h ↦ not_le_of_gt hr₂ ((norm_mk_le_iff hr0).mpr h)
      have hcov : {x : X | r < |f x|} = ⋃ n : ℕ, {x : X | r + 1 / ((n : ℝ) + 1) ≤ |f x|} := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
          lt_of_lt_of_le (lt_add_of_pos_right r (one_div_pos.mpr (Nat.cast_add_one_pos n))) hn⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      have hnot_all : ¬ ∀ n : ℕ, IsMeagre {x : X | r + 1 / ((n : ℝ) + 1) ≤ |f x|} := fun hall ↦
        hnot <| Filter.mem_of_superset
          (show IsMeagre {x : X | r < |f x|} by
            rw [hcov, IsMeagre, compl_iUnion]; exact countable_iInter_mem.mpr hall)
          fun x (hx : ¬ r < |f x|) ↦ not_lt.mp hx
      obtain ⟨n, hn⟩ := not_forall.mp hnot_all
      let δ : ℝ := r + 1 / ((n : ℝ) + 1)
      have hδr : r < δ := lt_add_of_pos_right r (one_div_pos.mpr (Nat.cast_add_one_pos n))
      let Epos : Set X := {x : X | δ ≤ f x}
      let Eneg : Set X := {x : X | f x ≤ -δ}
      have hEm_pos : MeasurableSet Epos := f.measurable (isClosed_Ici (a := δ)).measurableSet
      have hEm_neg : MeasurableSet Eneg := f.measurable (isClosed_Iic (a := -δ)).measurableSet
      have hnot_both : ¬ (IsMeagre Epos ∧ IsMeagre Eneg) := fun ⟨h₁, h₂⟩ ↦
        hn <| Filter.mem_of_superset (Filter.inter_mem h₁ h₂)
          fun x ⟨hx₁, hx₂⟩ (hxδ : δ ≤ |f x|) ↦
            (le_abs.mp hxδ).elim (fun (hxp : δ ≤ f x) ↦ hx₁ hxp)
              (fun (hxn : δ ≤ -f x) ↦ hx₂ (show f x ≤ -δ by linarith))
      rcases not_and_or.mp hnot_both with hnm | hnm
      · let U : RegularOpen X := hEm_pos.baireMeasurableSet.regularOpenRep
        have hUne : U ≠ ⊥ := fun hbot ↦ hnm <| by
          have hreq : Epos =ᵇ (U : Set X) := hEm_pos.baireMeasurableSet.residualEq_regularOpenRep
          rw [hbot, RegularOpen.coe_bot] at hreq
          exact Filter.mem_of_superset hreq fun _ hx hxE ↦ (hx.mp hxE).elim
        obtain ⟨P, hP, hUP, -⟩ :=
          Order.PFilter.exists_isPrime_mem_notMem_of_not_le (a := U) (b := ⊥) (by simp [hUne])
        let p : GleasonCover X := ⟨P, hP⟩
        have hb := evalGleasonAux_mem_Icc_of_mem (f := f) (p := p) hUP
          (a := δ) (b := max ‖mk f‖ δ) <| by
            filter_upwards [hEm_pos.baireMeasurableSet.residualEq_regularOpenRep.symm,
              eventually_abs_le_norm_mk f] with _ hxU hxf hx
            exact ⟨hxU.mp hx, (le_abs_self _).trans (hxf.trans (le_max_left _ _))⟩
        have hle_norm : evalGleasonAux f p ≤ ‖toContinuousGleasonAux f‖ :=
          (le_abs_self _).trans ((toContinuousGleasonAux f).norm_coe_le_norm p)
        linarith
      · let U : RegularOpen X := hEm_neg.baireMeasurableSet.regularOpenRep
        have hUne : U ≠ ⊥ := fun hbot ↦ hnm <| by
          have hreq : Eneg =ᵇ (U : Set X) := hEm_neg.baireMeasurableSet.residualEq_regularOpenRep
          rw [hbot, RegularOpen.coe_bot] at hreq
          exact Filter.mem_of_superset hreq fun _ hx hxE ↦ (hx.mp hxE).elim
        obtain ⟨P, hP, hUP, -⟩ :=
          Order.PFilter.exists_isPrime_mem_notMem_of_not_le (a := U) (b := ⊥) (by simp [hUne])
        let p : GleasonCover X := ⟨P, hP⟩
        have hb := evalGleasonAux_mem_Icc_of_mem (f := f) (p := p) hUP
          (a := -max ‖mk f‖ δ) (b := -δ) <| by
            filter_upwards [hEm_neg.baireMeasurableSet.residualEq_regularOpenRep.symm,
              eventually_abs_le_norm_mk f] with _ hxU hxf hx
            exact ⟨neg_le_of_abs_le (hxf.trans (le_max_left _ _)), hxU.mp hx⟩
        have hle_norm : -‖toContinuousGleasonAux f‖ ≤ evalGleasonAux f p :=
          neg_le_of_abs_le ((toContinuousGleasonAux f).norm_coe_le_norm p)
        linarith)

section GleasonIso

variable {X : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]

@[simp] lemma toContinuousGleasonLI_mk (f : BoundedBorelFun X) (p : GleasonCover X) :
    toContinuousGleasonLI X (mk f) p = evalGleasonAux f p := rfl

lemma toContinuousGleasonLI_one : toContinuousGleasonLI X 1 = 1 := by
  ext p
  change evalGleasonAux 1 p = 1
  exact evalGleasonAux_eq_of_forall_pos (f := 1) (L := 1) fun ε hε ↦
    ⟨⊤, p.top_mem, Eventually.of_forall fun _ _ ↦ by simpa using hε.le⟩

lemma toContinuousGleasonLI_sup (u v : BaireModMeager X) :
    toContinuousGleasonLI X (u ⊔ v) = toContinuousGleasonLI X u ⊔ toContinuousGleasonLI X v := by
  induction u using BaireModMeager.ind; rename_i f
  induction v using BaireModMeager.ind; rename_i g
  ext p; change evalGleasonAux (f ⊔ g) p = evalGleasonAux f p ⊔ evalGleasonAux g p
  refine evalGleasonAux_eq_of_forall_pos (f := f ⊔ g)
    (L := evalGleasonAux f p ⊔ evalGleasonAux g p) fun ε hε ↦ ?_
  obtain ⟨Uf, hUf, hf⟩ := exists_mem_osc_le f p hε
  obtain ⟨Ug, hUg, hg⟩ := exists_mem_osc_le g p hε
  refine ⟨Uf ⊓ Ug, p.toPFilter.inf_mem hUf hUg, ?_⟩
  filter_upwards [hf, hg] with x hxf hxg hxU
  have h₁ := abs_sub_le_iff.mp (hxf hxU.1)
  have h₂ := abs_sub_le_iff.mp (hxg hxU.2)
  change |max (f x) (g x) - max (evalGleasonAux f p) (evalGleasonAux g p)| ≤ ε
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_), ?_⟩
  · linarith [le_max_left (evalGleasonAux f p) (evalGleasonAux g p)]
  · linarith [le_max_right (evalGleasonAux f p) (evalGleasonAux g p)]
  · rcases max_cases (evalGleasonAux f p) (evalGleasonAux g p) with ⟨hmax, -⟩ | ⟨hmax, -⟩ <;>
      rw [hmax]
    · linarith [le_max_left (f x) (g x)]
    · linarith [le_max_right (f x) (g x)]

lemma toContinuousGleasonLI_inf (u v : BaireModMeager X) :
    toContinuousGleasonLI X (u ⊓ v) = toContinuousGleasonLI X u ⊓ toContinuousGleasonLI X v := by
  have heq : u ⊓ v = -((-u) ⊔ (-v)) := by
    induction u using BaireModMeager.ind; induction v using BaireModMeager.ind
    apply congrArg mk; apply BoundedBorelFun.ext_apply; intro x
    simp only [BoundedBorelFun.inf_apply, BoundedBorelFun.neg_apply, BoundedBorelFun.sup_apply,
      min_def, max_def]
    split_ifs <;> linarith
  rw [heq, map_neg, toContinuousGleasonLI_sup, map_neg, map_neg]
  ext p
  simp only [ContinuousMap.inf_apply, neg_apply, ContinuousMap.sup_apply]
  change -max (-(toContinuousGleasonLI X u p)) (-(toContinuousGleasonLI X v p)) =
    min (toContinuousGleasonLI X u p) (toContinuousGleasonLI X v p)
  simp only [min_def, max_def]; split_ifs <;> linarith

theorem surjective_toContinuousGleasonLI : Surjective (toContinuousGleasonLI X) := by
  let Φ := toContinuousGleasonLI X
  let S : Submodule ℝ C(GleasonCover X, ℝ) := LinearMap.range Φ.toLinearMap
  have hS_coe : (S : Set C(GleasonCover X, ℝ)) = Set.range Φ := LinearMap.coe_range Φ.toLinearMap
  have hclosed : IsClosed (S : Set C(GleasonCover X, ℝ)) :=
    hS_coe ▸ Φ.isometry.isUniformInducing.isComplete_range.isClosed
  have honeS : (1 : C(GleasonCover X, ℝ)) ∈ S :=
    LinearMap.mem_range.mpr ⟨1, toContinuousGleasonLI_one⟩
  have hsupS : ∀ f ∈ (S : Set C(GleasonCover X, ℝ)), ∀ g ∈ (S : Set C(GleasonCover X, ℝ)),
      f ⊔ g ∈ (S : Set C(GleasonCover X, ℝ)) := by
    intro f hf g hg
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hf)
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hg)
    exact LinearMap.mem_range.mpr ⟨u ⊔ v, toContinuousGleasonLI_sup u v⟩
  have hinfS : ∀ f ∈ (S : Set C(GleasonCover X, ℝ)), ∀ g ∈ (S : Set C(GleasonCover X, ℝ)),
      f ⊓ g ∈ (S : Set C(GleasonCover X, ℝ)) := by
    intro f hf g hg
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hf)
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hg)
    exact LinearMap.mem_range.mpr ⟨u ⊓ v, toContinuousGleasonLI_inf u v⟩
  have hsep : ∀ ⦃p q : GleasonCover X⦄, p ≠ q → ∃ f ∈ S, f p ≠ f q := fun p q hpq ↦ by
    have hset : (p : Set (RegularOpen X)) ≠ (q : Set (RegularOpen X)) :=
      fun h ↦ hpq (SetLike.coe_injective h)
    obtain ⟨V, hV⟩ := not_forall.mp (mt Set.ext hset)
    refine ⟨Φ (mk (BoundedBorelFun.indicatorOne V.isOpen.measurableSet)),
      LinearMap.mem_range_self Φ.toLinearMap _, ?_⟩
    change toContinuousGleasonAux _ p ≠ toContinuousGleasonAux _ q
    rw [toContinuousGleasonAux_indicatorOne, toContinuousGleasonAux_indicatorOne]
    by_cases hp : V ∈ p
    · have hq : V ∉ q := fun hq ↦ hV (iff_of_true hp hq)
      rw [Set.indicator_of_mem (StoneSpectrum.mem_basicSet.mpr hp),
        Set.indicator_of_notMem (mt StoneSpectrum.mem_basicSet.mp hq), Pi.one_apply]
      norm_num
    · have hq : V ∈ q := by_contra fun hq ↦ hV (iff_of_false hp hq)
      rw [Set.indicator_of_notMem (mt StoneSpectrum.mem_basicSet.mp hp),
        Set.indicator_of_mem (StoneSpectrum.mem_basicSet.mpr hq), Pi.one_apply]
      norm_num
  have htop := ContinuousMap.sublattice_closure_eq_top (S : Set C(GleasonCover X, ℝ))
    ⟨1, honeS⟩ hinfS hsupS (separatesPointsStrongly_of_submodule_one S honeS hsep)
  rw [hclosed.closure_eq] at htop
  intro g
  have hg : g ∈ S := SetLike.mem_coe.mp (htop.symm ▸ trivial)
  exact LinearMap.mem_range.mp hg

variable (X) in
/-- Surjective linear lattice isometry `BaireModMeager X ≃ₗᵢ[ℝ] C(GleasonCover X, ℝ)` identifying
bounded Borel functions modulo meager sets on a Baire space `X` with continuous real-valued
functions on its Gleason cover `GleasonCover X`. -/
noncomputable def equivContinuousMapGleason : BaireModMeager X ≃ₗᵢ[ℝ] C(GleasonCover X, ℝ) :=
  LinearIsometryEquiv.ofSurjective (toContinuousGleasonLI X) surjective_toContinuousGleasonLI

theorem equivContinuousMapGleason_mk (f : BoundedBorelFun X) (p : GleasonCover X) :
    equivContinuousMapGleason X (mk f) p = evalGleasonAux f p := rfl

@[simp] theorem equivContinuousMapGleason_one : equivContinuousMapGleason X 1 = 1 :=
  toContinuousGleasonLI_one

@[simp] theorem equivContinuousMapGleason_sup (u v : BaireModMeager X) :
    equivContinuousMapGleason X (u ⊔ v) =
      equivContinuousMapGleason X u ⊔ equivContinuousMapGleason X v :=
  toContinuousGleasonLI_sup u v

@[simp] theorem equivContinuousMapGleason_inf (u v : BaireModMeager X) :
    equivContinuousMapGleason X (u ⊓ v) =
      equivContinuousMapGleason X u ⊓ equivContinuousMapGleason X v :=
  toContinuousGleasonLI_inf u v

@[simp] theorem equivContinuousMapGleason_indicatorOne (V : RegularOpen X) (p : GleasonCover X) :
    equivContinuousMapGleason X (mk (BoundedBorelFun.indicatorOne V.isOpen.measurableSet)) p =
      (StoneSpectrum.basicSet V).indicator 1 p :=
  toContinuousGleasonAux_indicatorOne V p

/-- `BaireModMeager.equivContinuousMapGleason` intertwines `BaireModMeager.ofContinuousMap` with
precomposition by `TopologicalSpace.gleasonCoverMap` on any compact Hausdorff space. -/
@[simp]
theorem equivContinuousMapGleason_ofContinuousMap {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : C(Y, ℝ)) (p : GleasonCover Y) :
    equivContinuousMapGleason Y (ofContinuousMap Y f) p = f (gleasonCoverMap Y p) := by
  rw [ofContinuousMap_apply, equivContinuousMapGleason_mk]
  refine evalGleasonAux_eq_of_forall_pos (X := Y) (f := f.toBoundedBorelFun)
    (L := f (gleasonCoverMap Y p)) fun ε hε ↦ ?_
  let x₀ : Y := gleasonCoverMap Y p
  let O : Set Y := {y : Y | |f y - f x₀| < ε}
  have hOo : IsOpen O := isOpen_lt (f.continuous.sub continuous_const).norm continuous_const
  have hx₀O : x₀ ∈ O := by simp [O, x₀, hε]
  let U : RegularOpen Y := RegularOpen.ofSet O
  have hUp : U ∈ p := by
    by_contra hnot
    have hcompl : Uᶜ ∈ p := (p.mem_or_compl_mem U).resolve_left hnot
    have hsub : ((Uᶜ : RegularOpen Y) : Set Y) ⊆ Oᶜ := by
      rw [RegularOpen.coe_compl]
      exact compl_subset_compl.mpr ((interior_maximal subset_closure hOo).trans subset_closure)
    exact closure_minimal hsub hOo.isClosed_compl (gleasonCoverMap_mem_closure hcompl) hx₀O
  refine ⟨U, hUp, Eventually.of_forall fun y hyU ↦ ?_⟩
  exact closure_minimal (fun _ hz ↦ le_of_lt hz)
    (isClosed_le (f.continuous.sub continuous_const).norm continuous_const)
    (interior_subset hyU)

end GleasonIso

end ContinuousEmbeddingAndGleason

end BaireModMeager

namespace TopologicalSpace

section CategoryPreserving

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is **category-preserving** if `f` is continuous
and the preimage of every nowhere dense subset of `Y` is nowhere dense in `X`. -/
def IsCategoryPreserving (f : X → Y) : Prop :=
  Continuous f ∧ ∀ A : Set Y, IsNowhereDense A → IsNowhereDense (f ⁻¹' A)

@[simp, grind =]
theorem isCategoryPreserving_iff {f : X → Y} :
    IsCategoryPreserving f ↔
      Continuous f ∧ ∀ A : Set Y, IsNowhereDense A → IsNowhereDense (f ⁻¹' A) := Iff.rfl

lemma IsCategoryPreserving.continuous {f : X → Y} (hf : IsCategoryPreserving f) : Continuous f :=
  hf.1

lemma IsCategoryPreserving.preimage_isNowhereDense {f : X → Y} (hf : IsCategoryPreserving f)
    {A : Set Y} (hA : IsNowhereDense A) : IsNowhereDense (f ⁻¹' A) := hf.2 A hA

theorem isCategoryPreserving_id : IsCategoryPreserving (id : X → X) :=
  ⟨continuous_id, fun _ hA ↦ hA⟩

theorem IsCategoryPreserving.comp {g : Y → Z} {f : X → Y}
    (hg : IsCategoryPreserving g) (hf : IsCategoryPreserving f) :
    IsCategoryPreserving (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous,
    fun _ hA ↦ hf.preimage_isNowhereDense (hg.preimage_isNowhereDense hA)⟩

theorem _root_.Homeomorph.isCategoryPreserving (e : X ≃ₜ Y) : IsCategoryPreserving e := by
  refine ⟨e.continuous, fun A hA ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have him : e x ∈ e '' interior (closure (e ⁻¹' A)) := mem_image_of_mem e hx
  have hsub : e '' interior (closure (e ⁻¹' A)) ⊆ closure A := by
    calc e '' interior (closure (e ⁻¹' A))
        ⊆ e '' closure (e ⁻¹' A) := image_mono interior_subset
      _ = closure (e '' (e ⁻¹' A)) := e.image_closure (e ⁻¹' A)
      _ = closure A := by rw [e.surjective.image_preimage]
  have hint : e x ∈ interior (closure A) :=
    interior_maximal hsub (e.isOpenMap _ isOpen_interior) him
  rw [hA] at hint; exact hint

/-- Every irreducible continuous surjection `π : X → Y` from a compact space `X` onto a Hausdorff
space `Y` is category-preserving. -/
theorem IsIrreducibleMap.isCategoryPreserving [CompactSpace X] [T2Space Y] {π : X → Y}
    (hπ : IsIrreducibleMap π) : IsCategoryPreserving π := by
  refine ⟨hπ.continuous, fun A hA ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hπ.nonempty_smallImage isOpen_interior ⟨x, hx⟩
  have hsub : smallImage π (interior (closure (π ⁻¹' A))) ⊆ closure A := fun z hz ↦ by
    obtain ⟨w, rfl⟩ := hπ.surjective z
    exact hπ.continuous.closure_preimage_subset A (interior_subset (mem_smallImage_iff.mp hz w rfl))
  have hy_int : y ∈ interior (closure A) :=
    interior_maximal hsub (hπ.isOpen_smallImage isOpen_interior) hy
  rw [hA] at hy_int; exact hy_int

/-- Under a category-preserving map `f : X → Y`, preimages of residual sets are residual
(`Tendsto f (residual X) (residual Y)`). -/
theorem IsCategoryPreserving.tendsto_residual {f : X → Y} (hf : IsCategoryPreserving f) :
    Tendsto f (residual X) (residual Y) := by
  intro s hs
  rw [Filter.mem_map, mem_residual_iff]; rw [mem_residual_iff] at hs
  obtain ⟨S, hSo, hSd, hSc, hSsub⟩ := hs
  refine ⟨(fun t ↦ f ⁻¹' t) '' S, ?_, ?_, hSc.image _, fun x hx ↦
    hSsub fun t ht ↦ hx (f ⁻¹' t) ⟨t, ht, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩; exact (hSo t ht).preimage hf.continuous
  · rintro _ ⟨t, ht, rfl⟩
    have hnd : IsNowhereDense tᶜ := by
      rw [IsNowhereDense, (hSo t ht).isClosed_compl.closure_eq, interior_compl,
        (hSd t ht).closure_eq, compl_univ]
    have hint := hf.preimage_isNowhereDense hnd
    rw [IsNowhereDense, preimage_compl,
      ((hSo t ht).preimage hf.continuous).isClosed_compl.closure_eq,
      interior_compl, Set.compl_empty_iff] at hint
    exact dense_iff_closure_eq.mpr hint

/-- Under a category-preserving map `f : X → Y`, preimages of meager sets are meager. -/
theorem IsCategoryPreserving.preimage_isMeagre {f : X → Y} (hf : IsCategoryPreserving f)
    {M : Set Y} (hM : IsMeagre M) : IsMeagre (f ⁻¹' M) :=
  hf.tendsto_residual hM

end CategoryPreserving

end TopologicalSpace

namespace BaireModMeager

section Functoriality

open TopologicalSpace

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

/-- Underlying function of `BaireModMeager.comap`. -/
def comapFun {f : X → Y} (hf : IsCategoryPreserving f) :
    BaireModMeager Y → BaireModMeager X :=
  Quotient.map (BoundedBorelFun.comap hf.continuous.measurable)
    fun _ _ h ↦ hf.tendsto_residual.eventually h

/-- Contractive linear pullback `BaireModMeager Y →L[ℝ] BaireModMeager X` induced by a
category-preserving map `f : X → Y`, sending `[g] ↦ [g ∘ f]`. -/
noncomputable def comap {f : X → Y} (hf : IsCategoryPreserving f) :
    BaireModMeager Y →L[ℝ] BaireModMeager X :=
  LinearMap.mkContinuous
    { toFun := comapFun hf
      map_add' := BaireModMeager.ind₂ fun _ _ ↦ rfl
      map_smul' := fun _ ↦ BaireModMeager.ind fun _ ↦ rfl }
    1
    (BaireModMeager.ind fun g ↦ by
      rw [one_mul]
      exact (norm_mk_le_iff (f := BoundedBorelFun.comap hf.continuous.measurable g)
        (essSupNorm_mem g).1).mpr
        (hf.tendsto_residual.eventually (eventually_abs_le_norm_mk g)))

lemma comap_mk {f : X → Y} (hf : IsCategoryPreserving f) (g : BoundedBorelFun Y) :
    comap hf (mk g) = mk (BoundedBorelFun.comap hf.continuous.measurable g) := rfl

@[simp] lemma comap_one {f : X → Y} (hf : IsCategoryPreserving f) : comap hf 1 = 1 := rfl

@[simp] lemma comap_sup {f : X → Y} (hf : IsCategoryPreserving f) (u v : BaireModMeager Y) :
    comap hf (u ⊔ v) = comap hf u ⊔ comap hf v := by
  induction u using BaireModMeager.ind; induction v using BaireModMeager.ind; rfl

@[simp] lemma comap_inf {f : X → Y} (hf : IsCategoryPreserving f) (u v : BaireModMeager Y) :
    comap hf (u ⊓ v) = comap hf u ⊓ comap hf v := by
  induction u using BaireModMeager.ind; induction v using BaireModMeager.ind; rfl

theorem norm_comap_le {f : X → Y} (hf : IsCategoryPreserving f) (u : BaireModMeager Y) :
    ‖comap hf u‖ ≤ ‖u‖ := by
  induction u using BaireModMeager.ind; rename_i g
  exact (norm_mk_le_iff (f := BoundedBorelFun.comap hf.continuous.measurable g)
    (essSupNorm_mem g).1).mpr
    (hf.tendsto_residual.eventually (eventually_abs_le_norm_mk g))

@[simp] theorem comap_id :
    comap (isCategoryPreserving_id (X := X)) = ContinuousLinearMap.id ℝ (BaireModMeager X) :=
  ContinuousLinearMap.ext (BaireModMeager.ind fun _ ↦ rfl)

theorem comap_comp {g : Y → Z} {f : X → Y}
    (hg : IsCategoryPreserving g) (hf : IsCategoryPreserving f) :
    comap (hg.comp hf) = (comap hf).comp (comap hg) :=
  ContinuousLinearMap.ext (BaireModMeager.ind fun _ ↦ rfl)

@[simp] theorem comap_ofContinuousMap [CompactSpace X] [BaireSpace X] [CompactSpace Y]
    [BaireSpace Y] {f : X → Y} (hf : IsCategoryPreserving f) (g : C(Y, ℝ)) :
    comap hf (ofContinuousMap Y g) = ofContinuousMap X (g.comp ⟨f, hf.continuous⟩) := rfl

/-- Covariant isometric linear lattice isomorphism `BaireModMeager X ≃ₗᵢ[ℝ] BaireModMeager Y`
induced by a homeomorphism `e : X ≃ₜ Y` via pushforward (`u ↦ u ∘ e.symm`). -/
noncomputable def mapHomeomorph (e : X ≃ₜ Y) : BaireModMeager X ≃ₗᵢ[ℝ] BaireModMeager Y where
  toFun := comap e.symm.isCategoryPreserving
  invFun := comap e.isCategoryPreserving
  left_inv := BaireModMeager.ind fun f ↦ by
    simp only [comap_mk]; exact congrArg mk (BoundedBorelFun.ext_apply fun x ↦ by simp)
  right_inv := BaireModMeager.ind fun g ↦ by
    simp only [comap_mk]; exact congrArg mk (BoundedBorelFun.ext_apply fun y ↦ by simp)
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := BaireModMeager.ind fun f ↦
    le_antisymm (norm_comap_le e.symm.isCategoryPreserving (mk f)) <| by
      have h := norm_comap_le e.isCategoryPreserving (comap e.symm.isCategoryPreserving (mk f))
      have hinv :
          comap e.isCategoryPreserving (comap e.symm.isCategoryPreserving (mk f)) = mk f := by
        simp only [comap_mk]; exact congrArg mk (BoundedBorelFun.ext_apply fun x ↦ by simp)
      rwa [hinv] at h

@[simp] lemma mapHomeomorph_mk (e : X ≃ₜ Y) (f : BoundedBorelFun X) :
    mapHomeomorph e (mk f) = mk (BoundedBorelFun.comap e.symm.continuous.measurable f) := rfl

@[simp] lemma mapHomeomorph_one (e : X ≃ₜ Y) : mapHomeomorph e 1 = 1 := rfl

@[simp] lemma mapHomeomorph_sup (e : X ≃ₜ Y) (u v : BaireModMeager X) :
    mapHomeomorph e (u ⊔ v) = mapHomeomorph e u ⊔ mapHomeomorph e v :=
  comap_sup e.symm.isCategoryPreserving u v

@[simp] lemma mapHomeomorph_inf (e : X ≃ₜ Y) (u v : BaireModMeager X) :
    mapHomeomorph e (u ⊓ v) = mapHomeomorph e u ⊓ mapHomeomorph e v :=
  comap_inf e.symm.isCategoryPreserving u v

@[simp] lemma mapHomeomorph_refl :
    mapHomeomorph (Homeomorph.refl X) = LinearIsometryEquiv.refl ℝ (BaireModMeager X) :=
  LinearIsometryEquiv.ext (BaireModMeager.ind fun _ ↦ rfl)

@[simp] lemma mapHomeomorph_symm (e : X ≃ₜ Y) :
    (mapHomeomorph e).symm = mapHomeomorph e.symm :=
  LinearIsometryEquiv.ext (BaireModMeager.ind fun _ ↦ rfl)

@[simp] lemma mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    mapHomeomorph (e₁.trans e₂) = (mapHomeomorph e₁).trans (mapHomeomorph e₂) :=
  LinearIsometryEquiv.ext (BaireModMeager.ind fun _ ↦ rfl)

/-- Compatibility of `BaireModMeager.mapHomeomorph` with `equivContinuousMapGleason` and
`GleasonCover.mapHomeomorph`. -/
@[simp]
theorem equivContinuousMapGleason_mapHomeomorph [BaireSpace X] [BaireSpace Y]
    (e : X ≃ₜ Y) (u : BaireModMeager X) (q : GleasonCover Y) :
    equivContinuousMapGleason Y (mapHomeomorph e u) q =
      equivContinuousMapGleason X u ((GleasonCover.mapHomeomorph e).symm q) := by
  induction u using BaireModMeager.ind; rename_i f
  rw [mapHomeomorph_mk, equivContinuousMapGleason_mk, equivContinuousMapGleason_mk]
  have hsub : ∀ r : ℝ,
      sublevelRO (BoundedBorelFun.comap e.symm.continuous.measurable f) r =
        RegularOpen.mapHomeomorph e (sublevelRO f r) := fun r ↦ by
    rw [sublevelRO, BaireMeasurableSet.regularOpenRep_eq_iff, RegularOpen.coe_mapHomeomorph]
    exact e.symm.isCategoryPreserving.tendsto_residual.eventually (sublevelRO_residualEq f r)
  exact congrArg sInf (Set.ext fun r ↦ by simp only [mem_ofPred_eq, hsub]; rfl)

end Functoriality

end BaireModMeager
