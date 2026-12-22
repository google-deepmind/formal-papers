module

public import PaperLib.Probability.Ergodic.Riesz.CondExp
public import PaperLib.Probability.Ergodic.Riesz.UniversalCompleteness
public import PaperLib.Probability.Ergodic.Riesz.UniversalEmbed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $L^1(T)$ Space and Extended Conditional Expectation of a Conditional Riesz Triple

For a conditional Riesz triple `(E, e, T)` with universal completion
`E^u = UniversalCompletion e he` and canonical Riesz embedding `univEmbed e : E →ₗ[ℝ] E^u`, this
module constructs the natural domain `L^1(T)` of the extended conditional expectation `extCondExp`
(following Kuo, Labuschagne, and Watson, *Conditional expectations on Riesz spaces*,
J. Math. Anal. Appl. 303 (2005), 509–521):

1. **Positive domain cone `l1Cone` and positive extension `extCondExpPos`**:
   `hT.l1Cone` consists of all `u ≥ 0` in `E^u` for which
   `{univEmbed e (T y) | 0 ≤ y ∧ univEmbed e y ≤ u}` is bounded above in `E^u`, with
   `hT.extCondExpPos u = latticeSup {univEmbed e (T y) | 0 ≤ y ∧ univEmbed e y ≤ u}`.
   We prove order density of the lower-approximating set `{y : E | 0 ≤ y ∧ univEmbed e y ≤ u}`,
   additivity, positive homogeneity, strict positivity, invariance of `hT.l1Cone` and idempotence
   of `extCondExpPos`, and order continuity from below (monotone convergence / Beppo Levi) on
   `hT.l1Cone`.
2. **The vector lattice `l1Space` ($L^1(T) = D - D$) and embedding `l1Embed`**:
   `hT.l1Space : Submodule ℝ (UniversalCompletion e hT.nonneg_unit)` consists of all `f` with
   `|f| ∈ hT.l1Cone`. It is an order ideal and regular sublattice of `E^u`, hence Dedekind complete,
   and receives an order-continuous, injective Riesz embedding `hT.l1Embed : E →ₗ[ℝ] ↥hT.l1Space`
   onto an order-dense order ideal.
3. **Extended conditional expectation `extCondExp`**:
   `hT.extCondExp : ↥hT.l1Space →ₗ[ℝ] ↥hT.l1Space` extends `T` (`extCondExp_l1Embed`) and makes
   `(↥hT.l1Space, hT.l1Unit, hT.extCondExp)` a conditional Riesz triple
   (`conditionalRieszTriple_extCondExp`).

## Main declarations

- `VectorLattice.ConditionalRieszTriple.l1Cone`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_nonneg`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_mem_l1Cone`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_idem`,
  `VectorLattice.ConditionalRieszTriple.univEmbed_mem_l1Cone`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_univEmbed`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_mono`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_add`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_smul`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_eq_zero_iff`,
  `VectorLattice.ConditionalRieszTriple.extCondExpPos_orderContinuous_below`
- `VectorLattice.ConditionalRieszTriple.l1Space`,
  `VectorLattice.ConditionalRieszTriple.isOrderIdeal_l1Space`,
  `VectorLattice.ConditionalRieszTriple.isRegularSublattice_l1Space`,
  `VectorLattice.ConditionalRieszTriple.instIsDedekindCompleteL1Space`,
  `VectorLattice.ConditionalRieszTriple.mem_l1Space_iff_sub_l1Cone`
- `VectorLattice.ConditionalRieszTriple.l1Unit`,
  `VectorLattice.ConditionalRieszTriple.l1Embed`,
  `VectorLattice.ConditionalRieszTriple.isLatticeHom_l1Embed`,
  `VectorLattice.ConditionalRieszTriple.l1Embed_unit`,
  `VectorLattice.ConditionalRieszTriple.l1Embed_injective`,
  `VectorLattice.ConditionalRieszTriple.isOrderIdeal_range_l1Embed`,
  `VectorLattice.ConditionalRieszTriple.isOrderDense_range_l1Embed`,
  `VectorLattice.ConditionalRieszTriple.isOrderContinuous_l1Embed`
- `VectorLattice.ConditionalRieszTriple.extCondExp`,
  `VectorLattice.ConditionalRieszTriple.extCondExp_of_nonneg`,
  `VectorLattice.ConditionalRieszTriple.extCondExp_l1Embed`,
  `VectorLattice.ConditionalRieszTriple.conditionalRieszTriple_extCondExp`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

section L1Definitions

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

/-- The positive cone `D` of integrable nonnegative elements in the universal completion
`UniversalCompletion e hT.nonneg_unit` with respect to a conditional Riesz triple `(E, e, T)`. -/
def ConditionalRieszTriple.l1Cone (hT : ConditionalRieszTriple E e T) :
    Set (UniversalCompletion e hT.nonneg_unit) :=
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  {u | 0 ≤ u ∧
    BddAbove ((fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u})}

/-- Unfolding characterization of `ConditionalRieszTriple.l1Cone`. -/
@[simp, grind =]
lemma ConditionalRieszTriple.mem_l1Cone_iff (hT : ConditionalRieszTriple E e T)
    {u : UniversalCompletion e hT.nonneg_unit} :
    u ∈ hT.l1Cone ↔
      let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
      0 ≤ u ∧
        BddAbove ((fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}) :=
  Iff.rfl

/-- Positive extension `T̂₊ : (E^u)⁺ → (E^u)⁺` of a conditional expectation `T` via lower
approximation from `E⁺`. -/
noncomputable def ConditionalRieszTriple.extCondExpPos (hT : ConditionalRieszTriple E e T)
    (u : UniversalCompletion e hT.nonneg_unit) : UniversalCompletion e hT.nonneg_unit :=
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  latticeSup ((fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u})

/-- Definitional unfolding of `ConditionalRieszTriple.extCondExpPos`. -/
lemma ConditionalRieszTriple.extCondExpPos_def (hT : ConditionalRieszTriple E e T)
    (u : UniversalCompletion e hT.nonneg_unit) :
    hT.extCondExpPos u =
      let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
      latticeSup ((fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}) :=
  rfl

end L1Definitions

section OrderHelpers

private lemma posPart_le_abs' {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    (x : X) : x⁺ ≤ |x| :=
  sup_le (le_abs_self x) (abs_nonneg x)

private lemma negPart_le_abs' {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    (x : X) : x⁻ ≤ |x| :=
  sup_le (neg_le_abs x) (abs_nonneg x)

private lemma isLUB_sup_of_bdd {X : Type*} [PartialOrder X] [Zero X] [IsDedekindComplete X]
    {S : Set X} (hne : S.Nonempty) (hbdd : BddAbove S) : IsLUB S (latticeSup S) :=
  isLUB_latticeSup (IsDedekindComplete.exists_isLUB hne hbdd)

private lemma isLUB_of_directedOn_of_isOrderContinuous
    {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    {f : X → Y} (hf : IsOrderContinuous f) (hmono : Monotone f)
    {ι : Type*} [Nonempty ι] {z : ι → X} {y : X}
    (hdir : DirectedOn (· ≤ ·) (Set.range z)) (hlub : IsLUB (Set.range z) y) :
    IsLUB (Set.range fun i ↦ f (z i)) (f y) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨by rintro _ ⟨i, rfl⟩; exact hmono (hlub.1 ⟨i, rfl⟩), fun w hw ↦ ?_⟩
  let Δ := ↥(Set.range z)
  have hneΔ : Nonempty Δ := ⟨⟨z i₀, i₀, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun d₁ d₂ ↦ by
    obtain ⟨x₃, hx₃, h₁, h₂⟩ := hdir d₁.val d₁.property d₂.val d₂.property
    exact ⟨⟨x₃, hx₃⟩, h₁, h₂⟩⟩
  let S : Set X := {s : X | ∃ d : Δ, s = y - d.val}
  have hS_ne : S.Nonempty := ⟨y - z i₀, ⟨z i₀, i₀, rfl⟩, rfl⟩
  have hS_dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
    obtain ⟨d₃, h₁, h₂⟩ := directed_of (· ≤ ·) d₁ d₂
    exact ⟨y - d₃.val, ⟨d₃, rfl⟩,
      sub_le_sub_left (show d₁.val ≤ d₃.val from h₁) y,
      sub_le_sub_left (show d₂.val ≤ d₃.val from h₂) y⟩
  have hS_glb : IsGLB S 0 := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rintro _ ⟨d, rfl⟩
      exact sub_nonneg.mpr (hlub.1 d.property)
    · have hy_le : y ≤ y - v := hlub.2 (by
        rintro _ ⟨i, rfl⟩
        exact le_sub_comm.mp (hv ⟨⟨z i, i, rfl⟩, rfl⟩))
      exact sub_nonpos.mp ((sub_le_iff_le_add'.mpr (by simpa [sub_eq_add_neg] using hy_le)).trans_eq
        (sub_self y))
  have hnet : OrderTendsto (fun d : Δ ↦ d.val) y := by
    refine orderTendsto_iff.mpr ⟨S, hS_ne, hS_dir, hS_glb, ?_⟩
    rintro _ ⟨d, rfl⟩
    refine ⟨d, fun t ht ↦ ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hlub.1 t.property)), neg_sub]
    exact sub_le_sub_left (show d.val ≤ t.val from ht) y
  obtain ⟨U, ⟨u₀, hu₀⟩, _, hglbU, hboundU⟩ := orderTendsto_iff.mp (hf.orderTendsto hnet)
  have hfy_le : f y - w ∈ lowerBounds U := by
    intro u hu
    obtain ⟨d, hd⟩ := hboundU u hu
    obtain ⟨i, hi⟩ := d.property
    have hfd_le_w : f d.val ≤ w := hi ▸ hw ⟨i, rfl⟩
    have hdiff : f y - f d.val ≤ u := by
      have h1 := hd d le_rfl
      dsimp only [Function.comp_apply] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr (hmono (hlub.1 d.property))), neg_sub] at h1
      exact h1
    exact (sub_le_sub_left hfd_le_w (f y)).trans hdiff
  exact sub_nonpos.mp (hglbU.2 hfy_le)

end OrderHelpers

section L1ConeTheory

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

private lemma lowerSet_nonempty [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg} (hu : 0 ≤ u) :
    {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}.Nonempty :=
  ⟨0, le_rfl, by simpa only [map_zero] using hu⟩

private lemma isLUB_univEmbed_lowerSet [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg} (hu : 0 ≤ u) :
    IsLUB (univEmbed e '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}) u := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact hy.2, fun w hw ↦ ?_⟩
  set uw := u ⊓ w
  have huw0 : 0 ≤ uw := le_inf hu (hw ⟨0, ⟨le_rfl, by simpa only [map_zero] using hu⟩, map_zero _⟩)
  have huw_le_u : uw ≤ u := inf_le_left
  have huw_le_w : uw ≤ w := inf_le_right
  set d := u - uw
  have hd0 : 0 ≤ d := sub_nonneg.mpr huw_le_u
  have hd_eq : d = 0 := by
    by_contra hd_ne
    have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_ne)
    obtain ⟨v, ⟨y, rfl⟩, hy_pos, hy_le_d⟩ :=
      (isOrderDense_iff.mp (isOrderDense_range_univEmbed e)) (x := d) hd_pos
    have hy0 : 0 ≤ y := by
      have hneg0 : univEmbed e (y⁻) = 0 := by
        rw [(isLatticeHom_univEmbed e).map_negPart, negPart_eq_zero.mpr hy_pos.le]
      exact negPart_eq_zero.mp (univEmbed_injective e (hneg0.trans (map_zero _).symm))
    have hnsmul_le : ∀ n : ℕ, n • univEmbed e y ≤ u := by
      intro n
      induction n with
      | zero => simpa using hu
      | succ n ih =>
        have hny_mem : n • y ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ u} :=
          ⟨nsmul_nonneg hy0 n, by rwa [map_nsmul]⟩
        have hny_le_w : n • univEmbed e y ≤ w := by
          rw [← map_nsmul]; exact hw ⟨n • y, hny_mem, rfl⟩
        have hny_le_uw : n • univEmbed e y ≤ uw := le_inf ih hny_le_w
        calc (n + 1) • univEmbed e y
            = univEmbed e y + n • univEmbed e y := succ_nsmul' _ _
          _ ≤ d + uw := add_le_add hy_le_d hny_le_uw
          _ = u := sub_add_cancel u uw
    have hy_zero : univEmbed e y = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hy_pos.le hu hnsmul_le
    exact hy_pos.ne' hy_zero
  have hu_eq_uw : u = uw := sub_eq_zero.mp hd_eq
  exact hu_eq_uw ▸ huw_le_w

private lemma univEmbed_nonneg_iff [IsWeakOrderUnit e] {y : E} :
    0 ≤ univEmbed e y ↔ 0 ≤ y := by
  refine ⟨fun h ↦ ?_, (isLatticeHom_univEmbed e).nonneg_of_nonneg⟩
  have hneg0 : univEmbed e (y⁻) = 0 := by
    rw [(isLatticeHom_univEmbed e).map_negPart, negPart_eq_zero.mpr h]
  exact negPart_eq_zero.mp (univEmbed_injective e (hneg0.trans (map_zero _).symm))

private lemma exists_univEmbed_eq_of_nonneg_le [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg} {x : E}
    (hu0 : 0 ≤ u) (hu_le : u ≤ univEmbed e x) :
    ∃! y : E, 0 ≤ y ∧ univEmbed e y = u := by
  have habs_le : |u| ≤ |univEmbed e x| := by
    rw [abs_of_nonneg hu0, ← (isLatticeHom_univEmbed e).map_abs]
    exact hu_le.trans ((isLatticeHom_univEmbed e).monotone (le_abs_self x))
  obtain ⟨y, hy⟩ := (isOrderIdeal_iff.mp (isOrderIdeal_range_univEmbed e)) habs_le ⟨x, rfl⟩
  have hy0 : 0 ≤ y := univEmbed_nonneg_iff.mp (hy ▸ hu0)
  exact ⟨y, ⟨hy0, hy⟩, fun y' ⟨_, hy'⟩ ↦ univEmbed_injective e (hy'.trans hy.symm)⟩

/-- `hT.extCondExpPos u` is nonnegative whenever `u ∈ hT.l1Cone`. -/
theorem ConditionalRieszTriple.extCondExpPos_nonneg (hT : ConditionalRieszTriple E e T)
    {u : UniversalCompletion e hT.nonneg_unit} (hu : u ∈ hT.l1Cone) :
    0 ≤ hT.extCondExpPos u := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  have h0_mem : (0 : UniversalCompletion e hT.nonneg_unit) ∈
      (fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u} :=
    ⟨0, ⟨le_rfl, by simpa only [map_zero] using hu.1⟩, by dsimp only; rw [map_zero, map_zero]⟩
  exact (isLUB_sup_of_bdd ⟨0, h0_mem⟩ hu.2).1 h0_mem

private lemma univEmbed_map_le_extCondExpPos (hT : ConditionalRieszTriple E e T)
    [IsWeakOrderUnit e] {u : UniversalCompletion e hT.nonneg_unit} (hu : u ∈ hT.l1Cone)
    {z : E} (hzu : univEmbed e z ≤ hT.extCondExpPos u) :
    univEmbed e (T z) ≤ hT.extCondExpPos u := by
  let I := {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}
  have hneI : Nonempty I := ⟨⟨0, le_rfl, by simpa only [map_zero] using hu.1⟩⟩
  have hne : ((fun y : E ↦ univEmbed e (T y)) '' I).Nonempty :=
    (lowerSet_nonempty hu.1).image _
  have hlu := isLUB_sup_of_bdd hne hu.2
  have hinf_lub : IsLUB ((univEmbed e z ⊓ ·) '' ((fun y : E ↦ univEmbed e (T y)) '' I))
      (univEmbed e z) := by
    have h1 := isLUB_image_inf_left hlu (univEmbed e z)
    rwa [← ConditionalRieszTriple.extCondExpPos_def hT u, inf_eq_left.mpr hzu] at h1
  have hz_dir : DirectedOn (· ≤ ·) (Set.range fun y : I ↦ z ⊓ T y.val) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hij : i.val ⊔ j.val ∈ I := ⟨le_sup_of_le_left i.property.1, by
      rw [(isLatticeHom_univEmbed e).map_sup]; exact sup_le i.property.2 j.property.2⟩
    refine ⟨z ⊓ T (i.val ⊔ j.val), ⟨⟨i.val ⊔ j.val, hij⟩, rfl⟩, ?_, ?_⟩
    · exact inf_le_inf_left z
        (LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive le_sup_left)
    · exact inf_le_inf_left z
        (LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive le_sup_right)
  have hz_lub : IsLUB (Set.range fun y : I ↦ z ⊓ T y.val) z := by
    refine ⟨fun _ ⟨_, hy⟩ ↦ hy ▸ inf_le_left, fun w hw ↦ ?_⟩
    have hw_u : univEmbed e z ≤ univEmbed e w := by
      refine hinf_lub.2 ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      dsimp only
      rw [← (isLatticeHom_univEmbed e).map_inf]
      exact (isLatticeHom_univEmbed e).monotone (hw ⟨⟨y, hy⟩, rfl⟩)
    exact inf_eq_left.mp (univEmbed_injective e
      (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hw_u]))
  have hoc_comp : IsOrderContinuous (fun x : E ↦ univEmbed e (T x)) :=
    (isOrderContinuous_univEmbed e).comp hT.isOrderContinuous
  have hmono_comp : Monotone (fun x : E ↦ univEmbed e (T x)) :=
    (isLatticeHom_univEmbed e).monotone.comp
      (LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive)
  refine (isLUB_of_directedOn_of_isOrderContinuous hoc_comp hmono_comp hz_dir hz_lub).2 ?_
  rintro _ ⟨y, rfl⟩
  have hle_Ty : T (z ⊓ T y.val) ≤ T y.val := by
    calc T (z ⊓ T y.val) ≤ T (T y.val) :=
          LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive inf_le_right
      _ = T y.val := hT.idem y.val
  exact ((isLatticeHom_univEmbed e).monotone hle_Ty).trans (hlu.1 ⟨y.val, y.property, rfl⟩)

/-- For `u ∈ hT.l1Cone`, `hT.extCondExpPos u` belongs again to `hT.l1Cone`. -/
theorem ConditionalRieszTriple.extCondExpPos_mem_l1Cone (hT : ConditionalRieszTriple E e T)
    {u : UniversalCompletion e hT.nonneg_unit} (hu : u ∈ hT.l1Cone) :
    hT.extCondExpPos u ∈ hT.l1Cone := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  refine ⟨ConditionalRieszTriple.extCondExpPos_nonneg hT hu, ⟨hT.extCondExpPos u, ?_⟩⟩
  rintro _ ⟨z, ⟨_, hzu⟩, rfl⟩
  exact univEmbed_map_le_extCondExpPos hT hu hzu

/-- Idempotence of `hT.extCondExpPos` on `hT.l1Cone`:
`hT.extCondExpPos (hT.extCondExpPos u) = hT.extCondExpPos u`. -/
theorem ConditionalRieszTriple.extCondExpPos_idem (hT : ConditionalRieszTriple E e T)
    {u : UniversalCompletion e hT.nonneg_unit} (hu : u ∈ hT.l1Cone) :
    hT.extCondExpPos (hT.extCondExpPos u) = hT.extCondExpPos u := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  have hTu_mem := ConditionalRieszTriple.extCondExpPos_mem_l1Cone hT hu
  have hl_u := isLUB_sup_of_bdd ((lowerSet_nonempty hu.1).image _) hu.2
  have hl_Tu := isLUB_sup_of_bdd ((lowerSet_nonempty hTu_mem.1).image _) hTu_mem.2
  refine le_antisymm (hl_Tu.2 ?_) (hl_u.2 ?_)
  · rintro _ ⟨z, ⟨_, hzu⟩, rfl⟩
    exact univEmbed_map_le_extCondExpPos hT hu hzu
  · rintro _ ⟨y, hy, rfl⟩
    have hTy0 : 0 ≤ T y := hT.isStrictlyPositive.map_nonneg hy.1
    have hTy_mem : T y ∈ {z : E | 0 ≤ z ∧ univEmbed e z ≤ hT.extCondExpPos u} :=
      ⟨hTy0, hl_u.1 ⟨y, hy, rfl⟩⟩
    have hidem_y : univEmbed e (T (T y)) = univEmbed e (T y) := by rw [hT.idem]
    dsimp only
    rw [← hidem_y]
    exact hl_Tu.1 ⟨T y, hTy_mem, rfl⟩

/-- Every `univEmbed e x` with `0 ≤ x` lies in `hT.l1Cone`. -/
theorem ConditionalRieszTriple.univEmbed_mem_l1Cone [IsWeakOrderUnit e]
    (hT : ConditionalRieszTriple E e T) {x : E} (hx : 0 ≤ x) :
    univEmbed e x ∈ hT.l1Cone := by
  refine ⟨(isLatticeHom_univEmbed e).nonneg_of_nonneg hx, ⟨univEmbed e (T x), ?_⟩⟩
  rintro _ ⟨y, ⟨_, hy_le⟩, rfl⟩
  have hyx : y ≤ x := by
    have hinf : univEmbed e (y ⊓ x) = univEmbed e y := by
      rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hy_le]
    exact inf_eq_left.mp (univEmbed_injective e hinf)
  exact (isLatticeHom_univEmbed e).monotone
    (LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive hyx)

/-- On nonnegative elements `x ≥ 0` of `E`,
`hT.extCondExpPos (univEmbed e x) = univEmbed e (T x)`. -/
theorem ConditionalRieszTriple.extCondExpPos_univEmbed [IsWeakOrderUnit e]
    (hT : ConditionalRieszTriple E e T) {x : E} (hx : 0 ≤ x) :
    hT.extCondExpPos (univEmbed e x) = univEmbed e (T x) := by
  have hu := ConditionalRieszTriple.univEmbed_mem_l1Cone hT hx
  have hne : ((fun y : E ↦ univEmbed e (T y)) ''
      {y : E | 0 ≤ y ∧ univEmbed e y ≤ univEmbed e x}).Nonempty :=
    (lowerSet_nonempty hu.1).image _
  refine le_antisymm ?_ ?_
  · refine (isLUB_sup_of_bdd hne hu.2).2 ?_
    rintro _ ⟨y, ⟨_, hy_le⟩, rfl⟩
    have hyx : y ≤ x := inf_eq_left.mp (univEmbed_injective e
      (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hy_le]))
    exact (isLatticeHom_univEmbed e).monotone
      (LinearMap.IsStrictlyPositive.monotone (ConditionalRieszTriple.isStrictlyPositive hT) hyx)
  · exact (isLUB_sup_of_bdd hne hu.2).1 ⟨x, ⟨hx, le_rfl⟩, rfl⟩

/-- `0` lies in `hT.l1Cone`. -/
theorem ConditionalRieszTriple.zero_mem_l1Cone (hT : ConditionalRieszTriple E e T) :
    (0 : UniversalCompletion e hT.nonneg_unit) ∈ hT.l1Cone := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  simpa only [map_zero] using ConditionalRieszTriple.univEmbed_mem_l1Cone hT (le_refl (0 : E))

/-- `hT.extCondExpPos 0 = 0`. -/
@[simp]
theorem ConditionalRieszTriple.extCondExpPos_zero (hT : ConditionalRieszTriple E e T) :
    hT.extCondExpPos 0 = 0 := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  simpa only [map_zero] using ConditionalRieszTriple.extCondExpPos_univEmbed hT (le_refl (0 : E))

/-- Downward closure of `hT.l1Cone` on `[0, v]`. -/
theorem ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le (hT : ConditionalRieszTriple E e T)
    {u v : UniversalCompletion e hT.nonneg_unit}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ∈ hT.l1Cone) :
    u ∈ hT.l1Cone := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  obtain ⟨M, hM⟩ := hv.2
  refine ⟨hu, ⟨M, ?_⟩⟩
  rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
  exact hM ⟨y, ⟨hy0, hy_le.trans huv⟩, rfl⟩

/-- Monotonicity of `hT.extCondExpPos` on `hT.l1Cone`. -/
theorem ConditionalRieszTriple.extCondExpPos_mono (hT : ConditionalRieszTriple E e T)
    {u v : UniversalCompletion e hT.nonneg_unit}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ∈ hT.l1Cone) :
    hT.extCondExpPos u ≤ hT.extCondExpPos v := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  have hu_mem := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT hu huv hv
  refine (isLUB_sup_of_bdd ((lowerSet_nonempty hu).image _) hu_mem.2).2 ?_
  rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
  exact (isLUB_sup_of_bdd ((lowerSet_nonempty hv.1).image _) hv.2).1
    ⟨y, ⟨hy0, hy_le.trans huv⟩, rfl⟩

/-- Additivity of `hT.extCondExpPos` and closure of `hT.l1Cone` under `+`. -/
theorem ConditionalRieszTriple.extCondExpPos_add (hT : ConditionalRieszTriple E e T)
    {u v : UniversalCompletion e hT.nonneg_unit}
    (hu : u ∈ hT.l1Cone) (hv : v ∈ hT.l1Cone) :
    u + v ∈ hT.l1Cone ∧
      hT.extCondExpPos (u + v) = hT.extCondExpPos u + hT.extCondExpPos v := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  have huv0 : 0 ≤ u + v := add_nonneg hu.1 hv.1
  have hlu := isLUB_sup_of_bdd ((lowerSet_nonempty hu.1).image _) hu.2
  have hlv := isLUB_sup_of_bdd ((lowerSet_nonempty hv.1).image _) hv.2
  have hub : ∀ z ∈ (fun y : E ↦ univEmbed e (T y)) ''
      {y : E | 0 ≤ y ∧ univEmbed e y ≤ u + v},
      z ≤ hT.extCondExpPos u + hT.extCondExpPos v := by
    rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
    set w₁ := univEmbed e y ⊓ u
    set w₂ := univEmbed e y - w₁
    have hw₁0 : 0 ≤ w₁ := le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy0) hu.1
    have hw₁_le : w₁ ≤ univEmbed e y := inf_le_left
    have hw₂0 : 0 ≤ w₂ := sub_nonneg.mpr inf_le_left
    have hw₂_le_y : w₂ ≤ univEmbed e y := sub_le_self _ hw₁0
    have hw₂_le_v : w₂ ≤ v := by
      have hsub : w₂ = (univEmbed e y - u)⁺ := by
        dsimp only [w₂, w₁]
        rw [sub_inf, sub_self, sup_comm, ← posPart_def]
      rw [hsub]
      exact sup_le (sub_le_iff_le_add'.mpr hy_le) hv.1
    obtain ⟨y₁, ⟨hy₁0, hy₁_eq⟩, _⟩ := exists_univEmbed_eq_of_nonneg_le hw₁0 hw₁_le
    obtain ⟨y₂, ⟨hy₂0, hy₂_eq⟩, _⟩ := exists_univEmbed_eq_of_nonneg_le hw₂0 hw₂_le_y
    have hy_eq : y = y₁ + y₂ := univEmbed_injective e (by
      rw [map_add, hy₁_eq, hy₂_eq, add_sub_cancel])
    have hy₁_mem : y₁ ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ u} :=
      ⟨hy₁0, hy₁_eq.trans_le inf_le_right⟩
    have hy₂_mem : y₂ ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ v} :=
      ⟨hy₂0, hy₂_eq.trans_le hw₂_le_v⟩
    dsimp only
    rw [hy_eq, map_add, map_add]
    exact add_le_add (hlu.1 ⟨y₁, hy₁_mem, rfl⟩) (hlv.1 ⟨y₂, hy₂_mem, rfl⟩)
  have huv_mem : u + v ∈ hT.l1Cone := ⟨huv0, ⟨hT.extCondExpPos u + hT.extCondExpPos v, hub⟩⟩
  have hluv := isLUB_sup_of_bdd ((lowerSet_nonempty huv0).image _) huv_mem.2
  refine ⟨huv_mem, le_antisymm (hluv.2 hub) ?_⟩
  have h1 : ∀ a ∈ (fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u},
      a ≤ hT.extCondExpPos (u + v) - hT.extCondExpPos v := by
    rintro _ ⟨y₁, ⟨hy₁0, hy₁_le⟩, rfl⟩
    rw [ConditionalRieszTriple.extCondExpPos_def hT v]
    dsimp only
    have hsum_le : latticeSup ((fun y : E ↦ univEmbed e (T y)) ''
        {y : E | 0 ≤ y ∧ univEmbed e y ≤ v}) ≤
        hT.extCondExpPos (u + v) - univEmbed e (T y₁) := by
      refine hlv.2 ?_
      rintro _ ⟨y₂, ⟨hy₂0, hy₂_le⟩, rfl⟩
      dsimp only
      refine le_sub_iff_add_le.mpr ?_
      rw [add_comm, ← map_add, ← map_add]
      exact hluv.1
        ⟨y₁ + y₂, ⟨add_nonneg hy₁0 hy₂0, by rw [map_add]; exact add_le_add hy₁_le hy₂_le⟩, rfl⟩
    exact le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp hsum_le)
  exact add_le_of_le_sub_right (hlu.2 h1)

/-- Positive homogeneity of `hT.extCondExpPos` and cone scaling of `hT.l1Cone`. -/
theorem ConditionalRieszTriple.extCondExpPos_smul (hT : ConditionalRieszTriple E e T)
    {r : ℝ} (hr : 0 ≤ r) {u : UniversalCompletion e hT.nonneg_unit} (hu : u ∈ hT.l1Cone) :
    r • u ∈ hT.l1Cone ∧
      hT.extCondExpPos (r • u) = r • hT.extCondExpPos u := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [ConditionalRieszTriple.zero_mem_l1Cone hT, ConditionalRieszTriple.extCondExpPos_zero hT]
  · have hru0 : 0 ≤ r • u := smul_nonneg hr hu.1
    have hlu := isLUB_sup_of_bdd ((lowerSet_nonempty hu.1).image _) hu.2
    have hub : ∀ z ∈ (fun y : E ↦ univEmbed e (T y)) ''
        {y : E | 0 ≤ y ∧ univEmbed e y ≤ r • u},
        z ≤ r • hT.extCondExpPos u := by
      rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
      have hmem : r⁻¹ • y ∈ {w : E | 0 ≤ w ∧ univEmbed e w ≤ u} := by
        refine ⟨smul_nonneg (inv_nonneg.mpr hr) hy0, ?_⟩
        rw [map_smul]
        exact (smul_le_smul_of_nonneg_left hy_le (inv_nonneg.mpr hr)).trans_eq
          (inv_smul_smul₀ hr_pos.ne' u)
      have hle := smul_le_smul_of_nonneg_left (hlu.1 ⟨r⁻¹ • y, hmem, rfl⟩) hr
      rwa [← map_smul, ← map_smul, smul_inv_smul₀ hr_pos.ne'] at hle
    have hru_mem : r • u ∈ hT.l1Cone := ⟨hru0, ⟨r • hT.extCondExpPos u, hub⟩⟩
    have hlru := isLUB_sup_of_bdd ((lowerSet_nonempty hru0).image _) hru_mem.2
    refine ⟨hru_mem, le_antisymm (hlru.2 hub) ?_⟩
    have h1 : ∀ a ∈ (fun y : E ↦ univEmbed e (T y)) '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u},
        a ≤ r⁻¹ • hT.extCondExpPos (r • u) := by
      rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
      have hmem : r • y ∈ {w : E | 0 ≤ w ∧ univEmbed e w ≤ r • u} :=
        ⟨smul_nonneg hr hy0, by rw [map_smul]; exact smul_le_smul_of_nonneg_left hy_le hr⟩
      have hle := smul_le_smul_of_nonneg_left (hlru.1 ⟨r • y, hmem, rfl⟩) (inv_nonneg.mpr hr)
      rwa [← map_smul, ← map_smul, inv_smul_smul₀ hr_pos.ne'] at hle
    have hle_final := smul_le_smul_of_nonneg_left (hlu.2 h1) hr
    rwa [smul_inv_smul₀ hr_pos.ne'] at hle_final

/-- Strict positivity of `hT.extCondExpPos` on `hT.l1Cone`. -/
theorem ConditionalRieszTriple.extCondExpPos_eq_zero_iff (hT : ConditionalRieszTriple E e T)
    {u : UniversalCompletion e hT.nonneg_unit} (hu : u ∈ hT.l1Cone) :
    hT.extCondExpPos u = 0 ↔ u = 0 := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, ConditionalRieszTriple.extCondExpPos_zero hT]⟩
  have hlu := isLUB_sup_of_bdd ((lowerSet_nonempty hu.1).image _) hu.2
  have hy_zero : ∀ y ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}, y = 0 := by
    intro y hy
    have h_emb_le : univEmbed e (T y) ≤ univEmbed e (0 : E) := by
      rw [map_zero]
      exact (hlu.1 ⟨y, hy, rfl⟩).trans_eq h0
    have hTy0 : T y = 0 := le_antisymm
      (inf_eq_left.mp (univEmbed_injective e
        (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr h_emb_le])))
      ((ConditionalRieszTriple.isStrictlyPositive hT).map_nonneg hy.1)
    exact (ConditionalRieszTriple.isStrictlyPositive hT).eq_zero_of_map_eq_zero hy.1 hTy0
  refine le_antisymm ?_ hu.1
  refine (isLUB_univEmbed_lowerSet hu.1).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [hy_zero y hy, map_zero]

/-- Monotone convergence (order continuity from below) of `hT.extCondExpPos` on `hT.l1Cone`. -/
theorem ConditionalRieszTriple.extCondExpPos_orderContinuous_below
    (hT : ConditionalRieszTriple E e T) {ι : Type*} [Nonempty ι]
    {u : ι → UniversalCompletion e hT.nonneg_unit} {u₀ : UniversalCompletion e hT.nonneg_unit}
    (hdir : DirectedOn (· ≤ ·) (Set.range u))
    (hu_mem : ∀ i, u i ∈ hT.l1Cone)
    (hlub : IsLUB (Set.range u) u₀)
    (hbdd : BddAbove (Set.range fun i ↦ hT.extCondExpPos (u i))) :
    u₀ ∈ hT.l1Cone ∧
      IsLUB (Set.range fun i ↦ hT.extCondExpPos (u i)) (hT.extCondExpPos u₀) := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hu₀0 : 0 ≤ u₀ := (hu_mem i₀).1.trans (hlub.1 ⟨i₀, rfl⟩)
  obtain ⟨M, hM⟩ := hbdd
  have hoc_comp : IsOrderContinuous (fun x : E ↦ univEmbed e (T x)) :=
    (isOrderContinuous_univEmbed e).comp (ConditionalRieszTriple.isOrderContinuous hT)
  have hmono_comp : Monotone (fun x : E ↦ univEmbed e (T x)) :=
    (isLatticeHom_univEmbed e).monotone.comp
      (LinearMap.IsStrictlyPositive.monotone (ConditionalRieszTriple.isStrictlyPositive hT))
  have hub_y : ∀ y ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ u₀}, univEmbed e (T y) ≤ M := by
    intro y hy
    have hsec : ∀ i : ι, ∃! z : E, 0 ≤ z ∧ univEmbed e z = univEmbed e y ⊓ u i := fun i ↦
      exists_univEmbed_eq_of_nonneg_le
        (le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy.1) (hu_mem i).1) inf_le_left
    choose z hz using hsec
    have hz0 : ∀ i, 0 ≤ z i := fun i ↦ (hz i).1.1
    have hz_eq : ∀ i, univEmbed e (z i) = univEmbed e y ⊓ u i := fun i ↦ (hz i).1.2
    have hz_dir : DirectedOn (· ≤ ·) (Set.range z) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨_, ⟨k, rfl⟩, hik, hjk⟩ := hdir (u i) ⟨i, rfl⟩ (u j) ⟨j, rfl⟩
      refine ⟨z k, ⟨k, rfl⟩, ?_, ?_⟩
      · have hinf : univEmbed e (z i ⊓ z k) = univEmbed e (z i) := by
          rw [(isLatticeHom_univEmbed e).map_inf, hz_eq i, hz_eq k,
            inf_eq_left.mpr (le_inf inf_le_left (inf_le_right.trans hik))]
        exact inf_eq_left.mp (univEmbed_injective e hinf)
      · have hinf : univEmbed e (z j ⊓ z k) = univEmbed e (z j) := by
          rw [(isLatticeHom_univEmbed e).map_inf, hz_eq j, hz_eq k,
            inf_eq_left.mpr (le_inf inf_le_left (inf_le_right.trans hjk))]
        exact inf_eq_left.mp (univEmbed_injective e hinf)
    have hzlub_u : IsLUB (Set.range fun i ↦ univEmbed e (z i)) (univEmbed e y) := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rw [hz_eq i]
        exact inf_le_left
      · have h1 : ∀ i : ι, u i ≤ w + (u₀ - univEmbed e y) := fun i ↦ by
          have hle1 : u i ≤ (univEmbed e y ⊓ u i) + (u₀ - univEmbed e y) := by
            have hsub : u i - (univEmbed e y ⊓ u i) = (u i - univEmbed e y)⁺ := by
              simp only [posPart_def, sub_inf, sub_self, sup_comm]
            have hle2 : u i - (univEmbed e y ⊓ u i) ≤ u₀ - univEmbed e y := by
              rw [hsub]
              exact sup_le (sub_le_sub_right (hlub.1 ⟨i, rfl⟩) _) (sub_nonneg.mpr hy.2)
            exact le_add_of_sub_left_le hle2
          calc u i ≤ univEmbed e (z i) + (u₀ - univEmbed e y) := by rwa [hz_eq i]
            _ ≤ w + (u₀ - univEmbed e y) := add_le_add (hw ⟨i, rfl⟩) le_rfl
        have hu₀_le : u₀ ≤ w + (u₀ - univEmbed e y) :=
          hlub.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
        have h2 := add_le_add_right hu₀_le (univEmbed e y - u₀)
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
    have hzlub : IsLUB (Set.range z) y := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact inf_eq_left.mp (univEmbed_injective e
          (by rw [(isLatticeHom_univEmbed e).map_inf, hz_eq i, inf_eq_left.mpr inf_le_left]))
      · have hle_w : univEmbed e y ≤ univEmbed e w :=
          hzlub_u.2 (by rintro _ ⟨i, rfl⟩; exact (isLatticeHom_univEmbed e).monotone (hw ⟨i, rfl⟩))
        exact inf_eq_left.mp (univEmbed_injective e
          (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hle_w]))
    have hT_lub : IsLUB (Set.range fun i ↦ univEmbed e (T (z i))) (univEmbed e (T y)) :=
      isLUB_of_directedOn_of_isOrderContinuous hoc_comp hmono_comp hz_dir hzlub
    refine hT_lub.2 ?_
    rintro _ ⟨i, rfl⟩
    have hzi_mem : z i ∈ {w : E | 0 ≤ w ∧ univEmbed e w ≤ u i} :=
      ⟨hz0 i, (hz_eq i).trans_le inf_le_right⟩
    have hne_i : ((fun w : E ↦ univEmbed e (T w)) ''
        {w : E | 0 ≤ w ∧ univEmbed e w ≤ u i}).Nonempty :=
      ⟨0, 0, ⟨le_rfl, by simpa using (hu_mem i).1⟩, by dsimp only; rw [map_zero, map_zero]⟩
    have hlui := isLUB_sup_of_bdd hne_i (hu_mem i).2
    exact (hlui.1 ⟨z i, hzi_mem, rfl⟩).trans (hM ⟨i, rfl⟩)
  have hu₀_mem : u₀ ∈ hT.l1Cone := ⟨hu₀0, ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hub_y y hy⟩⟩
  refine ⟨hu₀_mem, ⟨fun _ ⟨i, hi⟩ ↦
    hi ▸ ConditionalRieszTriple.extCondExpPos_mono hT (hu_mem i).1 (hlub.1 ⟨i, rfl⟩) hu₀_mem,
    fun w hw ↦ ?_⟩⟩
  have hne_u₀ : ((fun y : E ↦ univEmbed e (T y)) ''
      {y : E | 0 ≤ y ∧ univEmbed e y ≤ u₀}).Nonempty :=
    ⟨0, 0, ⟨le_rfl, by simpa using hu₀0⟩, by dsimp only; rw [map_zero, map_zero]⟩
  refine (isLUB_sup_of_bdd hne_u₀ hu₀_mem.2).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hsec : ∀ i : ι, ∃! z : E, 0 ≤ z ∧ univEmbed e z = univEmbed e y ⊓ u i := fun i ↦
    exists_univEmbed_eq_of_nonneg_le
      (le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy.1) (hu_mem i).1) inf_le_left
  choose z hz using hsec
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ (hz i).1.1
  have hz_eq : ∀ i, univEmbed e (z i) = univEmbed e y ⊓ u i := fun i ↦ (hz i).1.2
  have hz_dir : DirectedOn (· ≤ ·) (Set.range z) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨_, ⟨k, rfl⟩, hik, hjk⟩ := hdir (u i) ⟨i, rfl⟩ (u j) ⟨j, rfl⟩
    refine ⟨z k, ⟨k, rfl⟩, ?_, ?_⟩
    · exact inf_eq_left.mp (univEmbed_injective e (by
        rw [(isLatticeHom_univEmbed e).map_inf, hz_eq i, hz_eq k,
          inf_eq_left.mpr (le_inf inf_le_left (inf_le_right.trans hik))]))
    · exact inf_eq_left.mp (univEmbed_injective e (by
        rw [(isLatticeHom_univEmbed e).map_inf, hz_eq j, hz_eq k,
          inf_eq_left.mpr (le_inf inf_le_left (inf_le_right.trans hjk))]))
  have hzlub_u : IsLUB (Set.range fun i ↦ univEmbed e (z i)) (univEmbed e y) := by
    refine ⟨?_, fun w' hw' ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      rw [hz_eq i]
      exact inf_le_left
    · have h1 : ∀ i : ι, u i ≤ w' + (u₀ - univEmbed e y) := fun i ↦ by
        have hsub : u i - (univEmbed e y ⊓ u i) = (u i - univEmbed e y)⁺ := by
          simp only [posPart_def, sub_inf, sub_self, sup_comm]
        have hle2 : u i - (univEmbed e y ⊓ u i) ≤ u₀ - univEmbed e y := by
          rw [hsub]
          exact sup_le (sub_le_sub_right (hlub.1 ⟨i, rfl⟩) _) (sub_nonneg.mpr hy.2)
        calc u i ≤ univEmbed e (z i) + (u₀ - univEmbed e y) := by
              rw [hz_eq i]; exact le_add_of_sub_left_le hle2
          _ ≤ w' + (u₀ - univEmbed e y) := add_le_add (hw' ⟨i, rfl⟩) le_rfl
      have hu₀_le : u₀ ≤ w' + (u₀ - univEmbed e y) :=
        hlub.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
      have h2 := add_le_add_right hu₀_le (univEmbed e y - u₀)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
  have hzlub : IsLUB (Set.range z) y := by
    refine ⟨?_, fun w' hw' ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact inf_eq_left.mp (univEmbed_injective e
        (by rw [(isLatticeHom_univEmbed e).map_inf, hz_eq i, inf_eq_left.mpr inf_le_left]))
    · have hle_w := hzlub_u.2
        (by rintro _ ⟨i, rfl⟩; exact (isLatticeHom_univEmbed e).monotone (hw' ⟨i, rfl⟩))
      exact inf_eq_left.mp (univEmbed_injective e
        (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hle_w]))
  refine (isLUB_of_directedOn_of_isOrderContinuous hoc_comp hmono_comp hz_dir hzlub).2 ?_
  rintro _ ⟨i, rfl⟩
  have hne_i : ((fun w : E ↦ univEmbed e (T w)) ''
      {w : E | 0 ≤ w ∧ univEmbed e w ≤ u i}).Nonempty :=
    ⟨0, 0, ⟨le_rfl, by simpa using (hu_mem i).1⟩, by dsimp only; rw [map_zero, map_zero]⟩
  have hlui := isLUB_sup_of_bdd hne_i (hu_mem i).2
  exact (hlui.1 ⟨z i, ⟨hz0 i, (hz_eq i).trans_le inf_le_right⟩, rfl⟩).trans (hw ⟨i, rfl⟩)

end L1ConeTheory

section L1SpaceAndExtension

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

/-- The vector lattice `L^1(T) = D - D` of `T`-integrable elements in
`UniversalCompletion e hT.nonneg_unit`. -/
def ConditionalRieszTriple.l1Space (hT : ConditionalRieszTriple E e T) :
    Submodule ℝ (UniversalCompletion e hT.nonneg_unit) where
  carrier := {f | |f| ∈ hT.l1Cone}
  zero_mem' := by simpa using ConditionalRieszTriple.zero_mem_l1Cone hT
  add_mem' {f g} hf hg :=
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (abs_nonneg _) (abs_add_le f g)
      (ConditionalRieszTriple.extCondExpPos_add hT hf hg).1
  smul_mem' r {f} hf := by
    change |r • f| ∈ hT.l1Cone
    rw [abs_smul]
    exact (ConditionalRieszTriple.extCondExpPos_smul hT (abs_nonneg r) hf).1

/-- Membership characterization for `hT.l1Space`. -/
@[simp, grind =]
lemma ConditionalRieszTriple.mem_l1Space_iff (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} :
    f ∈ hT.l1Space ↔ |f| ∈ hT.l1Cone := Iff.rfl

/-- `hT.l1Space` is an order ideal in `UniversalCompletion e hT.nonneg_unit`. -/
theorem ConditionalRieszTriple.isOrderIdeal_l1Space (hT : ConditionalRieszTriple E e T) :
    IsOrderIdeal hT.l1Space :=
  isOrderIdeal_iff.mpr fun {f _} hfy hy ↦
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (abs_nonneg f) hfy hy

/-- `hT.l1Space` is a vector sublattice of `UniversalCompletion e hT.nonneg_unit`. -/
instance ConditionalRieszTriple.instIsVectorSublatticeL1Space
    (hT : ConditionalRieszTriple E e T) : IsVectorSublattice hT.l1Space :=
  PaperLib.VectorLattice.IsOrderIdeal.isVectorSublattice
    (ConditionalRieszTriple.isOrderIdeal_l1Space hT)

/-- `hT.l1Space` is a regular sublattice of `UniversalCompletion e hT.nonneg_unit`. -/
theorem ConditionalRieszTriple.isRegularSublattice_l1Space (hT : ConditionalRieszTriple E e T) :
    IsRegularVectorSublattice hT.l1Space :=
  PaperLib.VectorLattice.IsOrderIdeal.isRegularVectorSublattice
    (ConditionalRieszTriple.isOrderIdeal_l1Space hT)

/-- `hT.l1Space` is Dedekind complete in the induced order. -/
instance ConditionalRieszTriple.instIsDedekindCompleteL1Space (hT : ConditionalRieszTriple E e T) :
    IsDedekindComplete ↥hT.l1Space where
  exists_isLUB S hne hbdd := by
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨b, hb⟩ := hbdd
    obtain ⟨u, hu⟩ := IsDedekindComplete.exists_isLUB (S := Subtype.val '' S)
      ⟨s₀.val, s₀, hs₀, rfl⟩ ⟨b.val, by rintro _ ⟨s, hs, rfl⟩; exact hb hs⟩
    have hu_abs : |u| ≤ |s₀.val| + |b.val| := by
      refine abs_le'.mpr ⟨?_, ?_⟩
      · exact (hu.2 (by
            rintro _ ⟨s, hs, rfl⟩
            exact (Subtype.mk_le_mk.mp (hb hs)).trans (le_abs_self b.val))).trans
          (le_add_of_nonneg_left (abs_nonneg s₀.val))
      · have hs₀_le : s₀.val ≤ u := hu.1 ⟨s₀, hs₀, rfl⟩
        calc -u ≤ -s₀.val := neg_le_neg hs₀_le
          _ ≤ |s₀.val| := neg_le_abs s₀.val
          _ ≤ |s₀.val| + |b.val| := le_add_of_nonneg_right (abs_nonneg b.val)
    have hsum_mem : |s₀.val| + |b.val| ∈ hT.l1Space := by
      rw [ConditionalRieszTriple.mem_l1Space_iff,
        abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact (ConditionalRieszTriple.extCondExpPos_add hT s₀.property b.property).1
    have hu_mem : u ∈ hT.l1Space :=
      isOrderIdeal_iff.mp (ConditionalRieszTriple.isOrderIdeal_l1Space hT)
        (hu_abs.trans_eq (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm)
        hsum_mem
    exact ⟨⟨u, hu_mem⟩,
      ⟨fun s hs ↦ hu.1 ⟨s, hs, rfl⟩, fun w hw ↦ hu.2 (by rintro _ ⟨s, hs, rfl⟩; exact hw hs)⟩⟩

/-- `L^1(T) = D - D`: an element belongs to `hT.l1Space` iff it is the difference of two elements
of `hT.l1Cone`. -/
theorem ConditionalRieszTriple.mem_l1Space_iff_sub_l1Cone (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} :
    f ∈ hT.l1Space ↔ ∃ u ∈ hT.l1Cone, ∃ v ∈ hT.l1Cone, f = u - v := by
  refine ⟨fun hf ↦ ⟨f⁺,
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (posPart_nonneg f) (posPart_le_abs' f) hf,
    f⁻,
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (negPart_nonneg f) (negPart_le_abs' f) hf,
    (posPart_sub_negPart f).symm⟩, ?_⟩
  rintro ⟨u, hu, v, hv, rfl⟩
  have hu' : u ∈ hT.l1Space := by
    rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hu.1]; exact hu
  have hv' : v ∈ hT.l1Space := by
    rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hv.1]; exact hv
  exact hT.l1Space.sub_mem hu' hv'

/-- The multiplicative identity `1` viewed inside `hT.l1Space`. -/
noncomputable def ConditionalRieszTriple.l1Unit (hT : ConditionalRieszTriple E e T) :
    ↥hT.l1Space :=
  ⟨1, by
    let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
    have he0 : 0 ≤ e := ConditionalRieszTriple.nonneg_unit hT
    change |(1 : UniversalCompletion e he0)| ∈ hT.l1Cone
    rw [← univEmbed_unit e, abs_of_nonneg ((isLatticeHom_univEmbed e).nonneg_of_nonneg he0)]
    exact ConditionalRieszTriple.univEmbed_mem_l1Cone hT he0⟩

/-- Canonical Riesz embedding `E →ₗ[ℝ] ↥hT.l1Space`. -/
noncomputable def ConditionalRieszTriple.l1Embed (hT : ConditionalRieszTriple E e T) :
    E →ₗ[ℝ] ↥hT.l1Space :=
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  { toFun := fun x ↦ ⟨univEmbed e x, by
      change |univEmbed e x| ∈ hT.l1Cone
      rw [← (isLatticeHom_univEmbed e).map_abs]
      exact ConditionalRieszTriple.univEmbed_mem_l1Cone hT (abs_nonneg x)⟩
    map_add' := fun x y ↦ Subtype.ext (map_add (univEmbed e) x y)
    map_smul' := fun r x ↦ Subtype.ext (map_smul (univEmbed e) r x) }

/-- Underlying element of `hT.l1Embed x` in `UniversalCompletion`. -/
@[simp]
theorem ConditionalRieszTriple.coe_l1Embed [IsWeakOrderUnit e]
    (hT : ConditionalRieszTriple E e T) (x : E) :
    ((hT.l1Embed x : ↥hT.l1Space) : UniversalCompletion e hT.nonneg_unit) = univEmbed e x :=
  rfl

/-- `hT.l1Embed` is a Riesz homomorphism. -/
theorem ConditionalRieszTriple.isLatticeHom_l1Embed (hT : ConditionalRieszTriple E e T) :
    IsLatticeHom hT.l1Embed := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  intro x y
  dsimp only [ConditionalRieszTriple.l1Embed, LinearMap.coe_mk, AddHom.coe_mk]
  exact Subtype.ext ((isLatticeHom_univEmbed e).map_sup x y)

/-- `hT.l1Embed` maps `e` to `hT.l1Unit`. -/
@[simp]
theorem ConditionalRieszTriple.l1Embed_unit (hT : ConditionalRieszTriple E e T) :
    hT.l1Embed e = hT.l1Unit := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  dsimp only [ConditionalRieszTriple.l1Embed, ConditionalRieszTriple.l1Unit,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact Subtype.ext (univEmbed_unit e)

/-- `hT.l1Embed` is injective. -/
theorem ConditionalRieszTriple.l1Embed_injective (hT : ConditionalRieszTriple E e T) :
    Function.Injective hT.l1Embed := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  intro x y hxy
  dsimp only [ConditionalRieszTriple.l1Embed, LinearMap.coe_mk, AddHom.coe_mk] at hxy
  exact univEmbed_injective e (congrArg Subtype.val hxy)

/-- `LinearMap.range hT.l1Embed` is an order ideal in `↥hT.l1Space`. -/
theorem ConditionalRieszTriple.isOrderIdeal_range_l1Embed (hT : ConditionalRieszTriple E e T) :
    IsOrderIdeal (LinearMap.range hT.l1Embed) := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  refine isOrderIdeal_iff.mpr fun {f g} hfg hg ↦ ?_
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hg
  dsimp only [ConditionalRieszTriple.l1Embed, LinearMap.coe_mk, AddHom.coe_mk] at hx
  have hval : |f.val| ≤ |univEmbed e x| := by
    have h1 : |f.val| ≤ |g.val| := Subtype.mk_le_mk.mp hfg
    have hx1 : univEmbed e x = g.val := congrArg Subtype.val hx
    rwa [hx1]
  obtain ⟨y, hy⟩ := (isOrderIdeal_iff.mp (isOrderIdeal_range_univEmbed e)) hval
    (LinearMap.mem_range.mpr ⟨x, rfl⟩)
  refine LinearMap.mem_range.mpr ⟨y, Subtype.ext ?_⟩
  dsimp only [ConditionalRieszTriple.l1Embed, LinearMap.coe_mk, AddHom.coe_mk]
  exact hy

/-- `LinearMap.range hT.l1Embed` is order-dense in `↥hT.l1Space`. -/
theorem ConditionalRieszTriple.isOrderDense_range_l1Embed (hT : ConditionalRieszTriple E e T) :
    IsOrderDense (LinearMap.range hT.l1Embed) := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  rw [isOrderDense_iff]
  intro f hf
  obtain ⟨u, hu_mem, hu_pos, hu_le⟩ :=
    (isOrderDense_iff.mp (isOrderDense_range_univEmbed e)) (x := f.val) hf
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hu_mem
  refine ⟨hT.l1Embed y, LinearMap.mem_range.mpr ⟨y, rfl⟩,
    Subtype.mk_lt_mk.mpr (by simpa [ConditionalRieszTriple.l1Embed, hy] using hu_pos),
    Subtype.mk_le_mk.mpr (by simpa [ConditionalRieszTriple.l1Embed, hy] using hu_le)⟩

/-- `hT.l1Embed` is order continuous. -/
theorem ConditionalRieszTriple.isOrderContinuous_l1Embed (hT : ConditionalRieszTriple E e T) :
    IsOrderContinuous hT.l1Embed := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  rw [isOrderContinuous_iff]
  intro Γ _ _ _ x a hx
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨hT.l1Embed '' S, ⟨hT.l1Embed s₀, s₀, hs₀, rfl⟩,
    hdir.mono_comp fun _ _ (h : _ ≥ _) ↦
      (ConditionalRieszTriple.isLatticeHom_l1Embed hT).monotone h,
    ⟨by rintro _ ⟨s, hs, rfl⟩
        exact (ConditionalRieszTriple.isLatticeHom_l1Embed hT).nonneg_of_nonneg (hglb.1 hs),
     fun w hw ↦ ?_⟩,
    by rintro _ ⟨s, hs, rfl⟩
       obtain ⟨α₀, hα₀⟩ := hbound s hs
       refine ⟨α₀, fun α hα ↦ ?_⟩
       dsimp only [Function.comp_apply]
       rw [← map_sub]
       have h1 := (ConditionalRieszTriple.isLatticeHom_l1Embed hT).monotone (hα₀ α hα)
       rwa [(ConditionalRieszTriple.isLatticeHom_l1Embed hT).map_abs] at h1⟩
  let DownS := OrderDual ↥S
  have hneS : Nonempty DownS := ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩
  have hdirS : IsDirectedOrder DownS := ⟨fun s₁ s₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir (OrderDual.ofDual s₁).val (OrderDual.ofDual s₁).property
      (OrderDual.ofDual s₂).val (OrderDual.ofDual s₂).property
    exact ⟨OrderDual.toDual ⟨s₃, hs₃⟩, h₁, h₂⟩⟩
  let y : DownS → E := fun s ↦ (OrderDual.ofDual s).val
  have hy : OrderTendsto y 0 := by
    refine orderTendsto_iff.mpr
      ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, fun s hs ↦ ⟨OrderDual.toDual ⟨s, hs⟩, fun t ht ↦ ?_⟩⟩
    dsimp only [y]
    rw [sub_zero, abs_of_nonneg (hglb.1 (OrderDual.ofDual t).property)]
    exact ht
  obtain ⟨U, _, _, hglbU, hboundU⟩ :=
    orderTendsto_iff.mp ((isOrderContinuous_iff.mp (isOrderContinuous_univEmbed e)) y 0 hy)
  rw [map_zero] at hboundU
  have hwU : w.val ∈ lowerBounds U := by
    intro u hu
    obtain ⟨s, hs⟩ := hboundU u hu
    have hle_s : univEmbed e (OrderDual.ofDual s).val ≤ u := by
      simpa [y, abs_of_nonneg ((isLatticeHom_univEmbed e).nonneg_of_nonneg
        (hglb.1 (OrderDual.ofDual s).property))] using hs s le_rfl
    have hws : w.val ≤ (hT.l1Embed (OrderDual.ofDual s).val).val :=
      Subtype.mk_le_mk.mp (hw ⟨(OrderDual.ofDual s).val, (OrderDual.ofDual s).property, rfl⟩)
    dsimp only [ConditionalRieszTriple.l1Embed, LinearMap.coe_mk, AddHom.coe_mk] at hws
    exact hws.trans hle_s
  exact hglbU.2 hwU

/-- Extended conditional expectation `T̂ : L^1(T) →ₗ[ℝ] L^1(T)`. -/
noncomputable def ConditionalRieszTriple.extCondExp (hT : ConditionalRieszTriple E e T) :
    ↥hT.l1Space →ₗ[ℝ] ↥hT.l1Space where
  toFun f :=
    ⟨hT.extCondExpPos f.val⁺ - hT.extCondExpPos f.val⁻,
      (ConditionalRieszTriple.mem_l1Space_iff_sub_l1Cone hT).mpr
        ⟨hT.extCondExpPos f.val⁺,
          ConditionalRieszTriple.extCondExpPos_mem_l1Cone hT
            (ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
              (posPart_nonneg f.val) (sup_le (le_abs_self f.val) (abs_nonneg f.val)) f.property),
          hT.extCondExpPos f.val⁻,
          ConditionalRieszTriple.extCondExpPos_mem_l1Cone hT
            (ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
              (negPart_nonneg f.val) (sup_le (neg_le_abs f.val) (abs_nonneg f.val)) f.property),
          rfl⟩⟩
  map_add' f g := by
    apply Subtype.ext
    have hf := f.property; have hg := g.property; have hfg := (f + g).property
    have hfp := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (posPart_nonneg f.val) (posPart_le_abs' f.val) hf
    have hfn := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (negPart_nonneg f.val) (negPart_le_abs' f.val) hf
    have hgp := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (posPart_nonneg g.val) (posPart_le_abs' g.val) hg
    have hgn := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (negPart_nonneg g.val) (negPart_le_abs' g.val) hg
    have hfgp := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (posPart_nonneg (f + g).val) (posPart_le_abs' (f + g).val) hfg
    have hfgn := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (negPart_nonneg (f + g).val) (negPart_le_abs' (f + g).val) hfg
    have hdecomp : (f + g).val⁺ + (f.val⁻ + g.val⁻) = (f.val⁺ + g.val⁺) + (f + g).val⁻ := by
      have h1 : (f + g).val⁺ - (f + g).val⁻ = (f.val⁺ - f.val⁻) + (g.val⁺ - g.val⁻) := by
        rw [posPart_sub_negPart, posPart_sub_negPart, posPart_sub_negPart]; rfl
      exact sub_eq_sub_iff_add_eq_add.mp (by
        calc (f + g).val⁺ - (f + g).val⁻ = (f.val⁺ - f.val⁻) + (g.val⁺ - g.val⁻) := h1
          _ = (f.val⁺ + g.val⁺) - (f.val⁻ + g.val⁻) := by abel)
    have hsum1 := (ConditionalRieszTriple.extCondExpPos_add hT hfgp
      (ConditionalRieszTriple.extCondExpPos_add hT hfn hgn).1).2
    have hsum2 := (ConditionalRieszTriple.extCondExpPos_add hT
      (ConditionalRieszTriple.extCondExpPos_add hT hfp hgp).1 hfgn).2
    rw [hdecomp, hsum2, (ConditionalRieszTriple.extCondExpPos_add hT hfp hgp).2] at hsum1
    rw [(ConditionalRieszTriple.extCondExpPos_add hT hfn hgn).2] at hsum1
    change hT.extCondExpPos (f + g).val⁺ - hT.extCondExpPos (f + g).val⁻ =
      (hT.extCondExpPos f.val⁺ - hT.extCondExpPos f.val⁻) +
        (hT.extCondExpPos g.val⁺ - hT.extCondExpPos g.val⁻)
    rw [sub_eq_iff_eq_add]
    calc hT.extCondExpPos (f + g).val⁺
        = (hT.extCondExpPos (f + g).val⁺ + (hT.extCondExpPos f.val⁻ + hT.extCondExpPos g.val⁻)) -
            (hT.extCondExpPos f.val⁻ + hT.extCondExpPos g.val⁻) := (add_sub_cancel_right _ _).symm
      _ = (hT.extCondExpPos f.val⁺ + hT.extCondExpPos g.val⁺ + hT.extCondExpPos (f + g).val⁻) -
            (hT.extCondExpPos f.val⁻ + hT.extCondExpPos g.val⁻) := by rw [hsum1]
      _ = (hT.extCondExpPos f.val⁺ - hT.extCondExpPos f.val⁻) +
            (hT.extCondExpPos g.val⁺ - hT.extCondExpPos g.val⁻) +
              hT.extCondExpPos (f + g).val⁻ := by abel
  map_smul' r f := by
    apply Subtype.ext
    rw [RingHom.id_apply]
    have hf := f.property
    have hfp := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (posPart_nonneg f.val) (posPart_le_abs' f.val) hf
    have hfn := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (negPart_nonneg f.val) (negPart_le_abs' f.val) hf
    change hT.extCondExpPos (r • f).val⁺ - hT.extCondExpPos (r • f).val⁻ =
      r • (hT.extCondExpPos f.val⁺ - hT.extCondExpPos f.val⁻)
    rcases le_total 0 r with hr | hr
    · have hpos : (r • f).val⁺ = r • f.val⁺ := posPart_smul_of_nonneg hr f.val
      have hneg : (r • f).val⁻ = r • f.val⁻ := negPart_smul_of_nonneg hr f.val
      rw [hpos, hneg, (ConditionalRieszTriple.extCondExpPos_smul hT hr hfp).2,
        (ConditionalRieszTriple.extCondExpPos_smul hT hr hfn).2, ← smul_sub]
    · have hr' : 0 ≤ -r := neg_nonneg.mpr hr
      have hpos : (r • f).val⁺ = (-r) • f.val⁻ := by
        rw [show (r • f).val = -((-r) • f.val) by simp [neg_smul], posPart_neg]
        exact negPart_smul_of_nonneg hr' f.val
      have hneg : (r • f).val⁻ = (-r) • f.val⁺ := by
        rw [show (r • f).val = -((-r) • f.val) by simp [neg_smul], negPart_neg]
        exact posPart_smul_of_nonneg hr' f.val
      rw [hpos, hneg, (ConditionalRieszTriple.extCondExpPos_smul hT hr' hfn).2,
        (ConditionalRieszTriple.extCondExpPos_smul hT hr' hfp).2]
      simp [neg_smul, sub_eq_add_neg]; abel

/-- Formula for `(hT.extCondExp f).val` on nonnegative `f : ↥hT.l1Space`. -/
theorem ConditionalRieszTriple.extCondExp_of_nonneg (hT : ConditionalRieszTriple E e T)
    {f : ↥hT.l1Space} (hf : 0 ≤ f) :
    (hT.extCondExp f).val = hT.extCondExpPos f.val := by
  have hf0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ f.val := hf
  dsimp only [ConditionalRieszTriple.extCondExp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [posPart_eq_self.mpr hf0, negPart_eq_zero.mpr hf0,
    ConditionalRieszTriple.extCondExpPos_zero hT, sub_zero]

/-- `hT.extCondExp` extends `T` along `hT.l1Embed`. -/
@[simp]
theorem ConditionalRieszTriple.extCondExp_l1Embed (hT : ConditionalRieszTriple E e T) (x : E) :
    hT.extCondExp (hT.l1Embed x) = hT.l1Embed (T x) := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  apply Subtype.ext
  conv_lhs => rw [← posPart_sub_negPart x]
  conv_rhs => rw [← posPart_sub_negPart x]
  rw [map_sub, map_sub, map_sub, map_sub, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub,
    ConditionalRieszTriple.extCondExp_of_nonneg hT
      ((ConditionalRieszTriple.isLatticeHom_l1Embed hT).nonneg_of_nonneg (posPart_nonneg x)),
    ConditionalRieszTriple.extCondExp_of_nonneg hT
      ((ConditionalRieszTriple.isLatticeHom_l1Embed hT).nonneg_of_nonneg (negPart_nonneg x)),
    ConditionalRieszTriple.coe_l1Embed, ConditionalRieszTriple.coe_l1Embed,
    ConditionalRieszTriple.coe_l1Embed, ConditionalRieszTriple.coe_l1Embed,
    ConditionalRieszTriple.extCondExpPos_univEmbed hT (posPart_nonneg x),
    ConditionalRieszTriple.extCondExpPos_univEmbed hT (negPart_nonneg x)]

/-- `(↥hT.l1Space, hT.l1Unit, hT.extCondExp)` is itself a conditional Riesz triple. -/
theorem ConditionalRieszTriple.conditionalRieszTriple_extCondExp
    (hT : ConditionalRieszTriple E e T) :
    ConditionalRieszTriple ↥hT.l1Space hT.l1Unit hT.extCondExp := by
  let _ : IsWeakOrderUnit e := ConditionalRieszTriple.isWeakOrderUnit hT
  have hunit0 : 0 ≤ hT.l1Unit := by
    change (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1
    rw [← univEmbed_unit e]; exact (isLatticeHom_univEmbed e).nonneg_of_nonneg hT.nonneg_unit
  have hwunit : IsWeakOrderUnit hT.l1Unit := by
    rw [isWeakOrderUnit_iff]
    refine ⟨hunit0, fun f hf ↦ Subtype.ext ?_⟩
    exact (isWeakOrderUnit_iff.mp instIsWeakOrderUnitOneUniversalCompletion).2
      (congrArg Subtype.val hf)
  have hstrict : PaperLib.LinearMap.IsStrictlyPositive hT.extCondExp :=
    LinearMap.isStrictlyPositive_iff_pos.mpr fun f hf ↦ by
    have hf0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ f.val := hf.le
    have hf1 : f.val ∈ hT.l1Cone := by
      have h2 := f.property
      rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hf0] at h2
      exact h2
    have hpos_val : 0 < hT.extCondExpPos f.val :=
      lt_of_le_of_ne (ConditionalRieszTriple.extCondExpPos_nonneg hT hf1) fun h0 ↦
        hf.ne' (Subtype.ext ((ConditionalRieszTriple.extCondExpPos_eq_zero_iff hT hf1).mp h0.symm))
    rw [← ConditionalRieszTriple.extCondExp_of_nonneg hT hf.le] at hpos_val
    exact Subtype.mk_lt_mk.mpr hpos_val
  have hoc : IsOrderContinuous hT.extCondExp := by
    rw [isOrderContinuous_iff]
    intro Γ _ _ _ x a hx
    obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
    refine orderTendsto_iff.mpr ⟨hT.extCondExp '' S, ⟨hT.extCondExp s₀, s₀, hs₀, rfl⟩,
      hdir.mono_comp fun _ _ (h : _ ≥ _) ↦ LinearMap.IsStrictlyPositive.monotone hstrict h,
      ⟨by rintro _ ⟨s, hs, rfl⟩; exact hstrict.map_nonneg (hglb.1 hs), fun w hw ↦ ?_⟩,
      by rintro _ ⟨s, hs, rfl⟩
         obtain ⟨α₀, hα₀⟩ := hbound s hs
         refine ⟨α₀, fun α hα ↦ ?_⟩
         dsimp only [Function.comp_apply]
         rw [← map_sub]
         have habs_le : |hT.extCondExp (x α - a)| ≤ hT.extCondExp |x α - a| :=
           abs_le'.mpr ⟨LinearMap.IsStrictlyPositive.monotone hstrict (le_abs_self _),
             (map_neg hT.extCondExp _).symm.trans_le
               (LinearMap.IsStrictlyPositive.monotone hstrict (neg_le_abs _))⟩
         exact habs_le.trans (LinearMap.IsStrictlyPositive.monotone hstrict (hα₀ α hα))⟩
    have hglb_val : IsGLB (Subtype.val '' S) (0 : UniversalCompletion e hT.nonneg_unit) :=
      (ConditionalRieszTriple.isRegularSublattice_l1Space hT).isGLB ⟨s₀, hs₀⟩ hglb
    let J := {s : S | s.val ≤ s₀}
    have hneJ : Nonempty ↥J := ⟨⟨⟨s₀, hs₀⟩, show s₀ ≤ s₀ from le_rfl⟩⟩
    have hdir_sub : DirectedOn (· ≤ ·) (Set.range fun j : J ↦ (s₀ - j.val.val).val) := by
      rintro _ ⟨⟨i, hi⟩, rfl⟩ _ ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨k, hk, hki, hkj⟩ := hdir i.val i.property j.val j.property
      refine ⟨(s₀ - k).val, ⟨⟨⟨k, hk⟩, hki.trans hi⟩, rfl⟩,
        sub_le_sub_left hki _, sub_le_sub_left hkj _⟩
    have hlub_sub : IsLUB (Set.range fun j : J ↦ (s₀ - j.val.val).val) s₀.val := by
      refine ⟨by rintro _ ⟨⟨j, hj⟩, rfl⟩; exact sub_le_self _ (hglb.1 j.property), fun v hv ↦ ?_⟩
      have hlb : s₀.val - v ∈ lowerBounds (Subtype.val '' S) := by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨k, hk, hks, hks₀⟩ := hdir s hs s₀ hs₀
        have hvk : (s₀ - k).val ≤ v := hv ⟨⟨⟨k, hk⟩, hks₀⟩, rfl⟩
        exact (sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp hvk)).trans hks
      exact sub_nonpos.mp (hglb_val.2 hlb)
    have hmem_sub : ∀ j : J, (s₀ - j.val.val).val ∈ hT.l1Cone := fun j ↦ by
      rw [← abs_of_nonneg (sub_nonneg.mpr j.property)]; exact (s₀ - j.val.val).property
    have hbdd_sub : BddAbove (Set.range fun j : J ↦ hT.extCondExpPos (s₀ - j.val.val).val) :=
      ⟨hT.extCondExpPos s₀.val, by
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact ConditionalRieszTriple.extCondExpPos_mono hT (sub_nonneg.mpr hj)
          (sub_le_self _ (hglb.1 j.property))
          (by rw [← abs_of_nonneg (hglb.1 hs₀)]; exact s₀.property)⟩
    have hconv := (ConditionalRieszTriple.extCondExpPos_orderContinuous_below hT
      hdir_sub hmem_sub hlub_sub hbdd_sub).2
    have hle_s₀ : hT.extCondExp s₀ ≤ hT.extCondExp s₀ - w := by
      change (hT.extCondExp s₀).val ≤ (hT.extCondExp s₀ - w).val
      rw [ConditionalRieszTriple.extCondExp_of_nonneg hT (hglb.1 hs₀)]
      refine hconv.2 ?_
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [← ConditionalRieszTriple.extCondExp_of_nonneg hT (sub_nonneg.mpr j.property)]
      have hle_j : hT.extCondExp (s₀ - j.val.val) ≤ hT.extCondExp s₀ - w := by
        rw [map_sub]
        exact sub_le_sub_left (hw ⟨j.val.val, j.val.property, rfl⟩) _
      exact hle_j
    have hw_le := add_le_add_left hle_s₀ (-hT.extCondExp s₀)
    simpa [sub_eq_add_neg] using hw_le
  have hidem : ∀ f : ↥hT.l1Space, hT.extCondExp (hT.extCondExp f) = hT.extCondExp f := by
    intro f
    have hfp := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (posPart_nonneg f.val) (posPart_le_abs' f.val) f.property
    have hfn := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (negPart_nonneg f.val) (negPart_le_abs' f.val) f.property
    have hTp := ConditionalRieszTriple.extCondExpPos_mem_l1Cone hT hfp
    have hTn := ConditionalRieszTriple.extCondExpPos_mem_l1Cone hT hfn
    let u₁ : ↥hT.l1Space := ⟨hT.extCondExpPos f.val⁺, by
      rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hTp.1]; exact hTp⟩
    let u₂ : ↥hT.l1Space := ⟨hT.extCondExpPos f.val⁻, by
      rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hTn.1]; exact hTn⟩
    have hu₁_eq : hT.extCondExp u₁ = u₁ := by
      apply Subtype.ext
      rw [ConditionalRieszTriple.extCondExp_of_nonneg hT hTp.1]
      exact ConditionalRieszTriple.extCondExpPos_idem hT hfp
    have hu₂_eq : hT.extCondExp u₂ = u₂ := by
      apply Subtype.ext
      rw [ConditionalRieszTriple.extCondExp_of_nonneg hT hTn.1]
      exact ConditionalRieszTriple.extCondExpPos_idem hT hfn
    have hsplit : hT.extCondExp f = u₁ - u₂ := rfl
    rw [hsplit, map_sub, hu₁_eq, hu₂_eq]
  have hmap_unit : hT.extCondExp hT.l1Unit = hT.l1Unit := by
    rw [← ConditionalRieszTriple.l1Embed_unit hT,
      ConditionalRieszTriple.extCondExp_l1Embed hT, hT.map_unit]
  have hrange_dc : IsDedekindComplete ↥(LinearMap.range hT.extCondExp) := by
    let _ := ConditionalRieszTriple.instIsDedekindCompleteL1Space hT
    refine ⟨fun S hne hbdd ↦ ?_⟩
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨b, hb⟩ := hbdd
    obtain ⟨u, hu⟩ := IsDedekindComplete.exists_isLUB (S := Subtype.val '' S)
      ⟨s₀.val, s₀, hs₀, rfl⟩ ⟨b.val, by rintro _ ⟨s, hs, rfl⟩; exact hb hs⟩
    have hfix : ∀ s ∈ S, hT.extCondExp s.val = s.val := fun s _ ↦ by
      obtain ⟨g, hg⟩ := s.property
      rw [← hg, hidem]
    have hub_Tu : hT.extCondExp u ∈ upperBounds (Subtype.val '' S) := by
      rintro _ ⟨s, hs, rfl⟩
      calc s.val = hT.extCondExp s.val := (hfix s hs).symm
        _ ≤ hT.extCondExp u :=
          LinearMap.IsStrictlyPositive.monotone hstrict (hu.1 ⟨s, hs, rfl⟩)
    have hu_le_Tu : u ≤ hT.extCondExp u := hu.2 hub_Tu
    have hTu_eq_u : hT.extCondExp u = u := by
      have hdiff_zero : hT.extCondExp (hT.extCondExp u - u) = 0 := by
        rw [map_sub, hidem, sub_self]
      have hsub0 : hT.extCondExp u - u = 0 :=
        hstrict.eq_zero_of_map_eq_zero (sub_nonneg.mpr hu_le_Tu) hdiff_zero
      exact sub_eq_zero.mp hsub0
    have hu_mem : u ∈ LinearMap.range hT.extCondExp := ⟨u, hTu_eq_u⟩
    exact ⟨⟨u, hu_mem⟩, ⟨fun s hs ↦ hu.1 ⟨s, hs, rfl⟩, fun w hw ↦
      hu.2 (by rintro _ ⟨s, hs, rfl⟩; exact hw hs)⟩⟩
  exact ⟨ConditionalRieszTriple.instIsDedekindCompleteL1Space hT,
    hunit0, hwunit, hstrict, hoc, hidem, hmap_unit, hrange_dc, inferInstance, inferInstance⟩

end L1SpaceAndExtension

end VectorLattice
