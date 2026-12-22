module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Groups of Germs of Continuous Group Actions

This module develops the group of germs $\mathcal{O}_G(\omega) = \mathrm{St}_G(\omega) / {\sim}$
for a group $G$ acting on a topological space $\Omega$ by homeomorphisms (`ContinuousConstSMul G Ω`)
at a basepoint $\omega \in \Omega$:

1. **Trivial-germ normal subgroup (`MulAction.trivialGermSubgroup`)**:
   Elements $g \in \mathrm{St}_G(\omega)$ that act as the identity on some neighborhood of $\omega$,
   together with its normality `MulAction.instNormalTrivialGermSubgroup` inside
   `MulAction.stabilizer G ω`.
2. **Germ group (`MulAction.Germ`) and quotient API (`MulAction.Germ.mk`)**:
   The quotient group `MulAction.Germ G ω`, quotient homomorphism `MulAction.Germ.mk G ω`,
   kernel characterization `MulAction.Germ.ker_mk`, equality criteria via neighborhoods and filter
   bases (`mk_eq_one_iff`, `mk_eq_one_iff_exists_nhds`, `mk_eq_mk_iff`,
   `mk_eq_mk_iff_exists_nhds`, `mk_eq_one_iff_exists_basis`), and injective subgroup functoriality
   (`MulAction.Germ.mapOfLe`, `MulAction.Germ.subtypeLift`).
3. **Concrete witnesses**:
   A nontrivial stabilizer element with trivial germ (`Equiv.swap 1 2` on discrete `Fin 3` at `0`),
   and a nontrivial germ quotient (`ℝˣ` scaling on `ℝ` at `0`).

## Main declarations

- `MulAction.Germ.instContinuousConstSMulSubgroup`
- `MulAction.trivialGermSubgroup`, `MulAction.mem_trivialGermSubgroup_iff`,
  `MulAction.mem_trivialGermSubgroup_iff_exists_nhds`, `MulAction.instNormalTrivialGermSubgroup`
- `MulAction.Germ`, `MulAction.Germ.mk`, `MulAction.Germ.mk_eq_one_iff`,
  `MulAction.Germ.mk_eq_one_iff_exists_nhds`, `MulAction.Germ.mk_eq_mk_iff`,
  `MulAction.Germ.mk_eq_mk_iff_exists_nhds`, `MulAction.Germ.mk_eq_one_iff_exists_basis`
- `MulAction.Germ.mapOfLe`, `MulAction.Germ.mapOfLe_injective`,
  `MulAction.Germ.subtypeLift`, `MulAction.Germ.subtypeLift_injective`
- `MulAction.Germ.trivialGermSubgroup_perm_fin3_ne_bot`,
  `MulAction.Germ.nontrivial_units_real_zero`

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology

namespace MulAction.Germ

/-- A subgroup inherits `ContinuousConstSMul` from the ambient group. -/
scoped instance instContinuousConstSMulSubgroup {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [MulAction G Ω] [ContinuousConstSMul G Ω] (H : Subgroup G) :
    ContinuousConstSMul H Ω where
  continuous_const_smul h := continuous_const_smul (h : G)

/-- Permutations of a discrete space act by continuous maps. -/
local instance instContinuousConstSMulPermDiscrete {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] : ContinuousConstSMul (Equiv.Perm α) α where
  continuous_const_smul _ := continuous_of_discreteTopology

end MulAction.Germ

open scoped MulAction.Germ

namespace MulAction

section TrivialGerm

variable (G : Type*) [Group G] {Ω : Type*} [TopologicalSpace Ω] [MulAction G Ω]

/-- Normal subgroup of `MulAction.stabilizer G ω` consisting of elements that fix an open
neighborhood of `ω` pointwise. -/
def trivialGermSubgroup (ω : Ω) : Subgroup (stabilizer G ω) where
  carrier := {g | ∀ᶠ x in 𝓝 ω, (g : G) • x = x}
  one_mem' := Filter.Eventually.of_forall fun _ ↦ one_smul G _
  mul_mem' {g h} hg hh := by
    filter_upwards [hg, hh] with x hgx hhx
    change ((g : G) * (h : G)) • x = x
    rw [mul_smul, hhx, hgx]
  inv_mem' {g} hg := by
    filter_upwards [hg] with x hgx
    change (g : G)⁻¹ • x = x
    rw [inv_smul_eq_iff, hgx]

theorem trivialGermSubgroup_def (ω : Ω) :
    (trivialGermSubgroup G ω : Set (stabilizer G ω)) =
      {g : stabilizer G ω | ∀ᶠ x in 𝓝 ω, (g : G) • x = x} := rfl

@[simp, grind =]
theorem mem_trivialGermSubgroup_iff {ω : Ω} {g : stabilizer G ω} :
    g ∈ trivialGermSubgroup G ω ↔ ∀ᶠ x in 𝓝 ω, (g : G) • x = x := Iff.rfl

theorem mem_trivialGermSubgroup_iff_exists_nhds {ω : Ω} {g : stabilizer G ω} :
    g ∈ trivialGermSubgroup G ω ↔ ∃ U ∈ 𝓝 ω, ∀ x ∈ U, (g : G) • x = x :=
  ⟨fun hg ↦ ⟨_, hg, fun _ hx ↦ hx⟩, fun ⟨_, hU, hfix⟩ ↦ Filter.mem_of_superset hU hfix⟩

end TrivialGerm

section GermGroup

section Normal

variable (G : Type*) [Group G] {Ω : Type*} [TopologicalSpace Ω] [MulAction G Ω]
  [ContinuousConstSMul G Ω]

/-- Normality of `trivialGermSubgroup G ω` inside `stabilizer G ω`, using continuity of the
conjugating action at the fixed point `ω`. -/
instance instNormalTrivialGermSubgroup (ω : Ω) : (trivialGermSubgroup G ω).Normal where
  conj_mem g hg k := by
    rw [mem_trivialGermSubgroup_iff] at hg ⊢
    have hktend : Filter.Tendsto (fun y : Ω ↦ (k⁻¹ : stabilizer G ω).val • y) (𝓝 ω) (𝓝 ω) := by
      have hkω : (k⁻¹ : stabilizer G ω).val • ω = ω := (k⁻¹).property
      simpa only [hkω] using
        ((continuous_const_smul (Γ := G) (T := Ω)
          (k⁻¹ : stabilizer G ω).val).continuousAt (x := ω)).tendsto
    filter_upwards [hktend.eventually hg] with y hy
    have hkgy : ((k * g * k⁻¹ : stabilizer G ω) : G) • y =
        (k : G) • ((g : G) • ((k⁻¹ : stabilizer G ω).val • y)) := by
      simp [mul_smul]
    rw [hkgy, hy, Subgroup.coe_inv, smul_inv_smul]

end Normal

variable (G : Type*) [Group G] {Ω : Type*} [TopologicalSpace Ω] [MulAction G Ω]

/-- Group of germs $\mathcal{O}_G(\omega) = \mathrm{St}_G(\omega) / \sim$ of a continuous
group action at `ω : Ω`. -/
def Germ (ω : Ω) : Type _ := ↥(stabilizer G ω) ⧸ trivialGermSubgroup G ω

namespace Germ

/-- Group structure on `MulAction.Germ G ω`. -/
instance instGroup [ContinuousConstSMul G Ω] (ω : Ω) : Group (Germ G ω) :=
  QuotientGroup.Quotient.group (trivialGermSubgroup G ω)

/-- Inhabited instance on `MulAction.Germ G ω`, witnessed by `1`. -/
instance instInhabited [ContinuousConstSMul G Ω] (ω : Ω) : Inhabited (Germ G ω) := ⟨1⟩

section QuotAPI

variable [ContinuousConstSMul G Ω]

/-- Canonical quotient homomorphism $\mathrm{St}_G(\omega) \to \mathcal{O}_G(\omega)$. -/
def mk (ω : Ω) : stabilizer G ω →* Germ G ω :=
  QuotientGroup.mk' (trivialGermSubgroup G ω)

theorem mk_def (ω : Ω) :
    mk G ω = QuotientGroup.mk' (trivialGermSubgroup G ω) := rfl

theorem mk_surjective (ω : Ω) : Function.Surjective (mk G ω) :=
  QuotientGroup.mk'_surjective (trivialGermSubgroup G ω)

/-- Induction principle on `MulAction.Germ G ω` via `MulAction.Germ.mk G ω`. -/
theorem induction_on {ω : Ω} {C : Germ G ω → Prop} (x : Germ G ω)
    (h : ∀ g : stabilizer G ω, C (mk G ω g)) : C x :=
  QuotientGroup.induction_on x h

@[simp, grind =]
theorem ker_mk (ω : Ω) : (mk G ω).ker = trivialGermSubgroup G ω :=
  QuotientGroup.ker_mk' (trivialGermSubgroup G ω)

@[simp, grind =]
theorem mk_eq_one_iff {ω : Ω} {g : stabilizer G ω} :
    mk G ω g = 1 ↔ ∀ᶠ x in 𝓝 ω, (g : G) • x = x :=
  (QuotientGroup.eq_one_iff g).trans (mem_trivialGermSubgroup_iff G)

theorem mk_eq_one_iff_exists_nhds {ω : Ω} {g : stabilizer G ω} :
    mk G ω g = 1 ↔ ∃ U ∈ 𝓝 ω, ∀ x ∈ U, (g : G) • x = x :=
  (QuotientGroup.eq_one_iff g).trans (mem_trivialGermSubgroup_iff_exists_nhds G)

@[simp, grind =]
theorem mk_eq_mk_iff {ω : Ω} {g h : stabilizer G ω} :
    mk G ω g = mk G ω h ↔ ∀ᶠ x in 𝓝 ω, (g : G) • x = (h : G) • x := by
  change QuotientGroup.mk g = QuotientGroup.mk h ↔ _
  rw [QuotientGroup.eq, mem_trivialGermSubgroup_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change ((g⁻¹ * h : stabilizer G ω) : G) • x = x ↔ (g : G) • x = (h : G) • x
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff, eq_comm]

theorem mk_eq_mk_iff_exists_nhds {ω : Ω} {g h : stabilizer G ω} :
    mk G ω g = mk G ω h ↔ ∃ U ∈ 𝓝 ω, ∀ x ∈ U, (g : G) • x = (h : G) • x := by
  rw [mk_eq_mk_iff]
  exact ⟨fun hfg ↦ ⟨_, hfg, fun _ hx ↦ hx⟩, fun ⟨_, hU, hfix⟩ ↦ Filter.mem_of_superset hU hfix⟩

theorem mk_eq_one_iff_exists_basis {ι : Sort*} {p : ι → Prop} {s : ι → Set Ω}
    {ω : Ω} (hb : (𝓝 ω).HasBasis p s) (g : stabilizer G ω) :
    mk G ω g = 1 ↔ ∃ i, p i ∧ ∀ x ∈ s i, (g : G) • x = x := by
  rw [mk_eq_one_iff_exists_nhds]
  refine ⟨fun ⟨U, hU, hx⟩ ↦ ?_, fun ⟨i, hi, hx⟩ ↦ ⟨s i, hb.mem_of_mem hi, hx⟩⟩
  obtain ⟨i, hi, his⟩ := hb.mem_iff.mp hU
  exact ⟨i, hi, fun x hxs ↦ hx x (his hxs)⟩

theorem mk_eq_mk_iff_exists_basis {ι : Sort*} {p : ι → Prop} {s : ι → Set Ω}
    {ω : Ω} (hb : (𝓝 ω).HasBasis p s) (g h : stabilizer G ω) :
    mk G ω g = mk G ω h ↔ ∃ i, p i ∧ ∀ x ∈ s i, (g : G) • x = (h : G) • x := by
  rw [mk_eq_mk_iff_exists_nhds]
  refine ⟨fun ⟨U, hU, hx⟩ ↦ ?_, fun ⟨i, hi, hx⟩ ↦ ⟨s i, hb.mem_of_mem hi, hx⟩⟩
  obtain ⟨i, hi, his⟩ := hb.mem_iff.mp hU
  exact ⟨i, hi, fun x hxs ↦ hx x (his hxs)⟩

end QuotAPI

section SubgroupFunctoriality

variable {G} [ContinuousConstSMul G Ω]

/-- Stabilizer-inclusion homomorphism `stabilizer H ω →* stabilizer K ω` for `H ≤ K`. -/
def stabilizerMapOfLe {H K : Subgroup G} (hHK : H ≤ K) (ω : Ω) :
    stabilizer H ω →* stabilizer K ω where
  toFun g := ⟨Subgroup.inclusion hHK g.val, g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Stabilizer-inclusion homomorphism `stabilizer H ω →* stabilizer G ω`. -/
def stabilizerSubtype (H : Subgroup G) (ω : Ω) :
    stabilizer H ω →* stabilizer G ω where
  toFun g := ⟨g.val.val, g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Injective group homomorphism `Germ H ω →* Germ K ω` induced by subgroup inclusion `H ≤ K`. -/
def mapOfLe {H K : Subgroup G} (hHK : H ≤ K) (ω : Ω) : Germ H ω →* Germ K ω :=
  QuotientGroup.lift (trivialGermSubgroup H ω)
    ((mk K ω).comp (stabilizerMapOfLe hHK ω)) fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff]
      exact (mem_trivialGermSubgroup_iff H).mp hg

@[simp, grind =]
theorem mapOfLe_mk {H K : Subgroup G} (hHK : H ≤ K) (ω : Ω) (g : stabilizer H ω) :
    mapOfLe hHK ω (mk H ω g) = mk K ω ⟨Subgroup.inclusion hHK g.val, g.property⟩ := rfl

/-- `MulAction.Germ.mapOfLe hHK ω` is injective for every inclusion `H ≤ K`. -/
theorem mapOfLe_injective {H K : Subgroup G} (hHK : H ≤ K) (ω : Ω) :
    Function.Injective (mapOfLe hHK ω) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  induction x using Germ.induction_on with | h g =>
  rw [MonoidHom.mem_ker, mapOfLe_mk, mk_eq_one_iff] at hx
  rw [Subgroup.mem_bot, mk_eq_one_iff]
  exact hx

/-- Injective group homomorphism `Germ H ω →* Germ G ω` lifting germs from a subgroup `H ≤ G`. -/
def subtypeLift {H : Subgroup G} (ω : Ω) : Germ H ω →* Germ G ω :=
  QuotientGroup.lift (trivialGermSubgroup H ω)
    ((mk G ω).comp (stabilizerSubtype H ω)) fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff]
      exact (mem_trivialGermSubgroup_iff H).mp hg

@[simp, grind =]
theorem subtypeLift_mk {H : Subgroup G} (ω : Ω) (g : stabilizer H ω) :
    subtypeLift ω (mk H ω g) = mk G ω ⟨g.val.val, g.property⟩ := rfl

/-- `MulAction.Germ.subtypeLift ω` is injective for every subgroup `H ≤ G`. -/
theorem subtypeLift_injective {H : Subgroup G} (ω : Ω) :
    Function.Injective (subtypeLift (G := G) (H := H) ω) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  induction x using Germ.induction_on with | h g =>
  rw [MonoidHom.mem_ker, subtypeLift_mk, mk_eq_one_iff] at hx
  rw [Subgroup.mem_bot, mk_eq_one_iff]
  exact hx

@[simp, grind =]
theorem mapOfLe_refl (H : Subgroup G) (ω : Ω) :
    mapOfLe (le_refl H) ω = MonoidHom.id (Germ H ω) := by
  ext1 x; induction x using Germ.induction_on with | h g => rfl

theorem mapOfLe_trans {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L) (ω : Ω) :
    (mapOfLe hKL ω).comp (mapOfLe hHK ω) = mapOfLe (hHK.trans hKL) ω := by
  ext1 x; induction x using Germ.induction_on with | h g => rfl

@[simp, grind =]
theorem subtypeLift_comp_mapOfLe {H K : Subgroup G} (hHK : H ≤ K) (ω : Ω) :
    (subtypeLift (G := G) (H := K) ω).comp (mapOfLe hHK ω) = subtypeLift ω := by
  ext1 x; induction x using Germ.induction_on with | h g => rfl

end SubgroupFunctoriality

end Germ

end GermGroup

section Witnesses

namespace Germ

/-- On the discrete space `Fin 3`, the swap `(1 2)` stabilizes `0`, is nontrivial in
`Equiv.Perm (Fin 3)`, and fixes the neighborhood `{0}` of `0`, so `trivialGermSubgroup` is
nontrivial. -/
theorem trivialGermSubgroup_perm_fin3_ne_bot :
    trivialGermSubgroup (Equiv.Perm (Fin 3)) (0 : Fin 3) ≠ ⊥ := by
  intro hbot
  let g : stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) :=
    ⟨Equiv.swap 1 2, by
      simp [mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.swap_apply_of_ne_of_ne]⟩
  have hgmem : g ∈ trivialGermSubgroup (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [mem_trivialGermSubgroup_iff_exists_nhds]
    refine ⟨{0}, (isOpen_discrete {0}).mem_nhds rfl, fun x hx ↦ ?_⟩
    subst hx; exact g.property
  rw [hbot, Subgroup.mem_bot] at hgmem
  have h1 := congrArg (fun s : stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ↦
    (s : Equiv.Perm (Fin 3)) 1) hgmem
  simp [g] at h1

/-- On `ℝ` under multiplication by `ℝˣ`, `-1` stabilizes `0` and moves every nonzero point, so its
germ at `0` is nontrivial and `Germ ℝˣ (0 : ℝ)` is nontrivial. -/
theorem nontrivial_units_real_zero : Nontrivial (Germ ℝˣ (0 : ℝ)) := by
  let g : stabilizer ℝˣ (0 : ℝ) := ⟨-1, by simp [mem_stabilizer_iff]⟩
  refine ⟨⟨mk ℝˣ (0 : ℝ) g, 1, fun h1 ↦ ?_⟩⟩
  rw [mk_eq_one_iff_exists_nhds] at h1
  obtain ⟨U, hU, hfix⟩ := h1
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  have hxU : ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith)
  have hfx := hfix (ε / 2) hxU
  change (-1 : ℝˣ) • (ε / 2) = ε / 2 at hfx
  rw [Units.smul_def, smul_eq_mul, Units.val_neg, Units.val_one, neg_one_mul] at hfx
  linarith

end Germ

end Witnesses

end MulAction
