module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Normalizing Coset Fixed-Point Counts and Orbit Bounds

This module develops the group-action combinatorics of fixed points in a normalizing right coset
`L * g` of a subgroup `L ≤ G` acting on a type `α`:

1. **Normalizer action on subgroup orbits and coset fixed sets**:
   For `g ∈ Subgroup.normalizer (L : Set G)`, left action by `g` permutes `L`-orbits
   (`MulAction.smul_orbit_eq_orbit_smul_of_mem_normalizer`) and preserves `MulAction.orbitRel L α`
   (`MulAction.orbitRel_smul_of_mem_normalizer`). The coset fixed-point set
   `MulAction.cosetFixedSet L g = {z : α | ∃ l ∈ L, (l * g) • z = z}` coincides with the set of
   points `z` satisfying `g • z ∈ MulAction.orbit L z`, and is saturated under `L`-orbits whenever
   `g` normalizes `L`.
2. **Transporter fiber bijections and generalized Burnside coset identities**:
   For any `z ∈ MulAction.cosetFixedSet L g`, the transporter fiber
   `{l : L // ((l : G) * g) • z = z}` is explicitly equivalent to `MulAction.stabilizer L z`
   (`MulAction.cosetTransporterEquivStabilizer`). On any `L`-orbit meeting `cosetFixedSet L g`,
   the orbit-stabilizer theorem yields a bijection between coset incidences on the orbit and `L`
   (`MulAction.cosetIncidenceOrbitEquivSubgroup`), while non-invariant orbits contribute zero
   incidences. Globally, `(Σ l : L, fixedBy α ((l : G) * g))` is in bijection with
   `(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) × L`
   (`MulAction.sigmaFixedByCosetEquivOrbitsProd`), yielding exact finite Burnside-type coset
   summation identities (`MulAction.sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup`,
   `MulAction.finsum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup`).
3. **Coset fixed-point orbit bound and pigeonhole corollaries**:
   When `L` and `α` are finite, `g ∈ Subgroup.normalizer (L : Set G)`, and every element `l * g`
   with `l ∈ L` fixes at most `b` points of `α`, the points of `cosetFixedSet L g` lie in at most
   `b` distinct `L`-orbits (`MulAction.card_image_orbitRel_cosetFixedSet_le`,
   `MulAction.ncard_image_orbitRel_cosetFixedSet_le`,
   `MulAction.card_image_orbitRel_cosetFixedSet_le_of_filter`). This implies a pigeonhole orbit
   collision criterion (`MulAction.exists_ne_smul_eq_of_card_fixedBy_le`) and a two-point `b = 1`
   transitivity specialization (`MulAction.exists_smul_eq_of_card_fixedBy_le_one`).
4. **Pointwise stabilizer normalizer helpers and `Equiv.Perm (Fin 4)` witnesses**:
   Any `g : G` stabilizing a set `S : Set α` setwise (in particular, mapping a finite set `S` into
   itself) normalizes `fixingSubgroup G S` (`MulAction.mem_normalizer_fixingSubgroup_of_iff`,
   `MulAction.mem_normalizer_fixingSubgroup_of_smul_eq`,
   `MulAction.mem_normalizer_fixingSubgroup_of_finite`). Concrete witnesses on `Equiv.Perm (Fin 4)`
   demonstrate non-vacuity and non-tautology of `cosetFixedSet`, sharp attainment of the orbit
   bound, and failure of the bound when `g ∈ Subgroup.normalizer (L : Set G)` is omitted.

## Main declarations

- `MulAction.cosetFixedSet`, `MulAction.cosetFixedSet_def`, `MulAction.mem_cosetFixedSet_iff`,
  `MulAction.mem_cosetFixedSet_iff_smul_mem_orbit`: coset fixed-point set and orbit invariance
  characterization.
- `MulAction.smul_orbit_eq_orbit_smul_of_mem_normalizer`,
  `MulAction.orbitRel_smul_of_mem_normalizer`,
  `MulAction.smul_mem_orbit_of_mul_smul_eq`, `MulAction.orbit_smul_eq_of_mul_smul_eq`,
  `MulAction.smul_orbit_eq_of_mul_smul_eq`, `MulAction.mem_cosetFixedSet_of_mem_orbit`,
  `MulAction.mem_cosetFixedSet_iff_of_orbitRel`, `MulAction.orbit_subset_cosetFixedSet`,
  `MulAction.mem_image_orbitRel_cosetFixedSet_iff_out`: normalizer permutation and saturation of
  `L`-orbits.
- `MulAction.cosetTransporterEquivStabilizer`,
  `MulAction.card_cosetTransporter_eq_card_stabilizer`,
  `MulAction.cosetIncidenceOrbitEquivSubgroup`,
  `MulAction.card_cosetIncidence_orbit_eq_card_subgroup`,
  `MulAction.card_cosetIncidence_orbit_eq_zero`,
  `MulAction.sigmaFixedByCosetEquivOrbitsProd`,
  `MulAction.sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup`,
  `MulAction.finsum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup`: transporter fibers and
  exact Burnside-type coset incidence bijections and counts.
- `MulAction.card_image_orbitRel_cosetFixedSet_le`,
  `MulAction.ncard_image_orbitRel_cosetFixedSet_le`,
  `MulAction.card_image_orbitRel_cosetFixedSet_le_of_filter`,
  `MulAction.exists_ne_smul_eq_of_card_fixedBy_le`,
  `MulAction.exists_smul_eq_of_card_fixedBy_le_one`: coset fixed-point orbit bound, pigeonhole
  corollary, and two-point `b = 1` specialization.
- `MulAction.mem_normalizer_fixingSubgroup_of_iff`,
  `MulAction.mem_normalizer_fixingSubgroup_of_smul_eq`,
  `MulAction.smul_mem_iff_of_finite_mapsTo`,
  `MulAction.smul_eq_self_of_finite_mapsTo`,
  `MulAction.mem_normalizer_fixingSubgroup_of_finite`: normalizer membership criteria for
  `fixingSubgroup G S`.
- `MulAction.exists_mem_and_notMem_cosetFixedSet_fin_four`,
  `MulAction.exists_normalizing_coset_orbit_bound_sharp_fin_four`,
  `MulAction.exists_nonNormalizing_coset_exceeding_orbit_bound_fin_four`: non-vacuity, sharp
  attainment, and hypothesis-sharpness witnesses on `Equiv.Perm (Fin 4)`.

## References

* IGOR DOLINKA, D. G. FITZGERALD, JAMES D. MITCHELL, *Semirigidity and the enumeration of
  nilpotent semigroups of index three*, arXiv:2411.00466 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Pointwise

namespace MulAction

section NormalizerOrbit

variable {G α : Type*} [Group G] [MulAction G α]

/-- The set of points in `α` fixed by at least one element of the right coset `L * g`, i.e.,
`{z : α | ∃ l ∈ L, (l * g) • z = z}`. -/
def cosetFixedSet (L : Subgroup G) (g : G) : Set α :=
  {z : α | ∃ l ∈ L, (l * g) • z = z}

/-- Definitional unfolding of `MulAction.cosetFixedSet`. -/
theorem cosetFixedSet_def (L : Subgroup G) (g : G) :
    (cosetFixedSet L g : Set α) = {z : α | ∃ l ∈ L, (l * g) • z = z} := by
  rfl

@[simp, grind =]
theorem mem_cosetFixedSet_iff {L : Subgroup G} {g : G} {z : α} :
    z ∈ cosetFixedSet L g ↔ ∃ l ∈ L, (l * g) • z = z := by
  rfl

/-- A point `z` is fixed by some element of `L * g` if and only if `g • z` lies in the `L`-orbit
of `z`. -/
theorem mem_cosetFixedSet_iff_smul_mem_orbit {L : Subgroup G} {g : G} {z : α} :
    z ∈ cosetFixedSet L g ↔ g • z ∈ orbit L z := by
  constructor
  · rintro ⟨l, hl, hz⟩
    refine ⟨⟨l⁻¹, L.inv_mem hl⟩, ?_⟩
    change l⁻¹ • z = g • z
    calc
      l⁻¹ • z = l⁻¹ • ((l * g) • z) := by rw [hz]
      _ = l⁻¹ • (l • (g • z)) := by rw [mul_smul]
      _ = g • z := inv_smul_smul l (g • z)
  · rintro ⟨⟨l, hl⟩, hz⟩
    change l • z = g • z at hz
    refine ⟨l⁻¹, L.inv_mem hl, ?_⟩
    calc
      (l⁻¹ * g) • z = l⁻¹ • (g • z) := mul_smul l⁻¹ g z
      _ = l⁻¹ • (l • z) := by rw [hz]
      _ = z := inv_smul_smul l z

/-- An element `g` normalizing a subgroup `L` permutes `L`-orbits via
`g • orbit L x = orbit L (g • x)`. -/
theorem smul_orbit_eq_orbit_smul_of_mem_normalizer {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) (x : α) :
    g • orbit L x = orbit L (g • x) := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨⟨l, hl⟩, hy⟩
    refine ⟨⟨g * l * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg l).mp hl⟩, ?_⟩
    change (g * l * g⁻¹) • (g • x) = y
    calc
      (g * l * g⁻¹) • (g • x) = g • (l • (g⁻¹ • (g • x))) := by simp [mul_smul]
      _ = g • (l • x) := by rw [inv_smul_smul]
      _ = g • (g⁻¹ • y) := by rw [show l • x = g⁻¹ • y from hy]
      _ = y := smul_inv_smul g y
  · rintro ⟨⟨l, hl⟩, hy⟩
    refine ⟨⟨g⁻¹ * l * g, (Subgroup.mem_normalizer_iff''.mp hg l).mp hl⟩, ?_⟩
    change (g⁻¹ * l * g) • x = g⁻¹ • y
    calc
      (g⁻¹ * l * g) • x = g⁻¹ • (l • (g • x)) := by simp [mul_smul]
      _ = g⁻¹ • y := by rw [show l • (g • x) = y from hy]

/-- Left action by an element `g` normalizing `L` preserves the `L`-orbit equivalence relation. -/
theorem orbitRel_smul_of_mem_normalizer {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {x y : α} (h : orbitRel L α x y) :
    orbitRel L α (g • x) (g • y) := by
  change g • x ∈ orbit L (g • y)
  rw [← smul_orbit_eq_orbit_smul_of_mem_normalizer hg y]
  exact Set.smul_mem_smul_set h

/-- If `(l * g) • z = z` for some `l ∈ L`, then `g • z` lies in the `L`-orbit of `z`. -/
theorem smul_mem_orbit_of_mul_smul_eq {L : Subgroup G} {g l : G} (hl : l ∈ L) {z : α}
    (hz : (l * g) • z = z) : g • z ∈ orbit L z :=
  mem_cosetFixedSet_iff_smul_mem_orbit.mp ⟨l, hl, hz⟩

/-- If `(l * g) • z = z` for some `l ∈ L`, then `orbit L (g • z) = orbit L z`. -/
theorem orbit_smul_eq_of_mul_smul_eq {L : Subgroup G} {g l : G} (hl : l ∈ L) {z : α}
    (hz : (l * g) • z = z) : orbit L (g • z) = orbit L z :=
  orbit_eq_iff.mpr (smul_mem_orbit_of_mul_smul_eq hl hz)

/-- If `g` normalizes `L` and `(l * g) • z = z` for some `l ∈ L`, then the orbit `orbit L z` is
`g`-invariant. -/
theorem smul_orbit_eq_of_mul_smul_eq {L : Subgroup G} {g l : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) (hl : l ∈ L) {z : α}
    (hz : (l * g) • z = z) : g • orbit L z = orbit L z := by
  rw [smul_orbit_eq_orbit_smul_of_mem_normalizer hg z, orbit_smul_eq_of_mul_smul_eq hl hz]

/-- When `g` normalizes `L`, membership in `cosetFixedSet L g` transfers across `L`-orbits. -/
theorem mem_cosetFixedSet_of_mem_orbit {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {y z : α}
    (hy : y ∈ orbit L z) (hz : z ∈ cosetFixedSet L g) :
    y ∈ cosetFixedSet L g := by
  rw [mem_cosetFixedSet_iff_smul_mem_orbit] at hz ⊢
  have hinv : g • orbit L z = orbit L z := by
    rw [smul_orbit_eq_orbit_smul_of_mem_normalizer hg z, orbit_eq_iff.mpr hz]
  rw [orbit_eq_iff.mpr hy, ← hinv]
  exact Set.smul_mem_smul_set hy

/-- When `g` normalizes `L`, `cosetFixedSet L g` is saturated under `MulAction.orbitRel L α`. -/
theorem mem_cosetFixedSet_iff_of_orbitRel {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {y z : α} (h : orbitRel L α y z) :
    y ∈ cosetFixedSet L g ↔ z ∈ cosetFixedSet L g :=
  ⟨mem_cosetFixedSet_of_mem_orbit hg (Setoid.symm' (orbitRel L α) h),
    mem_cosetFixedSet_of_mem_orbit hg h⟩

/-- When `g` normalizes `L`, every `L`-orbit meeting `cosetFixedSet L g` is contained in
`cosetFixedSet L g`. -/
theorem orbit_subset_cosetFixedSet {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {z : α} (hz : z ∈ cosetFixedSet L g) :
    orbit L z ⊆ cosetFixedSet L g :=
  fun _ hy ↦ mem_cosetFixedSet_of_mem_orbit hg hy hz

/-- When `g` normalizes `L`, an `L`-orbit class `ω` meets `cosetFixedSet L g` if and only if its
representative `ω.out` lies in `cosetFixedSet L g`. -/
theorem mem_image_orbitRel_cosetFixedSet_iff_out {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) (ω : orbitRel.Quotient L α) :
    ω ∈ Quotient.mk (orbitRel L α) '' cosetFixedSet L g ↔ ω.out ∈ cosetFixedSet L g := by
  constructor
  · rintro ⟨z, hz, hω⟩
    have hrel : orbitRel L α ω.out z :=
      Quotient.exact' (by rw [Quotient.out_eq', ← hω])
    exact (mem_cosetFixedSet_iff_of_orbitRel hg hrel).mpr hz
  · intro hout
    exact ⟨ω.out, hout, Quotient.out_eq' ω⟩

end NormalizerOrbit

section CosetBurnside

variable {G α : Type*} [Group G] [MulAction G α]

/-- Given `l₀ : L` satisfying `((l₀ : G) * g) • z = z`, right multiplication by `l₀⁻¹` identifies
the transporter fiber `{l : L // ((l : G) * g) • z = z}` with `MulAction.stabilizer L z`. -/
def cosetTransporterEquivStabilizer (L : Subgroup G) (g : G) (z : α) (l₀ : L)
    (hl₀ : ((l₀ : G) * g) • z = z) :
    {l : L // ((l : G) * g) • z = z} ≃ stabilizer L z where
  toFun l := ⟨l.val * l₀⁻¹, by
    change (((l.val * l₀⁻¹ : L) : G)) • z = z
    have hinv : (l₀⁻¹ : G) • z = g • z := by
      calc
        (l₀⁻¹ : G) • z = (l₀⁻¹ : G) • (((l₀ : G) * g) • z) := by rw [hl₀]
        _ = (l₀⁻¹ : G) • ((l₀ : G) • (g • z)) := by rw [mul_smul]
        _ = g • z := inv_smul_smul (l₀ : G) (g • z)
    calc
      (((l.val * l₀⁻¹ : L) : G)) • z = (l.val : G) • ((l₀⁻¹ : G) • z) := by
        simp [Subgroup.coe_mul, mul_smul]
      _ = (l.val : G) • (g • z) := by rw [hinv]
      _ = ((l.val : G) * g) • z := (mul_smul _ _ _).symm
      _ = z := l.property⟩
  invFun s := ⟨(s : L) * l₀, by
    calc
      ((((s : L) * l₀ : L) : G) * g) • z = ((s : L) : G) • (((l₀ : G) * g) • z) := by
        simp [Subgroup.coe_mul, mul_smul]
      _ = ((s : L) : G) • z := by rw [hl₀]
      _ = z := s.property⟩
  left_inv l := by ext; simp
  right_inv s := by ext; simp

@[simp, grind =]
theorem cosetTransporterEquivStabilizer_apply_coe (L : Subgroup G) (g : G) (z : α) (l₀ : L)
    (hl₀ : ((l₀ : G) * g) • z = z) (l : {l : L // ((l : G) * g) • z = z}) :
    ((cosetTransporterEquivStabilizer L g z l₀ hl₀ l : stabilizer L z) : L) = l.val * l₀⁻¹ := by
  rfl

@[simp, grind =]
theorem cosetTransporterEquivStabilizer_symm_apply_coe (L : Subgroup G) (g : G) (z : α) (l₀ : L)
    (hl₀ : ((l₀ : G) * g) • z = z) (s : stabilizer L z) :
    ((cosetTransporterEquivStabilizer L g z l₀ hl₀).symm s : L) = (s : L) * l₀ := by
  rfl

/-- Whenever `z ∈ cosetFixedSet L g`, the transporter fiber `{l : L // ((l : G) * g) • z = z}` has
the same `Nat.card` as `MulAction.stabilizer L z`. -/
theorem card_cosetTransporter_eq_card_stabilizer {L : Subgroup G} {g : G} {z : α}
    (hz : z ∈ cosetFixedSet L g) :
    Nat.card {l : L // ((l : G) * g) • z = z} = Nat.card (stabilizer L z) := by
  rcases hz with ⟨l₀, hl₀, hfix⟩
  exact Nat.card_congr (cosetTransporterEquivStabilizer L g z ⟨l₀, hl₀⟩ hfix)

private noncomputable def sigmaCosetTransporterOrbitEquivSubgroup {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {z₀ : α} (hz₀ : z₀ ∈ cosetFixedSet L g) :
    (Σ z : orbit L z₀, {l : L // ((l : G) * g) • (z : α) = z}) ≃ L :=
  let hmem : ∀ z : orbit L z₀, (z : α) ∈ cosetFixedSet L g := fun z ↦
    mem_cosetFixedSet_of_mem_orbit hg z.property hz₀
  let e₁ : (Σ z : orbit L z₀, {l : L // ((l : G) * g) • (z : α) = z}) ≃
      (Σ z : orbit L z₀, stabilizer L (z : α)) :=
    Equiv.sigmaCongrRight fun z ↦
      cosetTransporterEquivStabilizer L g (z : α)
        ⟨(hmem z).choose, (hmem z).choose_spec.1⟩ (hmem z).choose_spec.2
  let e₂ : (Σ z : orbit L z₀, stabilizer L (z : α)) ≃
      (Σ _ : orbit L z₀, stabilizer L z₀) :=
    Equiv.sigmaCongrRight fun z ↦ (stabilizerEquivStabilizerOfOrbitRel z.property).toEquiv
  (e₁.trans e₂).trans ((Equiv.sigmaEquivProd _ _).trans (orbitProdStabilizerEquivGroup L z₀))

/-- On a `g`-invariant `L`-orbit `orbit L z₀` (for `g ∈ Subgroup.normalizer (L : Set G)` and
`z₀ ∈ cosetFixedSet L g`), the set of coset incidences `(l, z) ∈ L × orbit L z₀` with
`((l : G) * g) • z = z` is in bijection with `L`. -/
noncomputable def cosetIncidenceOrbitEquivSubgroup {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {z₀ : α} (hz₀ : z₀ ∈ cosetFixedSet L g) :
    {p : L × orbit L z₀ // ((p.1 : G) * g) • (p.2 : α) = p.2} ≃ L :=
  ((Equiv.prodComm L (orbit L z₀)).subtypeEquiv fun _ ↦ Iff.rfl).trans <|
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun (z : orbit L z₀) (l : L) ↦ ((l : G) * g) • (z : α) = z)).trans
      (sigmaCosetTransporterOrbitEquivSubgroup hg hz₀)

/-- On any `L`-orbit meeting `cosetFixedSet L g` (with `g ∈ Subgroup.normalizer (L : Set G)`), the
number of coset incidences `(l, z) ∈ L × orbit L z₀` with `((l : G) * g) • z = z` equals
`Nat.card L`. -/
theorem card_cosetIncidence_orbit_eq_card_subgroup {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {z₀ : α} (hz₀ : z₀ ∈ cosetFixedSet L g) :
    Nat.card {p : L × orbit L z₀ // ((p.1 : G) * g) • (p.2 : α) = p.2} = Nat.card L :=
  Nat.card_congr (cosetIncidenceOrbitEquivSubgroup hg hz₀)

/-- On any `L`-orbit disjoint from `cosetFixedSet L g` (with `g ∈ Subgroup.normalizer (L : Set G)`),
there are zero coset incidences `(l, z) ∈ L × orbit L z₀` with `((l : G) * g) • z = z`. -/
theorem card_cosetIncidence_orbit_eq_zero {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {z₀ : α} (hz₀ : z₀ ∉ cosetFixedSet L g) :
    Nat.card {p : L × orbit L z₀ // ((p.1 : G) * g) • (p.2 : α) = p.2} = 0 := by
  have : IsEmpty {p : L × orbit L z₀ // ((p.1 : G) * g) • (p.2 : α) = p.2} := by
    refine ⟨fun ⟨⟨l, z⟩, hfix⟩ ↦ hz₀ ?_⟩
    have hz : (z : α) ∈ cosetFixedSet L g := ⟨l.val, l.property, hfix⟩
    exact (mem_cosetFixedSet_iff_of_orbitRel hg z.property).mp hz
  exact Nat.card_of_isEmpty

private noncomputable def cosetFixedSetEquivSigmaOrbits {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) :
    ↥(cosetFixedSet L g : Set α) ≃
      Σ ω : ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g),
        orbit L (ω.val : orbitRel.Quotient L α).out where
  toFun z :=
    let p := selfEquivSigmaOrbits L α z.val
    ⟨⟨p.1, by
        have hrel : orbitRel L α z.val p.1.out := p.2.property
        rw [mem_image_orbitRel_cosetFixedSet_iff_out hg]
        exact (mem_cosetFixedSet_iff_of_orbitRel hg hrel).mp z.property⟩, p.2⟩
  invFun p :=
    ⟨(selfEquivSigmaOrbits L α).symm ⟨p.1.val, p.2⟩, by
      have hout : p.1.val.out ∈ cosetFixedSet L g :=
        (mem_image_orbitRel_cosetFixedSet_iff_out hg p.1.val).mp p.1.property
      exact mem_cosetFixedSet_of_mem_orbit hg p.2.property hout⟩
  left_inv z := by
    ext
    exact (selfEquivSigmaOrbits L α).symm_apply_apply z.val
  right_inv p := by
    rcases p with ⟨⟨ω, hω⟩, z⟩
    have h := (selfEquivSigmaOrbits L α).apply_symm_apply ⟨ω, z⟩
    exact Sigma.ext (Subtype.ext (congrArg Sigma.fst h)) (Sigma.ext_iff.mp h).2

/-- **Generalized Burnside bijection for normalizing cosets**: when
`g ∈ Subgroup.normalizer (L : Set G)`, the disjoint union of fixed-point sets
`fixedBy α ((l : G) * g)` over `l : L` is in bijection with
`(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) × L`. -/
noncomputable def sigmaFixedByCosetEquivOrbitsProd {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) :
    (Σ l : L, fixedBy α ((l : G) * g)) ≃
      ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) × L :=
  calc
    (Σ l : L, fixedBy α ((l : G) * g))
        ≃ {p : L × α // ((p.1 : G) * g) • p.2 = p.2} :=
          (Equiv.subtypeProdEquivSigmaSubtype
            (fun (l : L) (z : α) ↦ ((l : G) * g) • z = z)).symm
    _ ≃ Σ z : ↥(cosetFixedSet L g : Set α), {l : L // ((l : G) * g) • (z : α) = z} :=
          { toFun := fun ⟨⟨l, z⟩, hfix⟩ ↦ ⟨⟨z, ⟨l.val, l.property, hfix⟩⟩, ⟨l, hfix⟩⟩
            invFun := fun ⟨⟨z, _⟩, ⟨l, hfix⟩⟩ ↦ ⟨⟨l, z⟩, hfix⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
    _ ≃ Σ p : (Σ ω : ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g),
            orbit L (ω.val : orbitRel.Quotient L α).out),
          {l : L // ((l : G) * g) • (p.2 : α) = p.2} :=
          (cosetFixedSetEquivSigmaOrbits (α := α) hg).sigmaCongrLeft'
    _ ≃ Σ ω : ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g),
          Σ z : orbit L (ω.val : orbitRel.Quotient L α).out,
            {l : L // ((l : G) * g) • (z : α) = z} :=
          Equiv.sigmaAssoc
            (fun (ω : ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g))
              (z : orbit L (ω.val : orbitRel.Quotient L α).out) ↦
                {l : L // ((l : G) * g) • (z : α) = z})
    _ ≃ Σ _ : ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g), L :=
          Equiv.sigmaCongrRight fun ω ↦
            sigmaCosetTransporterOrbitEquivSubgroup hg
              ((mem_image_orbitRel_cosetFixedSet_iff_out hg ω.val).mp ω.property)
    _ ≃ ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) × L :=
          Equiv.sigmaEquivProd _ _

/-- **Burnside-type coset identity (`Fintype` sum)**: when `L` and `α` are finite and
`g ∈ Subgroup.normalizer (L : Set G)`, the sum of fixed-point counts over `l : L` equals the
number of `L`-orbits meeting `cosetFixedSet L g` multiplied by `Nat.card L`. -/
theorem sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup {L : Subgroup G} {g : G}
    [Fintype L] [Finite α] (hg : g ∈ Subgroup.normalizer (L : Set G)) :
    (∑ l : L, Nat.card (fixedBy α ((l : G) * g))) =
      Nat.card (Quotient.mk (orbitRel L α) '' cosetFixedSet L g) * Nat.card L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) := Fintype.ofFinite _
  have _ : ∀ l : L, Fintype (fixedBy α ((l : G) * g)) := fun _ ↦ Fintype.ofFinite _
  calc
    (∑ l : L, Nat.card (fixedBy α ((l : G) * g)))
        = ∑ l : L, Fintype.card (fixedBy α ((l : G) * g)) := by
            refine Finset.sum_congr rfl fun l _ ↦ Nat.card_eq_fintype_card
    _ = Fintype.card (Σ l : L, fixedBy α ((l : G) * g)) := (Fintype.card_sigma).symm
    _ = Fintype.card (↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) × L) :=
          Fintype.card_congr (sigmaFixedByCosetEquivOrbitsProd hg)
    _ = Fintype.card ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) * Fintype.card L :=
          Fintype.card_prod _ _
    _ = Nat.card (Quotient.mk (orbitRel L α) '' cosetFixedSet L g) * Nat.card L := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- **Burnside-type coset identity (`finsum`)**: for finite `L` and `α` and
`g ∈ Subgroup.normalizer (L : Set G)`, the finsum of fixed-point counts over `l : L` equals the
number of `L`-orbits meeting `cosetFixedSet L g` multiplied by `Nat.card L`. -/
theorem finsum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup {L : Subgroup G} {g : G}
    [Finite L] [Finite α] (hg : g ∈ Subgroup.normalizer (L : Set G)) :
    (∑ᶠ l : L, Nat.card (fixedBy α ((l : G) * g))) =
      Nat.card (Quotient.mk (orbitRel L α) '' cosetFixedSet L g) * Nat.card L := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype, sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup hg]

end CosetBurnside

section OrbitBound

variable {G α : Type*} [Group G] [MulAction G α]

/-- **Normalizing coset fixed-point orbit bound**: if `L` and `α` are finite, `g` normalizes `L`,
and every element `l * g` (`l ∈ L`) fixes at most `b` points of `α`, then the points fixed by
elements of `L * g` lie in at most `b` distinct `L`-orbits. -/
theorem card_image_orbitRel_cosetFixedSet_le {L : Subgroup G} {g : G} [Finite L] [Finite α]
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {b : ℕ}
    (hb : ∀ l ∈ L, Nat.card (fixedBy α (l * g)) ≤ b) :
    Nat.card (Quotient.mk (orbitRel L α) '' cosetFixedSet L g) ≤ b := by
  let _ : Fintype L := Fintype.ofFinite L
  have hsum :
      Nat.card (Quotient.mk (orbitRel L α) '' cosetFixedSet L g) * Nat.card L ≤ b * Nat.card L := by
    rw [← sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup hg]
    calc
      (∑ l : L, Nat.card (fixedBy α ((l : G) * g)))
          ≤ ∑ _l : L, b := Finset.sum_le_sum fun l _ ↦ hb l.val l.property
      _ = Fintype.card L * b := by simp
      _ = b * Nat.card L := by rw [Nat.card_eq_fintype_card, mul_comm]
  exact Nat.le_of_mul_le_mul_right hsum Nat.card_pos

/-- `Set.ncard` form of `MulAction.card_image_orbitRel_cosetFixedSet_le`. -/
theorem ncard_image_orbitRel_cosetFixedSet_le {L : Subgroup G} {g : G} [Finite L] [Finite α]
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {b : ℕ}
    (hb : ∀ l ∈ L, (fixedBy α (l * g)).ncard ≤ b) :
    (Quotient.mk (orbitRel L α) '' cosetFixedSet L g).ncard ≤ b := by
  rw [Set.ncard_def]
  refine card_image_orbitRel_cosetFixedSet_le hg fun l hl ↦ ?_
  simpa [Set.ncard_def] using hb l hl

/-- `Finset.univ.filter` form of `MulAction.card_image_orbitRel_cosetFixedSet_le` on a `[Fintype α]`
carrier. -/
theorem card_image_orbitRel_cosetFixedSet_le_of_filter {L : Subgroup G} {g : G}
    [Finite L] [Fintype α] [DecidableEq α]
    (hg : g ∈ Subgroup.normalizer (L : Set G)) {b : ℕ}
    (hb : ∀ l ∈ L, (Finset.univ.filter fun z : α ↦ (l * g) • z = z).card ≤ b) :
    Nat.card (Quotient.mk (orbitRel L α) '' cosetFixedSet L g) ≤ b := by
  refine card_image_orbitRel_cosetFixedSet_le hg fun l hl ↦ ?_
  have hcard : Nat.card (fixedBy α (l * g)) =
      (Finset.univ.filter fun z : α ↦ (l * g) • z = z).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨z, hz⟩ ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z, (Finset.mem_filter.mp hz).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard]
  exact hb l hl

/-- **Pigeonhole corollary of the coset orbit bound**: if `L`, `α`, and `ι` are finite with
`b < Nat.card ι`, `g` normalizes `L`, every `l * g` (`l ∈ L`) fixes at most `b` points of `α`, and
every `a i` lies in `cosetFixedSet L g`, then two distinct indices `i ≠ j` lie in the same
`L`-orbit. -/
theorem exists_ne_smul_eq_of_card_fixedBy_le {L : Subgroup G} {g : G} [Finite L] [Finite α]
    {ι : Type*} [Finite ι] (hg : g ∈ Subgroup.normalizer (L : Set G)) {b : ℕ}
    (hb : ∀ l ∈ L, Nat.card (fixedBy α (l * g)) ≤ b) (hlt : b < Nat.card ι)
    {a : ι → α} (ha : ∀ i : ι, a i ∈ cosetFixedSet L g) :
    ∃ i j : ι, i ≠ j ∧ ∃ l ∈ L, l • a i = a j := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) := Fintype.ofFinite _
  let f : ι → ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) :=
    fun i ↦ ⟨Quotient.mk (orbitRel L α) (a i), ⟨a i, ha i, rfl⟩⟩
  have hcard :
      Fintype.card ↥(Quotient.mk (orbitRel L α) '' cosetFixedSet L g) < Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt (card_image_orbitRel_cosetFixedSet_le hg hb) hlt
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, heq⟩
  have hmk : Quotient.mk (orbitRel L α) (a i) = Quotient.mk (orbitRel L α) (a j) :=
    congrArg Subtype.val heq
  have hrel : orbitRel L α (a i) (a j) := Quotient.exact' hmk
  rcases hrel with ⟨⟨l, hl⟩, hli⟩
  change l • a j = a i at hli
  refine ⟨i, j, hij, l⁻¹, L.inv_mem hl, ?_⟩
  rw [← hli, inv_smul_smul]

/-- **Two-point `b = 1` specialization**: if `L` and `α` are finite, `g` normalizes `L`, and every
`l * g` (`l ∈ L`) fixes at most one point of `α`, then any two points `u, v ∈ cosetFixedSet L g`
lie in the same `L`-orbit. -/
theorem exists_smul_eq_of_card_fixedBy_le_one {L : Subgroup G} {g : G} [Finite L] [Finite α]
    (hg : g ∈ Subgroup.normalizer (L : Set G))
    (hb : ∀ l ∈ L, Nat.card (fixedBy α (l * g)) ≤ 1)
    {u v : α} (hu : u ∈ cosetFixedSet L g) (hv : v ∈ cosetFixedSet L g) :
    ∃ l ∈ L, l • u = v := by
  have hle : (Quotient.mk (orbitRel L α) '' cosetFixedSet L g).ncard ≤ 1 := by
    rw [Set.ncard_def]
    exact card_image_orbitRel_cosetFixedSet_le hg hb
  have hsub : (Quotient.mk (orbitRel L α) '' cosetFixedSet L g).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp hle
  have hmk : Quotient.mk (orbitRel L α) u = Quotient.mk (orbitRel L α) v :=
    hsub ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  have hrel : orbitRel L α u v := Quotient.exact' hmk
  rcases hrel with ⟨⟨l, hl⟩, hlu⟩
  change l • v = u at hlu
  refine ⟨l⁻¹, L.inv_mem hl, ?_⟩
  rw [← hlu, inv_smul_smul]

end OrbitBound

section FixingSubgroupNormalizer

variable {G α : Type*} [Group G] [MulAction G α]

/-- If `g : G` preserves membership in `S : Set α` in both directions, then `g` normalizes the
pointwise stabilizer `fixingSubgroup G S`. -/
theorem mem_normalizer_fixingSubgroup_of_iff {S : Set α} {g : G}
    (hS : ∀ x : α, x ∈ S ↔ g • x ∈ S) :
    g ∈ Subgroup.normalizer (fixingSubgroup G S : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  simp only [mem_fixingSubgroup_iff]
  constructor
  · intro hh y hy
    have hginv : g⁻¹ • y ∈ S := by
      rw [hS (g⁻¹ • y), smul_inv_smul]
      exact hy
    calc
      (g * h * g⁻¹) • y = g • (h • (g⁻¹ • y)) := by simp [mul_smul]
      _ = g • (g⁻¹ • y) := by rw [hh (g⁻¹ • y) hginv]
      _ = y := smul_inv_smul g y
  · intro hh y hy
    have hgy : g • y ∈ S := (hS y).mp hy
    have hfix := hh (g • y) hgy
    have hgy' : g • (h • y) = g • y := by
      calc
        g • (h • y) = g • (h • (g⁻¹ • (g • y))) := by rw [inv_smul_smul]
        _ = (g * h * g⁻¹) • (g • y) := by simp [mul_smul]
        _ = g • y := hfix
    exact (smul_left_cancel_iff g).mp hgy'

/-- If `g • S = S`, then `g` normalizes the pointwise stabilizer `fixingSubgroup G S`. -/
theorem mem_normalizer_fixingSubgroup_of_smul_eq {S : Set α} {g : G} (hS : g • S = S) :
    g ∈ Subgroup.normalizer (fixingSubgroup G S : Set G) :=
  mem_normalizer_fixingSubgroup_of_iff fun x ↦ ((set_mem_fixedBy_iff S g).mp hS x).symm

/-- If a group element `g` maps a finite set `S : Set α` into itself, then `x ∈ S ↔ g • x ∈ S`
for every `x : α`. -/
theorem smul_mem_iff_of_finite_mapsTo {S : Set α} (hfin : S.Finite) {g : G}
    (hS : ∀ x ∈ S, g • x ∈ S) (x : α) :
    x ∈ S ↔ g • x ∈ S := by
  have hbij : Set.BijOn (g • ·) S S :=
    (hfin.injOn_iff_bijOn_of_mapsTo hS).mp (MulAction.injective g).injOn
  refine ⟨hS x, fun hgx ↦ ?_⟩
  rcases hbij.surjOn hgx with ⟨y, hyS, hy⟩
  have hxy : y = x := MulAction.injective g hy
  exact hxy ▸ hyS

/-- If a group element `g` maps a finite set `S : Set α` into itself, then `g • S = S`. -/
theorem smul_eq_self_of_finite_mapsTo {S : Set α} (hfin : S.Finite) {g : G}
    (hS : ∀ x ∈ S, g • x ∈ S) : g • S = S :=
  (set_mem_fixedBy_iff S g).mpr fun x ↦ (smul_mem_iff_of_finite_mapsTo hfin hS x).symm

/-- If a group element `g` maps a finite set `S : Set α` into itself, then `g` normalizes the
pointwise stabilizer `fixingSubgroup G S`. -/
theorem mem_normalizer_fixingSubgroup_of_finite {S : Set α} (hfin : S.Finite) {g : G}
    (hS : ∀ x ∈ S, g • x ∈ S) :
    g ∈ Subgroup.normalizer (fixingSubgroup G S : Set G) :=
  mem_normalizer_fixingSubgroup_of_iff (smul_mem_iff_of_finite_mapsTo hfin hS)

end FixingSubgroupNormalizer

section Witnesses

private theorem zpowers_involution_mem_iff {G : Type*} [Group G] {s : G} (hs : s * s = 1)
    {x : G} : x ∈ Subgroup.zpowers s ↔ x = 1 ∨ x = s := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      have hsq : s ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, hs]
      rw [hsq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_one]
      have hsq : s ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, hs]
      rw [hsq, one_zpow, one_mul]
  · rintro (hx | hx)
    · rw [hx]; exact one_mem _
    · rw [hx]; exact Subgroup.mem_zpowers s

private theorem card_fixedBy_perm_fin_four (σ : Equiv.Perm (Fin 4)) :
    Nat.card (fixedBy (Fin 4) σ) = (Finset.univ.filter fun z : Fin 4 ↦ σ z = z).card := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z, (Finset.mem_filter.mp hz).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem two_le_card_image_orbitRel_fin_four (L : Subgroup (Equiv.Perm (Fin 4)))
    (g : Equiv.Perm (Fin 4)) {u v : Fin 4}
    (hu : u ∈ cosetFixedSet L g) (hv : v ∈ cosetFixedSet L g)
    (hne : Quotient.mk (orbitRel L (Fin 4)) u ≠ Quotient.mk (orbitRel L (Fin 4)) v) :
    2 ≤ Nat.card (Quotient.mk (orbitRel L (Fin 4)) '' cosetFixedSet L g) := by
  let f : Fin 2 → ↥(Quotient.mk (orbitRel L (Fin 4)) '' cosetFixedSet L g) :=
    fun i ↦ if i = 0 then ⟨Quotient.mk (orbitRel L (Fin 4)) u, ⟨u, hu, rfl⟩⟩
      else ⟨Quotient.mk (orbitRel L (Fin 4)) v, ⟨v, hv, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne (congrArg Subtype.val hij))
    · exact False.elim (hne (congrArg Subtype.val hij).symm)
    · rfl
  simpa using Nat.card_le_card_of_injective f hinj

private theorem doubleTransposition_orbit_ne_zero_two :
    let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    Quotient.mk (orbitRel (Subgroup.zpowers s) (Fin 4)) (0 : Fin 4) ≠
      Quotient.mk (orbitRel (Subgroup.zpowers s) (Fin 4)) (2 : Fin 4) := by
  intro s heq
  have hs : s * s = 1 := by ext i; fin_cases i <;> decide
  rcases Quotient.exact' heq with ⟨⟨l, hl⟩, hlu⟩
  rcases (zpowers_involution_mem_iff hs).mp hl with rfl | rfl
  · change (1 : Equiv.Perm (Fin 4)) 2 = 0 at hlu
    revert hlu; decide
  · change s 2 = 0 at hlu
    revert hlu; decide

/-- Non-vacuity and non-tautology witness for `MulAction.cosetFixedSet` on the nontrivial carrier
`Fin 4`: with `L = ⟨(0 1)⟩` and `g = (2 3)`, `0 ∈ cosetFixedSet L g` while
`2 ∉ cosetFixedSet L g`. -/
theorem exists_mem_and_notMem_cosetFixedSet_fin_four :
    ∃ (L : Subgroup (Equiv.Perm (Fin 4))) (g : Equiv.Perm (Fin 4)) (x y : Fin 4),
      x ∈ cosetFixedSet L g ∧ y ∉ cosetFixedSet L g := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let L : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers s
  let g : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hs : s * s = 1 := by ext i; fin_cases i <;> decide
  refine ⟨L, g, 0, 2, ?_, ?_⟩
  · refine ⟨1, one_mem L, ?_⟩
    decide
  · rintro ⟨l, hl, hfix⟩
    rcases (zpowers_involution_mem_iff hs).mp hl with rfl | rfl
    · revert hfix; decide
    · revert hfix; decide

/-- Sharp attainment witness for `MulAction.card_image_orbitRel_cosetFixedSet_le` on `Fin 4`:
with `L = ⟨(0 1)(2 3)⟩` and `g = (0 1) ∉ L`, `g` normalizes `L`, every element of `L * g` fixes at
most `2` points, and `cosetFixedSet L g` meets exactly `2` distinct `L`-orbits. -/
theorem exists_normalizing_coset_orbit_bound_sharp_fin_four :
    ∃ (L : Subgroup (Equiv.Perm (Fin 4))) (g : Equiv.Perm (Fin 4)),
      g ∉ L ∧ g ∈ Subgroup.normalizer (L : Set (Equiv.Perm (Fin 4))) ∧
      (∀ l ∈ L, Nat.card (fixedBy (Fin 4) (l * g)) ≤ 2) ∧
      Nat.card (Quotient.mk (orbitRel L (Fin 4)) '' cosetFixedSet L g) = 2 := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let L : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers s
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hs : s * s = 1 := by ext i; fin_cases i <;> decide
  have hcomm : g * s * g⁻¹ = s := by ext i; fin_cases i <;> decide
  have hg_notMem : g ∉ L := by
    intro hgL
    rcases (zpowers_involution_mem_iff hs).mp hgL with h1 | h2
    · have h0 := Equiv.Perm.congr_fun h1 0
      revert h0; decide
    · have h2' := Equiv.Perm.congr_fun h2 2
      revert h2'; decide
  have hg_norm : g ∈ Subgroup.normalizer (L : Set (Equiv.Perm (Fin 4))) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    simp only [L, zpowers_involution_mem_iff hs]
    constructor
    · rintro (rfl | rfl)
      · left; group
      · right; exact hcomm
    · intro hconj
      have h' : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      rcases hconj with h1 | h2
      · left; rw [← h', h1]; group
      · right
        have hinv : g⁻¹ * s * g = s := by
          calc
            g⁻¹ * s * g = g⁻¹ * (g * s * g⁻¹) * g := by rw [hcomm]
            _ = s := by group
        rw [← h', h2, hinv]
  have hbound : ∀ l ∈ L, Nat.card (fixedBy (Fin 4) (l * g)) ≤ 2 := by
    intro l hl
    rcases (zpowers_involution_mem_iff hs).mp hl with rfl | rfl
    · rw [card_fixedBy_perm_fin_four]; decide
    · rw [card_fixedBy_perm_fin_four]; decide
  have hle : Nat.card (Quotient.mk (orbitRel L (Fin 4)) '' cosetFixedSet L g) ≤ 2 :=
    card_image_orbitRel_cosetFixedSet_le hg_norm hbound
  have h0_mem : (0 : Fin 4) ∈ cosetFixedSet L g := ⟨s, Subgroup.mem_zpowers s, by decide⟩
  have h2_mem : (2 : Fin 4) ∈ cosetFixedSet L g := ⟨1, one_mem L, by decide⟩
  have hge := two_le_card_image_orbitRel_fin_four L g h0_mem h2_mem
    doubleTransposition_orbit_ne_zero_two
  exact ⟨L, g, hg_notMem, hg_norm, hbound, le_antisymm hle hge⟩

/-- Hypothesis-sharpness counterexample on `Fin 4` refuting the coset orbit bound when
`g ∈ Subgroup.normalizer (L : Set G)` is dropped: for `L = ⟨(0 1)(2 3)⟩` and `g = (1 2 3)`,
`g ∉ Subgroup.normalizer (L : Set _)`, every element of `L * g` fixes at most `1` point, yet
`cosetFixedSet L g` meets `2 > 1` distinct `L`-orbits. -/
theorem exists_nonNormalizing_coset_exceeding_orbit_bound_fin_four :
    ∃ (L : Subgroup (Equiv.Perm (Fin 4))) (g : Equiv.Perm (Fin 4)),
      g ∉ Subgroup.normalizer (L : Set (Equiv.Perm (Fin 4))) ∧
      (∀ l ∈ L, Nat.card (fixedBy (Fin 4) (l * g)) ≤ 1) ∧
      1 < Nat.card (Quotient.mk (orbitRel L (Fin 4)) '' cosetFixedSet L g) := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let L : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers s
  let g : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have hs : s * s = 1 := by ext i; fin_cases i <;> decide
  have hg_notNorm : g ∉ Subgroup.normalizer (L : Set (Equiv.Perm (Fin 4))) := by
    intro hnorm
    have hconj : g * s * g⁻¹ ∈ L :=
      (Subgroup.mem_normalizer_iff.mp hnorm s).mp (Subgroup.mem_zpowers s)
    rcases (zpowers_involution_mem_iff hs).mp hconj with h1 | h2
    · have h0 := Equiv.Perm.congr_fun h1 0
      revert h0; decide
    · have h0 := Equiv.Perm.congr_fun h2 0
      revert h0; decide
  have hbound : ∀ l ∈ L, Nat.card (fixedBy (Fin 4) (l * g)) ≤ 1 := by
    intro l hl
    rcases (zpowers_involution_mem_iff hs).mp hl with rfl | rfl
    · rw [card_fixedBy_perm_fin_four]; decide
    · rw [card_fixedBy_perm_fin_four]; decide
  have h0_mem : (0 : Fin 4) ∈ cosetFixedSet L g := ⟨1, one_mem L, by decide⟩
  have h2_mem : (2 : Fin 4) ∈ cosetFixedSet L g := ⟨s, Subgroup.mem_zpowers s, by decide⟩
  have hge := two_le_card_image_orbitRel_fin_four L g h0_mem h2_mem
    doubleTransposition_orbit_ne_zero_two
  exact ⟨L, g, hg_notNorm, hbound, by omega⟩

end Witnesses

end MulAction
