module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Suborbits, Subdegrees, Permutational Rank, and Orbital Digraphs

`PaperLib.GroupTheory.Perm.Suborbit.Basic` develops the foundational Wielandt--Higman theory of
suborbits, subdegrees, permutational rank, minimal nontrivial subdegree, and orbital digraphs for
group actions `MulAction G Ω` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), bridging Mathlib's `MulAction.orbitRel.Quotient`, `MulAction.stabilizer`, and
`MulAction.IsMultiplyPretransitive` with `PaperLib.Combinatorics.Digraph.Basic`:

1. **Suborbits and trivial suborbit**: `PaperLib.MulAction.Suborbit G α` (orbits of
   `MulAction.stabilizer G α` on `Ω`), `PaperLib.MulAction.trivialSuborbit G α` with singleton
   orbit `{α}`, and trivial-suborbit membership criteria.
2. **Subdegrees, two-point stabilizers, and degree partitions**: `PaperLib.MulAction.subdegree`,
   the two-point stabilizer formula
   `PaperLib.MulAction.natCard_stabilizer_eq_subdegree_mk_mul_natCard_inf`
   (`|G_α| = |G_α · β| * |G_α ⊓ G_β|`), divisibility and upper bounds on finite stabilizers,
   basepoint-change equivalence `PaperLib.MulAction.subdegreeEquivOfPretransitive`, subdegree
   multiplicities `PaperLib.MulAction.subdegreeMultiplicity`, and finite partition sums.
3. **Permutational rank and multiple transitivity**: `PaperLib.MulAction.permutationalRank`
   (`|(Ω × Ω) / G|`), canonical orbital-to-suborbit bijection
   `PaperLib.MulAction.orbitalQuotientEquivSuborbit`, and exact rank `1` (`Subsingleton Ω`) and
   rank `2` (`MulAction.IsMultiplyPretransitive G Ω 2`) characterizations on finite carriers.
4. **Minimal nontrivial subdegree and equivariant invariance**:
   `PaperLib.MulAction.enatMinSubdegree` in `ℕ∞` and `PaperLib.MulAction.minSubdegree` in `ℕ`,
   attainability on transitive actions, fixed-point characterization of `2 ≤ minSubdegree G Ω` vs
   `minSubdegree G Ω = 1`, the `2`-transitive formula `Nat.card Ω - 1`, regular-action collapse,
   and invariance under surjective maps with equivariant bijections.
5. **Higman's orbital and suborbit digraphs**: `PaperLib.Digraph.orbitalDigraph` and
   `PaperLib.Digraph.suborbitDigraph`, the bijection `PaperLib.Digraph.suborbitEquivOrbitalDigraph`,
   looplessness, uniform out-regularity and in-regularity of valency `subdegree o` on finite
   transitive actions, complete-lattice decomposition of `G`-invariant digraphs, and the
   out-valency lower bound `PaperLib.Digraph.minSubdegree_le_outDegree_of_isLoopless`.

## Main definitions

- `PaperLib.MulAction.Suborbit`, `PaperLib.MulAction.trivialSuborbit`,
  `PaperLib.MulAction.subdegree`, `PaperLib.MulAction.subdegreeMultiplicity`,
  `PaperLib.MulAction.subdegreeEquivOfPretransitive`, `PaperLib.MulAction.permutationalRank`,
  `PaperLib.MulAction.orbitalQuotientEquivSuborbit`, `PaperLib.MulAction.enatMinSubdegree`,
  `PaperLib.MulAction.minSubdegree`
- `PaperLib.Digraph.orbitalDigraph`, `PaperLib.Digraph.suborbitDigraph`,
  `PaperLib.Digraph.suborbitEquivOrbitalDigraph`

## Main results

- `PaperLib.MulAction.natCard_stabilizer_eq_subdegree_mk_mul_natCard_inf`,
  `PaperLib.MulAction.sum_subdegree_eq_natCard`,
  `PaperLib.MulAction.subdegreeMultiplicity_eq_of_isPretransitive`
- `PaperLib.MulAction.permutationalRank_eq_natCard_suborbit`,
  `PaperLib.MulAction.permutationalRank_eq_one_iff_subsingleton`,
  `PaperLib.MulAction.permutationalRank_eq_two_iff_isMultiplyPretransitive_two`
- `PaperLib.MulAction.exists_ne_natCard_orbit_eq_minSubdegree`,
  `PaperLib.MulAction.two_le_minSubdegree_iff`, `PaperLib.MulAction.minSubdegree_eq_one_iff`,
  `PaperLib.MulAction.minSubdegree_eq_natCard_sub_one_of_isMultiplyPretransitive_two`,
  `PaperLib.MulAction.permutationalRank_congr`, `PaperLib.MulAction.minSubdegree_congr`
- `PaperLib.Digraph.isLoopless_suborbitDigraph_iff`, `PaperLib.Digraph.outDegree_suborbitDigraph`,
  `PaperLib.Digraph.inDegree_suborbitDigraph`,
  `PaperLib.Digraph.eq_sSup_orbitalDigraph_of_smul_adj_iff`,
  `PaperLib.Digraph.minSubdegree_le_outDegree_of_isLoopless`

## References

- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 978-0-12-749650-4.
- D. G. Higman, *Intersection matrices for finite permutation groups*, J. Algebra **6** (1967),
  22--42, doi:10.1016/0021-8693(67)90011-7.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer-Verlag, New York, 1996, ISBN 978-1-4612-0731-3.
* Marco Barbieri, Pablo Spiga, *On the proportion of derangements and on suborbits in finite
  transitive groups*, arXiv:2402.05089 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace PaperLib.MulAction

open _root_.MulAction

section SuborbitDefs

/-- The type of suborbits of a group `G` acting on `Ω` with respect to the basepoint `α : Ω`,
defined as the orbit quotient of `Ω` under `stabilizer G α`. -/
abbrev Suborbit (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (α : Ω) : Type _ :=
  orbitRel.Quotient (stabilizer G α) Ω

/-- The trivial suborbit of `G` at `α : Ω`, represented by the basepoint `α` itself. -/
def trivialSuborbit (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (α : Ω) : Suborbit G α :=
  Quotient.mk (orbitRel (stabilizer G α) Ω) α

/-- Definitional unfolding of `PaperLib.MulAction.trivialSuborbit`. -/
lemma trivialSuborbit_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (α : Ω) :
    trivialSuborbit G α = Quotient.mk (orbitRel (stabilizer G α) Ω) α := by rfl

/-- The underlying subset of `trivialSuborbit G α` is the singleton `{α}`. -/
@[simp, grind =] theorem orbit_trivialSuborbit (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (α : Ω) : orbitRel.Quotient.orbit (trivialSuborbit G α) = {α} := by
  ext y
  rw [trivialSuborbit_def, ← @Quotient.mk''_eq_mk, orbitRel.Quotient.orbit_mk,
    mem_orbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ hg.symm.trans g.property, fun hy ↦ ⟨1, hy.symm ▸ one_smul _ α⟩⟩

/-- The suborbit of `β` at `α` equals `trivialSuborbit G α` if and only if `β = α`. -/
theorem suborbitMk_eq_trivialSuborbit_iff {G Ω : Type*} [Group G] [MulAction G Ω] {α β : Ω} :
    (Quotient.mk (orbitRel (stabilizer G α) Ω) β : Suborbit G α) =
      trivialSuborbit G α ↔ β = α := by
  rw [← orbitRel.Quotient.orbit_inj, orbit_trivialSuborbit, ← @Quotient.mk''_eq_mk,
    orbitRel.Quotient.orbit_mk]
  exact ⟨fun h ↦ Set.mem_singleton_iff.mp (h ▸ mem_orbit_self β),
    fun h ↦ h ▸ orbit_trivialSuborbit G α⟩

/-- `α` belongs to the orbit of `o : Suborbit G α` if and only if `o = trivialSuborbit G α`. -/
theorem mem_orbit_suborbit_iff_eq_trivialSuborbit {G Ω : Type*} [Group G] [MulAction G Ω]
    {α : Ω} {o : Suborbit G α} :
    α ∈ orbitRel.Quotient.orbit o ↔ o = trivialSuborbit G α := by
  rw [orbitRel.Quotient.mem_orbit, trivialSuborbit_def, @Quotient.mk''_eq_mk, eq_comm]

end SuborbitDefs
section Subdegree

/-- The subdegree of a suborbit `o : Suborbit G α`, defined as `Nat.card` of its `G_α`-orbit. -/
noncomputable def subdegree {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω}
    (o : Suborbit G α) : ℕ :=
  Nat.card (orbitRel.Quotient.orbit o)

/-- Definitional unfolding of `PaperLib.MulAction.subdegree`. -/
lemma subdegree_def {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω} (o : Suborbit G α) :
    subdegree o = Nat.card (orbitRel.Quotient.orbit o) := by rfl

/-- The trivial suborbit `trivialSuborbit G α` has subdegree `1`. -/
@[simp, grind =] theorem subdegree_trivialSuborbit (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] (α : Ω) : subdegree (trivialSuborbit G α) = 1 := by
  rw [subdegree_def, orbit_trivialSuborbit, Nat.card_unique]

/-- The subdegree of the suborbit class of `β` at `α` equals `Nat.card (orbit G_α β)`. -/
theorem subdegree_mk_eq_natCard_orbit {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω} (β : Ω) :
    subdegree (Quotient.mk (orbitRel (stabilizer G α) Ω) β : Suborbit G α) =
      Nat.card (orbit (stabilizer G α) β) := by rfl

/-- On a finite carrier `Ω`, every suborbit `o : Suborbit G α` has positive subdegree. -/
theorem subdegree_pos {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω] {α : Ω}
    (o : Suborbit G α) : 0 < subdegree o := by
  have _ : Nonempty (orbitRel.Quotient.orbit o) := o.nonempty_orbit.to_subtype
  exact Nat.card_pos

/-- **Two-point stabilizer formula**: `|G_α| = |G_α · β| * |G_α ⊓ G_β|`. -/
theorem natCard_stabilizer_eq_subdegree_mk_mul_natCard_inf {G Ω : Type*} [Group G]
    [MulAction G Ω] (α β : Ω) :
    Nat.card (stabilizer G α) =
      Nat.card (orbit (stabilizer G α) β) *
        Nat.card ↥(stabilizer G α ⊓ stabilizer G β) := by
  have heq : stabilizer (stabilizer G α) β ≃
      ↥(stabilizer G α ⊓ stabilizer G β) :=
    ⟨fun g ↦ ⟨g.val.val, g.val.property, g.property⟩, fun g ↦ ⟨⟨g.val, g.property.1⟩,
        g.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_congr heq, ← Nat.card_prod]
  exact (Nat.card_congr (orbitProdStabilizerEquivGroup
    (stabilizer G α) β)).symm

/-- Every subdegree at `α` divides `Nat.card (stabilizer G α)`. -/
theorem subdegree_dvd_natCard_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω}
    (o : Suborbit G α) : subdegree o ∣ Nat.card (stabilizer G α) := by
  induction o using Quotient.inductionOn with | h β =>
  rw [subdegree_mk_eq_natCard_orbit,
    natCard_stabilizer_eq_subdegree_mk_mul_natCard_inf α β]
  exact dvd_mul_right _ _

/-- When `G_α` is finite, every subdegree at `α` is at most `Nat.card (stabilizer G α)`. -/
theorem subdegree_le_natCard_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω}
    [Finite (stabilizer G α)] (o : Suborbit G α) :
    subdegree o ≤ Nat.card (stabilizer G α) :=
  Nat.le_of_dvd Nat.card_pos (subdegree_dvd_natCard_stabilizer o)

/-- On a finite carrier `Ω`, summing `subdegree` over all suborbits at `α` yields `Nat.card Ω`. -/
theorem sum_subdegree_eq_natCard {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω}
    [Fintype (Suborbit G α)] [Finite Ω] :
    ∑ o : Suborbit G α, subdegree o = Nat.card Ω := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : ∀ o : Suborbit G α, Fintype o.orbit := fun o ↦ Fintype.ofFinite o.orbit
  calc
    ∑ o : Suborbit G α, subdegree o
        = ∑ o : Suborbit G α, Fintype.card o.orbit :=
          Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
    _ = Fintype.card (Σ o : Suborbit G α, o.orbit) := Fintype.card_sigma.symm
    _ = Fintype.card Ω :=
        Fintype.card_congr (selfEquivSigmaOrbits' (stabilizer G α) Ω).symm
    _ = Nat.card Ω := Nat.card_eq_fintype_card.symm

/-- `Fintype` version of `PaperLib.MulAction.sum_subdegree_eq_natCard` over `Finset.univ`. -/
theorem sum_subdegree_eq_card {G Ω : Type*} [Group G] [MulAction G Ω] {α : Ω}
    [Fintype Ω] [Fintype (Suborbit G α)] :
    ∑ o : Suborbit G α, subdegree o = Fintype.card Ω := by
  rw [sum_subdegree_eq_natCard, Nat.card_eq_fintype_card]
end Subdegree
section Multiplicity
/-- The multiplicity `μ_d(α)` of a subdegree `d : ℕ` at basepoint `α : Ω`. -/
noncomputable def subdegreeMultiplicity (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (α : Ω) (d : ℕ) : ℕ :=
  Nat.card {o : Suborbit G α // subdegree o = d}

/-- Definitional unfolding of `PaperLib.MulAction.subdegreeMultiplicity`. -/
lemma subdegreeMultiplicity_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (α : Ω) (d : ℕ) :
    subdegreeMultiplicity G α d = Nat.card {o : Suborbit G α // subdegree o = d} := by rfl

private theorem suborbitMk_smul_congr {G Ω : Type*} [Group G] [MulAction G Ω]
    {α β : Ω} {g₁ g₂ : G} (hg₁ : g₁ • α = β) (hg₂ : g₂ • α = β) (y : Ω) :
    (Quotient.mk (orbitRel (stabilizer G β) Ω) (g₁ • y) : Suborbit G β) =
      Quotient.mk (orbitRel (stabilizer G β) Ω) (g₂ • y) := by
  apply Quotient.sound
  refine ⟨⟨g₁ * g₂⁻¹, ?_⟩, ?_⟩
  · simp [mul_smul, hg₂.symm, hg₁]
  · simp [Subgroup.smul_def, mul_smul]

/-- Canonical basepoint-change equivalence `Suborbit G α ≃ Suborbit G β` for a pretransitive
action, sending `G_α · y` to `G_β · (g • y)` independently of `g` with `g • α = β`. -/
noncomputable def subdegreeEquivOfPretransitive (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (α β : Ω) :
    Suborbit G α ≃ Suborbit G β where
  toFun := Quotient.lift
    (fun y ↦ Quotient.mk (orbitRel (stabilizer G β) Ω)
      ((exists_smul_eq G α β).choose • y))
    fun y₁ y₂ ⟨k, hk⟩ ↦ by
      set g := (exists_smul_eq G α β).choose
      have hg : g • α = β := (exists_smul_eq G α β).choose_spec
      apply Quotient.sound
      refine ⟨⟨g * k * g⁻¹, ?_⟩, ?_⟩
      · rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.mpr hg.symm, k.property, hg]
      · change (k : G) • y₂ = y₁ at hk
        change (g * (k : G) * g⁻¹) • (g • y₂) = g • y₁
        rw [mul_smul, mul_smul, inv_smul_smul, hk]
  invFun := Quotient.lift
    (fun y ↦ Quotient.mk (orbitRel (stabilizer G α) Ω)
      ((exists_smul_eq G β α).choose • y))
    fun y₁ y₂ ⟨k, hk⟩ ↦ by
      set g := (exists_smul_eq G β α).choose
      have hg : g • β = α := (exists_smul_eq G β α).choose_spec
      apply Quotient.sound
      refine ⟨⟨g * k * g⁻¹, ?_⟩, ?_⟩
      · rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.mpr hg.symm, k.property, hg]
      · change (k : G) • y₂ = y₁ at hk
        change (g * (k : G) * g⁻¹) • (g • y₂) = g • y₁
        rw [mul_smul, mul_smul, inv_smul_smul, hk]
  left_inv o := by
    induction o using Quotient.inductionOn with | h y =>
    set g₁ := (exists_smul_eq G α β).choose
    have hg₁ : g₁ • α = β := (exists_smul_eq G α β).choose_spec
    simpa [Quotient.mk''_eq_mk] using suborbitMk_smul_congr
      (exists_smul_eq G β α).choose_spec (inv_smul_eq_iff.mpr hg₁.symm) (g₁ • y)
  right_inv o := by
    induction o using Quotient.inductionOn with | h y =>
    set g₂ := (exists_smul_eq G β α).choose
    have hg₂ : g₂ • β = α := (exists_smul_eq G β α).choose_spec
    simpa [Quotient.mk''_eq_mk] using suborbitMk_smul_congr
      (exists_smul_eq G α β).choose_spec (inv_smul_eq_iff.mpr hg₂.symm) (g₂ • y)

/-- Explicit transporter evaluation of `PaperLib.MulAction.subdegreeEquivOfPretransitive` along any
`g : G` satisfying `g • α = β`. -/
lemma subdegreeEquivOfPretransitive_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α β : Ω} {g : G} (hg : g • α = β) (y : Ω) :
    subdegreeEquivOfPretransitive G α β
        (Quotient.mk (orbitRel (stabilizer G α) Ω) y) =
      Quotient.mk (orbitRel (stabilizer G β) Ω) (g • y) :=
  suborbitMk_smul_congr (exists_smul_eq G α β).choose_spec hg y

/-- Forward evaluation of `PaperLib.MulAction.subdegreeEquivOfPretransitive` at `β = g • α`. -/
@[simp] theorem subdegreeEquivOfPretransitive_apply (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (g : G) (α y : Ω) :
    subdegreeEquivOfPretransitive G α (g • α)
        (Quotient.mk (orbitRel (stabilizer G α) Ω) y) =
      Quotient.mk (orbitRel (stabilizer G (g • α)) Ω) (g • y) :=
  subdegreeEquivOfPretransitive_def G rfl y

/-- Inverse evaluation of `PaperLib.MulAction.subdegreeEquivOfPretransitive` at `β = g • α`. -/
@[simp] theorem subdegreeEquivOfPretransitive_symm_apply (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (g : G) (α y : Ω) :
    (subdegreeEquivOfPretransitive G α (g • α)).symm
        (Quotient.mk (orbitRel (stabilizer G (g • α)) Ω) y) =
      Quotient.mk (orbitRel (stabilizer G α) Ω) (g⁻¹ • y) := by
  apply (subdegreeEquivOfPretransitive G α (g • α)).injective
  simp

/-- `PaperLib.MulAction.subdegreeEquivOfPretransitive` maps `trivialSuborbit G α` to
`trivialSuborbit G β`. -/
@[simp, grind =] theorem subdegreeEquivOfPretransitive_trivialSuborbit (G : Type*) {Ω : Type*}
    [Group G] [MulAction G Ω] [IsPretransitive G Ω] (α β : Ω) :
    subdegreeEquivOfPretransitive G α β (trivialSuborbit G α) = trivialSuborbit G β := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G α β
  rw [trivialSuborbit_def, subdegreeEquivOfPretransitive_apply, trivialSuborbit_def]

/-- `PaperLib.MulAction.subdegreeEquivOfPretransitive` preserves subdegrees unconditionally. -/
@[simp, grind =] theorem subdegree_subdegreeEquivOfPretransitive (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (α β : Ω) (o : Suborbit G α) :
    subdegree (subdegreeEquivOfPretransitive G α β o) = subdegree o := by
  induction o using Quotient.inductionOn with | h y =>
  obtain ⟨g, rfl⟩ := exists_smul_eq G α β
  rw [subdegreeEquivOfPretransitive_apply, subdegree_mk_eq_natCard_orbit,
    subdegree_mk_eq_natCard_orbit]
  refine Nat.card_congr
    { toFun := fun z ↦ ⟨g⁻¹ • z.val, ?_⟩
      invFun := fun z ↦ ⟨g • z.val, ?_⟩
      left_inv := fun z ↦ Subtype.ext (smul_inv_smul g z.val)
      right_inv := fun z ↦ Subtype.ext (inv_smul_smul g z.val) }
  · obtain ⟨k, hk⟩ := z.property
    refine ⟨⟨g⁻¹ * k * g, ?_⟩, ?_⟩
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, k.property, inv_smul_smul]
    · change (k : G) • (g • y) = z.val at hk
      change (g⁻¹ * (k : G) * g) • y = g⁻¹ • z.val
      rw [mul_smul, mul_smul, hk]
  · obtain ⟨k, hk⟩ := z.property
    refine ⟨⟨g * k * g⁻¹, ?_⟩, ?_⟩
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, k.property]
    · change (k : G) • y = z.val at hk
      change (g * (k : G) * g⁻¹) • (g • y) = g • z.val
      rw [mul_smul, mul_smul, inv_smul_smul, hk]

/-- **Basepoint invariance of subdegree multiplicities** for pretransitive actions. -/
theorem subdegreeMultiplicity_eq_of_isPretransitive {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α β : Ω) (d : ℕ) :
    subdegreeMultiplicity G α d = subdegreeMultiplicity G β d := by
  refine Nat.card_congr ((subdegreeEquivOfPretransitive G α β).subtypeEquiv fun o ↦ ?_)
  rw [subdegree_subdegreeEquivOfPretransitive]

/-- Summing `subdegreeMultiplicity G α d` over any `S : Finset ℕ` containing all occurring
subdegrees at `α` yields `Nat.card (Suborbit G α)`. -/
theorem sum_subdegreeMultiplicity_eq_natCard_suborbit {G Ω : Type*} [Group G] [MulAction G Ω]
    {α : Ω} [Finite (Suborbit G α)] {S : Finset ℕ}
    (hS : ∀ o : Suborbit G α, subdegree o ∈ S) :
    ∑ d ∈ S, subdegreeMultiplicity G α d = Nat.card (Suborbit G α) := by
  classical
  let _ : Fintype (Suborbit G α) := Fintype.ofFinite (Suborbit G α)
  have hmult (d : ℕ) :
      subdegreeMultiplicity G α d = #{o : Suborbit G α | subdegree o = d} := by
    rw [subdegreeMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hmult]
  rw [← Finset.card_eq_sum_card_fiberwise (f := subdegree) (s := Finset.univ) (t := S)
    (fun o _ ↦ hS o), Finset.card_univ, Nat.card_eq_fintype_card]

/-- On a finite carrier `Ω`, summing `d * subdegreeMultiplicity G α d` over any `S : Finset ℕ`
containing all occurring subdegrees at `α` yields `Nat.card Ω`. -/
theorem sum_mul_subdegreeMultiplicity_eq_natCard {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] {α : Ω} {S : Finset ℕ} (hS : ∀ o : Suborbit G α, subdegree o ∈ S) :
    ∑ d ∈ S, d * subdegreeMultiplicity G α d = Nat.card Ω := by
  classical
  let _ : Fintype (Suborbit G α) := Fintype.ofFinite (Suborbit G α)
  have hmult (d : ℕ) :
      subdegreeMultiplicity G α d = #{o : Suborbit G α | subdegree o = d} := by
    rw [subdegreeMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← sum_subdegree_eq_natCard (G := G) (α := α),
    ← Finset.sum_fiberwise_of_maps_to (fun o _ ↦ hS o) subdegree]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  calc
    d * subdegreeMultiplicity G α d
        = #{o : Suborbit G α | subdegree o = d} * d := by rw [hmult, mul_comm]
    _ = ∑ _o ∈ Finset.univ.filter (fun o : Suborbit G α ↦ subdegree o = d), d := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ o ∈ Finset.univ.filter (fun o : Suborbit G α ↦ subdegree o = d), subdegree o :=
        Finset.sum_congr rfl fun o ho ↦ (Finset.mem_filter.mp ho).2.symm

end Multiplicity
section PermutationalRank
/-- The permutational rank `r(G, Ω)` of `G` acting on `Ω`, defined as `Nat.card ((Ω × Ω) / G)`. -/
noncomputable def permutationalRank (G Ω : Type*) [Group G] [MulAction G Ω] : ℕ :=
  Nat.card (orbitRel.Quotient G (Ω × Ω))

/-- Definitional unfolding of `PaperLib.MulAction.permutationalRank`. -/
lemma permutationalRank_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    permutationalRank G Ω = Nat.card (orbitRel.Quotient G (Ω × Ω)) := by rfl

private theorem suborbitMk_inv_smul_congr {G Ω : Type*} [Group G] [MulAction G Ω]
    {α x : Ω} {g₁ g₂ : G} (hg₁ : g₁ • α = x) (hg₂ : g₂ • α = x) (y : Ω) :
    (Quotient.mk (orbitRel (stabilizer G α) Ω) (g₁⁻¹ • y) : Suborbit G α) =
      Quotient.mk (orbitRel (stabilizer G α) Ω) (g₂⁻¹ • y) := by
  apply Quotient.sound
  refine ⟨⟨g₁⁻¹ * g₂, ?_⟩, ?_⟩
  · simp [mul_smul, hg₂, inv_smul_eq_iff, hg₁]
  · simp [Subgroup.smul_def, mul_smul]

/-- Canonical bijection `(Ω × Ω) / G ≃ Suborbit G α` for a pretransitive action. -/
noncomputable def orbitalQuotientEquivSuborbit (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) :
    orbitRel.Quotient G (Ω × Ω) ≃ Suborbit G α where
  toFun := Quotient.lift
    (fun p : Ω × Ω ↦ Quotient.mk (orbitRel (stabilizer G α) Ω)
      ((exists_smul_eq G α p.1).choose⁻¹ • p.2))
    fun p₁ p₂ ⟨u, hu⟩ ↦ by
      have hp₁ : u • p₂.1 = p₁.1 := congrArg Prod.fst hu
      have hp₂ : u • p₂.2 = p₁.2 := congrArg Prod.snd hu
      set g₂ := (exists_smul_eq G α p₂.1).choose
      have hg₂ : g₂ • α = p₂.1 := (exists_smul_eq G α p₂.1).choose_spec
      have hug₂ : (u * g₂) • α = p₁.1 := by rw [mul_smul, hg₂, hp₁]
      rw [suborbitMk_inv_smul_congr (exists_smul_eq G α p₁.1).choose_spec hug₂ p₁.2,
        ← hp₂, mul_inv_rev, mul_smul, inv_smul_smul]
  invFun := Quotient.lift
    (fun y : Ω ↦ Quotient.mk (orbitRel G (Ω × Ω)) (α, y))
    fun y₁ y₂ ⟨k, hk⟩ ↦ Quotient.sound ⟨(k : G), Prod.ext k.property hk⟩
  left_inv ω := by
    induction ω using Quotient.inductionOn with | h p =>
    set g := (exists_smul_eq G α p.1).choose
    have hg : g • α = p.1 := (exists_smul_eq G α p.1).choose_spec
    exact Quotient.sound ⟨g⁻¹, Prod.ext (inv_smul_eq_iff.mpr hg.symm) rfl⟩
  right_inv o := by
    induction o using Quotient.inductionOn with | h y =>
    simpa [Quotient.mk''_eq_mk] using suborbitMk_inv_smul_congr
      (exists_smul_eq G α α).choose_spec (one_smul G α) y

/-- Explicit transporter characterization of `PaperLib.orbitalQuotientEquivSuborbit`. -/
lemma orbitalQuotientEquivSuborbit_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) {x y : Ω} {g : G} (hg : g • α = x) :
    orbitalQuotientEquivSuborbit G α (Quotient.mk (orbitRel G (Ω × Ω)) (x, y)) =
      Quotient.mk (orbitRel (stabilizer G α) Ω) (g⁻¹ • y) :=
  suborbitMk_inv_smul_congr (exists_smul_eq G α x).choose_spec hg y

/-- Inverse evaluation of `PaperLib.orbitalQuotientEquivSuborbit` sends `G_α · y` to `G · (α, y)`.
-/
@[simp] theorem orbitalQuotientEquivSuborbit_symm_apply (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (α y : Ω) :
    (orbitalQuotientEquivSuborbit G α).symm
        (Quotient.mk (orbitRel (stabilizer G α) Ω) y) =
      Quotient.mk (orbitRel G (Ω × Ω)) (α, y) := by rfl

/-- Forward evaluation of `PaperLib.orbitalQuotientEquivSuborbit` on `G · (α, y)`. -/
@[simp] theorem orbitalQuotientEquivSuborbit_apply (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (α y : Ω) :
    orbitalQuotientEquivSuborbit G α (Quotient.mk (orbitRel G (Ω × Ω)) (α, y)) =
      Quotient.mk (orbitRel (stabilizer G α) Ω) y :=
  (orbitalQuotientEquivSuborbit G α).apply_symm_apply
    (Quotient.mk (orbitRel (stabilizer G α) Ω) y)

/-- For a pretransitive action, `permutationalRank G Ω = Nat.card (Suborbit G α)`. -/
theorem permutationalRank_eq_natCard_suborbit (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) :
    permutationalRank G Ω = Nat.card (Suborbit G α) :=
  Nat.card_congr (orbitalQuotientEquivSuborbit G α)

/-- On any finite nonempty carrier `Ω`, `permutationalRank G Ω` is positive. -/
theorem permutationalRank_pos {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] :
    0 < permutationalRank G Ω := by
  obtain ⟨α⟩ := ‹Nonempty Ω›
  have _ : Nonempty (orbitRel.Quotient G (Ω × Ω)) := ⟨Quotient.mk _ (α, α)⟩
  exact Nat.card_pos

private theorem orbitalMk_diag_ne_of_ne {G Ω : Type*} [Group G] [MulAction G Ω]
    {a b c : Ω} (hab : a ≠ b) :
    (Quotient.mk (orbitRel G (Ω × Ω)) (c, c)) ≠
      Quotient.mk (orbitRel G (Ω × Ω)) (a, b) := by
  intro heq
  obtain ⟨g, hg⟩ := Quotient.exact heq
  exact hab (_root_.MulAction.injective g
    ((congrArg Prod.fst hg).trans (congrArg Prod.snd hg).symm))

/-- On a finite carrier `Ω` with `Nontrivial Ω`, the permutational rank is at least `2`. -/
theorem two_le_permutationalRank_of_nontrivial {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] : 2 ≤ permutationalRank G Ω := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  have _ : Nontrivial (orbitRel.Quotient G (Ω × Ω)) :=
    ⟨⟨Quotient.mk _ (a, a), Quotient.mk _ (a, b), orbitalMk_diag_ne_of_ne (c := a) hab⟩⟩
  exact Finite.one_lt_card

/-- On a finite nonempty carrier `Ω`, `permutationalRank G Ω = 1` iff `Subsingleton Ω`. -/
theorem permutationalRank_eq_one_iff_subsingleton {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nonempty Ω] :
    permutationalRank G Ω = 1 ↔ Subsingleton Ω := by
  refine ⟨fun hr ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hns
    have _ : Nontrivial Ω := not_subsingleton_iff_nontrivial.mp hns
    have h2 : 2 ≤ permutationalRank G Ω := two_le_permutationalRank_of_nontrivial
    omega
  · have _ : Unique Ω := uniqueOfSubsingleton (Classical.arbitrary Ω)
    exact Nat.card_unique

/-- On a finite nontrivial carrier `Ω`, `permutationalRank G Ω = 2` if and only if `G` acts
`2`-pretransitively on `Ω`. -/
theorem permutationalRank_eq_two_iff_isMultiplyPretransitive_two {G Ω : Type*} [Group G]
    [MulAction G Ω] [Finite Ω] [Nontrivial Ω] :
    permutationalRank G Ω = 2 ↔ IsMultiplyPretransitive G Ω 2 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  let _ : Fintype (orbitRel.Quotient G (Ω × Ω)) := Fintype.ofFinite _
  set q₀ : orbitRel.Quotient G (Ω × Ω) := Quotient.mk _ (a, a)
  set q₁ : orbitRel.Quotient G (Ω × Ω) := Quotient.mk _ (a, b)
  have hne01 : q₀ ≠ q₁ := orbitalMk_diag_ne_of_ne hab
  rw [permutationalRank_def, Nat.card_eq_fintype_card, is_two_pretransitive_iff]
  refine ⟨fun hcard ↦ ?_, fun h2 ↦ ?_⟩
  · intro c d u v hcd huv
    have huniv : (Finset.univ : Finset (orbitRel.Quotient G (Ω × Ω))) = {q₀, q₁} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_univ, hcard, Finset.card_pair hne01]
    have hcd_q1 : Quotient.mk (orbitRel G (Ω × Ω)) (c, d) = q₁ := by
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ _) with heq | heq
      · exact (orbitalMk_diag_ne_of_ne hcd heq.symm).elim
      · exact Finset.mem_singleton.mp heq
    have huv_q1 : Quotient.mk (orbitRel G (Ω × Ω)) (u, v) = q₁ := by
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ _) with heq | heq
      · exact (orbitalMk_diag_ne_of_ne huv heq.symm).elim
      · exact Finset.mem_singleton.mp heq
    obtain ⟨g, hg⟩ := Quotient.exact (huv_q1.trans hcd_q1.symm)
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · have huniv : (Finset.univ : Finset (orbitRel.Quotient G (Ω × Ω))) = {q₀, q₁} := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      induction ω using Quotient.inductionOn with | h p =>
      by_cases hp : p.1 = p.2
      · left
        obtain ⟨x, hpx⟩ := exists_ne p.1
        obtain ⟨g, hga, _⟩ := h2 hab hpx.symm
        exact Quotient.sound ⟨g, Prod.ext hga (hga.trans hp)⟩
      · right
        obtain ⟨g, hga, hgb⟩ := h2 hab hp
        exact Quotient.sound ⟨g, Prod.ext hga hgb⟩
    rw [← Finset.card_univ, huniv, Finset.card_pair hne01]
end PermutationalRank
section MinSubdegree
/-- The extended minimal nontrivial subdegree in `ℕ∞`, equal to `⊤` on subsingleton carriers (or
when all nontrivial suborbits are infinite) and to the minimum of `ENat.card (G_α · β)` over
`α ≠ β` in general. -/
noncomputable def enatMinSubdegree (G Ω : Type*) [Group G] [MulAction G Ω] : ℕ∞ :=
  ⨅ p : {q : Ω × Ω // q.1 ≠ q.2},
    ENat.card (orbit (stabilizer G p.val.1) p.val.2)

/-- Definitional unfolding of `PaperLib.MulAction.enatMinSubdegree`. -/
lemma enatMinSubdegree_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    enatMinSubdegree G Ω =
      ⨅ p : {q : Ω × Ω // q.1 ≠ q.2},
        ENat.card (orbit (stabilizer G p.val.1) p.val.2) := by rfl

/-- The minimal nontrivial subdegree `d_G : ℕ`, defined as `(enatMinSubdegree G Ω).toNat`. -/
noncomputable def minSubdegree (G Ω : Type*) [Group G] [MulAction G Ω] : ℕ :=
  (enatMinSubdegree G Ω).toNat

/-- Definitional unfolding of `PaperLib.MulAction.minSubdegree`. -/
lemma minSubdegree_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    minSubdegree G Ω = (enatMinSubdegree G Ω).toNat := by rfl

/-- On a finite carrier `Ω`, `enatMinSubdegree G Ω = ⊤` if and only if `Subsingleton Ω`. -/
theorem enatMinSubdegree_eq_top_iff_subsingleton {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] : enatMinSubdegree G Ω = ⊤ ↔ Subsingleton Ω := by
  refine ⟨fun htop ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hns
    have _ : Nontrivial Ω := not_subsingleton_iff_nontrivial.mp hns
    obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
    have hle : enatMinSubdegree G Ω ≤
        ENat.card (orbit (stabilizer G a) b) :=
      iInf_le (fun p : {q : Ω × Ω // q.1 ≠ q.2} ↦
        ENat.card (orbit (stabilizer G p.val.1) p.val.2)) ⟨(a, b), hab⟩
    rw [htop, top_le_iff, ENat.card_eq_coe_natCard] at hle
    exact ENat.natCast_ne_top _ hle
  · have _ : IsEmpty {q : Ω × Ω // q.1 ≠ q.2} := ⟨fun p ↦ p.property (Subsingleton.elim _ _)⟩
    exact iInf_of_empty _

/-- On a finite nontrivial carrier `Ω`, `(minSubdegree G Ω : ℕ∞) = enatMinSubdegree G Ω`. -/
theorem coe_minSubdegree_eq_enatMinSubdegree {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] :
    (minSubdegree G Ω : ℕ∞) = enatMinSubdegree G Ω := by
  apply ENat.natCast_toNat
  rw [ne_eq, enatMinSubdegree_eq_top_iff_subsingleton]
  exact not_subsingleton Ω

/-- On a finite nontrivial carrier `Ω`, `minSubdegree G Ω` is strictly positive. -/
theorem minSubdegree_pos {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω] :
    0 < minSubdegree G Ω := by
  suffices h1 : (1 : ℕ∞) ≤ (minSubdegree G Ω : ℕ∞) by exact_mod_cast h1
  rw [coe_minSubdegree_eq_enatMinSubdegree, enatMinSubdegree_def]
  refine le_iInf fun p ↦ ?_
  rw [ENat.card_eq_coe_natCard]
  have hpos : 0 < Nat.card (orbit (stabilizer G p.val.1) p.val.2) :=
    subdegree_pos (G := G) (α := p.val.1) (Quotient.mk _ p.val.2)
  exact_mod_cast hpos

/-- On a finite carrier `Ω`, `minSubdegree G Ω ≤ Nat.card (orbit G_α β)` whenever `β ≠ α`. -/
theorem minSubdegree_le_natCard_orbit_of_ne {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {α β : Ω} (h : β ≠ α) :
    minSubdegree G Ω ≤ Nat.card (orbit (stabilizer G α) β) := by
  have _ : Nontrivial Ω := ⟨⟨α, β, h.symm⟩⟩
  have hle : (minSubdegree G Ω : ℕ∞) ≤
      ENat.card (orbit (stabilizer G α) β) := by
    rw [coe_minSubdegree_eq_enatMinSubdegree, enatMinSubdegree_def]
    exact iInf_le (fun p : {q : Ω × Ω // q.1 ≠ q.2} ↦
      ENat.card (orbit (stabilizer G p.val.1) p.val.2)) ⟨(α, β), h.symm⟩
  rw [ENat.card_eq_coe_natCard] at hle
  exact Nat.cast_le.mp hle

/-- On a finite carrier `Ω`, `minSubdegree G Ω ≤ subdegree o` whenever `o ≠ trivialSuborbit G α`. -/
theorem minSubdegree_le_subdegree_of_ne {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {α : Ω} {o : Suborbit G α} (ho : o ≠ trivialSuborbit G α) :
    minSubdegree G Ω ≤ subdegree o := by
  induction o using Quotient.inductionOn with | h β =>
  exact minSubdegree_le_natCard_orbit_of_ne (mt suborbitMk_eq_trivialSuborbit_iff.mpr ho)

/-- For a pretransitive action on a finite nontrivial carrier `Ω`, at every basepoint `α : Ω`
there exists `β ≠ α` with `Nat.card (orbit G_α β) = minSubdegree G Ω`. -/
theorem exists_ne_natCard_orbit_eq_minSubdegree {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] (α : Ω) :
    ∃ β ≠ α, Nat.card (orbit (stabilizer G α) β) = minSubdegree G Ω := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne Ω
  have _ : Nonempty {q : Ω × Ω // q.1 ≠ q.2} := ⟨⟨(a₀, b₀), hab₀⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite (f := fun p : {q : Ω × Ω // q.1 ≠ q.2} ↦
    ENat.card (orbit (stabilizer G p.val.1) p.val.2))
  have hp_nat : Nat.card (orbit (stabilizer G p.val.1) p.val.2) =
      minSubdegree G Ω := by
    apply ENat.natCast_inj.mp
    rw [← ENat.card_eq_coe_natCard, coe_minSubdegree_eq_enatMinSubdegree,
      enatMinSubdegree_def, ← hp]
  obtain ⟨g, hg⟩ := exists_smul_eq G α p.val.1
  refine ⟨g⁻¹ • p.val.2, fun hEq ↦ p.property ?_, ?_⟩
  · calc
      p.val.1 = g • α := hg.symm
      _ = g • (g⁻¹ • p.val.2) := by rw [hEq]
      _ = p.val.2 := smul_inv_smul g p.val.2
  · have hsub := subdegree_subdegreeEquivOfPretransitive G α p.val.1
      (Quotient.mk (orbitRel (stabilizer G α) Ω) (g⁻¹ • p.val.2))
    rw [subdegreeEquivOfPretransitive_def G hg, smul_inv_smul, subdegree_mk_eq_natCard_orbit,
      subdegree_mk_eq_natCard_orbit] at hsub
    exact hsub.symm.trans hp_nat

/-- At any basepoint `α` of a finite nontrivial pretransitive action, some nontrivial suborbit
achieves `minSubdegree G Ω`. -/
theorem exists_suborbit_ne_trivial_subdegree_eq_minSubdegree {G Ω : Type*} [Group G]
    [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] (α : Ω) :
    ∃ o : Suborbit G α, o ≠ trivialSuborbit G α ∧ subdegree o = minSubdegree G Ω := by
  obtain ⟨β, hβ, hcard⟩ := exists_ne_natCard_orbit_eq_minSubdegree (G := G) α
  exact ⟨Quotient.mk _ β, mt suborbitMk_eq_trivialSuborbit_iff.mp hβ, hcard⟩

/-- When `Ω` is finite and nontrivial, `G` acts pretransitively, and `G_α` is finite,
`minSubdegree G Ω ≤ Nat.card (stabilizer G α)`. -/
theorem minSubdegree_le_natCard_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] (α : Ω)
    [Finite (stabilizer G α)] :
    minSubdegree G Ω ≤ Nat.card (stabilizer G α) := by
  obtain ⟨o, _, ho_eq⟩ := exists_suborbit_ne_trivial_subdegree_eq_minSubdegree (G := G) α
  exact ho_eq ▸ subdegree_le_natCard_stabilizer o

/-- For a finite nontrivial pretransitive action, `2 ≤ minSubdegree G Ω` if and only if `G_α`
fixes no point of `Ω` other than `α`. -/
theorem two_le_minSubdegree_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] (α : Ω) :
    2 ≤ minSubdegree G Ω ↔ ∀ β ≠ α, ∃ g : stabilizer G α, g • β ≠ β := by
  refine ⟨fun h2 β hβ ↦ ?_, fun hmov ↦ ?_⟩
  · by_contra hfix
    push Not at hfix
    have hsub : Subsingleton (orbit (stabilizer G α) β) := by
      refine ⟨fun x y ↦ Subtype.ext ?_⟩
      obtain ⟨gx, hgx⟩ := x.property
      obtain ⟨gy, hgy⟩ := y.property
      exact (hgx.symm.trans (hfix gx)).trans (hgy.symm.trans (hfix gy)).symm
    have _ : Unique (orbit (stabilizer G α) β) :=
      uniqueOfSubsingleton ⟨β, mem_orbit_self β⟩
    have h1 : Nat.card (orbit (stabilizer G α) β) = 1 := Nat.card_unique
    have hge2 : 2 ≤ Nat.card (orbit (stabilizer G α) β) :=
      h2.trans (minSubdegree_le_natCard_orbit_of_ne hβ)
    omega
  · obtain ⟨β, hβ, hcard⟩ := exists_ne_natCard_orbit_eq_minSubdegree (G := G) α
    obtain ⟨g, hg⟩ := hmov β hβ
    have _ : Nontrivial (orbit (stabilizer G α) β) :=
      ⟨⟨⟨g • β, mem_orbit β g⟩, ⟨β, mem_orbit_self β⟩,
        fun h ↦ hg (congrArg Subtype.val h)⟩⟩
    rw [← hcard]
    exact Finite.one_lt_card

/-- For a finite nontrivial pretransitive action, `minSubdegree G Ω = 1` if and only if some
`β ≠ α` is fixed by the entire point stabilizer `G_α`. -/
theorem minSubdegree_eq_one_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] (α : Ω) :
    minSubdegree G Ω = 1 ↔ ∃ β ≠ α, ∀ g : stabilizer G α, g • β = β := by
  have hpos : 0 < minSubdegree G Ω := minSubdegree_pos (G := G) (Ω := Ω)
  have hiff : minSubdegree G Ω = 1 ↔ ¬ 2 ≤ minSubdegree G Ω := by omega
  rw [hiff, two_le_minSubdegree_iff (G := G) α]
  push Not; rfl

/-- For any `2`-pretransitive action on a finite nontrivial carrier `Ω`,
`minSubdegree G Ω = Nat.card Ω - 1`. -/
theorem minSubdegree_eq_natCard_sub_one_of_isMultiplyPretransitive_two {G Ω : Type*} [Group G]
    [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [h2 : IsMultiplyPretransitive G Ω 2] :
    minSubdegree G Ω = Nat.card Ω - 1 := by
  have _ : IsPretransitive G Ω := isPretransitive_of_is_two_pretransitive
  obtain ⟨α, _, _⟩ := exists_pair_ne Ω
  obtain ⟨β, hβ, hcard⟩ := exists_ne_natCard_orbit_eq_minSubdegree (G := G) α
  have horb : orbit (stabilizer G α) β = ({α}ᶜ : Set Ω) := by
    ext y
    simp only [mem_orbit_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨g, hg⟩ hy
      apply hβ
      have hgβ : (g : G) • β = α := hg.trans hy
      exact _root_.MulAction.injective (g : G) (hgβ.trans g.property.symm)
    · obtain ⟨g, hga, hgb⟩ := (is_two_pretransitive_iff.mp h2) hβ.symm (Ne.symm hy)
      exact ⟨⟨g, hga⟩, hgb⟩
  rw [← hcard, horb]
  classical
  have hsum : Nat.card (({α} : Set Ω) ⊕ ({α}ᶜ : Set Ω)) = Nat.card Ω :=
    Nat.card_congr (Equiv.Set.sumCompl ({α} : Set Ω))
  rw [Nat.card_sum, Nat.card_unique] at hsum; omega

/-- Equivariant invariance of `PaperLib.MulAction.permutationalRank` along a surjective map
`σ : G → H` and a `σ`-equivariant bijection `f : Ω ≃ Ω'`. -/
theorem permutationalRank_congr {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] {σ : G → H} (hσ : Surjective σ) (f : Ω ≃ Ω')
    (hf : ∀ (g : G) (x : Ω), f (g • x) = σ g • f x) :
    permutationalRank G Ω = permutationalRank H Ω' := by
  refine Nat.card_congr (Quotient.congr (f.prodCongr f) fun p₁ p₂ ↦ ?_)
  simp only [orbitRel_apply, mem_orbit_iff, Equiv.prodCongr_apply,
    Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
  calc
    (∃ g : G, g • p₂.1 = p₁.1 ∧ g • p₂.2 = p₁.2)
        ↔ ∃ g : G, f (g • p₂.1) = f p₁.1 ∧ f (g • p₂.2) = f p₁.2 := by
          simp_rw [f.injective.eq_iff]
    _ ↔ ∃ g : G, σ g • f p₂.1 = f p₁.1 ∧ σ g • f p₂.2 = f p₁.2 := by simp_rw [hf]
    _ ↔ ∃ h : H, h • f p₂.1 = f p₁.1 ∧ h • f p₂.2 = f p₁.2 :=
          ⟨fun ⟨g, hg⟩ ↦ ⟨σ g, hg⟩, fun ⟨h, hh⟩ ↦ let ⟨g, hg⟩ := hσ h; ⟨g, hg ▸ hh⟩⟩

/-- Equivariant invariance of `PaperLib.MulAction.enatMinSubdegree` along a surjective map
`σ : G → H` and a `σ`-equivariant bijection `f : Ω ≃ Ω'`. -/
theorem enatMinSubdegree_congr {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] {σ : G → H} (hσ : Surjective σ) (f : Ω ≃ Ω')
    (hf : ∀ (g : G) (x : Ω), f (g • x) = σ g • f x) :
    enatMinSubdegree G Ω = enatMinSubdegree H Ω' := by
  let e : {q : Ω × Ω // q.1 ≠ q.2} ≃ {q' : Ω' × Ω' // q'.1 ≠ q'.2} :=
    (f.prodCongr f).subtypeEquiv fun q ↦ by simp [f.injective.eq_iff]
  rw [enatMinSubdegree_def, enatMinSubdegree_def]
  refine e.iInf_congr fun p ↦ ENat.card_congr ?_
  refine ((Equiv.Set.image f _ f.injective).trans (Set.equivOfEq ?_)).symm
  ext z'
  obtain ⟨z, rfl⟩ := f.surjective z'
  simp only [Set.mem_image, f.injective.eq_iff, exists_eq_right, mem_orbit_iff, e]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · refine ⟨⟨σ g.val, ?_⟩, ?_⟩
    · change σ g.val • f p.val.1 = f p.val.1; rw [← hf, g.property]
    · change σ g.val • f p.val.2 = f z; rw [← hf, ← Subgroup.smul_def, hg]
  · obtain ⟨g, hgσ⟩ := hσ h.val
    refine ⟨⟨g, f.injective ?_⟩, f.injective ?_⟩
    · rw [hf, hgσ]; exact h.property
    · change f (g • p.val.2) = f z; rw [hf, hgσ]; exact hh

/-- Equivariant invariance of `PaperLib.MulAction.minSubdegree` along a surjective map `σ : G → H`
and a `σ`-equivariant bijection `f : Ω ≃ Ω'`. -/
theorem minSubdegree_congr {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] {σ : G → H} (hσ : Surjective σ) (f : Ω ≃ Ω')
    (hf : ∀ (g : G) (x : Ω), f (g • x) = σ g • f x) :
    minSubdegree G Ω = minSubdegree H Ω' := by
  rw [minSubdegree_def, minSubdegree_def, enatMinSubdegree_congr hσ f hf]

/-- For a regular (pretransitive and free) action on a nonempty carrier `Ω`,
`permutationalRank G Ω = Nat.card Ω`. -/
theorem permutationalRank_eq_natCard_of_isCancelSMul {G Ω : Type*} [Group G] [MulAction G Ω]
    [Nonempty Ω] [IsPretransitive G Ω] [IsCancelSMul G Ω] :
    permutationalRank G Ω = Nat.card Ω := by
  obtain ⟨α⟩ := ‹Nonempty Ω›
  rw [permutationalRank_eq_natCard_suborbit G α]
  refine Nat.card_congr
    { toFun := Quotient.lift id fun x y ⟨g, hg⟩ ↦ by
        have hg1 : (g : G) = 1 :=
          Subgroup.mem_bot.mp (IsCancelSMul.stabilizer_eq_bot (G := G) α ▸ g.property)
        simpa [Subgroup.smul_def, hg1] using hg.symm
      invFun := Quotient.mk _
      left_inv := fun o ↦ Quotient.inductionOn o fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- For a regular (pretransitive and free) action on a finite nontrivial carrier `Ω`,
`minSubdegree G Ω = 1`. -/
theorem minSubdegree_eq_one_of_isCancelSMul {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] [IsCancelSMul G Ω] :
    minSubdegree G Ω = 1 := by
  obtain ⟨α, β, hαβ⟩ := exists_pair_ne Ω
  rw [minSubdegree_eq_one_iff (G := G) α]
  refine ⟨β, hαβ.symm, fun g ↦ ?_⟩
  have hg1 : (g : G) = 1 := Subgroup.mem_bot.mp (IsCancelSMul.stabilizer_eq_bot (G :=
      G) α ▸ g.property)
  simp [Subgroup.smul_def, hg1]
end MinSubdegree
end PaperLib.MulAction

namespace PaperLib.Digraph

open _root_.Digraph _root_.MulAction PaperLib.MulAction

section OrbitalDigraph

/-- The orbital digraph `Γ_ω` on `Ω` attached to an orbital `ω : (Ω × Ω) / G`, with directed arc
`(x, y)` precisely when `(x, y)` belongs to `ω`. -/
@[expose]
def orbitalDigraph (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (ω : orbitRel.Quotient G (Ω × Ω)) : Digraph Ω where
  Adj x y := (x, y) ∈ orbitRel.Quotient.orbit ω

/-- Definitional unfolding of `PaperLib.Digraph.orbitalDigraph`. -/
lemma orbitalDigraph_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (ω : orbitRel.Quotient G (Ω × Ω)) :
    orbitalDigraph G ω = ⟨fun x y ↦ (x, y) ∈ orbitRel.Quotient.orbit ω⟩ := rfl

/-- Adjacency in `PaperLib.Digraph.orbitalDigraph G ω` is membership of `(x, y)` in `ω`. -/
@[simp, grind =] theorem orbitalDigraph_adj (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (ω : orbitRel.Quotient G (Ω × Ω)) (x y : Ω) :
    (orbitalDigraph G ω).Adj x y ↔ (x, y) ∈ orbitRel.Quotient.orbit ω := .rfl

/-- Distinct orbitals determine distinct orbital digraphs. -/
theorem orbitalDigraph_injective (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] :
    Injective (orbitalDigraph G (Ω := Ω)) := by
  intro ω₁ ω₂ h
  apply orbitRel.Quotient.orbit_injective
  ext ⟨x, y⟩
  change (orbitalDigraph G ω₁).Adj x y ↔ (orbitalDigraph G ω₂).Adj x y; rw [h]

/-- Every orbital digraph is `G`-invariant under simultaneous action on endpoints. -/
theorem adj_orbitalDigraph_smul_iff (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    (ω : orbitRel.Quotient G (Ω × Ω)) (g : G) (x y : Ω) :
    (orbitalDigraph G ω).Adj (g • x) (g • y) ↔ (orbitalDigraph G ω).Adj x y := by
  simp only [orbitalDigraph_adj, orbitRel.Quotient.mem_orbit]
  change (⟦g • (x, y)⟧ : orbitRel.Quotient G (Ω × Ω)) = ω ↔ ⟦(x, y)⟧ = ω
  rw [orbitRel.Quotient.quotient_smul_eq]

/-- The suborbit digraph `Γ_o` on `Ω` attached to a suborbit
`o : PaperLib.MulAction.Suborbit G α` of a pretransitive action. -/
noncomputable def suborbitDigraph {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α : Ω} (o : Suborbit G α) : Digraph Ω :=
  orbitalDigraph G ((orbitalQuotientEquivSuborbit G α).symm o)

/-- Definitional unfolding of `PaperLib.Digraph.suborbitDigraph`. -/
lemma suborbitDigraph_def {G Ω : Type*} [Group G] [MulAction G Ω] [IsPretransitive G Ω]
    {α : Ω} (o : Suborbit G α) :
    suborbitDigraph o = orbitalDigraph G ((orbitalQuotientEquivSuborbit G α).symm o) := by
  rfl

/-- Outgoing arcs of `suborbitDigraph o` from `α` land precisely in the `G_α`-orbit of `o`. -/
@[simp, grind =] theorem suborbitDigraph_adj_self {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α : Ω} (o : Suborbit G α) (y : Ω) :
    (suborbitDigraph o).Adj α y ↔ y ∈ orbitRel.Quotient.orbit o := by
  induction o using Quotient.inductionOn with | h β =>
  rw [suborbitDigraph_def,
    orbitalQuotientEquivSuborbit_symm_apply, orbitalDigraph_adj,
    ← @Quotient.mk''_eq_mk, orbitRel.Quotient.orbit_mk,
    orbitRel.Quotient.orbit_mk, mem_orbit_iff, mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, congrArg Prod.fst hg⟩, congrArg Prod.snd hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.val, Prod.ext g.property hg⟩⟩

/-- Every suborbit digraph is `G`-invariant. -/
theorem adj_suborbitDigraph_smul_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α : Ω} (o : Suborbit G α) (g : G) (x y : Ω) :
    (suborbitDigraph o).Adj (g • x) (g • y) ↔ (suborbitDigraph o).Adj x y :=
  adj_orbitalDigraph_smul_iff G _ g x y

/-- Distinct suborbits at `α` produce distinct suborbit digraphs on `Ω`. -/
theorem suborbitDigraph_injective {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α : Ω} :
    Injective (suborbitDigraph (G := G) (Ω := Ω) (α := α)) :=
  (orbitalDigraph_injective G).comp (orbitalQuotientEquivSuborbit G α).symm.injective

/-- Canonical bijection between suborbits of `G_α` and orbital digraphs of `G` on `Ω`. -/
noncomputable def suborbitEquivOrbitalDigraph (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) :
    Suborbit G α ≃ Set.range (orbitalDigraph G (Ω := Ω)) :=
  (orbitalQuotientEquivSuborbit G α).symm.trans
    (Equiv.ofInjective (orbitalDigraph G (Ω := Ω)) (orbitalDigraph_injective G))

/-- Definitional unfolding of `PaperLib.Digraph.suborbitEquivOrbitalDigraph`. -/
lemma suborbitEquivOrbitalDigraph_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) :
    suborbitEquivOrbitalDigraph G α =
      (orbitalQuotientEquivSuborbit G α).symm.trans
        (Equiv.ofInjective (orbitalDigraph G (Ω := Ω)) (orbitalDigraph_injective G)) := by rfl

/-- Forward coercion of `PaperLib.Digraph.suborbitEquivOrbitalDigraph` evaluates to
`suborbitDigraph`. -/
@[simp] theorem suborbitEquivOrbitalDigraph_apply (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] (α : Ω) (o : Suborbit G α) :
    (suborbitEquivOrbitalDigraph G α o : Digraph Ω) = suborbitDigraph o := by rfl

/-- Inverse evaluation of `PaperLib.Digraph.suborbitEquivOrbitalDigraph` on `orbitalDigraph G ω`. -/
@[simp] theorem suborbitEquivOrbitalDigraph_symm_apply (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [IsPretransitive G Ω] (α : Ω)
    (ω : orbitRel.Quotient G (Ω × Ω)) :
    (suborbitEquivOrbitalDigraph G α).symm ⟨orbitalDigraph G ω, ⟨ω, rfl⟩⟩ =
      orbitalQuotientEquivSuborbit G α ω := by
  apply (suborbitEquivOrbitalDigraph G α).injective; ext1; simp [suborbitDigraph_def]

/-- `suborbitDigraph o` is loopless if and only if `o ≠ PaperLib.MulAction.trivialSuborbit G α`. -/
@[simp, grind =] theorem isLoopless_suborbitDigraph_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α : Ω} {o : Suborbit G α} :
    (suborbitDigraph o).IsLoopless ↔ o ≠ trivialSuborbit G α := by
  refine ⟨fun h heq ↦ ?_, fun hne v hv ↦ hne ?_⟩
  · refine h α ((suborbitDigraph_adj_self o α).mpr ?_)
    rw [heq, orbit_trivialSuborbit]; exact Set.mem_singleton α
  · obtain ⟨g, hg⟩ := exists_smul_eq G v α
    have hgv : (suborbitDigraph o).Adj (g • v) (g • v) :=
      (adj_suborbitDigraph_smul_iff o g v v).mpr hv
    rw [hg] at hgv
    exact mem_orbit_suborbit_iff_eq_trivialSuborbit.mp
      ((suborbitDigraph_adj_self o α).mp hgv)

private def isoOfSMul {G Ω : Type*} [Group G] [MulAction G Ω] {Γ : Digraph Ω}
    (hΓ : ∀ (g : G) (x y : Ω), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) (g : G) : Γ.Iso Γ where
  toEquiv := toPerm g
  map_rel_iff' := hΓ g _ _

/-- On a finite carrier `Ω`, `suborbitDigraph o` has outdegree `subdegree o` at every vertex `x`. -/
@[simp, grind =] theorem outDegree_suborbitDigraph {G Ω : Type*} [Group G] [MulAction G Ω]
    [Fintype Ω] [IsPretransitive G Ω] {α : Ω} (o : Suborbit G α) (x : Ω) :
    (suborbitDigraph o).outDegree x = subdegree o := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G α x
  have hiso := (isoOfSMul (adj_suborbitDigraph_smul_iff o) g).outDegree_eq α
  change (suborbitDigraph o).outDegree (g • α) = (suborbitDigraph o).outDegree α at hiso
  rw [hiso, outDegree_def, subdegree_def, Nat.card_coe_set_eq]
  congr 1
  ext y
  exact suborbitDigraph_adj_self o y

/-- On a finite carrier `Ω`, `suborbitDigraph o` has indegree `subdegree o` at every vertex `x`. -/
@[simp, grind =] theorem inDegree_suborbitDigraph {G Ω : Type*} [Group G] [MulAction G Ω]
    [Fintype Ω] [IsPretransitive G Ω] {α : Ω} (o : Suborbit G α) (x : Ω) :
    (suborbitDigraph o).inDegree x = subdegree o := by
  have _ : Nonempty Ω := ⟨α⟩
  have hconst (u : Ω) : (suborbitDigraph o).inDegree u = (suborbitDigraph o).inDegree α := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G α u
    exact (isoOfSMul (adj_suborbitDigraph_smul_iff o) g).inDegree_eq α
  rw [hconst x]
  have hsum : Fintype.card Ω * (suborbitDigraph o).inDegree α =
      Fintype.card Ω * subdegree o := by
    calc
      Fintype.card Ω * (suborbitDigraph o).inDegree α
          = ∑ u : Ω, (suborbitDigraph o).inDegree u := by
              rw [← Finset.sum_congr rfl fun u _ ↦ (hconst u).symm, Finset.sum_const,
                Finset.card_univ, smul_eq_mul]
      _ = ∑ u : Ω, (suborbitDigraph o).outDegree u :=
          (sum_outDegree_eq_sum_inDegree (suborbitDigraph o)).symm
      _ = Fintype.card Ω * subdegree o := by
          simp_rw [outDegree_suborbitDigraph]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hsum

/-- Every `G`-invariant digraph `Γ` on `Ω` decomposes as the supremum of `orbitalDigraph G ω`
over those orbitals `ω` whose representative `ω.out` is an arc of `Γ`. -/
theorem eq_sSup_orbitalDigraph_of_smul_adj_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    {Γ : Digraph Ω} (hΓ : ∀ (g : G) (x y : Ω), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) :
    Γ = ⨆ ω ∈ {ω : orbitRel.Quotient G (Ω × Ω) | Γ.Adj ω.out.1 ω.out.2},
      orbitalDigraph G ω := by
  ext x y
  simp only [iSup_adj, Set.mem_ofPred_eq, orbitalDigraph_adj]
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · set ω : orbitRel.Quotient G (Ω × Ω) := Quotient.mk _ (x, y)
    have hmem : (x, y) ∈ ω.orbit := orbitRel.Quotient.mem_orbit.mpr rfl
    have hout : ω.out ∈ orbit G (x, y) := Quotient.exact (Quotient.out_eq' ω)
    obtain ⟨g, hg⟩ := hout
    have hgx : g • x = ω.out.1 := congrArg Prod.fst hg
    have hgy : g • y = ω.out.2 := congrArg Prod.snd hg
    exact ⟨ω, hgx ▸ hgy ▸ (hΓ g x y).mpr hxy, hmem⟩
  · rintro ⟨ω, hout, hmem⟩
    rw [orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq'] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hgx : g • ω.out.1 = x := congrArg Prod.fst hg
    have hgy : g • ω.out.2 = y := congrArg Prod.snd hg
    exact hgx ▸ hgy ▸ (hΓ g ω.out.1 ω.out.2).mpr hout

/-- **Valency lower bound on `minSubdegree`**: if `Γ` is a loopless `G`-invariant digraph on a
finite carrier `Ω` with `1 ≤ Γ.outDegree α`, then `Nontrivial Ω` and
`minSubdegree G Ω ≤ Γ.outDegree α`. -/
theorem minSubdegree_le_outDegree_of_isLoopless {G Ω : Type*} [Group G] [MulAction G Ω]
    [Fintype Ω] {Γ : Digraph Ω} (hloop : Γ.IsLoopless)
    (hinv : ∀ (g : G) (x y : Ω), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) {α : Ω}
    (hdeg : 1 ≤ Γ.outDegree α) :
    Nontrivial Ω ∧ minSubdegree G Ω ≤ Γ.outDegree α := by
  obtain ⟨β, hαβ⟩ := outDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg)
  have hne : α ≠ β := hloop.ne_of_adj hαβ
  refine ⟨⟨⟨α, β, hne⟩⟩, (minSubdegree_le_natCard_orbit_of_ne (G := G) hne.symm).trans ?_⟩
  rw [Nat.card_coe_set_eq, outDegree_def]
  refine Set.ncard_le_ncard (fun y hy ↦ ?_) (Set.toFinite _)
  obtain ⟨g, rfl⟩ := hy
  have hadj : Γ.Adj ((g : G) • α) ((g : G) • β) := (hinv (g : G) α β).mpr hαβ
  rwa [g.property] at hadj

end OrbitalDigraph
end PaperLib.Digraph

namespace PaperLib.MulAction

open _root_.Digraph _root_.MulAction PaperLib.Digraph

section Witnesses

/-- Concrete `2`-transitive non-abelian witness: `Equiv.Perm (Fin 3)` acting naturally on `Fin 3`
has `permutationalRank = 2`, `minSubdegree = 2`, and a loopless suborbit digraph of valency `2`. -/
private theorem perm_fin_three_suborbit_witness :
    permutationalRank (Equiv.Perm (Fin 3)) (Fin 3) = 2 ∧
      minSubdegree (Equiv.Perm (Fin 3)) (Fin 3) = 2 ∧
      ∃ o : Suborbit (Equiv.Perm (Fin 3)) (0 : Fin 3),
        o ≠ trivialSuborbit (Equiv.Perm (Fin 3)) 0 ∧
          (suborbitDigraph o).IsLoopless ∧
          (suborbitDigraph o).outDegree 0 = 2 ∧
          (suborbitDigraph o).inDegree 0 = 2 := by
  have _ : IsMultiplyPretransitive (Equiv.Perm (Fin 3)) (Fin 3) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin 3) 2
  have _ : IsPretransitive (Equiv.Perm (Fin 3)) (Fin 3) :=
    isPretransitive_of_is_two_pretransitive
  have hrank : permutationalRank (Equiv.Perm (Fin 3)) (Fin 3) = 2 :=
    permutationalRank_eq_two_iff_isMultiplyPretransitive_two.mpr inferInstance
  have hmin : minSubdegree (Equiv.Perm (Fin 3)) (Fin 3) = 2 := by
    rw [minSubdegree_eq_natCard_sub_one_of_isMultiplyPretransitive_two, Nat.card_fin]
  obtain ⟨o, hne, hsub⟩ := exists_suborbit_ne_trivial_subdegree_eq_minSubdegree
    (G := Equiv.Perm (Fin 3)) (0 : Fin 3)
  refine ⟨hrank, hmin, o, hne, isLoopless_suborbitDigraph_iff.mpr hne, ?_, ?_⟩
  · rw [outDegree_suborbitDigraph, hsub, hmin]
  · rw [inDegree_suborbitDigraph, hsub, hmin]

/-- Concrete abelian regular witness: `Multiplicative (ZMod 3)` acting by translation on `ZMod 3`
has `permutationalRank = 3` and `minSubdegree = 1`. -/
private theorem multiplicative_zmod_three_suborbit_witness :
    permutationalRank (Multiplicative (ZMod 3)) (ZMod 3) = 3 ∧
      minSubdegree (Multiplicative (ZMod 3)) (ZMod 3) = 1 := by
  have _ : IsPretransitive (Multiplicative (ZMod 3)) (ZMod 3) :=
    ⟨fun x y ↦ ⟨Multiplicative.ofAdd (y - x), sub_add_cancel y x⟩⟩
  have _ : IsCancelSMul (Multiplicative (ZMod 3)) (ZMod 3) :=
    { right_cancel' := fun g₁ g₂ x h ↦ by
        change g₁.toAdd + x = g₂.toAdd + x at h
        exact Multiplicative.toAdd.injective (add_right_cancel h) }
  refine ⟨?_, minSubdegree_eq_one_of_isCancelSMul⟩
  rw [permutationalRank_eq_natCard_of_isCancelSMul, Nat.card_zmod]

end Witnesses
end PaperLib.MulAction
