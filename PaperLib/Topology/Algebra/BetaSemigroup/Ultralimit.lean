module

public import PaperLib.Topology.Algebra.BetaSemigroup.Basic

/-!
# Ultrafilter $p$-Limits and Iterated Semigroup Ultralimits

This module develops relational and chosen ultrafilter $p$-limits (`PaperLib.Ultrafilter.HasPLimit`
and `PaperLib.Ultrafilter.pLim`), subtype restrictions `PaperLib.Ultrafilter.restrict`, and iterated
ultralimit formulas for products in `Ultrafilter S` under the `PaperLib.BetaSemigroup` scope:

1. **Relational $p$-limits**: `PaperLib.Ultrafilter.HasPLimit`, congruence along ultrafilter member
   sets, pushforward along continuous maps, principal and constant $p$-limits.
2. **Uniqueness, indiscrete non-uniqueness, and compact existence**:
   `PaperLib.Ultrafilter.HasPLimit.unique` under `[T2Space X]`, an explicit indiscrete
   non-uniqueness witness `PaperLib.Ultrafilter.exists_nonunique_hasPLimit_indiscrete`, and compact
   existence `PaperLib.Ultrafilter.exists_hasPLimit`.
3. **Chosen ultralimit operator `PaperLib.Ultrafilter.pLim`**: existence/convergence in compact
   spaces, identification with `Ultrafilter.extend`, continuity
   `PaperLib.Ultrafilter.continuous_pLim`, pure and constant evaluations, continuous map
   preservation `PaperLib.Continuous.map_pLim`, and `PaperLib.Ultrafilter.pLim_pure_ultrafilter`.
4. **Subtype restriction `PaperLib.Ultrafilter.restrict`**: pulling back an ultrafilter along
   `A ∈ p`, membership/preimage/pushforward identities, and invariance of `HasPLimit` and `pLim`.
5. **Iterated semigroup ultralimits**: `PaperLib.Ultrafilter.hasPLimit_mul_of_iterated`,
   `PaperLib.Ultrafilter.hasPLimit_mul_of_forall`,
   `PaperLib.Ultrafilter.hasPLimit_mul_eq_of_iterated`, and `PaperLib.Ultrafilter.pLim_mul` under
   `PaperLib.BetaSemigroup`.
6. **`[Nontrivial]` concrete witness**: `PaperLib.Ultrafilter.pLim_zmod_mul_pnat` evaluating
   `PaperLib.Ultrafilter.pLim_mul` on `Multiplicative ℕ+` into `ZMod 2`.

## Main definitions

- `PaperLib.Ultrafilter.HasPLimit`: relational ultrafilter $p$-limit predicate.
- `PaperLib.Ultrafilter.pLim`: chosen $p$-limit of a family into a compact space.
- `PaperLib.Ultrafilter.restrict`: pullback restriction of an ultrafilter to a member subset
  `A ∈ p`.

## Main results

- `PaperLib.Ultrafilter.hasPLimit_def`, `PaperLib.Ultrafilter.hasPLimit_iff`,
  `PaperLib.Ultrafilter.hasPLimit_iff_tendsto`, `PaperLib.Ultrafilter.hasPLimit_pure`,
  `PaperLib.Ultrafilter.hasPLimit_const`, `PaperLib.Ultrafilter.HasPLimit.congr`,
  `PaperLib.Ultrafilter.HasPLimit.map_continuous`.
- `PaperLib.Ultrafilter.HasPLimit.unique`,
  `PaperLib.Ultrafilter.exists_nonunique_hasPLimit_indiscrete`,
  `PaperLib.Ultrafilter.exists_hasPLimit`.
- `PaperLib.Ultrafilter.pLim_def`, `PaperLib.Ultrafilter.hasPLimit_pLim`,
  `PaperLib.Ultrafilter.tendsto_pLim`, `PaperLib.Ultrafilter.HasPLimit.pLim_eq`,
  `PaperLib.Ultrafilter.pLim_eq_iff`, `PaperLib.Ultrafilter.pLim_eq_extend`,
  `PaperLib.Ultrafilter.continuous_pLim`, `PaperLib.Ultrafilter.pLim_pure`,
  `PaperLib.Ultrafilter.pLim_const`, `PaperLib.Ultrafilter.pLim_congr`,
  `PaperLib.Continuous.map_pLim`, `PaperLib.Ultrafilter.pLim_pure_ultrafilter`.
- `PaperLib.Ultrafilter.restrict_def`, `PaperLib.Ultrafilter.mem_restrict_iff`,
  `PaperLib.Ultrafilter.preimage_mem_restrict_iff`, `PaperLib.Ultrafilter.map_val_restrict`,
  `PaperLib.Ultrafilter.hasPLimit_restrict_iff`,
  `PaperLib.Ultrafilter.hasPLimit_restrict_congr`, `PaperLib.Ultrafilter.pLim_restrict`.
- `PaperLib.Ultrafilter.hasPLimit_mul_of_iterated`,
  `PaperLib.Ultrafilter.hasPLimit_mul_of_forall`,
  `PaperLib.Ultrafilter.hasPLimit_mul_eq_of_iterated`, `PaperLib.Ultrafilter.pLim_mul`.
- `PaperLib.Ultrafilter.pLim_zmod_mul_pnat`.

## References

- N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification*, 2nd ed., De Gruyter,
  Berlin, 2011. DOI: `10.1515/9783110258356`.
- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley, 1966.
* Pintu Debnath, Sayan Goswami, Sourav Kanti Patra, *Dynamical characterization of central sets
  in adequate partial semigroups*, arXiv:2406.16918 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace PaperLib

namespace Ultrafilter

/-! ### 1. Relational `p`-limit (`HasPLimit`) -/

section HasPLimit

variable {D X : Type*} [TopologicalSpace X]

/-- Relational ultrafilter $p$-limit: `HasPLimit p x y` holds when for every neighborhood `U` of
`y`, the preimage `{s : D | x s ∈ U}` belongs to `p`. -/
@[expose] def HasPLimit (p : Ultrafilter D) (x : D → X) (y : X) : Prop :=
  ∀ U ∈ nhds y, {s : D | x s ∈ U} ∈ p

/-- Definitional unfolding of `PaperLib.Ultrafilter.HasPLimit`. -/
theorem hasPLimit_def (p : Ultrafilter D) (x : D → X) (y : X) :
    HasPLimit p x y = (∀ U ∈ nhds y, {s : D | x s ∈ U} ∈ p) := rfl

/-- Equivalence characterization of `PaperLib.Ultrafilter.HasPLimit`. -/
@[grind =]
theorem hasPLimit_iff {p : Ultrafilter D} {x : D → X} {y : X} :
    HasPLimit p x y ↔ ∀ U ∈ nhds y, {s : D | x s ∈ U} ∈ p := Iff.rfl

/-- `HasPLimit p x y` is equivalent to topological convergence `Filter.Tendsto x (p : Filter D)
(nhds y)`. -/
theorem hasPLimit_iff_tendsto {p : Ultrafilter D} {x : D → X} {y : X} :
    HasPLimit p x y ↔ Filter.Tendsto x (p : Filter D) (nhds y) := Iff.rfl

/-- Every family `x : D → X` has `x d` as a `(pure d)`-limit. -/
theorem hasPLimit_pure (d : D) (x : D → X) :
    HasPLimit (pure d : Ultrafilter D) x (x d) :=
  hasPLimit_iff_tendsto.mpr (tendsto_pure_nhds x d)

/-- Any constant family `fun _ ↦ y` has `y` as a `p`-limit along every ultrafilter `p`. -/
theorem hasPLimit_const (p : Ultrafilter D) (y : X) :
    HasPLimit p (fun _ ↦ y) y :=
  hasPLimit_iff_tendsto.mpr tendsto_const_nhds

/-- If two families `x₁, x₂ : D → X` agree on a member set of `p` and `HasPLimit p x₁ y`, then
`HasPLimit p x₂ y`. -/
theorem HasPLimit.congr {p : Ultrafilter D} {x₁ x₂ : D → X} {y : X}
    (hx : HasPLimit p x₁ y) (hEq : {s : D | x₁ s = x₂ s} ∈ p) : HasPLimit p x₂ y :=
  hasPLimit_iff_tendsto.mpr ((hasPLimit_iff_tendsto.mp hx).congr' hEq)

/-- Continuous maps push forward relational `p`-limits. -/
theorem HasPLimit.map_continuous {Y : Type*} [TopologicalSpace Y] {p : Ultrafilter D}
    {x : D → X} {y : X} {f : X → Y} (hf : Continuous f) (hx : HasPLimit p x y) :
    HasPLimit p (fun s ↦ f (x s)) (f y) :=
  hasPLimit_iff_tendsto.mpr ((hf.tendsto y).comp (hasPLimit_iff_tendsto.mp hx))

end HasPLimit

/-! ### 2. Uniqueness under `T2Space`, Indiscrete Non-Uniqueness, and Compact Existence -/

section UniquenessAndExistence

variable {D X : Type*} [TopologicalSpace X]

/-- In a Hausdorff space (`T2Space X`), relational `p`-limits are unique. -/
theorem HasPLimit.unique [T2Space X] {p : Ultrafilter D} {x : D → X} {y₁ y₂ : X}
    (h₁ : HasPLimit p x y₁) (h₂ : HasPLimit p x y₂) : y₁ = y₂ :=
  tendsto_nhds_unique (hasPLimit_iff_tendsto.mp h₁) (hasPLimit_iff_tendsto.mp h₂)

/-- Sharpness of Hausdorff uniqueness: on a nontrivial carrier (`Fin 2`) with the indiscrete
topology `⊤`, a family can admit two distinct `p`-limits simultaneously. -/
theorem exists_nonunique_hasPLimit_indiscrete :
    ∃ (D X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (p : Ultrafilter D)
      (x : D → X) (y₁ y₂ : X), y₁ ≠ y₂ ∧ HasPLimit p x y₁ ∧ HasPLimit p x y₂ := by
  let t : TopologicalSpace (Fin 2) := ⊤
  refine ⟨ℕ, Fin 2, t, inferInstance, Filter.hyperfilter ℕ, fun n : ℕ ↦ Fin.ofNat 2 n, 0, 1,
    by decide, ?_, ?_⟩
  · intro U hU
    rw [nhds_top, Filter.mem_top] at hU
    subst hU
    exact Filter.univ_mem
  · intro U hU
    rw [nhds_top, Filter.mem_top] at hU
    subst hU
    exact Filter.univ_mem

/-- In a compact space (`CompactSpace X`), every family `x : D → X` admits at least one `p`-limit
along any ultrafilter `p : Ultrafilter D`. -/
theorem exists_hasPLimit [CompactSpace X] (p : Ultrafilter D) (x : D → X) :
    ∃ y : X, HasPLimit p x y := by
  obtain ⟨y, -, hy⟩ :=
    isCompact_univ.ultrafilter_le_nhds (p.map x) (Filter.le_principal_iff.mpr Filter.univ_mem)
  exact ⟨y, hasPLimit_iff_tendsto.mpr hy⟩

end UniquenessAndExistence

/-! ### 3. Chosen Ultralimit Operator `pLim` -/

section PLim

variable {D X : Type*} [TopologicalSpace X]

/-- Chosen $p$-limit `pLim p x` of a family `x : D → X` into a compact space `X`. -/
@[expose] noncomputable def pLim [CompactSpace X] (p : Ultrafilter D) (x : D → X) : X :=
  (exists_hasPLimit p x).choose

/-- Definitional unfolding of `PaperLib.Ultrafilter.pLim`. -/
theorem pLim_def [CompactSpace X] (p : Ultrafilter D) (x : D → X) :
    pLim p x = (exists_hasPLimit p x).choose := rfl

/-- The chosen limit `pLim p x` is a relational `p`-limit of `x`. -/
theorem hasPLimit_pLim [CompactSpace X] (p : Ultrafilter D) (x : D → X) :
    HasPLimit p x (pLim p x) :=
  (exists_hasPLimit p x).choose_spec

/-- A family `x : D → X` into a compact space converges along `(p : Filter D)` to `pLim p x`. -/
theorem tendsto_pLim [CompactSpace X] (p : Ultrafilter D) (x : D → X) :
    Filter.Tendsto x (p : Filter D) (nhds (pLim p x)) :=
  hasPLimit_iff_tendsto.mp (hasPLimit_pLim p x)

/-- In a compact Hausdorff space, any relational `p`-limit `y` of `x` equals `pLim p x`. -/
theorem HasPLimit.pLim_eq [CompactSpace X] [T2Space X] {p : Ultrafilter D} {x : D → X} {y : X}
    (h : HasPLimit p x y) : pLim p x = y :=
  (hasPLimit_pLim p x).unique h

/-- In a compact Hausdorff space, `pLim p x = y` if and only if `HasPLimit p x y`. -/
@[simp, grind =_]
theorem pLim_eq_iff [CompactSpace X] [T2Space X] {p : Ultrafilter D} {x : D → X} {y : X} :
    pLim p x = y ↔ HasPLimit p x y :=
  ⟨fun h ↦ h ▸ hasPLimit_pLim p x, HasPLimit.pLim_eq⟩

/-- In a compact Hausdorff space, `pLim p x` coincides with Mathlib's Stone–Čech extension
`Ultrafilter.extend x p`. -/
theorem pLim_eq_extend [CompactSpace X] [T2Space X] (p : Ultrafilter D) (x : D → X) :
    pLim p x = Ultrafilter.extend x p :=
  (ultrafilter_extend_eq_iff.mpr (tendsto_pLim p x)).symm

/-- For any family `x : D → X` into a compact Hausdorff space, `p ↦ pLim p x` is continuous on
`Ultrafilter D`. -/
@[continuity, fun_prop]
theorem continuous_pLim [CompactSpace X] [T2Space X] (x : D → X) :
    Continuous (fun p : Ultrafilter D ↦ pLim p x) := by
  have hfun : (fun p : Ultrafilter D ↦ pLim p x) = Ultrafilter.extend x :=
    funext fun p ↦ pLim_eq_extend p x
  rw [hfun]
  exact continuous_ultrafilter_extend x

/-- Evaluation of `pLim` at a principal ultrafilter `pure d`. -/
@[simp]
theorem pLim_pure [CompactSpace X] [T2Space X] (d : D) (x : D → X) :
    pLim (pure d : Ultrafilter D) x = x d :=
  (hasPLimit_pure d x).pLim_eq

/-- Evaluation of `pLim` on a constant family. -/
@[simp]
theorem pLim_const [CompactSpace X] [T2Space X] (p : Ultrafilter D) (y : X) :
    pLim p (fun _ ↦ y) = y :=
  (hasPLimit_const p y).pLim_eq

/-- If two families into a compact Hausdorff space agree on a member set of `p`, their `pLim`
values coincide. -/
theorem pLim_congr [CompactSpace X] [T2Space X] {p : Ultrafilter D} {x₁ x₂ : D → X}
    (h : {s : D | x₁ s = x₂ s} ∈ p) : pLim p x₁ = pLim p x₂ :=
  ((hasPLimit_pLim p x₁).congr h).pLim_eq.symm

end PLim

end Ultrafilter

section PLimSpecializations

/-- Continuous maps from a compact space `X` into a compact Hausdorff space `Y` commute with
`PaperLib.Ultrafilter.pLim`. -/
theorem Continuous.map_pLim {D X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (p : Ultrafilter D) (x : D → X) :
    f (Ultrafilter.pLim p x) = Ultrafilter.pLim p (fun s ↦ f (x s)) :=
  ((Ultrafilter.hasPLimit_pLim p x).map_continuous hf).pLim_eq.symm

end PLimSpecializations

namespace Ultrafilter

section PLimSpecializations

/-- Taking the `pLim` of the principal embedding `pure : D → Ultrafilter D` along `p` recovers
`p`. -/
@[simp]
theorem pLim_pure_ultrafilter {D : Type*} (p : Ultrafilter D) :
    pLim p (pure : D → Ultrafilter D) = p :=
  (hasPLimit_iff_tendsto.mpr (Ultrafilter.tendsto_pure_self p)).pLim_eq

end PLimSpecializations

/-! ### 4. Subtype Restriction `PaperLib.Ultrafilter.restrict` -/

section Restrict

/-- Restriction (pullback) of an ultrafilter `p : Ultrafilter D` to a subtype `A : Set D` with
`hA : A ∈ p`. -/
@[expose] def restrict {D : Type*} (p : Ultrafilter D) {A : Set D} (hA : A ∈ p) : Ultrafilter A :=
  Ultrafilter.comap p Subtype.val_injective (by rwa [Subtype.range_coe])

/-- Definitional unfolding of `PaperLib.Ultrafilter.restrict`. -/
theorem restrict_def {D : Type*} (p : Ultrafilter D) {A : Set D} (hA : A ∈ p) :
    restrict p hA = Ultrafilter.comap p Subtype.val_injective (by rwa [Subtype.range_coe]) := rfl

/-- Membership characterization for `PaperLib.Ultrafilter.restrict`. -/
@[simp, grind =]
theorem mem_restrict_iff {D : Type*} {p : Ultrafilter D} {A : Set D} (hA : A ∈ p) {B : Set A} :
    B ∈ restrict p hA ↔ Subtype.val '' B ∈ p :=
  Ultrafilter.mem_comap p Subtype.val_injective _

/-- Preimage membership characterization for `PaperLib.Ultrafilter.restrict`. -/
theorem preimage_mem_restrict_iff {D : Type*} {p : Ultrafilter D} {A : Set D} (hA : A ∈ p)
    {C : Set D} : Subtype.val ⁻¹' C ∈ restrict p hA ↔ C ∈ p := by
  rw [mem_restrict_iff hA, Subtype.image_preimage_coe]
  exact ⟨fun hCA ↦ Filter.mem_of_superset hCA Set.inter_subset_right,
    fun hC ↦ Filter.inter_mem hA hC⟩

/-- Pushing `restrict p hA` forward along `Subtype.val` recovers `p`. -/
@[simp]
theorem map_val_restrict {D : Type*} (p : Ultrafilter D) {A : Set D} (hA : A ∈ p) :
    (restrict p hA).map Subtype.val = p :=
  Ultrafilter.ext fun _ ↦ preimage_mem_restrict_iff hA

/-- Relational `p`-limits are preserved under restricting the index set to any `A ∈ p`. -/
theorem hasPLimit_restrict_iff {D X : Type*} [TopologicalSpace X] {p : Ultrafilter D} {A : Set D}
    (hA : A ∈ p) {x : D → X} {y : X} :
    HasPLimit (restrict p hA) (fun t : A ↦ x t.val) y ↔ HasPLimit p x y := by
  rw [hasPLimit_iff, hasPLimit_iff]
  exact forall₂_congr fun U _ ↦ preimage_mem_restrict_iff hA (C := {s : D | x s ∈ U})

/-- Congruence transfer for relational `p`-limits along subtype restriction `restrict p hA`. -/
theorem hasPLimit_restrict_congr {D X : Type*} [TopologicalSpace X] {p : Ultrafilter D}
    {A : Set D} (hA : A ∈ p) {f : A → X} {x : D → X} {y : X} (hfx : ∀ t : A, f t = x t.val) :
    HasPLimit (restrict p hA) f y ↔ HasPLimit p x y := by
  have hfun : f = fun t : A ↦ x t.val := funext hfx
  rw [hfun]
  exact hasPLimit_restrict_iff hA

/-- In a compact Hausdorff space, `pLim` is invariant under restricting to any `A ∈ p`. -/
@[simp]
theorem pLim_restrict {D X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : Ultrafilter D) {A : Set D} (hA : A ∈ p) (x : D → X) :
    pLim (restrict p hA) (fun t : A ↦ x t.val) = pLim p x :=
  ((hasPLimit_restrict_iff hA).mpr (hasPLimit_pLim p x)).pLim_eq

end Restrict

/-! ### 5. Iterated Ultralimits on Multiplicative Carriers -/

section IteratedMul

open scoped PaperLib.BetaSemigroup

/-- If `HasPLimit q (fun t ↦ x (s * t)) (y s)` holds `p`-almost everywhere and `HasPLimit p y z`,
then `HasPLimit (p * q) x z` (for any multiplicative carrier `S` and arbitrary topological space
`X`). -/
theorem hasPLimit_mul_of_iterated {S X : Type*} [Mul S] [TopologicalSpace X]
    {p q : Ultrafilter S} {x y : S → X} {z : X}
    (hy : ∀ᶠ s in (p : Filter S), HasPLimit q (fun t ↦ x (s * t)) (y s))
    (hz : HasPLimit p y z) : HasPLimit (p * q) x z := by
  intro U hU
  obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.mp hU
  have hyV : {s : S | y s ∈ V} ∈ p := hz V (hVopen.mem_nhds hzV)
  rw [Ultrafilter.mem_mul_iff]
  refine Filter.mem_of_superset (Filter.inter_mem hyV hy) fun s ⟨hsV, hsq⟩ ↦ ?_
  exact Filter.mem_of_superset (hsq V (hVopen.mem_nhds hsV)) fun t htV ↦ hVU htV

/-- Iterated `p`-limit theorem for everywhere-convergent inner translates: if
`∀ s : S, HasPLimit q (fun t ↦ x (s * t)) (y s)` and `HasPLimit p y z`, then
`HasPLimit (p * q) x z`. -/
theorem hasPLimit_mul_of_forall {S X : Type*} [Mul S] [TopologicalSpace X]
    {p q : Ultrafilter S} {x y : S → X} {z : X}
    (hy : ∀ s : S, HasPLimit q (fun t ↦ x (s * t)) (y s))
    (hz : HasPLimit p y z) : HasPLimit (p * q) x z :=
  hasPLimit_mul_of_iterated (Filter.Eventually.of_forall hy) hz

/-- In a Hausdorff space, any `(p * q)`-limit coincides with an iterated `p`-limit of
`q`-limits. -/
theorem hasPLimit_mul_eq_of_iterated {S X : Type*} [Mul S] [TopologicalSpace X] [T2Space X]
    {p q : Ultrafilter S} {x y : S → X} {w z : X} (hw : HasPLimit (p * q) x w)
    (hy : ∀ s : S, HasPLimit q (fun t ↦ x (s * t)) (y s)) (hz : HasPLimit p y z) : w = z :=
  hw.unique (hasPLimit_mul_of_forall hy hz)

/-- **Fubini/iterated ultralimit formula** in compact Hausdorff spaces:
`pLim (p * q) x = pLim p (fun s ↦ pLim q (fun t ↦ x (s * t)))`. -/
theorem pLim_mul {S X : Type*} [Mul S] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p q : Ultrafilter S) (x : S → X) :
    pLim (p * q) x = pLim p (fun s ↦ pLim q (fun t ↦ x (s * t))) :=
  (hasPLimit_mul_of_forall (fun s ↦ hasPLimit_pLim q (fun t ↦ x (s * t)))
    (hasPLimit_pLim p (fun s ↦ pLim q (fun t ↦ x (s * t))))).pLim_eq

end IteratedMul

/-! ### 6. `[Nontrivial]` Concrete Witnesses -/

section Witnesses

open scoped PaperLib.BetaSemigroup

/-- Evaluating `pLim_mul` on the modular reduction map `m ↦ ((m.toAdd : ℕ) : ZMod k)` from
`Multiplicative ℕ+` into discrete `ZMod k` (`k ≠ 0`) yields an additive homomorphism
`pLim (p * q) f = pLim p f + pLim q f`. -/
theorem pLim_zmod_mul_pnat (k : ℕ) [NeZero k] [TopologicalSpace (ZMod k)]
    [DiscreteTopology (ZMod k)] (p q : Ultrafilter (Multiplicative ℕ+)) :
    pLim (p * q) (fun m : Multiplicative ℕ+ ↦ ((m.toAdd : ℕ) : ZMod k)) =
      pLim p (fun m : Multiplicative ℕ+ ↦ ((m.toAdd : ℕ) : ZMod k)) +
        pLim q (fun m : Multiplicative ℕ+ ↦ ((m.toAdd : ℕ) : ZMod k)) := by
  let f : Multiplicative ℕ+ → ZMod k := fun m ↦ ((m.toAdd : ℕ) : ZMod k)
  have hf_mul : ∀ s t : Multiplicative ℕ+, f (s * t) = f s + f t := fun s t ↦ by
    simp only [f, toAdd_mul, PNat.add_coe, Nat.cast_add]
  rw [pLim_mul]
  have hinner : ∀ s : Multiplicative ℕ+,
      pLim q (fun t ↦ f (s * t)) = f s + pLim q f := fun s ↦ by
    have hcongr : (fun t ↦ f (s * t)) = (fun t ↦ f s + f t) := funext (hf_mul s)
    rw [hcongr]
    exact (Continuous.map_pLim
      (continuous_of_discreteTopology (f := fun z : ZMod k ↦ f s + z)) q f).symm
  have houter : (fun s ↦ pLim q (fun t ↦ f (s * t))) = fun s ↦ f s + pLim q f :=
    funext hinner
  change pLim p (fun s ↦ pLim q (fun t ↦ f (s * t))) = pLim p f + pLim q f
  rw [houter]
  exact (Continuous.map_pLim
    (continuous_of_discreteTopology (f := fun z : ZMod k ↦ z + pLim q f)) p f).symm

/-- Combined `[Nontrivial]` witnesses for `PaperLib.Ultrafilter.HasPLimit` and
`PaperLib.Ultrafilter.pLim`: non-uniqueness in an indiscrete nontrivial space (`Fin 2`), alongside
evaluation of `PaperLib.Ultrafilter.pLim_mul` on the parity homomorphism
`Multiplicative ℕ+ → ZMod 2` at a free minimal idempotent `e` and odd free translate `q`. -/
private theorem exists_nontrivial_plimit_witnesses :
    (∃ (D X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (p : Ultrafilter D)
      (x : D → X) (y₁ y₂ : X), y₁ ≠ y₂ ∧ HasPLimit p x y₁ ∧ HasPLimit p x y₂) ∧
    (∃ (_ : TopologicalSpace (ZMod 2)) (_ : CompactSpace (ZMod 2)) (_ : T2Space (ZMod 2))
      (_ : Nontrivial (ZMod 2)) (e q : Ultrafilter (Multiplicative ℕ+)),
      e ∈ filterClosure Filter.cofinite ∧
      q ∈ filterClosure Filter.cofinite ∧
      pLim (e * q) (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) =
        pLim e (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) +
          pLim q (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) ∧
      pLim e (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) = 0 ∧
      pLim q (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) = 1 ∧
      pLim (e * q) (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) = 1 ∧
      pLim (q * q) (fun m ↦ ((m.toAdd : ℕ) : ZMod 2)) = 0) := by
  let t : TopologicalSpace (ZMod 2) := ⊥
  have hd : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let par : Multiplicative ℕ+ → ZMod 2 := fun m ↦ ((m.toAdd : ℕ) : ZMod 2)
  obtain ⟨eSub, heSub⟩ := exists_mem_minimalIdempotents_filterClosure_cofinite_pnat
  let e : Ultrafilter (Multiplicative ℕ+) := eSub.val
  have he_idem : e * e = e := congrArg Subtype.val heSub.2.eq
  have he_add : pLim e par + pLim e par = pLim e par := by
    rw [← pLim_zmod_mul_pnat 2 e e, he_idem]
  have he0 : pLim e par = 0 := add_left_cancel (he_add.trans (add_zero _).symm)
  let q : Ultrafilter (Multiplicative ℕ+) :=
    (pure (Multiplicative.ofAdd (1 : ℕ+)) : Ultrafilter (Multiplicative ℕ+)) * e
  have hq_free : q ∈ filterClosure Filter.cofinite := by
    intro A hA
    rw [Filter.mem_cofinite] at hA
    change A ∈ (pure (Multiplicative.ofAdd (1 : ℕ+)) : Ultrafilter (Multiplicative ℕ+)) * e
    rw [pure_mul, Ultrafilter.mem_map]
    exact eSub.property (Filter.mem_cofinite.mpr (hA.preimage (mul_right_injective _).injOn))
  have h1 :
      pLim (pure (Multiplicative.ofAdd (1 : ℕ+)) : Ultrafilter (Multiplicative ℕ+)) par =
        (1 : ZMod 2) := by
    rw [pLim_pure]
    rfl
  have hq1 : pLim q par = 1 := by
    rw [pLim_zmod_mul_pnat 2, h1, he0, add_zero]
  refine ⟨exists_nonunique_hasPLimit_indiscrete,
    t, inferInstance, inferInstance, inferInstance, e, q, eSub.property, hq_free,
    pLim_zmod_mul_pnat 2 e q, he0, hq1, ?_, ?_⟩
  · rw [pLim_zmod_mul_pnat 2, he0, hq1, zero_add]
  · rw [pLim_zmod_mul_pnat 2, hq1]
    decide

end Witnesses

end Ultrafilter

end PaperLib

end
