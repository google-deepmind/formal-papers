module

public import PaperLib.AlgebraicGeometry.Moduli.FieldOfModuli
public import PaperLib.GroupTheory.FixedSubgroup.Orbit
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Lang–Steinberg Subgroup Conjugation Transfer and Normalizer Cocycles

For a group `G`, an endomorphism `F : G →* G`, a subgroup `A ≤ G`, and an `F`-invariant normal
subgroup `C₀ ◁ N_G(A)` contained in `C_G(A)`, this module establishes the subgroup conjugation
correspondence and normalizer–centralizer cocycle laws:

1. **Conjugation equivariance and `F`-invariance**: conjugation formulas for `Subgroup.normalizer`,
   `Subgroup.centralizer`, and `Subgroup.map F`; `F`-invariance of `N_G(A)` and `C_G(A)` whenever
   `A.map F = A`; and the transitive conjugation `G`-set `Subgroup.ConjOrbit A` with stabilizer
   `N_G(A)`.
2. **Normalizer–centralizer `1`-cocycle**: for `A ≤ TauCeti.fixedSubgroup F`, the right-Lang map
   `n ↦ n⁻¹ * F n` maps `N_G(A)` into `C_G(A)` with cocycle law
   `ϕ(n₁ * n₂) = (n₂⁻¹ * ϕ(n₁) * n₂) * ϕ(n₂)`, while `n ↦ F n * n⁻¹` defines a canonical
   `MulDistribMulAction.NonabelianOneCocycle ↥(normalizer (A : Set G)) ↥(centralizer (A : Set G))`
   under the left conjugation action of `N_G(A)` on `C_G(A)`, and `F` induces the identity on
   `N_G(A) ⧸ C_G(A)`.
3. **Existence of `F`-stable and `G^F`-contained conjugates**: existence of an `F`-stable
   `G`-conjugate whenever `A.map F` is `G`-conjugate to `A` and `MonoidHom.commutatorMap F` is
   surjective; criterion for a `G`-conjugate to lie inside `fixedSubgroup F` via `N_G(B)`-conjugacy
   and via surjectivity of `Subgroup.normalizerMonoidHom` (or finite `Nat.card` equality with
   `MulAut ↥A`).
4. **`G^F`-conjugacy class correspondence**: canonical bijection between `G^F`-conjugacy classes of
   subgroups of `G^F` that are `G`-conjugate to `A`, and the `F`-twisted conjugacy classes in
   `N_G(A) ⧸ C₀` represented by elements of `C_G(A) ⧸ C₀`.

## Main declarations

- `Subgroup.mem_map_conj_iff`, `Subgroup.map_conj_eq_self_iff`, `Subgroup.map_end_map_conj`,
  `Subgroup.normalizer_map_conj`, `Subgroup.centralizer_map_conj`,
  `Subgroup.map_eq_self_of_le_fixedSubgroup`, `Subgroup.mem_normalizer_map_of_map_eq`,
  `Subgroup.mem_centralizer_map_of_map_eq`
- `Subgroup.ConjOrbit`, `Subgroup.ConjOrbit.self`, `Subgroup.ConjOrbit.stabilizer_self`,
  `Subgroup.FixedConjOrbit`
- `Subgroup.instMulDistribMulActionNormalizerCentralizer`,
  `Subgroup.inv_mul_map_mem_centralizer_of_le_fixedSubgroup`,
  `Subgroup.map_mul_inv_mem_centralizer_of_le_fixedSubgroup`,
  `Subgroup.inv_mul_map_cocycle_rule`, `Subgroup.normalizerCentralizerCocycle`,
  `Subgroup.descendEnd_normalizer_quotient_centralizer_eq_id`
- `Subgroup.exists_conj_map_eq_self_of_isConj_map`, `Subgroup.map_conj_le_fixedSubgroup_iff`,
  `Subgroup.exists_conj_le_fixedSubgroup_iff`,
  `Subgroup.exists_conj_le_fixedSubgroup_iff_of_surjective_normalizerMonoidHom`,
  `Subgroup.exists_conj_le_fixedSubgroup_iff_of_natCard_quotient_eq_natCard_mulAut`,
  `Subgroup.fixedConjOrbitQuotientEquivCentralizerTwistedClasses`
- `Subgroup.normalizerCentralizerCocycle_perm_fin_three_witness`,
  `Subgroup.not_exists_conj_le_fixedSubgroup_zmod_three_witness`

## References

* Jianbei An, Heiko Dietrich, Alastair J. Litterick, *Elementary abelian subgroups: from
  algebraic groups to finite groups*, arXiv:2303.02364 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Subgroup

open TauCeti

section ConjugationAndInvariance

variable {G : Type*} [Group G]

/-- Membership in the inner-conjugate subgroup `A.map (MulAut.conj g).toMonoidHom` is equivalent
to `g⁻¹ * x * g ∈ A`. -/
@[grind =]
theorem mem_map_conj_iff (A : Subgroup G) (g x : G) :
    x ∈ A.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ A := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using ha
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- Inner conjugation by `g : G` fixes a subgroup `A ≤ G` if and only if
`g ∈ Subgroup.normalizer (A : Set G)`. -/
theorem map_conj_eq_self_iff (A : Subgroup G) (g : G) :
    A.map (MulAut.conj g).toMonoidHom = A ↔ g ∈ normalizer (A : Set G) := by
  simp only [Subgroup.ext_iff, mem_map_conj_iff, mem_normalizer_iff'', Iff.comm]

/-- Inner conjugation by `1 : G` fixes every subgroup `A ≤ G`. -/
@[grind =]
theorem map_conj_one (A : Subgroup G) :
    A.map (MulAut.conj (1 : G)).toMonoidHom = A := by
  ext x
  simp

/-- Composing inner conjugations on a subgroup multiplies conjugating elements on the left. -/
theorem map_conj_comp (A : Subgroup G) (g₁ g₂ : G) :
    (A.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom =
      A.map (MulAut.conj (g₁ * g₂)).toMonoidHom := by
  ext x
  simp [mul_assoc]

/-- Pushing forward an inner-conjugate subgroup along an endomorphism `F : G →* G` intertwines
conjugation by `g` with conjugation by `F g`. -/
theorem map_end_map_conj (F : G →* G) (A : Subgroup G) (g : G) :
    (A.map (MulAut.conj g).toMonoidHom).map F =
      (A.map F).map (MulAut.conj (F g)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨F a, ⟨a, ha, rfl⟩, by simp [map_mul, map_inv]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨g * a * g⁻¹, ⟨a, ha, rfl⟩, by simp [map_mul, map_inv]⟩

/-- Inner conjugation by `g` maps `normalizer (A : Set G)` onto the normalizer of
`A.map (MulAut.conj g).toMonoidHom`. -/
theorem normalizer_map_conj (A : Subgroup G) (g : G) :
    normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (normalizer (A : Set G)).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_map_conj_iff, mem_normalizer_iff'', mem_normalizer_iff'']
  constructor
  · intro hx a
    have h := hx (g * a * g⁻¹)
    rw [mem_map_conj_iff, mem_map_conj_iff] at h
    simpa [mul_assoc] using h
  · intro hx b
    have h := hx (g⁻¹ * b * g)
    rw [mem_map_conj_iff, mem_map_conj_iff]
    simpa [mul_assoc] using h

/-- Inner conjugation by `g` maps `centralizer (A : Set G)` onto the centralizer of
`A.map (MulAut.conj g).toMonoidHom`. -/
theorem centralizer_map_conj (A : Subgroup G) (g : G) :
    centralizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (centralizer (A : Set G)).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_map_conj_iff, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro hx a ha
    have hmem : g * a * g⁻¹ ∈ A.map (MulAut.conj g).toMonoidHom :=
      (mem_map_conj_iff A g _).mpr (by simpa [mul_assoc] using ha)
    have h := hx (g * a * g⁻¹) hmem
    have h1 := congrArg (fun z ↦ g⁻¹ * z * g) h
    simpa [mul_assoc] using h1
  · intro hx b hb
    have hmem : g⁻¹ * b * g ∈ A := (mem_map_conj_iff A g b).mp hb
    have h := hx (g⁻¹ * b * g) hmem
    have h1 := congrArg (fun z ↦ g * z * g⁻¹) h
    simpa [mul_assoc] using h1

/-- Any subgroup contained in `TauCeti.fixedSubgroup F` is mapped onto itself by `F`. -/
theorem map_eq_self_of_le_fixedSubgroup {F : G →* G} {A : Subgroup G} (hA : A ≤ fixedSubgroup F) :
    A.map F = A := by
  ext x
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ (mem_fixedSubgroup.mp (hA ha)).symm ▸ ha,
    fun hx ↦ ⟨x, hx, mem_fixedSubgroup.mp (hA hx)⟩⟩

/-- If `A.map F = A`, then `Subgroup.normalizer (A : Set G)` is `F`-invariant. -/
theorem mem_normalizer_map_of_map_eq {F : G →* G} {A : Subgroup G} (hA : A.map F = A) {n : G}
    (hn : n ∈ normalizer (A : Set G)) :
    F n ∈ normalizer (A : Set G) := by
  rw [mem_normalizer_iff] at hn ⊢
  intro y
  constructor
  · intro hy
    have hy' : y ∈ A.map F := hA.symm ▸ hy
    rcases Subgroup.mem_map.mp hy' with ⟨a, ha, rfl⟩
    have hna : n * a * n⁻¹ ∈ A := (hn a).mp ha
    have hF : F (n * a * n⁻¹) ∈ A.map F := Subgroup.mem_map_of_mem F hna
    rw [hA, map_mul, map_mul, map_inv] at hF
    exact hF
  · intro hy
    have hy' : F n * y * (F n)⁻¹ ∈ A.map F := hA.symm ▸ hy
    rcases Subgroup.mem_map.mp hy' with ⟨b, hb, hFb⟩
    have hnb : n⁻¹ * b * n ∈ A := (mem_normalizer_iff''.mp hn b).mp hb
    have hF : F (n⁻¹ * b * n) ∈ A.map F := Subgroup.mem_map_of_mem F hnb
    rw [hA, map_mul, map_mul, map_inv, hFb] at hF
    simpa [mul_assoc] using hF

/-- If `A.map F = A`, then `Subgroup.centralizer (A : Set G)` is `F`-invariant. -/
theorem mem_centralizer_map_of_map_eq {F : G →* G} {A : Subgroup G} (hA : A.map F = A) {c : G}
    (hc : c ∈ centralizer (A : Set G)) :
    F c ∈ centralizer (A : Set G) := by
  rw [mem_centralizer_iff] at hc ⊢
  intro y hy
  have hy' : y ∈ A.map F := hA.symm ▸ hy
  rcases Subgroup.mem_map.mp hy' with ⟨a, ha, rfl⟩
  rw [← map_mul, ← map_mul, hc a ha]

/-- The `G`-conjugacy orbit of a subgroup `A ≤ G`, consisting of all inner conjugates
`A.map (MulAut.conj g).toMonoidHom`. -/
abbrev ConjOrbit (A : Subgroup G) : Type _ :=
  { B : Subgroup G // ∃ g : G, B = A.map (MulAut.conj g).toMonoidHom }

namespace ConjOrbit

/-- The basepoint `A` inside its own conjugation orbit `Subgroup.ConjOrbit A`. -/
def self (A : Subgroup G) : ConjOrbit A :=
  ⟨A, 1, (map_conj_one A).symm⟩

/-- `Subgroup.ConjOrbit A` is inhabited by `ConjOrbit.self A`. -/
instance instInhabited (A : Subgroup G) : Inhabited (ConjOrbit A) :=
  ⟨self A⟩

/-- Left conjugation action of `G` on `Subgroup.ConjOrbit A`. -/
instance instMulAction (A : Subgroup G) : MulAction G (ConjOrbit A) where
  smul g B :=
    ⟨B.val.map (MulAut.conj g).toMonoidHom, by
      rcases B.property with ⟨h, hh⟩
      exact ⟨g * h, by rw [hh, map_conj_comp]⟩⟩
  one_smul B := Subtype.ext (map_conj_one B.val)
  mul_smul g₁ g₂ B := Subtype.ext (map_conj_comp B.val g₁ g₂).symm

/-- Underlying subgroup of `g • B` in `Subgroup.ConjOrbit A`. -/
@[simp, grind =]
theorem val_smul (A : Subgroup G) (g : G) (B : ConjOrbit A) :
    (g • B).val = B.val.map (MulAut.conj g).toMonoidHom :=
  rfl

/-- Underlying subgroup of `Subgroup.ConjOrbit.self A`. -/
@[simp, grind =]
theorem val_self (A : Subgroup G) :
    (self A).val = A :=
  rfl

/-- The conjugation action of `G` on `Subgroup.ConjOrbit A` is pretransitive. -/
instance instIsPretransitive (A : Subgroup G) : MulAction.IsPretransitive G (ConjOrbit A) where
  exists_smul_eq B₁ B₂ := by
    rcases B₁.property with ⟨g₁, h₁⟩
    rcases B₂.property with ⟨g₂, h₂⟩
    refine ⟨g₂ * g₁⁻¹, Subtype.ext ?_⟩
    rw [val_smul, h₁, h₂, map_conj_comp, mul_assoc, inv_mul_cancel, mul_one]

/-- The stabilizer of `ConjOrbit.self A` under the conjugation action of `G` is
`Subgroup.normalizer (A : Set G)`. -/
@[simp, grind =]
theorem stabilizer_self (A : Subgroup G) :
    MulAction.stabilizer G (self A) = normalizer (A : Set G) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, val_smul, val_self, map_conj_eq_self_iff]

end ConjOrbit

/-- Subgroups of `TauCeti.fixedSubgroup F` that are `G`-conjugate to `A`. -/
abbrev FixedConjOrbit (F : G →* G) (A : Subgroup G) : Type _ :=
  { B : Subgroup G // (∃ g : G, B = A.map (MulAut.conj g).toMonoidHom) ∧ B ≤ fixedSubgroup F }

namespace FixedConjOrbit

/-- Left conjugation action of `TauCeti.fixedSubgroup F` on `Subgroup.FixedConjOrbit F A`. -/
instance instMulAction (F : G →* G) (A : Subgroup G) :
    MulAction ↥(fixedSubgroup F) (FixedConjOrbit F A) where
  smul x B :=
    ⟨B.val.map (MulAut.conj (x : G)).toMonoidHom,
      ⟨by
        rcases B.property.1 with ⟨h, hh⟩
        exact ⟨(x : G) * h, by rw [hh, map_conj_comp]⟩,
      fun y hy ↦ by
        rcases Subgroup.mem_map.mp hy with ⟨b, hb, rfl⟩
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact (fixedSubgroup F).mul_mem ((fixedSubgroup F).mul_mem x.property (B.property.2 hb))
          ((fixedSubgroup F).inv_mem x.property)⟩⟩
  one_smul B := Subtype.ext (map_conj_one B.val)
  mul_smul x₁ x₂ B := Subtype.ext (map_conj_comp B.val (x₁ : G) (x₂ : G)).symm

/-- Underlying subgroup of `x • B` in `Subgroup.FixedConjOrbit F A`. -/
@[simp, grind =]
theorem val_smul (F : G →* G) (A : Subgroup G) (x : ↥(fixedSubgroup F))
    (B : FixedConjOrbit F A) :
    (x • B).val = B.val.map (MulAut.conj (x : G)).toMonoidHom :=
  rfl

end FixedConjOrbit

end ConjugationAndInvariance

section NormalizerCocycle

variable {G : Type*} [Group G]

/-- Left conjugation action of `Subgroup.normalizer (A : Set G)` on
`Subgroup.centralizer (A : Set G)`. -/
instance instMulDistribMulActionNormalizerCentralizer (A : Subgroup G) :
    MulDistribMulAction ↥(normalizer (A : Set G)) ↥(centralizer (A : Set G)) where
  smul n c :=
    ⟨(n : G) * (c : G) * (n : G)⁻¹, by
      have hmem : (⟨(c : G), centralizer_le_normalizer (A : Set G) c.property⟩ :
          ↥(normalizer (A : Set G))) ∈ (centralizer (A : Set G)).subgroupOf
          (normalizer (A : Set G)) := c.property
      exact (normal_subgroupOf_centralizer_normalizer (A : Set G)).conj_mem _ hmem n⟩
  one_smul c := Subtype.ext (by change (1 : G) * (c : G) * (1 : G)⁻¹ = (c : G); group)
  mul_smul n₁ n₂ c := Subtype.ext (by
    change ((n₁ : G) * (n₂ : G)) * (c : G) * ((n₁ : G) * (n₂ : G))⁻¹ =
      (n₁ : G) * ((n₂ : G) * (c : G) * (n₂ : G)⁻¹) * (n₁ : G)⁻¹
    group)
  smul_mul n c₁ c₂ := Subtype.ext (by
    change (n : G) * ((c₁ : G) * (c₂ : G)) * (n : G)⁻¹ =
      ((n : G) * (c₁ : G) * (n : G)⁻¹) * ((n : G) * (c₂ : G) * (n : G)⁻¹)
    group)
  smul_one n := Subtype.ext (by change (n : G) * (1 : G) * (n : G)⁻¹ = (1 : G); group)

/-- Underlying element of `n • c` under the left conjugation action of `N_G(A)` on `C_G(A)`. -/
@[simp, grind =]
theorem coe_normalizer_smul_centralizer (A : Subgroup G) (n : ↥(normalizer (A : Set G)))
    (c : ↥(centralizer (A : Set G))) :
    ((n • c : ↥(centralizer (A : Set G))) : G) = (n : G) * (c : G) * (n : G)⁻¹ :=
  rfl

/-- For `A ≤ TauCeti.fixedSubgroup F`, the right-Lang map `n ↦ n⁻¹ * F n` maps
`Subgroup.normalizer (A : Set G)` into `Subgroup.centralizer (A : Set G)`. -/
theorem inv_mul_map_mem_centralizer_of_le_fixedSubgroup {F : G →* G} {A : Subgroup G}
    (hA : A ≤ fixedSubgroup F) {n : G} (hn : n ∈ normalizer (A : Set G)) :
    n⁻¹ * F n ∈ centralizer (A : Set G) := by
  rw [mem_centralizer_iff]
  intro a ha
  have hna : n * a * n⁻¹ ∈ A := (mem_normalizer_iff.mp hn a).mp ha
  have hFna : F (n * a * n⁻¹) = n * a * n⁻¹ := mem_fixedSubgroup.mp (hA hna)
  rw [map_mul, map_mul, map_inv, mem_fixedSubgroup.mp (hA ha)] at hFna
  have h1 := congrArg (fun z ↦ n⁻¹ * z * F n) hFna
  simpa [mul_assoc] using h1.symm

/-- For `A ≤ TauCeti.fixedSubgroup F`, `n ↦ F n * n⁻¹` maps `Subgroup.normalizer (A : Set G)`
into `Subgroup.centralizer (A : Set G)`. -/
theorem map_mul_inv_mem_centralizer_of_le_fixedSubgroup {F : G →* G} {A : Subgroup G}
    (hA : A ≤ fixedSubgroup F) {n : G} (hn : n ∈ normalizer (A : Set G)) :
    F n * n⁻¹ ∈ centralizer (A : Set G) := by
  have h := inv_mul_map_mem_centralizer_of_le_fixedSubgroup hA hn
  have hconj := (normal_subgroupOf_centralizer_normalizer (A : Set G)).conj_mem
    ⟨n⁻¹ * F n, centralizer_le_normalizer (A : Set G) h⟩ h ⟨n, hn⟩
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using hconj

/-- Right-action cocycle law for the right-Lang map `ϕ(n) = n⁻¹ * F n`:
`ϕ(n₁ * n₂) = (n₂⁻¹ * ϕ(n₁) * n₂) * ϕ(n₂)`. -/
theorem inv_mul_map_cocycle_rule (F : G →* G) (n₁ n₂ : G) :
    (n₁ * n₂)⁻¹ * F (n₁ * n₂) = (n₂⁻¹ * (n₁⁻¹ * F n₁) * n₂) * (n₂⁻¹ * F n₂) := by
  simp [map_mul, mul_assoc]

/-- The canonical non-abelian `1`-cocycle `n ↦ F n * n⁻¹` from `Subgroup.normalizer (A : Set G)`
to `Subgroup.centralizer (A : Set G)` (under left conjugation) attached to a subgroup
`A ≤ TauCeti.fixedSubgroup F`. -/
def normalizerCentralizerCocycle (F : G →* G) (A : Subgroup G) (hA : A ≤ fixedSubgroup F) :
    MulDistribMulAction.NonabelianOneCocycle ↥(normalizer (A : Set G))
      ↥(centralizer (A : Set G)) where
  toFun n := ⟨F (n : G) * (n : G)⁻¹, map_mul_inv_mem_centralizer_of_le_fixedSubgroup hA n.property⟩
  map_mul' n₁ n₂ := Subtype.ext (by simp [map_mul, mul_assoc])

/-- Structural unfolding equation for `Subgroup.normalizerCentralizerCocycle`. -/
theorem normalizerCentralizerCocycle_def (F : G →* G) (A : Subgroup G) (hA : A ≤ fixedSubgroup F) :
    normalizerCentralizerCocycle F A hA =
      { toFun := fun n ↦
          ⟨F (n : G) * (n : G)⁻¹, map_mul_inv_mem_centralizer_of_le_fixedSubgroup hA n.property⟩
        map_mul' := fun _ _ ↦ Subtype.ext (by simp [map_mul, mul_assoc]) } :=
  rfl

/-- Evaluating `Subgroup.normalizerCentralizerCocycle F A hA` at `n` yields `F n * n⁻¹` in `G`. -/
@[simp, grind =]
theorem coe_normalizerCentralizerCocycle_apply (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F) (n : ↥(normalizer (A : Set G))) :
    (normalizerCentralizerCocycle F A hA n : G) = F (n : G) * (n : G)⁻¹ :=
  rfl

/-- When `A ≤ TauCeti.fixedSubgroup F`, the endomorphism induced by `F` on the quotient
`N_G(A) ⧸ C_G(A)` is the identity. -/
theorem descendEnd_normalizer_quotient_centralizer_eq_id (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F) :
    QuotientGroup.descendEnd
      ((centralizer (A : Set G)).subgroupOf (normalizer (A : Set G)))
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
      (fun c hc ↦ by
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_restrictEnd_apply]
        exact mem_centralizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hc) =
      MonoidHom.id _ := by
  refine MonoidHom.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H n =>
    rw [QuotientGroup.descendEnd_mk, MonoidHom.id_apply, QuotientGroup.eq]
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.coe_restrictEnd_apply]
    have hmem : (n : G)⁻¹ * F (n : G) ∈ centralizer (A : Set G) :=
      inv_mul_map_mem_centralizer_of_le_fixedSubgroup hA n.property
    simpa [mul_inv_rev] using (centralizer (A : Set G)).inv_mem hmem

end NormalizerCocycle

section TransferCorrespondence

variable {G : Type*} [Group G]

/-- **Existence of an `F`-stable conjugate**: if `A.map F` is `G`-conjugate to `A` and
`MonoidHom.commutatorMap F` is surjective, then some `G`-conjugate of `A` is mapped onto itself by
`F`. -/
theorem exists_conj_map_eq_self_of_isConj_map (F : G →* G) (A : Subgroup G)
    (hconj : ∃ k : G, A.map F = A.map (MulAut.conj k).toMonoidHom)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F)) :
    ∃ g : G, (A.map (MulAut.conj g).toMonoidHom).map F = A.map (MulAut.conj g).toMonoidHom := by
  let F_M : ConjOrbit A → ConjOrbit A := fun B ↦
    ⟨B.val.map F, by
      rcases B.property with ⟨h, hh⟩
      rcases hconj with ⟨k, hk⟩
      exact ⟨F h * k, by rw [hh, map_end_map_conj, hk, map_conj_comp]⟩⟩
  have hF_M : ∀ (g : G) (B : ConjOrbit A), F_M (g • B) = F g • F_M B := fun g B ↦
    Subtype.ext (map_end_map_conj F B.val g)
  obtain ⟨⟨B, g, hBg⟩, hfix⟩ :=
    MulAction.exists_fixed_of_surjective_commutatorMap F F_M hF_M hlang
  have hfix' : B.map F = B := congrArg Subtype.val hfix
  exact ⟨g, hBg ▸ hfix'⟩

/-- When `A ≤ TauCeti.fixedSubgroup F`, an inner conjugate `A.map (MulAut.conj g).toMonoidHom` lies
inside `TauCeti.fixedSubgroup F` if and only if `g⁻¹ * F g ∈ Subgroup.centralizer (A : Set G)`. -/
theorem map_conj_le_fixedSubgroup_iff {F : G →* G} {A : Subgroup G} (hA : A ≤ fixedSubgroup F)
    (g : G) :
    A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F ↔
      g⁻¹ * F g ∈ centralizer (A : Set G) := by
  rw [mem_centralizer_iff]
  constructor
  · intro hle a ha
    have hfix : F (g * a * g⁻¹) = g * a * g⁻¹ :=
      mem_fixedSubgroup.mp (hle ⟨a, ha, rfl⟩)
    rw [map_mul, map_mul, map_inv, mem_fixedSubgroup.mp (hA ha)] at hfix
    have h1 := congrArg (fun z ↦ g⁻¹ * z * F g) hfix
    simpa [mul_assoc] using h1.symm
  · intro hcent y hy
    rcases Subgroup.mem_map.mp hy with ⟨a, ha, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_fixedSubgroup,
      map_mul, map_mul, map_inv, mem_fixedSubgroup.mp (hA ha)]
    have hcomm := hcent a ha
    have h1 := congrArg (fun z ↦ g * z * (F g)⁻¹) hcomm
    simpa [mul_assoc] using h1.symm

/-- **Existence of a conjugate inside `G^F` (general criterion)**: assuming
`MonoidHom.commutatorMap F` is surjective, `A` has a `G`-conjugate inside `TauCeti.fixedSubgroup F`
if and only if `A.map F` is `G`-conjugate to `A` and there exists an `F`-stable `G`-conjugate `B`
of `A` on which `F` acts as conjugation by an element of `Subgroup.normalizer (B : Set G)`. -/
theorem exists_conj_le_fixedSubgroup_iff (F : G →* G) (A : Subgroup G)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F)) :
    (∃ g : G, A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F) ↔
      (∃ k : G, A.map F = A.map (MulAut.conj k).toMonoidHom) ∧
        ∃ h : G,
          (A.map (MulAut.conj h).toMonoidHom).map F = A.map (MulAut.conj h).toMonoidHom ∧
            ∃ n ∈ normalizer ((A.map (MulAut.conj h).toMonoidHom : Subgroup G) : Set G),
              ∀ b ∈ A.map (MulAut.conj h).toMonoidHom, F b = n * b * n⁻¹ := by
  constructor
  · rintro ⟨g, hg⟩
    have hBg : (A.map (MulAut.conj g).toMonoidHom).map F = A.map (MulAut.conj g).toMonoidHom :=
      map_eq_self_of_le_fixedSubgroup hg
    have hconj : ∃ k : G, A.map F = A.map (MulAut.conj k).toMonoidHom := by
      refine ⟨(F g)⁻¹ * g, ?_⟩
      rw [← map_conj_comp, ← hBg, map_end_map_conj, map_conj_comp, inv_mul_cancel, map_conj_one]
    exact ⟨hconj, g, hBg, 1, (normalizer _).one_mem,
      fun b hb ↦ by simpa using mem_fixedSubgroup.mp (hg hb)⟩
  · rintro ⟨_, h, _, n, _, hn_act⟩
    have hright : Function.Surjective (fun x : G ↦ x⁻¹ * F x) :=
      (MonoidHom.surjective_inv_mul_iff_surjective_commutatorMap F).mpr hlang
    obtain ⟨g, hg⟩ := hright n⁻¹
    refine ⟨g * h, ?_⟩
    rw [← map_conj_comp]
    intro y hy
    rcases Subgroup.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_fixedSubgroup,
      map_mul, map_mul, map_inv, hn_act b hb]
    have hFg : F g = g * n⁻¹ := eq_mul_of_inv_mul_eq hg
    rw [hFg]
    group

private theorem surjective_normalizerMonoidHom_map_conj (A : Subgroup G) (h : G)
    (hsurj : Function.Surjective A.normalizerMonoidHom) :
    Function.Surjective (A.map (MulAut.conj h).toMonoidHom).normalizerMonoidHom := by
  let B := A.map (MulAut.conj h).toMonoidHom
  let e : ↥A ≃* ↥B :=
    { toFun := fun a ↦ ⟨h * a * h⁻¹, (mem_map_conj_iff A h _).mpr (by simp [mul_assoc])⟩
      invFun := fun b ↦ ⟨h⁻¹ * b * h, (mem_map_conj_iff A h _).mp b.property⟩
      left_inv := fun a ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun b ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a₁ a₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  intro α
  let αA : MulAut ↥A := e.trans (α.trans e.symm)
  obtain ⟨n, hn⟩ := hsurj αA
  have hnB : h * (n : G) * h⁻¹ ∈ normalizer (B : Set G) := by
    rw [normalizer_map_conj, mem_map_conj_iff]
    simp [mul_assoc]
  refine ⟨⟨h * (n : G) * h⁻¹, hnB⟩, MulEquiv.ext fun b ↦ Subtype.ext ?_⟩
  have hstep := congrArg (fun x : ↥A ↦ (x : G)) (MulEquiv.congr_fun hn (e.symm b))
  have h1 : (n : G) * (h⁻¹ * (b : G) * h) * (n : G)⁻¹ = h⁻¹ * (α b : G) * h := by
    have hα : ((αA (e.symm b) : ↥A) : G) = h⁻¹ * (α b : G) * h := by
      simp only [αA, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      rfl
    exact hstep.trans hα
  have h2 := congrArg (fun z ↦ h * z * h⁻¹) h1
  change (h * (n : G) * h⁻¹) * (b : G) * (h * (n : G) * h⁻¹)⁻¹ = (α b : G)
  simpa [mul_assoc] using h2

/-- If `F` is injective, `MonoidHom.commutatorMap F` is surjective, and
`Subgroup.normalizerMonoidHom : N_G(A) →* MulAut ↥A` is surjective, then `A` has a `G`-conjugate in
`TauCeti.fixedSubgroup F` if and only if `A.map F` is `G`-conjugate to `A`. -/
theorem exists_conj_le_fixedSubgroup_iff_of_surjective_normalizerMonoidHom (F : G →* G)
    (A : Subgroup G) (hinj : Function.Injective F)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    (hsurj : Function.Surjective A.normalizerMonoidHom) :
    (∃ g : G, A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F) ↔
      ∃ k : G, A.map F = A.map (MulAut.conj k).toMonoidHom := by
  rw [exists_conj_le_fixedSubgroup_iff F A hlang]
  refine ⟨fun h ↦ h.1, fun hconj ↦ ⟨hconj, ?_⟩⟩
  obtain ⟨h, hBh⟩ := exists_conj_map_eq_self_of_isConj_map F A hconj hlang
  set B := A.map (MulAut.conj h).toMonoidHom
  have hB_inv : ∀ b ∈ B, F b ∈ B := fun b hb ↦ by
    rw [← hBh]
    exact Subgroup.mem_map_of_mem F hb
  let fB : B →* B := B.restrictEnd F hB_inv
  have hfB_bij : Function.Bijective fB := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hinj ?_), fun y ↦ ?_⟩
    · have hval := congrArg Subtype.val hxy
      simpa [fB, Subgroup.coe_restrictEnd_apply] using hval
    · have hy : (y : G) ∈ B.map F := hBh.symm ▸ y.property
      rcases Subgroup.mem_map.mp hy with ⟨x, hx, hFx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (by simpa [fB, Subgroup.coe_restrictEnd_apply] using hFx)⟩
  obtain ⟨n, hn⟩ := surjective_normalizerMonoidHom_map_conj A h hsurj
    (MulEquiv.ofBijective fB hfB_bij)
  refine ⟨h, hBh, (n : G), n.property, fun b hb ↦ ?_⟩
  have hstep := congrArg Subtype.val (MulEquiv.congr_fun hn ⟨b, hb⟩)
  change F b = (n : G) * b * (n : G)⁻¹
  have hlhs : ((B.normalizerMonoidHom n ⟨b, hb⟩ : ↥B) : G) = (n : G) * b * (n : G)⁻¹ := rfl
  have hrhs : ((MulEquiv.ofBijective fB hfB_bij ⟨b, hb⟩ : ↥B) : G) = F b :=
    Subgroup.coe_restrictEnd_apply B F hB_inv ⟨b, hb⟩
  exact hrhs.symm.trans (hstep.symm.trans hlhs)

/-- For a finite subgroup `A ≤ G`, if `MonoidHom.commutatorMap F` is surjective and
`Nat.card (↥(normalizer (A : Set G)) ⧸ (centralizer (A : Set G)).subgroupOf _)` equals
`Nat.card (MulAut ↥A)`, then `A` has a `G`-conjugate inside `TauCeti.fixedSubgroup F` if and only
if `A.map F` is `G`-conjugate to `A`. -/
theorem exists_conj_le_fixedSubgroup_iff_of_natCard_quotient_eq_natCard_mulAut
    (F : G →* G) (A : Subgroup G) [Finite A]
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    (hcard : Nat.card (↥(normalizer (A : Set G)) ⧸
      (centralizer (A : Set G)).subgroupOf (normalizer (A : Set G))) = Nat.card (MulAut ↥A)) :
    (∃ g : G, A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F) ↔
      ∃ k : G, A.map F = A.map (MulAut.conj k).toMonoidHom := by
  have hfinAut : Finite (MulAut ↥A) :=
    Finite.of_injective (fun e : MulAut ↥A ↦ (e : ↥A → ↥A)) DFunLike.coe_injective
  have hsurj : Function.Surjective A.normalizerMonoidHom := by
    let φ := QuotientGroup.kerLift A.normalizerMonoidHom
    have hφ_inj : Function.Injective φ := QuotientGroup.kerLift_injective A.normalizerMonoidHom
    let eKer := QuotientGroup.quotientMulEquivOfEq A.normalizerMonoidHom_ker
    let ψ := φ ∘ eKer.symm
    have hψ_inj : Function.Injective ψ := hφ_inj.comp eKer.symm.injective
    have hfinQ : Finite (↥(normalizer (A : Set G)) ⧸
        (centralizer (A : Set G)).subgroupOf (normalizer (A : Set G))) :=
      Finite.of_injective ψ hψ_inj
    classical
    let _ := Fintype.ofFinite (MulAut ↥A)
    let _ := Fintype.ofFinite (↥(normalizer (A : Set G)) ⧸
      (centralizer (A : Set G)).subgroupOf (normalizer (A : Set G)))
    have hcard' : Fintype.card (↥(normalizer (A : Set G)) ⧸
        (centralizer (A : Set G)).subgroupOf (normalizer (A : Set G))) =
        Fintype.card (MulAut ↥A) := by
      simpa only [Nat.card_eq_fintype_card] using hcard
    have hψ_bij : Function.Bijective ψ :=
      (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard'⟩
    intro α
    obtain ⟨q, hq⟩ := hψ_bij.2 α
    obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (eKer.symm q)
    refine ⟨n, ?_⟩
    have : ψ q = φ (QuotientGroup.mk n) := by simp [ψ, hn]
    simpa [φ] using this.symm.trans hq
  rw [exists_conj_le_fixedSubgroup_iff F A hlang]
  refine ⟨fun h ↦ h.1, fun hconj ↦ ⟨hconj, ?_⟩⟩
  obtain ⟨h, hBh⟩ := exists_conj_map_eq_self_of_isConj_map F A hconj hlang
  set B := A.map (MulAut.conj h).toMonoidHom
  have hfinB : Finite B :=
    Finite.of_surjective (fun a : ↥A ↦ (⟨h * a * h⁻¹,
      (mem_map_conj_iff A h _).mpr (by simp [mul_assoc])⟩ : ↥B)) fun b ↦
      ⟨⟨h⁻¹ * b * h, (mem_map_conj_iff A h _).mp b.property⟩, Subtype.ext (by simp [mul_assoc])⟩
  have hB_inv : ∀ b ∈ B, F b ∈ B := fun b hb ↦ by
    rw [← hBh]
    exact Subgroup.mem_map_of_mem F hb
  let fB : B →* B := B.restrictEnd F hB_inv
  have hfB_surj : Function.Surjective fB := fun y ↦ by
    have hy : (y : G) ∈ B.map F := hBh.symm ▸ y.property
    rcases Subgroup.mem_map.mp hy with ⟨x, hx, hFx⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (by simpa [fB, Subgroup.coe_restrictEnd_apply] using hFx)⟩
  have hfB_bij : Function.Bijective fB :=
    ⟨Finite.injective_iff_surjective.mpr hfB_surj, hfB_surj⟩
  obtain ⟨n, hn⟩ := surjective_normalizerMonoidHom_map_conj A h hsurj
    (MulEquiv.ofBijective fB hfB_bij)
  refine ⟨h, hBh, (n : G), n.property, fun b hb ↦ ?_⟩
  have hstep := congrArg Subtype.val (MulEquiv.congr_fun hn ⟨b, hb⟩)
  change F b = (n : G) * b * (n : G)⁻¹
  have hlhs : ((B.normalizerMonoidHom n ⟨b, hb⟩ : ↥B) : G) = (n : G) * b * (n : G)⁻¹ := rfl
  have hrhs : ((MulEquiv.ofBijective fB hfB_bij ⟨b, hb⟩ : ↥B) : G) = F b :=
    Subgroup.coe_restrictEnd_apply B F hB_inv ⟨b, hb⟩
  exact hrhs.symm.trans (hstep.symm.trans hlhs)

/-- **Lang–Steinberg bijection for `G^F`-conjugacy classes of subgroups of `G^F`**: for
`A ≤ TauCeti.fixedSubgroup F`, surjective `MonoidHom.commutatorMap F`, and an `F`-invariant normal
subgroup `C₀ ◁ N_G(A)` contained in `C_G(A)` whose inner-twisted Lang maps are surjective, the
`fixedSubgroup F`-conjugacy classes of subgroups of `fixedSubgroup F` that are `G`-conjugate to `A`
biject canonically with the `F`-twisted conjugacy classes in `N_G(A) ⧸ C₀` represented by elements
of `C_G(A) ⧸ C₀`. -/
noncomputable def fixedConjOrbitQuotientEquivCentralizerTwistedClasses (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G))
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (hlangC₀ : ∀ w : ↥(normalizer (A : Set G)), Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F w hx)))) :
    MulAction.orbitRel.Quotient ↥(fixedSubgroup F) (FixedConjOrbit F A) ≃
      { q : MonoidHom.TwistedConjClasses
          (QuotientGroup.descendEnd C₀
            ((normalizer (A : Set G)).restrictEnd F
              (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
            hC₀_F) //
        ∃ c : ↥(centralizer (A : Set G)),
          q = MonoidHom.TwistedConjClasses.mk _
            (QuotientGroup.mk
              (⟨(c : G), centralizer_le_normalizer (A : Set G) c.property⟩ :
                ↥(normalizer (A : Set G)))) } :=
  let hA_map : A.map F = A := map_eq_self_of_le_fixedSubgroup hA
  let F_M : ConjOrbit A → ConjOrbit A := fun B ↦
    ⟨B.val.map F, by
      rcases B.property with ⟨g, hg⟩
      exact ⟨F g, by rw [hg, map_end_map_conj, hA_map]⟩⟩
  have hF_M : ∀ (g : G) (B : ConjOrbit A), F_M (g • B) = F g • F_M B := fun g B ↦
    Subtype.ext (map_end_map_conj F B.val g)
  have hm₀ : F_M (ConjOrbit.self A) = ConjOrbit.self A := Subtype.ext hA_map
  let hN := fun _ hn ↦ mem_normalizer_map_of_map_eq hA_map hn
  let F_N := (normalizer (A : Set G)).restrictEnd F hN
  let F_bar := QuotientGroup.descendEnd C₀ F_N hC₀_F
  let eStab : ↥(MulAction.stabilizer G (ConjOrbit.self A)) ≃* ↥(normalizer (A : Set G)) :=
    MulEquiv.subgroupCongr (ConjOrbit.stabilizer_self A)
  have hStab_inter :
      eStab.toMonoidHom.comp
        ((MulAction.stabilizer G (ConjOrbit.self A)).restrictEnd F
          (fun _ hh ↦ MulAction.mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) =
      F_N.comp eStab.toMonoidHom := by
    ext x
    simp [F_N, eStab, Subgroup.coe_restrictEnd_apply]
  let eOrbit :
      MulAction.orbitRel.Quotient ↥(fixedSubgroup F)
        ↥(MulAction.fixedPointsSubMulAction F F_M hF_M) ≃
      MonoidHom.TwistedConjClasses F_bar :=
    (MulAction.orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).trans
      ((Equiv.ofBijective (MonoidHom.TwistedConjClasses.map eStab.toMonoidHom hStab_inter)
        ⟨fun q₁ q₂ hq ↦ by
          induction q₁ using MonoidHom.TwistedConjClasses.induction_on with
          | h x =>
            induction q₂ using MonoidHom.TwistedConjClasses.induction_on with
            | h y =>
              rw [MonoidHom.TwistedConjClasses.map_mk, MonoidHom.TwistedConjClasses.map_mk,
                MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff] at hq
              obtain ⟨u, hu⟩ := hq
              rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff]
              refine ⟨eStab.symm u, Subtype.ext ?_⟩
              have hval := congrArg Subtype.val hu
              simpa [MonoidHom.twistedConj_def, eStab, F_N, Subgroup.coe_restrictEnd_apply]
                using hval,
         fun q ↦ by
          induction q using MonoidHom.TwistedConjClasses.induction_on with
          | h x =>
            exact ⟨MonoidHom.TwistedConjClasses.mk _ (eStab.symm x), by simp⟩⟩).trans
        (QuotientGroup.twistedConjClassesEquivDescendEnd C₀ F_N hC₀_F hlangC₀))
  have hmem_iff : ∀ (q : MulAction.orbitRel.Quotient ↥(fixedSubgroup F)
        ↥(MulAction.fixedPointsSubMulAction F F_M hF_M)),
      (∃ B : FixedConjOrbit F A,
        q = Quotient.mk _ ⟨⟨B.val, B.property.1⟩, Subtype.ext
            (map_eq_self_of_le_fixedSubgroup B.property.2)⟩) ↔
      (∃ c : ↥(centralizer (A : Set G)),
        eOrbit q = MonoidHom.TwistedConjClasses.mk F_bar
          (QuotientGroup.mk ⟨(c : G), centralizer_le_normalizer (A : Set G) c.property⟩)) :=
              fun q ↦ by
    induction q using Quotient.inductionOn with
    | h m =>
      rcases m with ⟨⟨B, g, hBg⟩, hm⟩
      have hgm : g • ConjOrbit.self A = ⟨B, g, hBg⟩ := Subtype.ext hBg.symm
      have hgw : g⁻¹ * F g ∈ normalizer (A : Set G) := by
        rw [← ConjOrbit.stabilizer_self A]
        exact (MulAction.smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mp
          (by simpa [hgm] using hm)
      have heq_img : eOrbit (Quotient.mk _ ⟨⟨B, g, hBg⟩, hm⟩) =
          MonoidHom.TwistedConjClasses.mk F_bar (QuotientGroup.mk ⟨g⁻¹ * F g, hgw⟩) := by
        have hmk_eq : (⟨g • ConjOrbit.self A, by simpa [hgm] using hm⟩ :
            ↥(MulAction.fixedPointsSubMulAction F F_M hF_M)) =
            ⟨⟨B, g, hBg⟩, hm⟩ := Subtype.ext hgm
        rw [← hmk_eq]
        simp only [eOrbit, Equiv.trans_apply,
          MulAction.orbitQuotientEquivTwistedConjClasses_mk_smul]
        rfl
      rw [heq_img]
      constructor
      · rintro ⟨⟨B', hB'1, hB'2⟩, hq⟩
        have hrel := Quotient.exact hq
        rcases hrel with ⟨x, hx⟩
        have hBeq : B = B'.map (MulAut.conj (x : G)).toMonoidHom :=
          (congrArg (fun z : ↥(MulAction.fixedPointsSubMulAction F F_M hF_M) ↦ z.val.val) hx).symm
        have hle : A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F := by
          rw [← hBg, hBeq]
          intro y hy
          rcases Subgroup.mem_map.mp hy with ⟨b, hb, rfl⟩
          exact (fixedSubgroup F).mul_mem ((fixedSubgroup F).mul_mem x.property (hB'2 hb))
            ((fixedSubgroup F).inv_mem x.property)
        exact ⟨⟨g⁻¹ * F g, (map_conj_le_fixedSubgroup_iff hA g).mp hle⟩, rfl⟩
      · rintro ⟨c, hc⟩
        rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff] at hc
        obtain ⟨qu, hqu⟩ := hc
        induction qu using QuotientGroup.induction_on with
        | H u =>
          have hcoset : (QuotientGroup.mk
              (u * ⟨g⁻¹ * F g, hgw⟩ * (F_N u)⁻¹) : ↥(normalizer (A : Set G)) ⧸ C₀) =
              QuotientGroup.mk ⟨(c : G), centralizer_le_normalizer (A : Set G) c.property⟩ := by
            simpa [F_bar, MonoidHom.twistedConj_def] using hqu
          have hdiff : (⟨(c : G), centralizer_le_normalizer (A : Set G) c.property⟩ :
              ↥(normalizer (A : Set G)))⁻¹ * (u * ⟨g⁻¹ * F g, hgw⟩ * (F_N u)⁻¹) ∈ C₀ :=
            QuotientGroup.eq.mp hcoset.symm
          have hdiffC : (c : G)⁻¹ * ((u : G) * (g⁻¹ * F g) * (F (u : G))⁻¹) ∈
              centralizer (A : Set G) := by
            have h1 := hC₀_le ⟨_, hdiff, rfl⟩
            simpa [F_N, Subgroup.coe_restrictEnd_apply] using h1
          have hprodC : (u : G) * (g⁻¹ * F g) * (F (u : G))⁻¹ ∈ centralizer (A : Set G) := by
            have h1 := (centralizer (A : Set G)).mul_mem c.property hdiffC
            simpa [mul_assoc] using h1
          have huFu : (u : G) * (F (u : G))⁻¹ ∈ centralizer (A : Set G) := by
            have h1 := map_mul_inv_mem_centralizer_of_le_fixedSubgroup hA u.property
            simpa [mul_inv_rev] using (centralizer (A : Set G)).inv_mem h1
          have huwg : (u : G) * (g⁻¹ * F g) * (u : G)⁻¹ ∈ centralizer (A : Set G) := by
            have h1 := (centralizer (A : Set G)).mul_mem hprodC
              ((centralizer (A : Set G)).inv_mem huFu)
            simpa [mul_assoc] using h1
          have hgwC : g⁻¹ * F g ∈ centralizer (A : Set G) := by
            have h1 := (normal_subgroupOf_centralizer_normalizer (A : Set G)).conj_mem
              ⟨(u : G) * (g⁻¹ * F g) * (u : G)⁻¹, centralizer_le_normalizer (A : Set G) huwg⟩
              huwg u⁻¹
            simpa [Subgroup.mem_subgroupOf, mul_assoc] using h1
          exact ⟨⟨B, ⟨g, hBg⟩, hBg ▸ (map_conj_le_fixedSubgroup_iff hA g).mpr hgwC⟩, rfl⟩
  let incl : MulAction.orbitRel.Quotient ↥(fixedSubgroup F) (FixedConjOrbit F A) →
      { q : MulAction.orbitRel.Quotient ↥(fixedSubgroup F)
          ↥(MulAction.fixedPointsSubMulAction F F_M hF_M) //
        ∃ B : FixedConjOrbit F A,
          q = Quotient.mk _ ⟨⟨B.val, B.property.1⟩, Subtype.ext
              (map_eq_self_of_le_fixedSubgroup B.property.2)⟩ } :=
    Quotient.lift (s := MulAction.orbitRel ↥(fixedSubgroup F) (FixedConjOrbit F A))
      (fun B ↦ ⟨Quotient.mk _ ⟨⟨B.val, B.property.1⟩, Subtype.ext
          (map_eq_self_of_le_fixedSubgroup B.property.2)⟩,
        B, rfl⟩)
      fun B₁ B₂ hrel ↦ by
        rcases hrel with ⟨x, hx⟩
        apply Subtype.ext
        have hval : (x • (⟨⟨B₂.val, B₂.property.1⟩,
            Subtype.ext (map_eq_self_of_le_fixedSubgroup B₂.property.2)⟩ :
            ↥(MulAction.fixedPointsSubMulAction F F_M hF_M))).val.val = B₁.val :=
          congrArg Subtype.val hx
        exact Quotient.sound ⟨x, Subtype.ext (Subtype.ext hval)⟩
  have hincl_bij : Function.Bijective incl := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨q, B, hB⟩ ↦ ⟨Quotient.mk _ B, Subtype.ext hB.symm⟩⟩
    induction q₁ using Quotient.inductionOn with
    | h B₁ =>
      induction q₂ using Quotient.inductionOn with
      | h B₂ =>
        have hrel := Quotient.exact (congrArg Subtype.val hq)
        rcases hrel with ⟨x, hx⟩
        exact Quotient.sound ⟨x, Subtype.ext
          (congrArg (fun z : ↥(MulAction.fixedPointsSubMulAction F F_M hF_M) ↦ z.val.val) hx)⟩
  (Equiv.ofBijective incl hincl_bij).trans
    (Equiv.subtypeEquiv eOrbit hmem_iff)

/-- Evaluating `Subgroup.fixedConjOrbitQuotientEquivCentralizerTwistedClasses` on the `G^F`-orbit
of `A.map (MulAut.conj g).toMonoidHom` yields `[QuotientGroup.mk ⟨g⁻¹ * F g, _⟩]`. -/
@[simp, grind =]
theorem coe_fixedConjOrbitQuotientEquivCentralizerTwistedClasses_mk (F : G →* G) (A : Subgroup G)
    (hA : A ≤ fixedSubgroup F)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    (C₀ : Subgroup ↥(normalizer (A : Set G))) [C₀.Normal]
    (hC₀_le : C₀.map (normalizer (A : Set G)).subtype ≤ centralizer (A : Set G))
    (hC₀_F : ∀ x ∈ C₀,
      ((normalizer (A : Set G)).restrictEnd F
        (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)) x ∈ C₀)
    (hlangC₀ : ∀ w : ↥(normalizer (A : Set G)), Function.Surjective (MonoidHom.commutatorMap
      (C₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp C₀ _ hC₀_F w hx))))
    (g : G) (hg : A.map (MulAut.conj g : G →* G) ≤ fixedSubgroup F) :
    (fixedConjOrbitQuotientEquivCentralizerTwistedClasses F A hA hlang C₀ hC₀_le hC₀_F hlangC₀
      (Quotient.mk (MulAction.orbitRel ↥(fixedSubgroup F) (FixedConjOrbit F A))
        ⟨A.map (MulAut.conj g : G →* G), ⟨g, rfl⟩, hg⟩)).val =
      MonoidHom.TwistedConjClasses.mk
        (QuotientGroup.descendEnd C₀
          ((normalizer (A : Set G)).restrictEnd F
            (fun _ hn ↦ mem_normalizer_map_of_map_eq (map_eq_self_of_le_fixedSubgroup hA) hn))
          hC₀_F)
        (QuotientGroup.mk
          (⟨g⁻¹ * F g,
            centralizer_le_normalizer (A : Set G) ((map_conj_le_fixedSubgroup_iff hA g).mp hg)⟩ :
            ↥(normalizer (A : Set G)))) := by
  let hA_map : A.map F = A := map_eq_self_of_le_fixedSubgroup hA
  let F_M : ConjOrbit A → ConjOrbit A := fun B ↦
    ⟨B.val.map F, by rcases B.property with ⟨h, hh⟩; exact ⟨F h, by rw [hh, map_end_map_conj,
        hA_map]⟩⟩
  have hF_M : ∀ (x : G) (B : ConjOrbit A), F_M (x • B) = F x • F_M B := fun x B ↦
    Subtype.ext (map_end_map_conj F B.val x)
  have hm₀ : F_M (ConjOrbit.self A) = ConjOrbit.self A := Subtype.ext hA_map
  let hN : ∀ n ∈ normalizer (A : Set G), F n ∈ normalizer (A : Set G) :=
    fun _ hn ↦ mem_normalizer_map_of_map_eq hA_map hn
  let F_N := (normalizer (A : Set G)).restrictEnd F hN
  let eStab : ↥(MulAction.stabilizer G (ConjOrbit.self A)) ≃* ↥(normalizer (A : Set G)) :=
    MulEquiv.subgroupCongr (ConjOrbit.stabilizer_self A)
  have hStab_inter :
      eStab.toMonoidHom.comp
        ((MulAction.stabilizer G (ConjOrbit.self A)).restrictEnd F
          (fun _ hh ↦ MulAction.mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) =
      F_N.comp eStab.toMonoidHom := by
    ext x
    simp [F_N, eStab, Subgroup.coe_restrictEnd_apply]
  have hgm : g • ConjOrbit.self A = ⟨A.map (MulAut.conj g).toMonoidHom, g, rfl⟩ := Subtype.ext rfl
  have hmk_eq : (⟨g • ConjOrbit.self A, by
      rw [hgm]
      exact Subtype.ext (map_eq_self_of_le_fixedSubgroup hg)⟩ :
      ↥(MulAction.fixedPointsSubMulAction F F_M hF_M)) =
      ⟨⟨A.map (MulAut.conj g).toMonoidHom, g, rfl⟩,
        Subtype.ext (map_eq_self_of_le_fixedSubgroup hg)⟩ := Subtype.ext hgm
  change (QuotientGroup.twistedConjClassesEquivDescendEnd C₀ F_N hC₀_F hlangC₀
    (MonoidHom.TwistedConjClasses.map eStab.toMonoidHom hStab_inter
      (MulAction.orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀
        (Quotient.mk _ ⟨⟨A.map (MulAut.conj g).toMonoidHom, g, rfl⟩,
          Subtype.ext (map_eq_self_of_le_fixedSubgroup hg)⟩)))) = _
  rw [← hmk_eq, MulAction.orbitQuotientEquivTwistedConjClasses_mk_smul,
    MonoidHom.TwistedConjClasses.map_mk, QuotientGroup.twistedConjClassesEquivDescendEnd_mk]
  rfl

end TransferCorrespondence

section Witnesses

private theorem zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {τ : G} (hτ2 : τ ^ 2 = 1)
    (k : ℤ) : τ ^ k = 1 ∨ τ ^ k = τ := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have h1 : τ ^ (m + m) = (τ ^ (2 : ℕ)) ^ m := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      omega
    rw [h1, hτ2, one_zpow]
  · right
    have h1 : τ ^ (2 * m + 1) = (τ ^ (2 : ℕ)) ^ m * τ := by
      rw [zpow_add, zpow_one, ← zpow_natCast, ← zpow_mul]
      rfl
    rw [h1, hτ2, one_zpow, one_mul]

/-- Positive witness for `Subgroup.normalizerCentralizerCocycle` on the nontrivial symmetric group
`Equiv.Perm (Fin 3)`: for the proper nontrivial subgroup `A = zpowers (Equiv.swap 0 1)` and
`F = (MulAut.conj (Equiv.swap 0 1)).toMonoidHom`, `A ≤ fixedSubgroup F` and the
normalizer–centralizer cocycle is well-defined and equals `1`. -/
theorem normalizerCentralizerCocycle_perm_fin_three_witness :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let F : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) := (MulAut.conj τ).toMonoidHom
    let A : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers τ
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      A ≠ ⊥ ∧
      A ≠ ⊤ ∧
      ∃ hA : A ≤ fixedSubgroup F, normalizerCentralizerCocycle F A hA = 1 := by
  intro τ F A
  have hτ_ne : τ ≠ 1 := by decide
  have hτ2 : τ ^ 2 = 1 := by decide
  have hA : A ≤ fixedSubgroup F := by
    rw [Subgroup.zpowers_le, mem_fixedSubgroup]
    decide
  refine ⟨⟨1, τ, hτ_ne.symm⟩, ?_, ?_, hA, ?_⟩
  · intro hbot
    exact hτ_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers τ))
  · intro htop
    have hmem : Equiv.swap (0 : Fin 3) 2 ∈ A := htop.symm ▸ Subgroup.mem_top _
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hpow := zpow_eq_one_or_self_of_sq_eq_one hτ2 k
    rw [hk] at hpow
    rcases hpow with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · refine DFunLike.ext _ _ fun n ↦ Subtype.ext ?_
    have hn_eq : (n : Equiv.Perm (Fin 3)) = 1 ∨ (n : Equiv.Perm (Fin 3)) = τ := by
      have hmem : (n : Equiv.Perm (Fin 3)) * τ * (n : Equiv.Perm (Fin 3))⁻¹ ∈ A :=
        (mem_normalizer_iff.mp n.property τ).mp (Subgroup.mem_zpowers τ)
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
      have hpow := zpow_eq_one_or_self_of_sq_eq_one hτ2 k
      rw [hk] at hpow
      rcases hpow with h1 | h2
      · exfalso
        have h1' : τ = 1 := by
          have := congrArg (fun z ↦ (n : Equiv.Perm (Fin 3))⁻¹ * z * (n : Equiv.Perm (Fin 3))) h1
          simpa [mul_assoc] using this
        exact hτ_ne h1'
      · have hcomm : (n : Equiv.Perm (Fin 3)) * τ = τ * (n : Equiv.Perm (Fin 3)) := by
          have := congrArg (fun z ↦ z * (n : Equiv.Perm (Fin 3))) h2
          simpa [mul_assoc] using this
        have hcheck : ∀ σ : Equiv.Perm (Fin 3), σ * τ = τ * σ → σ = 1 ∨ σ = τ := by decide
        exact hcheck n.val hcomm
    rw [coe_normalizerCentralizerCocycle_apply,
      MulDistribMulAction.NonabelianOneCocycle.one_apply, Subgroup.coe_one]
    rcases hn_eq with h1 | h2
    · rw [h1, map_one, inv_one, mul_one]
    · rw [h2]
      decide

/-- Negative witness demonstrating that `A.map F` being `G`-conjugate to `A` (even with surjective
Lang map `MonoidHom.commutatorMap F`) does not force `A` to have a `G`-conjugate in
`TauCeti.fixedSubgroup F`: on `Multiplicative (ZMod 3)` with `F = invMonoidHom`, `A = ⊤` satisfies
`A.map F = A` and `Function.Surjective (MonoidHom.commutatorMap F)`, yet no conjugate of `A` lies
in `fixedSubgroup F = ⊥`. -/
theorem not_exists_conj_le_fixedSubgroup_zmod_three_witness :
    let G := Multiplicative (ZMod 3)
    let F : G →* G := invMonoidHom
    let A : Subgroup G := ⊤
    Nontrivial G ∧
      Function.Surjective (MonoidHom.commutatorMap F) ∧
      (∃ k : G, A.map F = A.map (MulAut.conj k).toMonoidHom) ∧
      ¬ ∃ g : G, A.map (MulAut.conj g).toMonoidHom ≤ fixedSubgroup F := by
  intro G F A
  have hfpf : MonoidHom.FixedPointFree F := by
    have key : ∀ a : ZMod 3, -a = a → a = 0 := by decide
    intro g hg
    exact Multiplicative.toAdd.injective
      (key (Multiplicative.toAdd g) (congrArg Multiplicative.toAdd hg))
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    hfpf.commutatorMap_surjective, ⟨1, ?_⟩, ?_⟩
  · ext x
    rw [map_conj_one, Subgroup.mem_map]
    exact ⟨fun _ ↦ Subgroup.mem_top x, fun _ ↦ ⟨x⁻¹, Subgroup.mem_top _, inv_inv x⟩⟩
  · rintro ⟨g, hg⟩
    have hmem : Multiplicative.ofAdd (1 : ZMod 3) ∈ A.map (MulAut.conj g).toMonoidHom := by
      rw [mem_map_conj_iff]
      exact Subgroup.mem_top _
    have h1 : Multiplicative.ofAdd (1 : ZMod 3) = 1 := hfpf _ (mem_fixedSubgroup.mp (hg hmem))
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end Witnesses

end Subgroup
