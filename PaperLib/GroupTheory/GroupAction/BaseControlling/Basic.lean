module

public import PaperLib.GroupTheory.Perm.PermutationBase.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Pairing

import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Base-Controlling Homomorphisms and Character Formulae for Regular Orbits and Base Size

This module formalizes the core character-theoretic framework for permutation bases of finite
groups admitting a base-controlling homomorphism $\phi : G \to \{1, -1\}$ (`G →* ℤˣ`), together
with the orbit-difference identities on $\Omega^l$ and the unconditional regular-orbit and
base-size formulae.

## Main definitions

* `PaperLib.ClassFunction.pow`: pointwise $l$-th power of a class function.
* `PaperLib.ClassFunction.hermitianPairing`: normalized Hermitian scalar product
  $|G|^{-1} \sum_{g \in G} \varphi_1(g) \overline{\varphi_2(g)}$ on `TauCeti.ClassFunction ℂ G`.
* `PaperLib.MulAction.IsBaseControlling`: predicate that for every $l$-tuple $\mathcal{A} \in
  \Omega^l$, $\mathcal{A}$ is a base (`PaperLib.MulAction.IsRegularTuple G 𝒜`) iff
  $\phi(G_{\mathcal{A}}) = \{1\}$.
* `PaperLib.MulAction.permClassFunction`: permutation character $\chi(g) = |\mathrm{fix}_\Omega(g)|$
  as a class function.
* `PaperLib.MulAction.pmOneClassFunction`, `PaperLib.MulAction.pmOneRepresentation`: class function
  and $1$-dimensional irreducible representation attached to `ϕ : G →* ℤˣ`.
* `PaperLib.MulAction.tupleOrbitCount`: number of orbits of $G$ on `Fin l → Ω`.

## Main results

* `PaperLib.MulAction.isIrreducible_pmOneRepresentation`: irreducibility of
  `PaperLib.MulAction.pmOneRepresentation k ϕ` over any field `k`.
* `PaperLib.MulAction.hermitianPairing_eq_sub_tupleOrbitCount`: orbit-difference identity
  $\langle \phi, \chi^l \rangle = o_K(l) - o(l)$ for nontrivial $G$ (`K = ϕ.ker`).
* `PaperLib.MulAction.sub_tupleOrbitCount_eq_regularOrbitCount`: equality
  $o_K(l) - o(l) = \mathrm{regularOrbitCount}\,G\,\Omega\,l$ for nontrivial $G$.
* `PaperLib.MulAction.subsingleton_orbit_diff_counterexample`: boundary counterexample at
  $|G| = 1$ where $\phi = 1$ is base-controlling on `Fin 1`, $o_K(l) - o(l) = 0$, and both
  $\langle \phi, \chi^l \rangle$ and `PaperLib.MulAction.regularOrbitCount` equal $1$.
* `PaperLib.MulAction.hermitianPairing_eq_regularOrbitCount`,
  `PaperLib.MulAction.characterPairing_eq_regularOrbitCount`: unconditional enumeration formula
  $\langle \phi, \chi^l \rangle = \mathrm{regularOrbitCount}\,G\,\Omega\,l$ for all finite
  $G, \Omega$.
* `PaperLib.MulAction.isLeast_hermitianPairing_ne_zero_baseSize`,
  `PaperLib.MulAction.baseSize_eq_sInf_hermitianPairing_ne_zero`: character formula
  $b(G) = \min \{ l \in \mathbb{N} : \langle \phi, \chi^l \rangle \ne 0 \}$.
* `PaperLib.MulAction.isBaseControlling_of_distinct_base`: general distinct-tuple criterion for
  `PaperLib.MulAction.IsBaseControlling`.
* `PaperLib.MulAction.isBaseControlling_sign_fin_four`,
  `PaperLib.MulAction.not_isBaseControlling_trivial_fin_four`: positive and negative `[Nontrivial]`
  witnesses on `Equiv.Perm (Fin 4)`.
* `PaperLib.MulAction.perm_fin_four_not_abstract_invariant`: action-dependence of admitting a
  base-controlling homomorphism.

## References

* R. F. Bailey and P. J. Cameron, *Base size, metric dimension and other invariants of groups and
  graphs*, Bull. Lond. Math. Soc. (2011), `doi:10.1112/blms/bdq096`.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer-Verlag (1977),
  `doi:10.1007/978-1-4684-9458-7`.
* P. J. Cameron, *Permutation Groups*, Cambridge University Press (1999),
  `doi:10.1017/cbo9780511623677`.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer-Verlag (1996),
  `doi:10.1007/978-1-4612-0731-3`.
* Coen del Valle, *A character theoretic formula for base size*, arXiv:2409.15153 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ClassFunction

section ClassFunctionOps

/-- Pointwise $l$-th power of a class function over a commutative semiring. -/
def pow {k G : Type*} [CommSemiring k] [Group G] (f : TauCeti.ClassFunction k G) (l : ℕ) :
    TauCeti.ClassFunction k G where
  val g := f.val g ^ l
  property := by
    rw [TauCeti.ClassFunction.mem_iff]
    intro x y
    rw [TauCeti.ClassFunction.mem_iff.mp f.property x y]

theorem pow_def {k G : Type*} [CommSemiring k] [Group G] (f : TauCeti.ClassFunction k G) (l : ℕ) :
    (pow f l).val = fun g ↦ f.val g ^ l := by
  rfl

@[simp, grind =]
theorem pow_apply {k G : Type*} [CommSemiring k] [Group G] (f : TauCeti.ClassFunction k G)
    (l : ℕ) (g : G) :
    (pow f l).val g = f.val g ^ l := by
  rfl

theorem pow_zero_apply {k G : Type*} [CommSemiring k] [Group G] (f : TauCeti.ClassFunction k G)
    (g : G) :
    (pow f 0).val g = 1 := by
  simp

/-- Standard normalized Hermitian scalar product
$\langle \varphi_1, \varphi_2 \rangle = |G|^{-1} \sum_{g \in G} \varphi_1(g)\overline{\varphi_2(g)}$
of complex-valued class functions on a finite group `G`. -/
noncomputable def hermitianPairing {G : Type*} [Group G] [Fintype G]
    (φ₁ φ₂ : TauCeti.ClassFunction ℂ G) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, φ₁.val g * star (φ₂.val g)

theorem hermitianPairing_def {G : Type*} [Group G] [Fintype G]
    (φ₁ φ₂ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing φ₁ φ₂ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, φ₁.val g * star (φ₂.val g) := by
  rfl

@[grind =]
theorem hermitianPairing_apply {G : Type*} [Group G] [Fintype G]
    (φ₁ φ₂ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing φ₁ φ₂ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, φ₁.val g * star (φ₂.val g) := by
  rfl

end ClassFunctionOps

end ClassFunction

namespace MulAction

open TauCeti
open _root_.MulAction

section Definitions

/-- A homomorphism `ϕ : G →* ℤˣ` into `{1, -1}` is base-controlling for the action of `G` on `Ω`
if for every `l : ℕ` and every `l`-tuple `𝒜 : Fin l → Ω`, `𝒜` is a base (`IsRegularTuple G 𝒜`) if
and only if `ϕ` is trivial on the pointwise stabilizer `stabilizer G 𝒜`. -/
def IsBaseControlling (G Ω : Type*) [Group G] [MulAction G Ω] (ϕ : G →* ℤˣ) : Prop :=
  ∀ (l : ℕ) (𝒜 : Fin l → Ω), IsRegularTuple G 𝒜 ↔ ∀ g ∈ stabilizer G 𝒜, ϕ g = 1

theorem isBaseControlling_def (G Ω : Type*) [Group G] [MulAction G Ω] (ϕ : G →* ℤˣ) :
    IsBaseControlling G Ω ϕ =
      (∀ (l : ℕ) (𝒜 : Fin l → Ω), IsRegularTuple G 𝒜 ↔ ∀ g ∈ stabilizer G 𝒜, ϕ g = 1) := by
  rfl

@[grind =]
theorem isBaseControlling_iff {G Ω : Type*} [Group G] [MulAction G Ω] {ϕ : G →* ℤˣ} :
    IsBaseControlling G Ω ϕ ↔
      ∀ (l : ℕ) (𝒜 : Fin l → Ω), IsRegularTuple G 𝒜 ↔ ∀ g ∈ stabilizer G 𝒜, ϕ g = 1 := by
  rfl

/-- Equivalently, `ϕ` is base-controlling iff `𝒜` is regular precisely when `stabilizer G 𝒜 ≤ ϕ.ker`
for every tuple `𝒜`. -/
theorem isBaseControlling_iff_stabilizer_le_ker {G Ω : Type*} [Group G] [MulAction G Ω]
    {ϕ : G →* ℤˣ} :
    IsBaseControlling G Ω ϕ ↔
      ∀ (l : ℕ) (𝒜 : Fin l → Ω), IsRegularTuple G 𝒜 ↔ stabilizer G 𝒜 ≤ ϕ.ker := by
  rfl

/-- Equivalence of `IsBaseControlling` across equivariant group and carrier equivalences. -/
theorem isBaseControlling_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (ϕ : G₂ →* ℤˣ) :
    IsBaseControlling G₁ Ω₁ (ϕ.comp eG.toMonoidHom) ↔ IsBaseControlling G₂ Ω₂ ϕ := by
  simp only [isBaseControlling_iff]
  refine forall_congr' fun l ↦ ⟨fun h 𝒜 ↦ ?_, fun h 𝒜 ↦ ?_⟩
  · let 𝒜' : Fin l → Ω₁ := fun i ↦ eΩ.symm (𝒜 i)
    have hcomp : eΩ ∘ 𝒜' = 𝒜 := funext fun i ↦ eΩ.apply_symm_apply (𝒜 i)
    have hreg : IsRegularTuple G₁ 𝒜' ↔ IsRegularTuple G₂ 𝒜 := by
      simpa [hcomp] using (isRegularTuple_iff_of_equivariant eG eΩ heq 𝒜').symm
    have hstab : ∀ g : G₁, g ∈ stabilizer G₁ 𝒜' ↔ eG g ∈ stabilizer G₂ 𝒜 := by
      intro g
      simp only [mem_stabilizer_iff, funext_iff, Pi.smul_apply, 𝒜']
      refine forall_congr' fun i ↦ ?_
      rw [← eΩ.apply_eq_iff_eq, heq, eΩ.apply_symm_apply]
    rw [← hreg, h 𝒜']
    exact ⟨fun hg g₂ hg₂ ↦ by simpa using hg (eG.symm g₂) ((hstab _).mpr (by simpa using hg₂)),
      fun hg g₁ hg₁ ↦ hg (eG g₁) ((hstab g₁).mp hg₁)⟩
  · let 𝒜' : Fin l → Ω₂ := eΩ ∘ 𝒜
    have hreg : IsRegularTuple G₁ 𝒜 ↔ IsRegularTuple G₂ 𝒜' :=
      (isRegularTuple_iff_of_equivariant eG eΩ heq 𝒜).symm
    have hstab : ∀ g : G₁, g ∈ stabilizer G₁ 𝒜 ↔ eG g ∈ stabilizer G₂ 𝒜' := by
      intro g
      simp only [mem_stabilizer_iff, funext_iff, Pi.smul_apply, 𝒜', Function.comp_apply,
        ← heq, eΩ.injective.eq_iff]
    rw [hreg, h 𝒜']
    exact ⟨fun hg g₁ hg₁ ↦ hg (eG g₁) ((hstab g₁).mp hg₁),
      fun hg g₂ hg₂ ↦ by simpa using hg (eG.symm g₂) ((hstab _).mpr (by simpa using hg₂))⟩

/-- Permutation class function `χ` attached to the `k`-linear permutation representation of a
`G`-set `Ω` (evaluating to `|fix_Ω(g)|` when `Ω` is finite). -/
noncomputable def permClassFunction (k G Ω : Type*) [Field k] [Group G] [MulAction G Ω] :
    TauCeti.ClassFunction k G :=
  TauCeti.ClassFunction.ofCharacter (Representation.ofMulAction k G Ω)

theorem permClassFunction_def (k G Ω : Type*) [Field k] [Group G] [MulAction G Ω] :
    permClassFunction k G Ω =
      TauCeti.ClassFunction.ofCharacter (Representation.ofMulAction k G Ω) := by
  rfl

@[simp, grind =]
theorem permClassFunction_apply (k G Ω : Type*) [Field k] [Group G] [MulAction G Ω] [Finite Ω]
    (g : G) :
    (permClassFunction k G Ω).val g = (Nat.card {x : Ω // g • x = x} : k) := by
  rw [permClassFunction_def, TauCeti.ClassFunction.ofCharacter_apply, TauCeti.char_ofMulAction]

/-- Class function `g ↦ ((ϕ g : ℤ) : k)` associated to a sign-valued homomorphism `ϕ : G →* ℤˣ`. -/
@[expose]
def pmOneClassFunction (k : Type*) {G : Type*} [Ring k] [Group G] (ϕ : G →* ℤˣ) :
    TauCeti.ClassFunction k G where
  val g := ((ϕ g : ℤ) : k)
  property := by
    rw [TauCeti.ClassFunction.mem_iff]
    intro x y
    have hcomm : ϕ (y * x * y⁻¹) = ϕ x := by
      rw [map_mul, map_mul, map_inv]
      exact mul_inv_cancel_comm (ϕ y) (ϕ x)
    simp [hcomm]

theorem pmOneClassFunction_def (k : Type*) {G : Type*} [Ring k] [Group G] (ϕ : G →* ℤˣ) :
    (pmOneClassFunction k ϕ).val = fun g ↦ ((ϕ g : ℤ) : k) :=
  rfl

@[simp, grind =]
theorem pmOneClassFunction_apply (k : Type*) {G : Type*} [Ring k] [Group G] (ϕ : G →* ℤˣ)
    (g : G) :
    (pmOneClassFunction k ϕ).val g = ((ϕ g : ℤ) : k) :=
  rfl

/-- One-dimensional `k`-linear representation attached to `ϕ : G →* ℤˣ`, whose character is
`pmOneClassFunction k ϕ` and which is irreducible over any field `k`. -/
def pmOneRepresentation (k : Type*) {G : Type*} [Field k] [Group G] (ϕ : G →* ℤˣ) :
    Representation k G k where
  toFun g := ((Units.map (Int.castRingHom k).toMonoidHom (ϕ g) : kˣ) : k) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

@[simp]
theorem ofCharacter_pmOneRepresentation (k : Type*) {G : Type*} [Field k] [Group G]
    (ϕ : G →* ℤˣ) :
    TauCeti.ClassFunction.ofCharacter (pmOneRepresentation k ϕ) = pmOneClassFunction k ϕ := by
  ext g
  rw [TauCeti.ClassFunction.ofCharacter_apply, pmOneClassFunction_apply, Representation.character,
    pmOneRepresentation]
  simp [LinearMap.trace_id]

/-- Every homomorphism `ϕ : G →* ℤˣ` (and hence every base-controlling homomorphism) defines an
irreducible one-dimensional representation over any field `k`. -/
theorem isIrreducible_pmOneRepresentation (k : Type*) {G : Type*} [Field k] [Group G]
    (ϕ : G →* ℤˣ) :
    (pmOneRepresentation k ϕ).IsIrreducible := by
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W.toSubmodule = ⊥
  · left
    ext y
    change y ∈ W.toSubmodule ↔ _
    simp [hbot]
  · obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    right
    ext y
    change y ∈ W.toSubmodule ↔ _
    suffices hy : y ∈ W.toSubmodule by simp [hy]
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using W.toSubmodule.smul_mem (y * x⁻¹) hxW

/-- Number of `G`-orbits on `l`-tuples `Fin l → Ω`. -/
noncomputable def tupleOrbitCount (G Ω : Type*) [Group G] [MulAction G Ω] (l : ℕ) : ℕ :=
  Nat.card (orbitRel.Quotient G (Fin l → Ω))

theorem tupleOrbitCount_def (G Ω : Type*) [Group G] [MulAction G Ω] (l : ℕ) :
    tupleOrbitCount G Ω l = Nat.card (orbitRel.Quotient G (Fin l → Ω)) := by
  rfl

end Definitions

section OrbitDifferenceAndMainTheorems

/-- On `ℂ`, `hermitianPairing` of `pmOneClassFunction` against
`ClassFunction.pow (permClassFunction ...)` coincides with `characterPairing`. -/
theorem hermitianPairing_eq_characterPairing {G Ω : Type*} [Group G] [Fintype G]
    [MulAction G Ω] [Finite Ω] (ϕ : G →* ℤˣ) (l : ℕ) :
    ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) =
    TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) := by
  rw [ClassFunction.hermitianPairing_apply, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hfix : Nat.card {x : Ω // g⁻¹ • x = x} = Nat.card {x : Ω // g • x = x} := by
    refine Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simpa using congr_arg (g • ·) hx.symm
    · simpa using congr_arg (g⁻¹ • ·) hx.symm
  simp [hfix]

private lemma natCard_fixedBy_tuple {G Ω : Type*} [Group G] [MulAction G Ω]
    (l : ℕ) (g : G) :
    Nat.card (fixedBy (Fin l → Ω) g) = Nat.card {x : Ω // g • x = x} ^ l := by
  let e : fixedBy (Fin l → Ω) g ≃ (Fin l → {x : Ω // g • x = x}) :=
    { toFun := fun f i ↦ ⟨f.val i, congr_fun f.property i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, funext fun i ↦ (f i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- Burnside's Orbit-Counting Lemma specialized to `Fin l → Ω`:
`|G| * o(l) = ∑ g : G, |fix_Ω(g)| ^ l`. -/
theorem card_mul_tupleOrbitCount_eq_sum_pow {G Ω : Type*} [Group G] [Fintype G]
    [MulAction G Ω] [Finite Ω] (l : ℕ) :
    Nat.card G * tupleOrbitCount G Ω l =
      ∑ g : G, Nat.card {x : Ω // g • x = x} ^ l := by
  classical
  cases nonempty_fintype Ω
  rw [tupleOrbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, natCard_fixedBy_tuple]

/-- If `G` is nontrivial and `ϕ : G →* ℤˣ` is base-controlling on `Ω`, then `ϕ` is surjective and
`ϕ.ker` has index `2` in `G`. -/
theorem index_ker_eq_two_of_isBaseControlling {G Ω : Type*} [Group G] [Nontrivial G]
    [MulAction G Ω] {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ) :
    ϕ.ker.index = 2 := by
  have hnot_reg : ¬ IsRegularTuple G (Fin.elim0 : Fin 0 → Ω) := by
    rw [isRegularTuple_iff_forall_smul_eq]
    push Not
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact ⟨g, fun i ↦ i.elim0, hg⟩
  have hnot_all_one : ¬ ∀ g ∈ stabilizer G (Fin.elim0 : Fin 0 → Ω), ϕ g = 1 :=
    mt (hϕ 0 Fin.elim0).mpr hnot_reg
  push Not at hnot_all_one
  obtain ⟨g₀, _, hg₀_ne⟩ := hnot_all_one
  have hg₀_neg : ϕ g₀ = -1 := by
    rcases Int.units_eq_one_or (ϕ g₀) with h1 | hneg
    · exact absurd h1 hg₀_ne
    · exact hneg
  have hsurj : Function.Surjective ϕ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one ϕ⟩
    · exact ⟨g₀, hg₀_neg⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide))

/-- Orbit-difference character interpretation: for a nontrivial finite group `G` acting on a finite
set `Ω` with base-controlling homomorphism `ϕ`, `⟨ϕ, χ^l⟩ = o_K(l) - o(l)` where `K = ϕ.ker`. -/
theorem hermitianPairing_eq_sub_tupleOrbitCount {G Ω : Type*} [Group G] [Fintype G]
    [Nontrivial G] [MulAction G Ω] [Finite Ω] {ϕ : G →* ℤˣ}
    (hϕ : IsBaseControlling G Ω ϕ) (l : ℕ) :
    ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) =
    (tupleOrbitCount ↥ϕ.ker Ω l : ℂ) - (tupleOrbitCount G Ω l : ℂ) := by
  classical
  let K := ϕ.ker
  have hidx : K.index = 2 := index_ker_eq_two_of_isBaseControlling hϕ
  have hcardG : Nat.card G = 2 * Nat.card K := by
    rw [← Subgroup.index_mul_card K, hidx]
  have hburnG := card_mul_tupleOrbitCount_eq_sum_pow (G := G) (Ω := Ω) l
  have hburnK := card_mul_tupleOrbitCount_eq_sum_pow (G := ↥K) (Ω := Ω) l
  have hsumK : (∑ k : ↥K, Nat.card {x : Ω // (k : G) • x = x} ^ l : ℂ) =
      ∑ g : G with g ∈ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l := by
    let eK : ↥K ≃ ↥(Finset.univ.filter (· ∈ K)) :=
      { toFun := fun k ↦ ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩⟩
        invFun := fun k ↦ ⟨k.val, (Finset.mem_filter.mp k.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Fintype.sum_equiv eK
      (fun k : ↥K ↦ (Nat.card {y : Ω // (k : G) • y = y} : ℂ) ^ l)
      (fun x : ↥(Finset.univ.filter (· ∈ K)) ↦ (Nat.card {y : Ω // (x : G) • y = y} : ℂ) ^ l)
      (fun _ ↦ rfl)).trans ?_
    exact (Finset.sum_coe_sort (Finset.univ.filter (· ∈ K))
      (fun g ↦ (Nat.card {y : Ω // g • y = y} : ℂ) ^ l))
  have hburnK_C : (Nat.card K : ℂ) * (tupleOrbitCount ↥K Ω l : ℂ) =
      ∑ g : G with g ∈ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l := by
    rw [← hsumK]
    exact_mod_cast hburnK
  have hburnG_C : (Nat.card G : ℂ) * (tupleOrbitCount G Ω l : ℂ) =
      (∑ g : G with g ∈ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l) +
      (∑ g : G with g ∉ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l) := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact_mod_cast hburnG
  have hpair_sum : ∑ g : G, (pmOneClassFunction ℂ ϕ).val g *
      star ((ClassFunction.pow (permClassFunction ℂ G Ω) l).val g) =
      (∑ g : G with g ∈ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l) -
      (∑ g : G with g ∉ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
    have hpos : ∑ g ∈ Finset.univ.filter (· ∈ K),
        (pmOneClassFunction ℂ ϕ).val g *
          star ((ClassFunction.pow (permClassFunction ℂ G Ω) l).val g) =
        ∑ g ∈ Finset.univ.filter (· ∈ K), (Nat.card {x : Ω // g • x = x} : ℂ) ^ l := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg1 : ϕ g = 1 := (Finset.mem_filter.mp hg).2
      simp [hg1]
    have hneg : ∑ g ∈ Finset.univ.filter (· ∉ K),
        (pmOneClassFunction ℂ ϕ).val g *
          star ((ClassFunction.pow (permClassFunction ℂ G Ω) l).val g) =
        - ∑ g ∈ Finset.univ.filter (· ∉ K), (Nat.card {x : Ω // g • x = x} : ℂ) ^ l := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg_not : ϕ g ≠ 1 := (Finset.mem_filter.mp hg).2
      have hg_m1 : ϕ g = -1 := by
        rcases Int.units_eq_one_or (ϕ g) with h1 | hm1
        · exact absurd h1 hg_not
        · exact hm1
      simp [hg_m1]
    rw [hpos, hneg, sub_eq_add_neg]
  have hcardG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [ClassFunction.hermitianPairing_apply, hpair_sum]
  apply mul_left_cancel₀ hcardG_ne
  rw [← mul_assoc, mul_inv_cancel₀ hcardG_ne, one_mul, mul_sub, hburnG_C]
  have h2K : (Nat.card G : ℂ) * (tupleOrbitCount ↥K Ω l : ℂ) =
      2 * ∑ g : G with g ∈ K, (Nat.card {x : Ω // g • x = x} : ℂ) ^ l := by
    have hc : (Nat.card G : ℂ) = 2 * (Nat.card K : ℂ) := by exact_mod_cast hcardG
    rw [hc, mul_assoc, hburnK_C]
  rw [h2K]
  ring

/-- For any subgroup `H ≤ G`, the number of `G`-orbits on `Fin l → Ω` is at most the number of
`H`-orbits on `Fin l → Ω`. -/
theorem tupleOrbitCount_le_of_subgroup {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (H : Subgroup G) (l : ℕ) :
    tupleOrbitCount G Ω l ≤ tupleOrbitCount ↥H Ω l := by
  classical
  cases nonempty_fintype Ω
  let π : orbitRel.Quotient ↥H (Fin l → Ω) → orbitRel.Quotient G (Fin l → Ω) :=
    Quotient.map' id fun a b ⟨h, hh⟩ ↦ ⟨h.val, hh⟩
  have hsurj : Function.Surjective π := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h x => exact ⟨⟦x⟧, rfl⟩
  rw [tupleOrbitCount_def, tupleOrbitCount_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective π hsurj

/-- Orbit-splitting lemma: for a nontrivial finite group `G` acting on a finite set `Ω` with
base-controlling homomorphism `ϕ`, `o_K(l) - o(l)` equals `regularOrbitCount G Ω l`
(`K = ϕ.ker`). -/
theorem sub_tupleOrbitCount_eq_regularOrbitCount {G Ω : Type*} [Group G] [Finite G]
    [Nontrivial G] [MulAction G Ω] [Finite Ω] {ϕ : G →* ℤˣ}
    (hϕ : IsBaseControlling G Ω ϕ) (l : ℕ) :
    tupleOrbitCount ↥ϕ.ker Ω l - tupleOrbitCount G Ω l = regularOrbitCount G Ω l := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype Ω
  have hidx : ϕ.ker.index = 2 := index_ker_eq_two_of_isBaseControlling hϕ
  obtain ⟨g₀, hg₀_not⟩ : ∃ g₀ : G, g₀ ∉ ϕ.ker := by
    by_contra h_all
    push Not at h_all
    have htop : ϕ.ker = ⊤ := eq_top_iff.mpr fun g _ ↦ h_all g
    rw [htop, Subgroup.index_top] at hidx
    omega
  have hg₀_m1 : ϕ g₀ = -1 := by
    rcases Int.units_eq_one_or (ϕ g₀) with h | h
    · exact absurd h hg₀_not
    · exact h
  let π : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) → orbitRel.Quotient G (Fin l → Ω) :=
    Quotient.map' id fun a b ⟨k, hk⟩ ↦ ⟨k.val, hk⟩
  have hfiber_card : ∀ q : orbitRel.Quotient G (Fin l → Ω),
      Fintype.card {p : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) // π p = q} =
        if q ∈ regularOrbits G Ω l then 2 else 1 := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      let p₀ : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) := ⟦x⟧
      let p₁ : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) := ⟦g₀ • x⟧
      have hcov : ∀ p : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω),
          π p = ⟦x⟧ → p = p₀ ∨ p = p₁ := by
        intro p hp
        induction p using Quotient.inductionOn with
        | h y =>
          obtain ⟨g, rfl⟩ : ∃ g : G, g • x = y := Quotient.exact' hp
          by_cases hgK : g ∈ ϕ.ker
          · left
            exact Quotient.sound' ⟨⟨g, hgK⟩, rfl⟩
          · right
            have hg_m1 : ϕ g = -1 := by
              rcases Int.units_eq_one_or (ϕ g) with h | h
              · exact absurd h hgK
              · exact h
            have hcoset : g * g₀⁻¹ ∈ ϕ.ker := by
              change ϕ (g * g₀⁻¹) = 1
              rw [map_mul, map_inv, hg_m1, hg₀_m1]
              decide
            refine Quotient.sound' ⟨⟨g * g₀⁻¹, hcoset⟩, ?_⟩
            simp [Subgroup.smul_def, mul_smul]
      have hp₀ : π p₀ = ⟦x⟧ := rfl
      have hp₁ : π p₁ = ⟦x⟧ := Quotient.sound' ⟨g₀, rfl⟩
      have heq_iff : p₀ = p₁ ↔ ¬ IsRegularTuple G x := by
        refine ⟨fun heq hreg ↦ ?_, fun hnot_reg ↦ ?_⟩
        · obtain ⟨k, hk⟩ : ∃ k : ↥ϕ.ker, k • (g₀ • x) = x := Quotient.exact' heq
          have hstab : k.val * g₀ ∈ stabilizer G x := by
            rw [mem_stabilizer_iff, mul_smul]
            exact hk
          rw [isRegularTuple_def] at hreg
          rw [hreg, Subgroup.mem_bot] at hstab
          have hg0_eq : g₀ = k.val⁻¹ := eq_inv_of_mul_eq_one_right hstab
          exact hg₀_not (hg0_eq ▸ ϕ.ker.inv_mem k.property)
        · have hnot_le : ¬ stabilizer G x ≤ ϕ.ker :=
            mt (isBaseControlling_iff_stabilizer_le_ker.mp hϕ l x).mpr hnot_reg
          obtain ⟨h, hh_stab, hh_notK⟩ := Set.not_subset.mp hnot_le
          have hh_m1 : ϕ h = -1 := by
            rcases Int.units_eq_one_or (ϕ h) with hc | hc
            · exact absurd hc hh_notK
            · exact hc
          have hcoset : h * g₀⁻¹ ∈ ϕ.ker := by
            change ϕ (h * g₀⁻¹) = 1
            rw [map_mul, map_inv, hh_m1, hg₀_m1]
            decide
          have hrel : (⟦(⟨h * g₀⁻¹, hcoset⟩ : ↥ϕ.ker) • (g₀ • x)⟧ :
              orbitRel.Quotient ↥ϕ.ker (Fin l → Ω)) = p₁ :=
            Quotient.sound' ⟨⟨h * g₀⁻¹, hcoset⟩, rfl⟩
          have hsmul : (⟨h * g₀⁻¹, hcoset⟩ : ↥ϕ.ker) • (g₀ • x) = x := by
            simp [Subgroup.smul_def, mul_smul, mem_stabilizer_iff.mp hh_stab]
          rw [hsmul] at hrel
          exact hrel
      have hreg_iff : (⟦x⟧ : orbitRel.Quotient G (Fin l → Ω)) ∈ regularOrbits G Ω l ↔
          IsRegularTuple G x := mk_mem_regularOrbits_iff x
      by_cases hreg : IsRegularTuple G x
      · rw [ite_eq_left (hreg_iff.mpr hreg)]
        have hne : p₀ ≠ p₁ := fun h ↦ (heq_iff.mp h) hreg
        let e2 : Bool ≃ {p : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) // π p = ⟦x⟧} :=
          { toFun := fun b ↦ if b then ⟨p₁, hp₁⟩ else ⟨p₀, hp₀⟩
            invFun := fun p ↦ decide (p.val = p₁)
            left_inv := fun b ↦ by cases b <;> simp [hne]
            right_inv := fun ⟨p, hp⟩ ↦ by
              rcases hcov p hp with rfl | rfl <;> simp [hne] }
        exact (Fintype.card_congr e2.symm).trans Fintype.card_bool
      · rw [ite_eq_right (mt hreg_iff.mp hreg)]
        have heq : p₀ = p₁ := heq_iff.mpr hreg
        let _ : Unique {p : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) // π p = ⟦x⟧} :=
          { default := ⟨p₀, hp₀⟩
            uniq := fun ⟨p, hp⟩ ↦ by
              rcases hcov p hp with rfl | rfl
              · rfl
              · exact Subtype.ext heq.symm }
        exact Fintype.card_unique
  have htot : tupleOrbitCount ↥ϕ.ker Ω l =
      ∑ q : orbitRel.Quotient G (Fin l → Ω),
        Fintype.card {p : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) // π p = q} := by
    rw [tupleOrbitCount_def, Nat.card_eq_fintype_card,
      ← Fintype.card_sigma (α := fun q ↦ {p : orbitRel.Quotient ↥ϕ.ker (Fin l → Ω) // π p = q})]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm
  have hsum_split :
      (∑ q : orbitRel.Quotient G (Fin l → Ω),
        if q ∈ regularOrbits G Ω l then 2 else 1) =
      tupleOrbitCount G Ω l + regularOrbitCount G Ω l := by
    have h12 : ∀ q : orbitRel.Quotient G (Fin l → Ω),
        (if q ∈ regularOrbits G Ω l then 2 else 1) =
          1 + (if q ∈ regularOrbits G Ω l then 1 else 0) := by
      intro q
      split_ifs <;> rfl
    simp_rw [h12, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    congr 1
    · simp [tupleOrbitCount_def, Nat.card_eq_fintype_card]
    · rw [regularOrbitCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [Finset.sum_boole]
  have htot' : tupleOrbitCount ↥ϕ.ker Ω l = tupleOrbitCount G Ω l + regularOrbitCount G Ω l := by
    rw [htot]
    simpa [hfiber_card] using hsum_split
  omega

/-- Counterexample showing that `[Nontrivial G]` is essential in the orbit-difference identities:
for the trivial permutation group `G = Equiv.Perm (Fin 1)` acting faithfully on `Ω = Fin 1`, the
trivial homomorphism `1 : G →* ℤˣ` is base-controlling, yet for every `l : ℕ`,
`o_K(l) - o(l) = 0 ≠ 1 = regularOrbitCount G Ω l = ⟨ϕ, χ^l⟩`. -/
theorem subsingleton_orbit_diff_counterexample (l : ℕ) :
    let G := Equiv.Perm (Fin 1)
    let Ω := Fin 1
    let ϕ : G →* ℤˣ := 1
    IsBaseControlling G Ω ϕ ∧
      tupleOrbitCount ↥ϕ.ker Ω l - tupleOrbitCount G Ω l = 0 ∧
      regularOrbitCount G Ω l = 1 ∧
      ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
        (ClassFunction.pow (permClassFunction ℂ G Ω) l) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m 𝒜
    refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ ?_⟩
    rw [isRegularTuple_iff_forall_smul_eq]
    intro g _
    exact Subsingleton.elim g 1
  · have h1 : tupleOrbitCount (Equiv.Perm (Fin 1)) (Fin 1) l = 1 := Nat.card_unique
    have h2 : tupleOrbitCount ↥(1 : Equiv.Perm (Fin 1) →* ℤˣ).ker (Fin 1) l = 1 := Nat.card_unique
    omega
  · rw [regularOrbitCount_def]
    let _ : Unique (regularOrbits (Equiv.Perm (Fin 1)) (Fin 1) l) :=
      { default := ⟨⟦fun _ ↦ 0⟧, (mk_mem_regularOrbits_iff _).mpr <|
          (isRegularTuple_iff_forall_smul_eq _ _).mpr fun g _ ↦ Subsingleton.elim g 1⟩
        uniq := fun ⟨q, _⟩ ↦ Subtype.ext (Subsingleton.elim q _) }
    exact Nat.card_unique
  · rw [ClassFunction.hermitianPairing_apply]
    have hcard : Nat.card (Equiv.Perm (Fin 1)) = 1 := Nat.card_unique
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext g
      simp [Subsingleton.elim g 1]
    rw [hcard, huniv]
    simp

/-- Character-theoretic enumeration of regular orbits: for any finite group `G` acting on a finite
set `Ω` with permutation character `χ` and base-controlling homomorphism `ϕ`, `G` has
`⟨ϕ, χ^l⟩` regular orbits on `Ω^l` for every `l : ℕ` (including when `|G| = 1` or `Ω = ∅`). -/
theorem hermitianPairing_eq_regularOrbitCount {G Ω : Type*} [Group G] [Fintype G]
    [MulAction G Ω] [Finite Ω] {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ) (l : ℕ) :
    ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) =
    (regularOrbitCount G Ω l : ℂ) := by
  by_cases hG : Nontrivial G
  · rw [hermitianPairing_eq_sub_tupleOrbitCount hϕ l]
    have hle := tupleOrbitCount_le_of_subgroup (Ω := Ω) ϕ.ker l
    have hsub := sub_tupleOrbitCount_eq_regularOrbitCount hϕ l
    rw [← hsub, Nat.cast_sub hle]
  · rw [not_nontrivial_iff_subsingleton] at hG
    classical
    cases nonempty_fintype Ω
    have hcardG : Nat.card G = 1 := Nat.card_unique
    have hreg : regularOrbitCount G Ω l = Fintype.card Ω ^ l := by
      rw [regularOrbitCount_def]
      let e : (Fin l → Ω) ≃ regularOrbits G Ω l :=
        { toFun := fun f ↦ ⟨⟦f⟧, (mk_mem_regularOrbits_iff f).mpr <|
            (isRegularTuple_iff_forall_smul_eq G f).mpr fun g _ ↦ Subsingleton.elim g 1⟩
          invFun := fun q ↦ Quotient.out q.val
          left_inv := fun f ↦ by
            obtain ⟨g, hg⟩ := Quotient.mk_out (s := orbitRel G (Fin l → Ω)) f
            have hg1 : g = 1 := Subsingleton.elim g 1
            subst hg1
            simpa using hg.symm
          right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (Quotient.out_eq q) }
      rw [← Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
    rw [ClassFunction.hermitianPairing_apply, hcardG, hreg]
    have huniv : (Finset.univ : Finset G) = {1} := by
      ext g
      simp [Subsingleton.elim g 1]
    rw [huniv]
    simp

private lemma characterPairing_eq_algebraMap_rat (F : Type*) [Field F] [CharZero F]
    {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [Finite Ω]
    (ϕ : G →* ℤˣ) (l : ℕ) :
    TauCeti.ClassFunction.characterPairing (pmOneClassFunction F ϕ)
      (ClassFunction.pow (permClassFunction F G Ω) l) =
    algebraMap ℚ F (TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℚ ϕ)
      (ClassFunction.pow (permClassFunction ℚ G Ω) l)) := by
  have hf1 : TauCeti.ClassFunction.map (algebraMap ℚ F) (pmOneClassFunction ℚ ϕ) =
      pmOneClassFunction F ϕ := by
    apply Subtype.ext
    funext g
    rw [TauCeti.ClassFunction.map_apply, pmOneClassFunction_apply, pmOneClassFunction_apply]
    simp
  have hf2 : TauCeti.ClassFunction.map (algebraMap ℚ F)
      (ClassFunction.pow (permClassFunction ℚ G Ω) l) =
      ClassFunction.pow (permClassFunction F G Ω) l := by
    apply Subtype.ext
    funext g
    rw [TauCeti.ClassFunction.map_apply, ClassFunction.pow_apply, ClassFunction.pow_apply,
      permClassFunction_apply, permClassFunction_apply]
    simp
  rw [← TauCeti.ClassFunction.characterPairing_map (algebraMap ℚ F), hf1, hf2]

/-- Algebraic `characterPairing` form of the regular-orbit enumeration formula over any
characteristic-zero field `k`. -/
theorem characterPairing_eq_regularOrbitCount (k : Type*) [Field k] [CharZero k]
    {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [Finite Ω]
    {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ) (l : ℕ) :
    TauCeti.ClassFunction.characterPairing (pmOneClassFunction k ϕ)
      (ClassFunction.pow (permClassFunction k G Ω) l) =
    (regularOrbitCount G Ω l : k) := by
  have hC := (hermitianPairing_eq_characterPairing (Ω := Ω) ϕ l).symm.trans
    (hermitianPairing_eq_regularOrbitCount hϕ l)
  rw [characterPairing_eq_algebraMap_rat ℂ ϕ l] at hC
  have hQ : TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℚ ϕ)
      (ClassFunction.pow (permClassFunction ℚ G Ω) l) = (regularOrbitCount G Ω l : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    simpa using hC
  rw [characterPairing_eq_algebraMap_rat k ϕ l, hQ, map_natCast]

/-- Character-theoretic formula for base size (`IsLeast` form): for any finite group `G` acting
faithfully on a finite set `Ω` with base-controlling homomorphism `ϕ`, `baseSize G Ω` is the least
`l : ℕ` such that `⟨ϕ, χ^l⟩ ≠ 0`. -/
theorem isLeast_hermitianPairing_ne_zero_baseSize {G Ω : Type*} [Group G] [Fintype G]
    [MulAction G Ω] [Finite Ω] [FaithfulSMul G Ω] {ϕ : G →* ℤˣ}
    (hϕ : IsBaseControlling G Ω ϕ) :
    IsLeast {l : ℕ | ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) ≠ 0} (baseSize G Ω) := by
  have hset : {l : ℕ | ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) ≠ 0} =
      {l : ℕ | ∃ f : Fin l → Ω, IsRegularTuple G f} := by
    ext l
    simp only [Set.mem_ofPred_eq, hermitianPairing_eq_regularOrbitCount hϕ l, Nat.cast_ne_zero,
      ← Nat.pos_iff_ne_zero, regularOrbitCount_pos_iff]
  rw [hset, baseSize_def]
  obtain ⟨f_card, hf_card⟩ := exists_isRegularTuple_natCard (G := G) (Ω := Ω)
  have hne : {l : ℕ | ∃ f : Fin l → Ω, IsRegularTuple G f}.Nonempty := ⟨Nat.card Ω, f_card, hf_card⟩
  exact ⟨Nat.sInf_mem hne, fun l hl ↦ Nat.sInf_le hl⟩

/-- Infimum formulation of the character-theoretic base-size formula:
`baseSize G Ω = sInf {l : ℕ | ⟨ϕ, χ^l⟩ ≠ 0}`. -/
theorem baseSize_eq_sInf_hermitianPairing_ne_zero {G Ω : Type*} [Group G] [Fintype G]
    [MulAction G Ω] [Finite Ω] [FaithfulSMul G Ω] {ϕ : G →* ℤˣ}
    (hϕ : IsBaseControlling G Ω ϕ) :
    baseSize G Ω = sInf {l : ℕ | ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
      (ClassFunction.pow (permClassFunction ℂ G Ω) l) ≠ 0} :=
  (isLeast_hermitianPairing_ne_zero_baseSize hϕ).csInf_eq.symm

end OrbitDifferenceAndMainTheorems

section DistinctBaseAndNonInvariance

/-- General criterion for base-controlling homomorphisms: if every tuple of `t` pairwise distinct
points has trivial stabilizer in `G`, and the pointwise stabilizer of every finite subset of `Ω` of
cardinality strictly less than `t` contains an element outside `ϕ.ker`, then `ϕ` is
base-controlling. -/
theorem isBaseControlling_of_distinct_base {G Ω : Type*} [Group G] [MulAction G Ω]
    {ϕ : G →* ℤˣ} (t : ℕ)
    (hbase : ∀ f : Fin t → Ω, Function.Injective f → IsRegularTuple G f)
    (hnonker : ∀ s : Finset Ω, s.card < t → ∃ g : G, (∀ x ∈ s, g • x = x) ∧ ϕ g ≠ 1) :
    IsBaseControlling G Ω ϕ := by
  classical
  intro l 𝒜
  refine ⟨fun hreg g hg ↦ ?_, fun htriv ↦ ?_⟩
  · rw [isRegularTuple_def] at hreg
    rw [hreg, Subgroup.mem_bot] at hg
    simp [hg]
  · let s : Finset Ω := Finset.univ.image 𝒜
    by_cases hlt : s.card < t
    · obtain ⟨g, hfix, hg_ne⟩ := hnonker s hlt
      have hg_stab : g ∈ stabilizer G 𝒜 := by
        rw [mem_stabilizer_iff]
        funext i
        exact hfix (𝒜 i) (Finset.mem_image_of_mem 𝒜 (Finset.mem_univ i))
      exact absurd (htriv g hg_stab) hg_ne
    · have hle : t ≤ s.card := not_lt.mp hlt
      obtain ⟨t_sub, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
      let e : Fin t ≃ t_sub := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
      have hex : ∀ i : Fin t, ∃ j : Fin l, 𝒜 j = (e i).val := by
        intro i
        have hmem : (e i).val ∈ s := ht_sub (e i).property
        simpa [s] using hmem
      choose idx hidx using hex
      have hinj : Function.Injective (fun i ↦ 𝒜 (idx i)) := by
        intro i₁ i₂ h12
        dsimp only at h12
        rw [hidx i₁, hidx i₂] at h12
        exact e.injective (Subtype.ext h12)
      have hreg_sub : IsRegularTuple G (fun i ↦ 𝒜 (idx i)) := hbase _ hinj
      exact hreg_sub.of_range_subset (by rintro _ ⟨i, rfl⟩; exact ⟨idx i, rfl⟩)

/-- Positive `[Nontrivial]` witness: `Equiv.Perm.sign` is base-controlling for `Equiv.Perm (Fin 4)`
acting naturally on `Fin 4`. -/
theorem isBaseControlling_sign_fin_four :
    IsBaseControlling (Equiv.Perm (Fin 4)) (Fin 4) Equiv.Perm.sign := by
  refine isBaseControlling_of_distinct_base (t := 3) (hbase := ?_) (hnonker := ?_)
  · intro f hf
    rw [isRegularTuple_iff_forall_smul_eq]
    intro σ hσ
    have hcard : (Finset.univ.image f).card = 3 := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    have hcompl : (Finset.univ \ Finset.univ.image f).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hcard]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.coe_one, id_eq]
    by_cases hx : x ∈ Finset.univ.image f
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hσ i
    · have hxz : x = z :=
        Finset.mem_singleton.mp (hz ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
      subst hxz
      by_contra hne
      have hmem_img : σ x ∈ Finset.univ.image f := by
        by_contra hnot
        have hσz : σ x = x :=
          Finset.mem_singleton.mp (hz ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        exact hne hσz
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem_img
      have hfx : f i = x := σ.injective (by rw [← hi]; exact hσ i)
      exact hx (hfx ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
  · intro s hs
    have hcompl : 2 ≤ (Finset.univ \ s).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcompl
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht_card
    have ha : a ∉ s := (Finset.mem_sdiff.mp (ht_sub (by simp))).2
    have hb : b ∉ s := (Finset.mem_sdiff.mp (ht_sub (by simp))).2
    refine ⟨Equiv.swap a b, fun x hx ↦ ?_, ?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hx)) (fun h ↦ hb (h ▸ hx))
    · simp [Equiv.Perm.sign_swap hab]

/-- Negative `[Nontrivial]` non-tautology witness: the trivial homomorphism `1` is not
base-controlling for `Equiv.Perm (Fin 4)` on `Fin 4`. -/
theorem not_isBaseControlling_trivial_fin_four :
    ¬ IsBaseControlling (Equiv.Perm (Fin 4)) (Fin 4) 1 := by
  intro hbc
  have hreg : IsRegularTuple (Equiv.Perm (Fin 4)) (Fin.elim0 : Fin 0 → Fin 4) :=
    (hbc 0 Fin.elim0).mpr fun _ _ ↦ rfl
  rw [isRegularTuple_iff_forall_smul_eq] at hreg
  have h1 := hreg (Equiv.swap 0 1) (fun i ↦ i.elim0)
  exact absurd h1 (by decide)

/-- Admitting a base-controlling homomorphism depends on the permutation representation and is not
an invariant of the abstract group: `Equiv.Perm (Fin 4)` admits `Equiv.Perm.sign` on `Fin 4`, yet
has a faithful transitive coset action `Equiv.Perm (Fin 4) ⧸ H` that admits **no** base-controlling
homomorphism `ϕ : Equiv.Perm (Fin 4) →* ℤˣ`. -/
theorem perm_fin_four_not_abstract_invariant :
    IsBaseControlling (Equiv.Perm (Fin 4)) (Fin 4) Equiv.Perm.sign ∧
    ∃ H : Subgroup (Equiv.Perm (Fin 4)),
      IsPretransitive (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4) ⧸ H) ∧
      FaithfulSMul (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4) ⧸ H) ∧
      ∀ ϕ : Equiv.Perm (Fin 4) →* ℤˣ,
        ¬ IsBaseControlling (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4) ⧸ H) ϕ := by
  refine ⟨isBaseControlling_sign_fin_four, ?_⟩
  let c₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let H : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers c₃
  have hc₃_ne_one : c₃ ≠ 1 := by decide
  have hc₃_cubed : c₃ ^ 3 = 1 := by decide
  have hfix3 : ∀ h ∈ H, h (3 : Fin 4) = 3 := by
    intro h hh
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have hstep : ∀ k : ℕ, (c₃ ^ k) (3 : Fin 4) = 3 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        decide
    cases n with
    | ofNat k => exact hstep k
    | negSucc k =>
      change ((c₃ ^ (k + 1))⁻¹) (3 : Fin 4) = 3
      apply (c₃ ^ (k + 1)).injective
      simp [hstep (k + 1)]
  have htrans : IsPretransitive (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4) ⧸ H) :=
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
      ⟨b * a⁻¹, by change QuotientGroup.mk (b * a⁻¹ * a) = QuotientGroup.mk b; simp⟩⟩
  have hfaith : FaithfulSMul (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4) ⧸ H) :=
    { eq_of_smul_eq_smul := fun {g₁ g₂} h ↦ by
        let g : Equiv.Perm (Fin 4) := g₁⁻¹ * g₂
        have hconj : ∀ x : Equiv.Perm (Fin 4), x * g * x⁻¹ ∈ H := fun x ↦ by
          have hx := h (QuotientGroup.mk x⁻¹)
          change QuotientGroup.mk (g₁ * x⁻¹) = QuotientGroup.mk (g₂ * x⁻¹) at hx
          rw [QuotientGroup.eq] at hx
          simpa [g, mul_assoc] using hx
        have hg_mem : g ∈ H := by simpa using hconj 1
        have hg1 : g = 1 := by
          apply Equiv.ext
          intro i
          simp only [Equiv.Perm.coe_one, id_eq]
          by_contra hne
          have hfix_conj := hfix3 _ (hconj (Equiv.swap i 3))
          have hi3 : i ≠ 3 := fun hi3 ↦ hne (hi3 ▸ hfix3 g hg_mem)
          have hgi3 : g i ≠ 3 :=
            fun hgi3 ↦ hi3 (g.injective (hgi3.trans (hfix3 g hg_mem).symm))
          have heval : (Equiv.swap i 3 * g * (Equiv.swap i 3)⁻¹) 3 = Equiv.swap i 3 (g i) := by
            simp [Equiv.Perm.mul_apply]
          rw [heval, Equiv.swap_apply_of_ne_of_ne hne hgi3] at hfix_conj
          exact hgi3 hfix_conj
        exact inv_mul_eq_one.mp hg1 }
  refine ⟨H, htrans, hfaith, fun ϕ hbc ↦ ?_⟩
  let 𝒜 : Fin 1 → (Equiv.Perm (Fin 4) ⧸ H) := fun _ ↦ QuotientGroup.mk 1
  have hc₃_stab : c₃ ∈ stabilizer (Equiv.Perm (Fin 4)) 𝒜 := by
    rw [mem_stabilizer_iff]
    funext _
    change QuotientGroup.mk (c₃ * 1) = QuotientGroup.mk 1
    rw [QuotientGroup.eq, mul_one, mul_one]
    exact inv_mem (Subgroup.mem_zpowers c₃)
  have hnot_reg : ¬ IsRegularTuple (Equiv.Perm (Fin 4)) 𝒜 := by
    intro hreg
    rw [isRegularTuple_def] at hreg
    rw [hreg, Subgroup.mem_bot] at hc₃_stab
    exact hc₃_ne_one hc₃_stab
  have hϕ_one : ∀ g ∈ stabilizer (Equiv.Perm (Fin 4)) 𝒜, ϕ g = 1 := by
    intro g hg
    have hg1 := congr_fun (mem_stabilizer_iff.mp hg) 0
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 at hg1
    rw [QuotientGroup.eq, mul_one, mul_one, inv_mem_iff] at hg1
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg1
    have hϕc₃ : ϕ c₃ = 1 := by
      have h3 : (ϕ c₃) ^ 3 = 1 := by rw [← map_pow, hc₃_cubed, map_one]
      rcases Int.units_eq_one_or (ϕ c₃) with h1 | hm1
      · exact h1
      · have h3' : ((-1 : ℤˣ) ^ 3 : ℤˣ) = 1 := hm1 ▸ h3
        exact absurd h3' (by decide)
    simp [map_zpow, hϕc₃]
  exact hnot_reg ((hbc 1 𝒜).mpr hϕ_one)

end DistinctBaseAndNonInvariance

end MulAction

end PaperLib
