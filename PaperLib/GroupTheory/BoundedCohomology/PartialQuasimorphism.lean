module

public import PaperLib.GroupTheory.BoundedCohomology.CommutatorLength
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.Perm.Fin

/-!
# Conjugation-Invariant Norms and Partial Quasimorphisms

Conjugation-invariant norms in the sense of Burago–Ivanov–Polterovich, trivial and fragmentation
norms, partial (`ν`-)quasimorphisms, semi-homogeneity, conjugation invariance of semi-homogeneous
partial quasimorphisms, commutator vanishing under conjugate-commuting hypotheses, and criteria
for non-extendability of partial and homogeneous quasimorphisms.

## Main declarations

- `Group.IsConjInvariantNorm`, `Group.trivialConjInvariantNorm`,
  `Group.isConjInvariantNorm_trivialConjInvariantNorm`.
- `Group.IsFragmentationProd`, `Group.mem_normalClosure_iff_exists_isFragmentationProd`,
  `Group.fragmentationENorm`, `Group.fragmentationNorm`,
  `Group.isConjInvariantNorm_fragmentationNorm`,
  `Group.fragmentationNorm_top_eq_trivialConjInvariantNorm`.
- `Group.IsPartialQuasimorphismWith`, `Group.IsPartialQuasimorphism`, `Group.IsSemiHomogeneous`,
  `Group.IsQuasimorphism.isPartialQuasimorphism_trivialConjInvariantNorm_of_map_one`,
  `Group.IsHomogeneousQuasimorphism.isPartialQuasimorphism_trivialConjInvariantNorm`,
  `Group.IsPartialQuasimorphism.isQuasimorphism_of_trivialConjInvariantNorm`,
  `Group.not_exists_strict_partialQuasimorphism`,
  `Group.not_isPartialQuasimorphism_const_one`.
- `Group.IsExtendablePartialQuasimorphism`,
  `Group.IsPartialQuasimorphism.map_conj_of_isSemiHomogeneous`,
  `Group.commutator_pow_eq_of_commute_conj_inv`,
  `Group.commutator_pow_eq_of_commute_conj_right_inv`,
  `Group.commutatorLength_commutator_pow_le_one_of_commute_conj_inv`,
  `Group.stableCommutatorLength_commutator_eq_zero_of_commute_conj_inv`,
  `Group.IsPartialQuasimorphism.map_commutator_eq_zero_of_commute_conj_inv`,
  `Group.IsPartialQuasimorphism.map_commutator_eq_zero_of_commute_conj_right_inv`,
  `Group.not_isExtendablePartialQuasimorphism_of_commute_conj_inv`,
  `Group.not_exists_homogeneousQuasimorphism_extend_of_commute_conj_inv`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology commutatorElement

namespace Group

/-! ### Conjugation-invariant norms -/

section ConjInvariantNorm

variable {G H : Type*} [Group G] [Group H]

/-- A real-valued function `ν : G → ℝ` is a conjugation-invariant norm in the sense of
Burago–Ivanov–Polterovich if it vanishes at `1`, is symmetric under inversion, is subadditive,
is conjugation-invariant, and is strictly positive on every non-identity element. -/
def IsConjInvariantNorm (ν : G → ℝ) : Prop :=
  ν 1 = 0 ∧ (∀ f : G, ν f = ν f⁻¹) ∧ (∀ f g : G, ν (f * g) ≤ ν f + ν g) ∧
    (∀ f g : G, ν f = ν (g * f * g⁻¹)) ∧ (∀ f : G, f ≠ 1 → 0 < ν f)

/-- Definitional unfolding of `Group.IsConjInvariantNorm`. -/
theorem isConjInvariantNorm_def (ν : G → ℝ) :
    IsConjInvariantNorm ν =
      (ν 1 = 0 ∧ (∀ f : G, ν f = ν f⁻¹) ∧ (∀ f g : G, ν (f * g) ≤ ν f + ν g) ∧
        (∀ f g : G, ν f = ν (g * f * g⁻¹)) ∧ (∀ f : G, f ≠ 1 → 0 < ν f)) :=
  rfl

/-- Characterization of `Group.IsConjInvariantNorm` by its five defining axioms. -/
@[simp, grind =]
theorem isConjInvariantNorm_iff {ν : G → ℝ} :
    IsConjInvariantNorm ν ↔
      ν 1 = 0 ∧ (∀ f : G, ν f = ν f⁻¹) ∧ (∀ f g : G, ν (f * g) ≤ ν f + ν g) ∧
        (∀ f g : G, ν f = ν (g * f * g⁻¹)) ∧ (∀ f : G, f ≠ 1 → 0 < ν f) :=
  Iff.rfl

/-- A conjugation-invariant norm vanishes at the identity element. -/
theorem IsConjInvariantNorm.map_one {ν : G → ℝ} (hν : IsConjInvariantNorm ν) : ν 1 = 0 :=
  hν.1

/-- A conjugation-invariant norm is invariant under taking inverses. -/
theorem IsConjInvariantNorm.map_inv {ν : G → ℝ} (hν : IsConjInvariantNorm ν) (f : G) :
    ν f⁻¹ = ν f :=
  (hν.2.1 f).symm

/-- Triangle inequality for a conjugation-invariant norm. -/
theorem IsConjInvariantNorm.map_mul_le {ν : G → ℝ} (hν : IsConjInvariantNorm ν) (f g : G) :
    ν (f * g) ≤ ν f + ν g :=
  hν.2.2.1 f g

/-- Conjugation invariance `ν (g * f * g⁻¹) = ν f` of a conjugation-invariant norm. -/
theorem IsConjInvariantNorm.map_conj {ν : G → ℝ} (hν : IsConjInvariantNorm ν) (g f : G) :
    ν (g * f * g⁻¹) = ν f :=
  (hν.2.2.2.1 f g).symm

/-- Positivity of a conjugation-invariant norm on non-identity elements. -/
theorem IsConjInvariantNorm.pos_of_ne_one {ν : G → ℝ} (hν : IsConjInvariantNorm ν) {f : G}
    (hf : f ≠ 1) : 0 < ν f :=
  hν.2.2.2.2 f hf

/-- Every conjugation-invariant norm is everywhere nonnegative. -/
theorem IsConjInvariantNorm.nonneg {ν : G → ℝ} (hν : IsConjInvariantNorm ν) (f : G) :
    0 ≤ ν f := by
  by_cases hf : f = 1
  · subst hf; exact hν.map_one.ge
  · exact (hν.pos_of_ne_one hf).le

/-- A conjugation-invariant norm vanishes at `f` if and only if `f = 1`. -/
theorem IsConjInvariantNorm.eq_zero_iff {ν : G → ℝ} (hν : IsConjInvariantNorm ν) {f : G} :
    ν f = 0 ↔ f = 1 := by
  refine ⟨fun h0 ↦ by_contra fun hf ↦ (hν.pos_of_ne_one hf).ne' h0, fun h1 ↦ ?_⟩
  rw [h1, hν.map_one]

/-- Natural-power submultiplicativity `ν (f ^ n) ≤ n * ν f` of a conjugation-invariant norm. -/
theorem IsConjInvariantNorm.pow_le {ν : G → ℝ} (hν : IsConjInvariantNorm ν) (f : G) (n : ℕ) :
    ν (f ^ n) ≤ (n : ℝ) * ν f := by
  induction n with
  | zero => simp [hν.map_one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact (hν.map_mul_le (f ^ n) f).trans (add_le_add ih le_rfl)

/-- Integer-power bound `ν (f ^ k) ≤ |k| * ν f` of a conjugation-invariant norm. -/
theorem IsConjInvariantNorm.zpow_le {ν : G → ℝ} (hν : IsConjInvariantNorm ν) (f : G) (k : ℤ) :
    ν (f ^ k) ≤ (|k| : ℝ) * ν f := by
  cases k with
  | ofNat n => simpa using hν.pow_le f n
  | negSucc n =>
    rw [zpow_negSucc, hν.map_inv]
    have habs : (|Int.negSucc n| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hneg, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs]
    exact hν.pow_le f (n + 1)

/-- Pulling back a conjugation-invariant norm along a group isomorphism preserves the norm
axioms. -/
theorem IsConjInvariantNorm.comp_mulEquiv {ν : G → ℝ} (hν : IsConjInvariantNorm ν)
    (e : H ≃* G) : IsConjInvariantNorm (ν ∘ e) := by
  refine ⟨by simp [hν.map_one], fun f ↦ ?_, fun f g ↦ ?_, fun f g ↦ ?_, fun f hf ↦ ?_⟩
  · simp [Function.comp_apply, hν.map_inv]
  · simpa [Function.comp_apply, map_mul] using hν.map_mul_le (e f) (e g)
  · simpa [Function.comp_apply, map_mul, map_inv] using (hν.map_conj (e g) (e f)).symm
  · exact hν.pos_of_ne_one (fun h ↦ hf (e.injective (h.trans (_root_.map_one e).symm)))

/-- The trivial conjugation-invariant norm `ν₀` taking value `0` at `1` and `1` elsewhere. -/
noncomputable def trivialConjInvariantNorm (g : G) : ℝ := by
  classical exact if g = 1 then 0 else 1

/-- Definitional unfolding of `Group.trivialConjInvariantNorm`. -/
theorem trivialConjInvariantNorm_def (g : G) :
    trivialConjInvariantNorm g = by classical exact if g = 1 then 0 else 1 :=
  rfl

/-- The trivial conjugation-invariant norm vanishes at `1`. -/
@[simp, grind =]
theorem trivialConjInvariantNorm_one : trivialConjInvariantNorm (1 : G) = 0 := by
  classical simp [trivialConjInvariantNorm_def]

/-- The trivial conjugation-invariant norm equals `1` on every non-identity element. -/
theorem trivialConjInvariantNorm_of_ne_one {g : G} (hg : g ≠ 1) :
    trivialConjInvariantNorm g = 1 := by
  classical simp [trivialConjInvariantNorm_def, hg]

variable (G) in
/-- The trivial norm `ν₀` is a conjugation-invariant norm on any group. -/
theorem isConjInvariantNorm_trivialConjInvariantNorm :
    IsConjInvariantNorm (trivialConjInvariantNorm (G := G)) := by
  refine ⟨trivialConjInvariantNorm_one, fun f ↦ ?_, fun f g ↦ ?_, fun f g ↦ ?_, fun f hf ↦ ?_⟩
  · by_cases hf : f = 1
    · subst hf; simp
    · rw [trivialConjInvariantNorm_of_ne_one hf,
        trivialConjInvariantNorm_of_ne_one (inv_ne_one.mpr hf)]
  · by_cases hf : f = 1
    · subst hf; simp
    · by_cases hg : g = 1
      · subst hg; simp
      · rw [trivialConjInvariantNorm_of_ne_one hf, trivialConjInvariantNorm_of_ne_one hg]
        by_cases hfg : f * g = 1
        · rw [hfg, trivialConjInvariantNorm_one]; norm_num
        · rw [trivialConjInvariantNorm_of_ne_one hfg]; norm_num
  · by_cases hf : f = 1
    · subst hf; simp
    · have hconj : g * f * g⁻¹ ≠ 1 := fun h ↦ hf (by
        have h1 : g⁻¹ * (g * f * g⁻¹) * g = g⁻¹ * 1 * g := by rw [h]
        simpa [mul_assoc] using h1)
      rw [trivialConjInvariantNorm_of_ne_one hf, trivialConjInvariantNorm_of_ne_one hconj]
  · rw [trivialConjInvariantNorm_of_ne_one hf]; exact zero_lt_one

end ConjInvariantNorm

/-! ### Fragmentation norms -/

section FragmentationNorm

variable {G : Type*} [Group G]

/-- An element `f : G` is an `H`-fragmentation product of length `k` if it is a product of `k`
conjugates `g_i * h_i * g_i⁻¹` with `g_i : G` and `h_i : H`. -/
def IsFragmentationProd (H : Subgroup G) (k : ℕ) (f : G) : Prop :=
  ∃ L : List (G × H), L.length = k ∧ (L.map fun p ↦ p.1 * (p.2 : G) * p.1⁻¹).prod = f

/-- Definitional unfolding of `Group.IsFragmentationProd`. -/
theorem isFragmentationProd_def (H : Subgroup G) (k : ℕ) (f : G) :
    IsFragmentationProd H k f =
      ∃ L : List (G × H), L.length = k ∧ (L.map fun p ↦ p.1 * (p.2 : G) * p.1⁻¹).prod = f :=
  rfl

/-- Characterization of `Group.IsFragmentationProd` by a length-`k` list of conjugate factors. -/
@[grind =]
theorem isFragmentationProd_iff {H : Subgroup G} {k : ℕ} {f : G} :
    IsFragmentationProd H k f ↔
      ∃ L : List (G × H), L.length = k ∧ (L.map fun p ↦ p.1 * (p.2 : G) * p.1⁻¹).prod = f :=
  Iff.rfl

/-- An element is an `H`-fragmentation product of length `0` if and only if it equals `1`. -/
@[simp, grind =]
theorem isFragmentationProd_zero_iff {H : Subgroup G} {f : G} :
    IsFragmentationProd H 0 f ↔ f = 1 := by
  refine ⟨?_, fun hf ↦ ⟨[], rfl, hf.symm⟩⟩
  rintro ⟨L, hL, rfl⟩
  rw [List.length_eq_zero_iff.mp hL]
  rfl

/-- Product of an `H`-fragmentation of length `k` and one of length `m` has length `k + m`. -/
theorem IsFragmentationProd.mul {H : Subgroup G} {k m : ℕ} {f₁ f₂ : G}
    (h₁ : IsFragmentationProd H k f₁) (h₂ : IsFragmentationProd H m f₂) :
    IsFragmentationProd H (k + m) (f₁ * f₂) := by
  obtain ⟨L₁, hL₁, rfl⟩ := h₁
  obtain ⟨L₂, hL₂, rfl⟩ := h₂
  exact ⟨L₁ ++ L₂, by simp [hL₁, hL₂], by simp⟩

/-- Inversion preserves `H`-fragmentation length. -/
theorem IsFragmentationProd.inv {H : Subgroup G} {k : ℕ} {f : G}
    (hf : IsFragmentationProd H k f) : IsFragmentationProd H k f⁻¹ := by
  obtain ⟨L, hL, rfl⟩ := hf
  refine ⟨L.reverse.map fun p ↦ (p.1, p.2⁻¹), by simp [hL], ?_⟩
  clear hL
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, Subgroup.coe_inv, ih]
    group

/-- Conjugation preserves `H`-fragmentation length. -/
theorem IsFragmentationProd.conj {H : Subgroup G} {k : ℕ} {f : G}
    (hf : IsFragmentationProd H k f) (g : G) : IsFragmentationProd H k (g * f * g⁻¹) := by
  obtain ⟨L, hL, rfl⟩ := hf
  refine ⟨L.map fun p ↦ (g * p.1, p.2), by simp [hL], ?_⟩
  clear hL
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

private lemma list_conj_prod_mem_normalClosure {H : Subgroup G} (L : List (G × H)) :
    (L.map fun p ↦ p.1 * (p.2 : G) * p.1⁻¹).prod ∈ Subgroup.normalClosure (H : Set G) := by
  induction L with
  | nil => exact one_mem _
  | cons p L ih =>
    refine mul_mem ?_ ih
    exact (Subgroup.normalClosure_normal (s := (H : Set G))).conj_mem _
      (Subgroup.subset_normalClosure p.2.property) p.1

/-- An element `f : G` lies in `Subgroup.normalClosure (H : Set G)` if and only if it is an
`H`-fragmentation product of some finite length `k : ℕ`. -/
theorem mem_normalClosure_iff_exists_isFragmentationProd {H : Subgroup G} {f : G} :
    f ∈ Subgroup.normalClosure (H : Set G) ↔ ∃ k : ℕ, IsFragmentationProd H k f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, L, _, hL⟩ ↦ hL ▸ list_conj_prod_mem_normalClosure L⟩
  rw [Subgroup.normalClosure] at hf
  induction hf using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, g, hg⟩ := mem_conjugatesOfSet_iff.mp hx
    refine ⟨1, [((g : G), ⟨h, hh⟩)], rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hmul : (g : G) * h = x * (g : G) := hg.eq
    rw [hmul]; group
  | one => exact ⟨0, [], rfl, rfl⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨kx, hkx⟩ := ihx
    obtain ⟨ky, hky⟩ := ihy
    exact ⟨kx + ky, hkx.mul hky⟩
  | inv _ _ ihx =>
    obtain ⟨kx, hkx⟩ := ihx
    exact ⟨kx, hkx.inv⟩

/-- Extended fragmentation norm `ν_H(f) ∈ ℕ∞`, returning the minimal number of conjugates of
elements of `H` whose product is `f`, and `⊤` when `f ∉ Subgroup.normalClosure (H : Set G)`. -/
noncomputable def fragmentationENorm (H : Subgroup G) (f : G) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ IsFragmentationProd H k f }

/-- Definitional unfolding of `Group.fragmentationENorm`. -/
theorem fragmentationENorm_def (H : Subgroup G) (f : G) :
    fragmentationENorm H f =
      sInf { n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ IsFragmentationProd H k f } :=
  rfl

/-- Every `H`-fragmentation of length `k` bounds `fragmentationENorm H f ≤ k`. -/
theorem fragmentationENorm_le_of_isFragmentationProd {H : Subgroup G} {k : ℕ} {f : G}
    (hf : IsFragmentationProd H k f) : fragmentationENorm H f ≤ k :=
  sInf_le ⟨k, rfl, hf⟩

/-- `fragmentationENorm H f < ⊤` if and only if `f` lies in the normal closure of `H`. -/
theorem fragmentationENorm_lt_top_iff {H : Subgroup G} {f : G} :
    fragmentationENorm H f < ⊤ ↔ f ∈ Subgroup.normalClosure (H : Set G) := by
  rw [mem_normalClosure_iff_exists_isFragmentationProd]
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦
    (fragmentationENorm_le_of_isFragmentationProd hk).trans_lt (ENat.natCast_lt_top k)⟩
  by_contra hnone
  have hemp : { n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ IsFragmentationProd H k f } = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k _ hk; exact hnone ⟨k, hk⟩
  rw [fragmentationENorm_def, hemp, sInf_empty] at hlt
  exact lt_irrefl ⊤ hlt

/-- `fragmentationENorm H f = ⊤` if and only if `f` does not lie in the normal closure of `H`. -/
theorem fragmentationENorm_eq_top_iff {H : Subgroup G} {f : G} :
    fragmentationENorm H f = ⊤ ↔ f ∉ Subgroup.normalClosure (H : Set G) := by
  rw [← fragmentationENorm_lt_top_iff, lt_top_iff_ne_top, not_not]

/-- Whenever `fragmentationENorm H f < ⊤`, it is attained by a fragmentation of length
`(fragmentationENorm H f).toNat`. -/
theorem isFragmentationProd_toNat_fragmentationENorm {H : Subgroup G} {f : G}
    (hf : fragmentationENorm H f < ⊤) :
    IsFragmentationProd H (fragmentationENorm H f).toNat f := by
  classical
  have hex : ∃ k : ℕ, IsFragmentationProd H k f :=
    mem_normalClosure_iff_exists_isFragmentationProd.mp (fragmentationENorm_lt_top_iff.mp hf)
  let m : ℕ := Nat.find hex
  have hm : IsFragmentationProd H m f := Nat.find_spec hex
  have hle : fragmentationENorm H f ≤ m := fragmentationENorm_le_of_isFragmentationProd hm
  have hge : (m : ℕ∞) ≤ fragmentationENorm H f := by
    refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩
    exact_mod_cast Nat.find_min' hex hk
  have heq : fragmentationENorm H f = m := le_antisymm hle hge
  rwa [heq, ENat.toNat_natCast]

/-- The extended fragmentation norm vanishes at `1`. -/
@[simp, grind =]
theorem fragmentationENorm_one (H : Subgroup G) : fragmentationENorm H 1 = 0 :=
  le_antisymm (fragmentationENorm_le_of_isFragmentationProd (isFragmentationProd_zero_iff.mpr rfl))
    zero_le

/-- `fragmentationENorm H f = 0` if and only if `f = 1`. -/
@[simp, grind =]
theorem fragmentationENorm_eq_zero_iff {H : Subgroup G} {f : G} :
    fragmentationENorm H f = 0 ↔ f = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ fragmentationENorm_one H⟩
  have hlt : fragmentationENorm H f < ⊤ := h0 ▸ ENat.natCast_lt_top 0
  have hprod := isFragmentationProd_toNat_fragmentationENorm hlt
  rw [h0, ENat.toNat_zero, isFragmentationProd_zero_iff] at hprod
  exact hprod

/-- Inversion invariance of `fragmentationENorm`. -/
theorem fragmentationENorm_inv (H : Subgroup G) (f : G) :
    fragmentationENorm H f⁻¹ = fragmentationENorm H f := by
  have hle : ∀ x : G, fragmentationENorm H x⁻¹ ≤ fragmentationENorm H x := fun x ↦ by
    by_cases hx : fragmentationENorm H x < ⊤
    · have hprod := (isFragmentationProd_toNat_fragmentationENorm hx).inv
      exact (fragmentationENorm_le_of_isFragmentationProd hprod).trans_eq (ENat.natCast_toNat hx.ne)
    · rw [not_lt, top_le_iff] at hx; rw [hx]; exact le_top
  exact le_antisymm (hle f) (by simpa using hle f⁻¹)

/-- Subadditivity of `fragmentationENorm`. -/
theorem fragmentationENorm_mul_le (H : Subgroup G) (f g : G) :
    fragmentationENorm H (f * g) ≤ fragmentationENorm H f + fragmentationENorm H g := by
  by_cases hf : fragmentationENorm H f < ⊤
  · by_cases hg : fragmentationENorm H g < ⊤
    · have hprod := (isFragmentationProd_toNat_fragmentationENorm hf).mul
        (isFragmentationProd_toNat_fragmentationENorm hg)
      refine (fragmentationENorm_le_of_isFragmentationProd hprod).trans_eq ?_
      rw [Nat.cast_add, ENat.natCast_toNat hf.ne, ENat.natCast_toNat hg.ne]
    · rw [not_lt, top_le_iff] at hg; rw [hg, add_top]; exact le_top
  · rw [not_lt, top_le_iff] at hf; rw [hf, top_add]; exact le_top

/-- Conjugation invariance of `fragmentationENorm`. -/
theorem fragmentationENorm_conj (H : Subgroup G) (g f : G) :
    fragmentationENorm H (g * f * g⁻¹) = fragmentationENorm H f := by
  have hle : ∀ a x : G, fragmentationENorm H (a * x * a⁻¹) ≤ fragmentationENorm H x := fun a x ↦ by
    by_cases hx : fragmentationENorm H x < ⊤
    · have hprod := (isFragmentationProd_toNat_fragmentationENorm hx).conj a
      exact (fragmentationENorm_le_of_isFragmentationProd hprod).trans_eq (ENat.natCast_toNat hx.ne)
    · rw [not_lt, top_le_iff] at hx; rw [hx]; exact le_top
  refine le_antisymm (hle g f) ?_
  have hback := hle g⁻¹ (g * f * g⁻¹)
  simpa [mul_assoc] using hback

/-- Real-valued fragmentation norm `ν_H(f) = (fragmentationENorm H f).toNat` (taking value `0`
at `⊤`; faithful on `Subgroup.normalClosure (H : Set G)`). -/
noncomputable def fragmentationNorm (H : Subgroup G) (f : G) : ℝ :=
  ((fragmentationENorm H f).toNat : ℝ)

/-- Definitional unfolding of `Group.fragmentationNorm`. -/
theorem fragmentationNorm_def (H : Subgroup G) (f : G) :
    fragmentationNorm H f = ((fragmentationENorm H f).toNat : ℝ) :=
  rfl

/-- The real-valued fragmentation norm vanishes at `1`. -/
@[simp, grind =]
theorem fragmentationNorm_one (H : Subgroup G) : fragmentationNorm H 1 = 0 := by
  simp [fragmentationNorm_def]

/-- Whenever the normal closure of `H` is the whole group `G` (equivalently
`∀ f, fragmentationENorm H f < ⊤`), `fragmentationNorm H` is a conjugation-invariant norm on `G`. -/
theorem isConjInvariantNorm_fragmentationNorm {H : Subgroup G}
    (hH : Subgroup.normalClosure (H : Set G) = ⊤) :
    IsConjInvariantNorm (fragmentationNorm H) := by
  have hfin : ∀ f : G, fragmentationENorm H f < ⊤ := fun f ↦
    fragmentationENorm_lt_top_iff.mpr (hH.symm ▸ Subgroup.mem_top f)
  refine ⟨fragmentationNorm_one H, fun f ↦ ?_, fun f g ↦ ?_, fun f g ↦ ?_, fun f hf ↦ ?_⟩
  · simp [fragmentationNorm_def, fragmentationENorm_inv]
  · simp only [fragmentationNorm_def]
    have hmul := fragmentationENorm_mul_le H f g
    rw [← ENat.natCast_toNat (hfin (f * g)).ne, ← ENat.natCast_toNat (hfin f).ne,
      ← ENat.natCast_toNat (hfin g).ne, ← Nat.cast_add] at hmul
    exact_mod_cast Nat.cast_le.mp hmul
  · simp [fragmentationNorm_def, fragmentationENorm_conj]
  · simp only [fragmentationNorm_def, Nat.cast_pos]
    refine Nat.pos_of_ne_zero fun h0 ↦ hf ((fragmentationENorm_eq_zero_iff (H := H)).mp ?_)
    rw [← ENat.natCast_toNat (hfin f).ne, h0, Nat.cast_zero]

/-- Equivalent form of `isConjInvariantNorm_fragmentationNorm` assuming finiteness
`∀ f, fragmentationENorm H f < ⊤`. -/
theorem isConjInvariantNorm_fragmentationNorm_of_lt_top {H : Subgroup G}
    (hfin : ∀ f : G, fragmentationENorm H f < ⊤) :
    IsConjInvariantNorm (fragmentationNorm H) :=
  isConjInvariantNorm_fragmentationNorm
    (eq_top_iff.mpr fun f _ ↦ fragmentationENorm_lt_top_iff.mp (hfin f))

variable (G) in
/-- For the improper subgroup `H = ⊤`, the fragmentation norm coincides with the trivial
conjugation-invariant norm `ν₀`. -/
theorem fragmentationNorm_top_eq_trivialConjInvariantNorm :
    fragmentationNorm (⊤ : Subgroup G) = trivialConjInvariantNorm := by
  funext f
  by_cases hf : f = 1
  · subst hf; simp
  · rw [trivialConjInvariantNorm_of_ne_one hf, fragmentationNorm_def]
    have hle : fragmentationENorm (⊤ : Subgroup G) f ≤ 1 :=
      fragmentationENorm_le_of_isFragmentationProd ⟨[(1, ⟨f, Subgroup.mem_top f⟩)], rfl, by simp⟩
    have hne0 : fragmentationENorm (⊤ : Subgroup G) f ≠ 0 :=
      mt fragmentationENorm_eq_zero_iff.mp hf
    have hlt : fragmentationENorm (⊤ : Subgroup G) f < ⊤ := hle.trans_lt (ENat.natCast_lt_top 1)
    have hnat_le : (fragmentationENorm (⊤ : Subgroup G) f).toNat ≤ 1 := by
      rw [← ENat.natCast_toNat hlt.ne] at hle; exact_mod_cast hle
    have hnat_ne0 : (fragmentationENorm (⊤ : Subgroup G) f).toNat ≠ 0 := fun h0 ↦
      hne0 (by rw [← ENat.natCast_toNat hlt.ne, h0, Nat.cast_zero])
    have heq1 : (fragmentationENorm (⊤ : Subgroup G) f).toNat = 1 := by omega
    rw [heq1, Nat.cast_one]

end FragmentationNorm

/-! ### Partial quasimorphisms and semi-homogeneity -/

section PartialQuasimorphism

variable {G H : Type*} [Group G] [Group H]

/-- A function `φ : G → ℝ` is a `C`-partial quasimorphism relative to `ν : G → ℝ` if `0 < C` and
`|φ (f * g) - φ f - φ g| ≤ C * min (ν f) (ν g)` for all `f, g : G`. -/
def IsPartialQuasimorphismWith (ν : G → ℝ) (C : ℝ) (φ : G → ℝ) : Prop :=
  0 < C ∧ ∀ f g : G, |φ (f * g) - φ f - φ g| ≤ C * min (ν f) (ν g)

/-- Definitional unfolding of `Group.IsPartialQuasimorphismWith`. -/
theorem isPartialQuasimorphismWith_def (ν : G → ℝ) (C : ℝ) (φ : G → ℝ) :
    IsPartialQuasimorphismWith ν C φ =
      (0 < C ∧ ∀ f g : G, |φ (f * g) - φ f - φ g| ≤ C * min (ν f) (ν g)) :=
  rfl

/-- Characterization of `Group.IsPartialQuasimorphismWith`. -/
@[simp, grind =]
theorem isPartialQuasimorphismWith_iff {ν : G → ℝ} {C : ℝ} {φ : G → ℝ} :
    IsPartialQuasimorphismWith ν C φ ↔
      0 < C ∧ ∀ f g : G, |φ (f * g) - φ f - φ g| ≤ C * min (ν f) (ν g) :=
  Iff.rfl

/-- A function `φ : G → ℝ` is a partial (`ν`-)quasimorphism if there exists `C > 0` such that
`|φ (f * g) - φ f - φ g| ≤ C * min (ν f) (ν g)` for all `f, g : G`. -/
def IsPartialQuasimorphism (ν : G → ℝ) (φ : G → ℝ) : Prop :=
  ∃ C : ℝ, IsPartialQuasimorphismWith ν C φ

/-- Definitional unfolding of `Group.IsPartialQuasimorphism`. -/
theorem isPartialQuasimorphism_def (ν : G → ℝ) (φ : G → ℝ) :
    IsPartialQuasimorphism ν φ = ∃ C : ℝ, IsPartialQuasimorphismWith ν C φ :=
  rfl

/-- Characterization of `Group.IsPartialQuasimorphism`. -/
@[simp, grind =]
theorem isPartialQuasimorphism_iff {ν : G → ℝ} {φ : G → ℝ} :
    IsPartialQuasimorphism ν φ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f g : G, |φ (f * g) - φ f - φ g| ≤ C * min (ν f) (ν g) :=
  Iff.rfl

/-- Every `C`-partial quasimorphism is a partial quasimorphism. -/
theorem IsPartialQuasimorphismWith.isPartialQuasimorphism {ν : G → ℝ} {C : ℝ} {φ : G → ℝ}
    (hφ : IsPartialQuasimorphismWith ν C φ) : IsPartialQuasimorphism ν φ :=
  ⟨C, hφ⟩

/-- Monotonicity of `IsPartialQuasimorphismWith` in the constant `C₁ ≤ C₂` when `ν` is
nonnegative. -/
theorem IsPartialQuasimorphismWith.mono {ν : G → ℝ} {C₁ C₂ : ℝ} {φ : G → ℝ}
    (hν : ∀ g : G, 0 ≤ ν g) (hφ : IsPartialQuasimorphismWith ν C₁ φ) (hC : C₁ ≤ C₂) :
    IsPartialQuasimorphismWith ν C₂ φ :=
  ⟨hφ.1.trans_le hC, fun f g ↦
    (hφ.2 f g).trans (mul_le_mul_of_nonneg_right hC (le_min (hν f) (hν g)))⟩

/-- Any partial quasimorphism relative to a function `ν` vanishing at `1` must satisfy `φ 1 = 0`. -/
theorem IsPartialQuasimorphism.map_one {ν : G → ℝ} {φ : G → ℝ}
    (hν1 : ν 1 = 0) (hφ : IsPartialQuasimorphism ν φ) : φ 1 = 0 := by
  obtain ⟨C, _, hC⟩ := hφ
  have h1 := hC 1 1
  simp only [mul_one, sub_self, zero_sub, abs_neg, hν1, min_self, mul_zero] at h1
  exact abs_nonpos_iff.mp h1

/-- A function `φ : G → ℝ` is semi-homogeneous if `φ (f ^ n) = n * φ f` for every `f : G` and
every natural number `n : ℕ`. -/
def IsSemiHomogeneous (φ : G → ℝ) : Prop :=
  ∀ (f : G) (n : ℕ), φ (f ^ n) = (n : ℝ) * φ f

/-- Definitional unfolding of `Group.IsSemiHomogeneous`. -/
theorem isSemiHomogeneous_def (φ : G → ℝ) :
    IsSemiHomogeneous φ = ∀ (f : G) (n : ℕ), φ (f ^ n) = (n : ℝ) * φ f :=
  rfl

/-- Characterization of `Group.IsSemiHomogeneous`. -/
@[simp, grind =]
theorem isSemiHomogeneous_iff {φ : G → ℝ} :
    IsSemiHomogeneous φ ↔ ∀ (f : G) (n : ℕ), φ (f ^ n) = (n : ℝ) * φ f :=
  Iff.rfl

/-- Every semi-homogeneous map vanishes at `1`. -/
theorem IsSemiHomogeneous.map_one {φ : G → ℝ} (hφ : IsSemiHomogeneous φ) : φ 1 = 0 := by
  simpa using hφ 1 0

/-- Every power-homogeneous map (scaling over `ℤ`) is semi-homogeneous (scaling over `ℕ`). -/
theorem IsPowerHomogeneous.isSemiHomogeneous {φ : G → ℝ} (hφ : IsPowerHomogeneous φ) :
    IsSemiHomogeneous φ :=
  fun f n ↦ hφ.map_pow f n

/-- Semi-homogeneous maps are closed under pointwise addition. -/
theorem IsSemiHomogeneous.add {φ₁ φ₂ : G → ℝ} (h₁ : IsSemiHomogeneous φ₁)
    (h₂ : IsSemiHomogeneous φ₂) : IsSemiHomogeneous (φ₁ + φ₂) := fun f n ↦ by
  simp only [Pi.add_apply, h₁ f n, h₂ f n]; ring

/-- Semi-homogeneous maps are closed under real scalar multiplication. -/
theorem IsSemiHomogeneous.smul {φ : G → ℝ} (c : ℝ) (hφ : IsSemiHomogeneous φ) :
    IsSemiHomogeneous (c • φ) := fun f n ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hφ f n]; ring

/-- Sum of partial quasimorphisms relative to `ν` is a partial quasimorphism relative to `ν`. -/
theorem IsPartialQuasimorphismWith.add {ν : G → ℝ} {C₁ C₂ : ℝ} {φ₁ φ₂ : G → ℝ}
    (h₁ : IsPartialQuasimorphismWith ν C₁ φ₁) (h₂ : IsPartialQuasimorphismWith ν C₂ φ₂) :
    IsPartialQuasimorphismWith ν (C₁ + C₂) (φ₁ + φ₂) := by
  refine ⟨add_pos h₁.1 h₂.1, fun f g ↦ ?_⟩
  have hsplit : (φ₁ + φ₂) (f * g) - (φ₁ + φ₂) f - (φ₁ + φ₂) g =
      (φ₁ (f * g) - φ₁ f - φ₁ g) + (φ₂ (f * g) - φ₂ f - φ₂ g) := by
    simp only [Pi.add_apply]; ring
  rw [hsplit, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁.2 f g) (h₂.2 f g))

/-- Partial quasimorphisms relative to `ν` are closed under pointwise addition. -/
theorem IsPartialQuasimorphism.add {ν : G → ℝ} {φ₁ φ₂ : G → ℝ}
    (h₁ : IsPartialQuasimorphism ν φ₁) (h₂ : IsPartialQuasimorphism ν φ₂) :
    IsPartialQuasimorphism ν (φ₁ + φ₂) :=
  let ⟨_, hC₁⟩ := h₁; let ⟨_, hC₂⟩ := h₂; (hC₁.add hC₂).isPartialQuasimorphism

/-- Partial quasimorphisms relative to a nonnegative function `ν` are closed under real scalar
multiplication. -/
theorem IsPartialQuasimorphism.smul {ν : G → ℝ} {φ : G → ℝ} (hν : ∀ g : G, 0 ≤ ν g) (c : ℝ)
    (hφ : IsPartialQuasimorphism ν φ) : IsPartialQuasimorphism ν (c • φ) := by
  obtain ⟨C, hCpos, hC⟩ := hφ
  refine ⟨(|c| + 1) * C, mul_pos (by positivity) hCpos, fun f g ↦ ?_⟩
  have heq : (c • φ) (f * g) - (c • φ) f - (c • φ) g = c * (φ (f * g) - φ f - φ g) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, abs_mul]
  calc |c| * |φ (f * g) - φ f - φ g|
      ≤ |c| * (C * min (ν f) (ν g)) := mul_le_mul_of_nonneg_left (hC f g) (abs_nonneg c)
    _ = (|c| * C) * min (ν f) (ν g) := by ring
    _ ≤ ((|c| + 1) * C) * min (ν f) (ν g) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (le_min (hν f) (hν g))

/-- Partial quasimorphisms relative to `ν` are closed under negation (with no sign assumption on
`ν`). -/
theorem IsPartialQuasimorphism.neg {ν : G → ℝ} {φ : G → ℝ} (hφ : IsPartialQuasimorphism ν φ) :
    IsPartialQuasimorphism ν (-φ) := by
  obtain ⟨C, hCpos, hC⟩ := hφ
  refine ⟨C, hCpos, fun f g ↦ ?_⟩
  have heq : (-φ) (f * g) - (-φ) f - (-φ) g = -(φ (f * g) - φ f - φ g) := by
    simp only [Pi.neg_apply]; ring
  rw [heq, abs_neg]
  exact hC f g

/-- Partial quasimorphisms relative to `ν` are closed under pointwise subtraction. -/
theorem IsPartialQuasimorphism.sub {ν : G → ℝ} {φ₁ φ₂ : G → ℝ}
    (h₁ : IsPartialQuasimorphism ν φ₁) (h₂ : IsPartialQuasimorphism ν φ₂) :
    IsPartialQuasimorphism ν (φ₁ - φ₂) :=
  sub_eq_add_neg φ₁ φ₂ ▸ h₁.add h₂.neg

/-- Every ordinary quasimorphism `φ` satisfying `φ 1 = 0` is a partial quasimorphism relative to
the trivial norm `ν₀`. -/
theorem IsQuasimorphism.isPartialQuasimorphism_trivialConjInvariantNorm_of_map_one {φ : G → ℝ}
    (hφ : IsQuasimorphism φ) (h1 : φ 1 = 0) :
    IsPartialQuasimorphism trivialConjInvariantNorm φ := by
  obtain ⟨D, hD0, hD⟩ := hφ
  refine ⟨D + 1, by linarith, fun f g ↦ ?_⟩
  by_cases hf : f = 1
  · subst hf
    simp only [one_mul, h1, sub_zero, sub_self, abs_zero, trivialConjInvariantNorm_one]
    exact mul_nonneg (by linarith)
      (le_min le_rfl ((isConjInvariantNorm_trivialConjInvariantNorm G).nonneg g))
  · by_cases hg : g = 1
    · subst hg
      simp only [mul_one, h1, sub_self, abs_zero, trivialConjInvariantNorm_one]
      exact mul_nonneg (by linarith)
        (le_min ((isConjInvariantNorm_trivialConjInvariantNorm G).nonneg f) le_rfl)
    · rw [trivialConjInvariantNorm_of_ne_one hf, trivialConjInvariantNorm_of_ne_one hg,
        min_self, mul_one]
      exact (hD f g).trans (by linarith)

/-- Every homogeneous quasimorphism is a partial quasimorphism relative to the trivial norm
`ν₀`. -/
theorem IsHomogeneousQuasimorphism.isPartialQuasimorphism_trivialConjInvariantNorm {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) :
    IsPartialQuasimorphism trivialConjInvariantNorm φ :=
  hφ.1.isPartialQuasimorphism_trivialConjInvariantNorm_of_map_one hφ.2.map_one

/-- Every partial quasimorphism relative to the trivial norm `ν₀` is an ordinary quasimorphism. -/
theorem IsPartialQuasimorphism.isQuasimorphism_of_trivialConjInvariantNorm {φ : G → ℝ}
    (hφ : IsPartialQuasimorphism trivialConjInvariantNorm φ) : IsQuasimorphism φ := by
  obtain ⟨C, hCpos, hC⟩ := hφ
  refine ⟨C, hCpos.le, fun f g ↦ (hC f g).trans ?_⟩
  have hle1 : min (trivialConjInvariantNorm f) (trivialConjInvariantNorm g) ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    by_cases hf : f = 1
    · subst hf; simp
    · rw [trivialConjInvariantNorm_of_ne_one hf]
  nlinarith

/-- Sharpness of non-strict inequality in the definition of partial quasimorphisms: if `ν 1 = 0`,
no function `φ : G → ℝ` and no constant `C : ℝ` can satisfy the strict inequality
`|φ (f * g) - φ f - φ g| < C * min (ν f) (ν g)` for all `f, g : G`. -/
theorem not_exists_strict_partialQuasimorphism (ν : G → ℝ) (hν1 : ν 1 = 0) (φ : G → ℝ) (C : ℝ) :
    ¬∀ f g : G, |φ (f * g) - φ f - φ g| < C * min (ν f) (ν g) := by
  intro h
  have h1 := h 1 1
  simp only [mul_one, sub_self, zero_sub, abs_neg, hν1, min_self, mul_zero] at h1
  exact not_lt_of_ge (abs_nonneg (φ 1)) h1

variable (G) in
/-- Sharpness of the `φ 1 = 0` hypothesis in the bridge from quasimorphisms to `ν₀`-quasimorphisms:
the constant function `1` is a quasimorphism on every group `G` but is not a partial quasimorphism
relative to `trivialConjInvariantNorm`. -/
theorem not_isPartialQuasimorphism_const_one :
    IsQuasimorphism (fun _ : G ↦ (1 : ℝ)) ∧
      ¬IsPartialQuasimorphism trivialConjInvariantNorm (fun _ : G ↦ (1 : ℝ)) := by
  refine ⟨⟨1, zero_le_one, fun _ _ ↦ by norm_num⟩, fun h ↦ ?_⟩
  have h1 := h.map_one (trivialConjInvariantNorm_one (G := G))
  norm_num at h1

end PartialQuasimorphism

/-! ### Conjugation invariance, commutator vanishing, and non-extendability -/

section NonExtendability

variable {G : Type*} [Group G]

variable (G) in
/-- A real-valued function `φ` on a subgroup `N ≤ G` is extendable as a semi-homogeneous partial
quasimorphism to `G` if there exist a conjugation-invariant norm `νHat` on `G` and a
semi-homogeneous `νHat`-quasimorphism `φHat` on `G` restricting to `φ` on `N`. -/
def IsExtendablePartialQuasimorphism (N : Subgroup G) (φ : N → ℝ) : Prop :=
  ∃ (νHat : G → ℝ) (φHat : G → ℝ),
    IsConjInvariantNorm νHat ∧ IsPartialQuasimorphism νHat φHat ∧ IsSemiHomogeneous φHat ∧
      ∀ x : N, φHat x = φ x

variable (G) in
/-- Definitional unfolding of `Group.IsExtendablePartialQuasimorphism`. -/
theorem isExtendablePartialQuasimorphism_def (N : Subgroup G) (φ : N → ℝ) :
    IsExtendablePartialQuasimorphism G N φ =
      ∃ (νHat : G → ℝ) (φHat : G → ℝ),
        IsConjInvariantNorm νHat ∧ IsPartialQuasimorphism νHat φHat ∧ IsSemiHomogeneous φHat ∧
          ∀ x : N, φHat x = φ x :=
  rfl

/-- Characterization of `Group.IsExtendablePartialQuasimorphism`. -/
@[simp, grind =]
theorem isExtendablePartialQuasimorphism_iff {N : Subgroup G} {φ : N → ℝ} :
    IsExtendablePartialQuasimorphism G N φ ↔
      ∃ (νHat : G → ℝ) (φHat : G → ℝ),
        IsConjInvariantNorm νHat ∧ IsPartialQuasimorphism νHat φHat ∧ IsSemiHomogeneous φHat ∧
          ∀ x : N, φHat x = φ x :=
  Iff.rfl

/-- Any function on `N ≤ G` that extends to a homogeneous quasimorphism on `G` is extendable as a
semi-homogeneous partial quasimorphism to `G` (via the trivial conjugation-invariant norm). -/
theorem IsExtendablePartialQuasimorphism.of_homogeneousQuasimorphism {N : Subgroup G}
    {φ : N → ℝ} {φHat : G → ℝ} (hφHat : IsHomogeneousQuasimorphism φHat)
    (hext : ∀ x : N, φHat x = φ x) :
    IsExtendablePartialQuasimorphism G N φ :=
  ⟨trivialConjInvariantNorm, φHat, isConjInvariantNorm_trivialConjInvariantNorm G,
    hφHat.isPartialQuasimorphism_trivialConjInvariantNorm, hφHat.2.isSemiHomogeneous, hext⟩

private lemma eq_zero_of_forall_nat_mul_abs_le {a B : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * |a| ≤ B) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨N, hN⟩ := exists_nat_gt (B / |a|)
  have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hbound := h (N + 1) hN1
  have hgt : B < ((N + 1 : ℕ) : ℝ) * |a| := by
    have hlt : B / |a| < ((N + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    exact (div_lt_iff₀ hpos).mp hlt
  linarith

/-- Every semi-homogeneous partial quasimorphism with respect to a conjugation-invariant norm is
conjugation-invariant: `φ (g * f * g⁻¹) = φ f`. -/
theorem IsPartialQuasimorphism.map_conj_of_isSemiHomogeneous {ν φ : G → ℝ}
    (hν : IsConjInvariantNorm ν) (hφ : IsPartialQuasimorphism ν φ)
    (hsh : IsSemiHomogeneous φ) (g f : G) :
    φ (g * f * g⁻¹) = φ f := by
  obtain ⟨C, hCpos, hC⟩ := hφ
  have hstep : ∀ a x : G, |φ (a * x * a⁻¹) - φ x - (φ a + φ a⁻¹)| ≤
      2 * C * ν a := fun a x ↦ by
    have h1 := hC a (x * a⁻¹)
    have h2 := hC x a⁻¹
    have hmin1 : min (ν a) (ν (x * a⁻¹)) ≤ ν a := min_le_left _ _
    have hmin2 : min (ν x) (ν a⁻¹) ≤ ν a := (min_le_right _ _).trans_eq (hν.map_inv a)
    have h1' : |φ (a * x * a⁻¹) - φ a - φ (x * a⁻¹)| ≤ C * ν a := by
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left hmin1 hCpos.le)
    have h2' : |φ (x * a⁻¹) - φ x - φ a⁻¹| ≤ C * ν a :=
      h2.trans (mul_le_mul_of_nonneg_left hmin2 hCpos.le)
    have heq : φ (a * x * a⁻¹) - φ x - (φ a + φ a⁻¹) =
        (φ (a * x * a⁻¹) - φ a - φ (x * a⁻¹)) + (φ (x * a⁻¹) - φ x - φ a⁻¹) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  suffices hzero : φ (g * f * g⁻¹) - φ f = 0 by linarith
  refine eq_zero_of_forall_nat_mul_abs_le (B := |φ g + φ g⁻¹| + 2 * C * ν g) fun n _ ↦ ?_
  have hconj_pow : g * f ^ n * g⁻¹ = (g * f * g⁻¹) ^ n := conj_pow.symm
  have hb := hstep g (f ^ n)
  rw [hconj_pow, hsh (g * f * g⁻¹) n, hsh f n] at hb
  have heq : (n : ℝ) * (φ (g * f * g⁻¹) - φ f) =
      ((n : ℝ) * φ (g * f * g⁻¹) - (n : ℝ) * φ f - (φ g + φ g⁻¹)) + (φ g + φ g⁻¹) := by ring
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← abs_of_nonneg hn_nonneg, ← abs_mul, heq]
  exact (abs_add_le _ _).trans (by linarith)

/-- If `f` commutes with `g * f⁻¹ * g⁻¹`, then `[f, g] ^ n = [f ^ n, g]` for all `n : ℕ`. -/
theorem commutator_pow_eq_of_commute_conj_inv {f g : G}
    (hcomm : Commute f (g * f⁻¹ * g⁻¹)) (n : ℕ) :
    ⁅f, g⁆ ^ n = ⁅f ^ n, g⁆ := by
  have h1 : ⁅f, g⁆ = f * (g * f⁻¹ * g⁻¹) := by rw [commutatorElement_def]; group
  rw [h1, hcomm.mul_pow, conj_pow, inv_pow, commutatorElement_def]
  group

/-- If `f * g * f⁻¹` commutes with `g⁻¹`, then `[f, g] ^ n = [f, g ^ n]` for all `n : ℕ`. -/
theorem commutator_pow_eq_of_commute_conj_right_inv {f g : G}
    (hcomm : Commute (f * g * f⁻¹) g⁻¹) (n : ℕ) :
    ⁅f, g⁆ ^ n = ⁅f, g ^ n⁆ := by
  have h1 : ⁅f, g⁆ = (f * g * f⁻¹) * g⁻¹ := commutatorElement_def f g
  rw [h1, hcomm.mul_pow, conj_pow, inv_pow, commutatorElement_def]

/-- If `f` commutes with `g * f⁻¹ * g⁻¹`, then every natural power `[f, g] ^ n` has commutator
length at most `1`. -/
theorem commutatorLength_commutator_pow_le_one_of_commute_conj_inv {f g : G}
    (hcomm : Commute f (g * f⁻¹ * g⁻¹)) (n : ℕ) :
    commutatorLength (commutatorElementSubgroup f g ^ n) ≤ 1 := by
  have heq : commutatorElementSubgroup f g ^ n = commutatorElementSubgroup (f ^ n) g := by
    ext
    simp only [Subgroup.coe_pow, coe_commutatorElementSubgroup]
    exact commutator_pow_eq_of_commute_conj_inv hcomm n
  rw [heq]
  exact commutatorLength_commutatorElementSubgroup_le (f ^ n) g

/-- If `f` commutes with `g * f⁻¹ * g⁻¹`, then the stable commutator length of `[f, g]`
vanishes. -/
theorem stableCommutatorLength_commutator_eq_zero_of_commute_conj_inv {f g : G}
    (hcomm : Commute f (g * f⁻¹ * g⁻¹)) :
    stableCommutatorLength (commutatorElementSubgroup f g) = 0 := by
  refine le_antisymm ?_ (stableCommutatorLength_nonneg _)
  refine ge_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hdiv := stableCommutatorLength_le_div (commutatorElementSubgroup f g) hn
  have hcl : (commutatorLength (commutatorElementSubgroup f g ^ n) : ℝ) ≤ 1 := by
    exact_mod_cast commutatorLength_commutator_pow_le_one_of_commute_conj_inv hcomm n
  exact hdiv.trans (div_le_div_of_nonneg_right hcl (by positivity))

/-- Any semi-homogeneous partial quasimorphism relative to a conjugation-invariant norm vanishes
on `[f, g]` whenever `f` commutes with `g * f⁻¹ * g⁻¹`. -/
theorem IsPartialQuasimorphism.map_commutator_eq_zero_of_commute_conj_inv {ν φ : G → ℝ}
    (hν : IsConjInvariantNorm ν) (hφ : IsPartialQuasimorphism ν φ)
    (hsh : IsSemiHomogeneous φ) {f g : G} (hcomm : Commute f (g * f⁻¹ * g⁻¹)) :
    φ ⁅f, g⁆ = 0 := by
  have hconj := hφ.map_conj_of_isSemiHomogeneous hν hsh
  obtain ⟨C, hCpos, hC⟩ := hφ
  refine eq_zero_of_forall_nat_mul_abs_le (B := |φ g + φ g⁻¹| + C * ν g) fun n _ ↦ ?_
  have hpow : (n : ℝ) * φ ⁅f, g⁆ = φ ⁅f ^ n, g⁆ := by
    rw [← hsh ⁅f, g⁆ n, commutator_pow_eq_of_commute_conj_inv hcomm n]
  have hsplit : ⁅f ^ n, g⁆ = (f ^ n * g * (f ^ n)⁻¹) * g⁻¹ := commutatorElement_def (f ^ n) g
  have hstep := hC (f ^ n * g * (f ^ n)⁻¹) g⁻¹
  rw [← hsplit, hconj (f ^ n) g] at hstep
  have hmin : min (ν (f ^ n * g * (f ^ n)⁻¹)) (ν g⁻¹) ≤ ν g :=
    (min_le_right _ _).trans_eq (hν.map_inv g)
  have hbound : |φ ⁅f ^ n, g⁆ - φ g - φ g⁻¹| ≤ C * ν g :=
    hstep.trans (mul_le_mul_of_nonneg_left hmin hCpos.le)
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← abs_of_nonneg hn_nonneg, ← abs_mul, hpow]
  have heq : φ ⁅f ^ n, g⁆ = (φ ⁅f ^ n, g⁆ - φ g - φ g⁻¹) + (φ g + φ g⁻¹) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

/-- Any semi-homogeneous partial quasimorphism relative to a conjugation-invariant norm vanishes
on `[f, g]` whenever `f * g * f⁻¹` commutes with `g⁻¹`. -/
theorem IsPartialQuasimorphism.map_commutator_eq_zero_of_commute_conj_right_inv {ν φ : G → ℝ}
    (hν : IsConjInvariantNorm ν) (hφ : IsPartialQuasimorphism ν φ)
    (hsh : IsSemiHomogeneous φ) {f g : G} (hcomm : Commute (f * g * f⁻¹) g⁻¹) :
    φ ⁅f, g⁆ = 0 := by
  have hconj := hφ.map_conj_of_isSemiHomogeneous hν hsh
  obtain ⟨C, hCpos, hC⟩ := hφ
  refine eq_zero_of_forall_nat_mul_abs_le (B := |φ f + φ f⁻¹| + C * ν f) fun n _ ↦ ?_
  have hpow : (n : ℝ) * φ ⁅f, g⁆ = φ ⁅f, g ^ n⁆ := by
    rw [← hsh ⁅f, g⁆ n, commutator_pow_eq_of_commute_conj_right_inv hcomm n]
  have hsplit : ⁅f, g ^ n⁆ = f * (g ^ n * f⁻¹ * (g ^ n)⁻¹) := by
    rw [commutatorElement_def]; group
  have hstep := hC f (g ^ n * f⁻¹ * (g ^ n)⁻¹)
  rw [← hsplit, hconj (g ^ n) f⁻¹] at hstep
  have hmin : min (ν f) (ν (g ^ n * f⁻¹ * (g ^ n)⁻¹)) ≤ ν f := min_le_left _ _
  have hbound : |φ ⁅f, g ^ n⁆ - φ f - φ f⁻¹| ≤ C * ν f :=
    hstep.trans (mul_le_mul_of_nonneg_left hmin hCpos.le)
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← abs_of_nonneg hn_nonneg, ← abs_mul, hpow]
  have heq : φ ⁅f, g ^ n⁆ = (φ ⁅f, g ^ n⁆ - φ f - φ f⁻¹) + (φ f + φ f⁻¹) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

/-- General non-extendability criterion: if `f, g : G` satisfy `Commute f (g * f⁻¹ * g⁻¹)` and
`⁅f, g⁆ ∈ N` with `φ ⟨⁅f, g⁆, hmem⟩ ≠ 0`, then `φ : N → ℝ` is not extendable as a
semi-homogeneous partial quasimorphism to `G`. -/
theorem not_isExtendablePartialQuasimorphism_of_commute_conj_inv {N : Subgroup G} {φ : N → ℝ}
    {f g : G} (hcomm : Commute f (g * f⁻¹ * g⁻¹)) (hmem : ⁅f, g⁆ ∈ N)
    (hne : φ ⟨⁅f, g⁆, hmem⟩ ≠ 0) :
    ¬IsExtendablePartialQuasimorphism G N φ := by
  rintro ⟨νHat, φHat, hνHat, hφHat, hsh, hext⟩
  apply hne
  rw [← hext ⟨⁅f, g⁆, hmem⟩]
  exact hφHat.map_commutator_eq_zero_of_commute_conj_inv hνHat hsh hcomm

/-- Corollary for homogeneous quasimorphisms: under the same conjugate-commuting hypotheses,
`φ : N → ℝ` does not extend to any homogeneous quasimorphism on `G`. -/
theorem not_exists_homogeneousQuasimorphism_extend_of_commute_conj_inv {N : Subgroup G}
    {φ : N → ℝ} {f g : G} (hcomm : Commute f (g * f⁻¹ * g⁻¹)) (hmem : ⁅f, g⁆ ∈ N)
    (hne : φ ⟨⁅f, g⁆, hmem⟩ ≠ 0) :
    ¬∃ φHat : G → ℝ, IsHomogeneousQuasimorphism φHat ∧ ∀ x : N, φHat x = φ x := by
  rintro ⟨φHat, hφHat, hext⟩
  exact not_isExtendablePartialQuasimorphism_of_commute_conj_inv hcomm hmem hne
    (IsExtendablePartialQuasimorphism.of_homogeneousQuasimorphism hφHat hext)

end NonExtendability

/-! ### Non-vacuity and separation witnesses -/

section SeparationWitnesses

/-- Positive and negative witnesses on `Multiplicative ℤ` for `IsConjInvariantNorm`,
`IsPartialQuasimorphism`, and `IsSemiHomogeneous`. -/
theorem exists_nontrivial_partialQuasimorphism_witnesses :
    Nontrivial (Multiplicative ℤ) ∧
      (∃ ν : Multiplicative ℤ → ℝ, IsConjInvariantNorm ν) ∧
      (∃ ν : Multiplicative ℤ → ℝ, ¬IsConjInvariantNorm ν) ∧
      (∃ φ : Multiplicative ℤ → ℝ,
        IsPartialQuasimorphism trivialConjInvariantNorm φ ∧ IsSemiHomogeneous φ ∧ φ ≠ 0) ∧
      (∃ φ : Multiplicative ℤ → ℝ,
        ¬IsPartialQuasimorphism trivialConjInvariantNorm φ) ∧
      (∃ φ : Multiplicative ℤ → ℝ,
        IsPartialQuasimorphism trivialConjInvariantNorm φ ∧ ¬IsSemiHomogeneous φ) := by
  refine ⟨inferInstance,
    ⟨trivialConjInvariantNorm, isConjInvariantNorm_trivialConjInvariantNorm _⟩,
    ⟨fun _ ↦ 0, fun h ↦ by
      have hpos := h.pos_of_ne_one (f := Multiplicative.ofAdd (1 : ℤ)) (by decide)
      exact lt_irrefl 0 hpos⟩,
    ⟨fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℝ),
      ⟨1, zero_lt_one, fun f g ↦ by
        simp only [toAdd_mul, Int.cast_add, add_sub_cancel_left, sub_self, abs_zero]
        exact mul_nonneg zero_le_one (le_min
          ((isConjInvariantNorm_trivialConjInvariantNorm _).nonneg f)
          ((isConjInvariantNorm_trivialConjInvariantNorm _).nonneg g))⟩,
      fun f n ↦ by simp,
      fun h0 ↦ by have h1 := congrFun h0 (Multiplicative.ofAdd 1); simp at h1⟩,
    ⟨fun _ ↦ 1, (not_isPartialQuasimorphism_const_one _).2⟩,
    ⟨mulIntSign,
      isQuasimorphism_mulIntSign.isPartialQuasimorphism_trivialConjInvariantNorm_of_map_one
        (by rw [← ofAdd_zero, mulIntSign_ofAdd]; simp),
      fun hsh ↦ by
        have h2 := hsh (Multiplicative.ofAdd 1) 2
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, mulIntSign_ofAdd, mulIntSign_ofAdd] at h2
        have hs2 : Int.sign ((2 : ℕ) : ℤ) = 1 := rfl
        have hs1 : Int.sign (1 : ℤ) = 1 := rfl
        rw [hs2, hs1] at h2; norm_num at h2⟩⟩

/-- Positive and negative witnesses for `IsExtendablePartialQuasimorphism` on `Equiv.Perm (Fin 3)`
with `N = commutator (Equiv.Perm (Fin 3))`: the zero map is extendable, while the indicator of
`[swap 0 1, swap 1 2]` is not (as its cube is `1` and any semi-homogeneous extension vanishes on
torsion). -/
theorem exists_nontrivial_extendablePartialQuasimorphism_witnesses :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (∃ φ : commutator (Equiv.Perm (Fin 3)) → ℝ,
        IsExtendablePartialQuasimorphism (Equiv.Perm (Fin 3))
          (commutator (Equiv.Perm (Fin 3))) φ) ∧
      (∃ φ : commutator (Equiv.Perm (Fin 3)) → ℝ,
        ¬IsExtendablePartialQuasimorphism (Equiv.Perm (Fin 3))
          (commutator (Equiv.Perm (Fin 3))) φ) := by
  let s₀₁ := Equiv.swap (0 : Fin 3) 1
  let s₁₂ := Equiv.swap (1 : Fin 3) 2
  let g₂ := commutatorElementSubgroup s₀₁ s₁₂
  have hpow3 : (g₂ : Equiv.Perm (Fin 3)) ^ 3 = 1 :=
    Equiv.Perm.ext fun i ↦ by fin_cases i <;> decide
  refine ⟨inferInstance,
    ⟨fun _ ↦ 0, trivialConjInvariantNorm, fun _ ↦ 0,
      isConjInvariantNorm_trivialConjInvariantNorm _,
      ⟨1, zero_lt_one, fun f g ↦ by
        simp only [sub_self, abs_zero]
        exact mul_nonneg zero_le_one (le_min
          ((isConjInvariantNorm_trivialConjInvariantNorm _).nonneg f)
          ((isConjInvariantNorm_trivialConjInvariantNorm _).nonneg g))⟩,
      fun _ _ ↦ by simp, fun _ ↦ rfl⟩,
    ⟨fun _ ↦ 1, ?_⟩⟩
  rintro ⟨_, φHat, _, _, hsh, hext⟩
  have h1 : φHat g₂ = 1 := hext g₂
  have h3 := hsh (g₂ : Equiv.Perm (Fin 3)) 3
  rw [hpow3, hsh.map_one, h1] at h3
  norm_num at h3

end SeparationWitnesses

end Group
