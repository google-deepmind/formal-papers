module

public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.GroupTheory.FixedSubgroup

/-!
# Fixed Subgroups, Automorphisms, Iterates, Intertwiners, and Products

This module develops foundational structural properties of the fixed subgroup
`TauCeti.fixedSubgroup F` of a group endomorphism `F : G →* G`, extending
`TauCeti.GroupTheory.FixedSubgroup` with fixed-point-free characterizations, inner and outer
automorphism symmetries, Euclidean greatest-common-divisor intersection laws for iterates of
injective endomorphisms, injectivity and preimage properties for intertwining homomorphisms,
restriction of commuting endomorphisms and automorphisms, and canonical group isomorphisms on
binary and indexed products.

## Main declarations
- `TauCeti.coe_fixedSubgroup_eq_fixedPoints`: the underlying set of `fixedSubgroup F` is
  `Function.fixedPoints F`.
- `TauCeti.fixedSubgroup_id`: the fixed subgroup of `MonoidHom.id G` is `⊤`.
- `TauCeti.fixedSubgroup_one`: the fixed subgroup of the trivial endomorphism `1 : G →* G` is `⊥`.
- `TauCeti.fixedSubgroup_eq_bot_iff_fixedPointFree`: `fixedSubgroup F = ⊥` iff
  `MonoidHom.FixedPointFree F`.
- `TauCeti.subsingleton_fixedSubgroup_iff_fixedPointFree`: `Subsingleton ↥(fixedSubgroup F)` iff
  `MonoidHom.FixedPointFree F`.
- `MulAut.fixedSubgroup_symm`: an automorphism and its inverse have the same fixed subgroup.
- `MulAut.fixedSubgroup_conj`: the fixed subgroup of inner conjugation `MulAut.conj g` is
  `Subgroup.centralizer {g}`.
- `MulAut.iInf_fixedSubgroup_conj_mem`: the intersection over `g ∈ S` of fixed subgroups of
  `MulAut.conj g` is `Subgroup.centralizer S`.
- `MulAut.iInf_fixedSubgroup_conj`: the intersection over all `g : G` of fixed subgroups of
  `MulAut.conj g` is `Subgroup.center G`.
- `MulAut.fixedSubgroup_conj_end`: the fixed subgroup of the conjugate endomorphism
  `α ∘ F ∘ α⁻¹` is `(fixedSubgroup F).map α`.
- `MulAut.fixedSubgroupConjEndMulEquiv`: the group isomorphism between `fixedSubgroup F` and
  `fixedSubgroup (α ∘ F ∘ α⁻¹)` induced by restricting `α : MulAut G`.
- `TauCeti.fixedSubgroup_pow_le_of_dvd`: iterate monotonicity `fixedSubgroup (F ^ m) ≤
  fixedSubgroup (F ^ n)` whenever `m ∣ n`.
- `TauCeti.fixedSubgroup_pow_inf_eq_gcd`: Euclidean GCD intersection law
  `fixedSubgroup (F ^ m) ⊓ fixedSubgroup (F ^ n) = fixedSubgroup (F ^ m.gcd n)` for injective `F`.
- `TauCeti.fixedSubgroup_pow_inf_eq_of_coprime`: coprime iterate intersection
  `fixedSubgroup (F ^ m) ⊓ fixedSubgroup (F ^ n) = fixedSubgroup F` for injective `F`.
- `MulAut.fixedSubgroup_pow_inf_eq_gcd`: Euclidean GCD intersection law for powers of
  `φ : MulAut G`.
- `TauCeti.bijective_of_pow_eq_one`: an endomorphism `F` satisfying `F ^ r = 1` with `0 < r` is
  bijective.
- `TauCeti.fixedSubgroup_pow_eq_of_pow_eq_one_of_coprime`: if `F ^ r = 1` and `k.Coprime r`, then
  `fixedSubgroup (F ^ k) = fixedSubgroup F` for all `k, r : ℕ`.
- `MonoidHom.injective_fixedSubgroupMap_iff`: injectivity characterization of
  `MonoidHom.fixedSubgroupMap` via disjointness of `ψ.ker` and `fixedSubgroup F`.
- `MonoidHom.comap_fixedSubgroup_of_injective`: preimage identity
  `(fixedSubgroup F').comap ψ = fixedSubgroup F` for an injective intertwiner `ψ`.
- `MonoidHom.restrictFixedSubgroup`: endomorphism restriction
  `↥(fixedSubgroup F) →* ↥(fixedSubgroup F)` of an endomorphism `E` commuting with `F`, with
  `map_subtype_fixedSubgroup_restrictFixedSubgroup`.
- `MulAut.restrictFixedSubgroup`: automorphism restriction `MulAut ↥(fixedSubgroup F)` of an
  automorphism `α` commuting with `F`.
- `MonoidHom.fixedSubgroup_prodMap` and `MonoidHom.fixedSubgroupProdMapMulEquiv`: product subgroup
  identity and canonical isomorphism for `F₁.prodMap F₂`.
- `MonoidHom.mem_fixedSubgroup_piMap_iff`, `MonoidHom.fixedSubgroup_piMap`, and
  `MonoidHom.fixedSubgroupPiMapMulEquiv`: coordinatewise membership, indexed product subgroup
  identity, and canonical isomorphism for `MonoidHom.piMap F`.
- `TauCeti.fixedSubgroup_inv_multiplicative_int_witness` and
  `TauCeti.fixedSubgroup_conj_perm_fin_three_witness`: nontrivial fixed-point-free and proper
  intermediate fixed-subgroup witnesses.
-/

public section

namespace TauCeti

section Basic

variable {G : Type*} [Group G]

/-- The underlying subset of `fixedSubgroup F` in `G` coincides with `Function.fixedPoints F`. -/
theorem coe_fixedSubgroup_eq_fixedPoints (F : G →* G) :
    (fixedSubgroup F : Set G) = Function.fixedPoints F := by
  ext x
  exact mem_fixedSubgroup

/-- The fixed subgroup of the identity endomorphism `MonoidHom.id G` is the whole group `⊤`. -/
theorem fixedSubgroup_id : fixedSubgroup (MonoidHom.id G) = ⊤ :=
  fixedSubgroup_eq_top_iff.mpr rfl

/-- The fixed subgroup of the trivial endomorphism `1 : G →* G` is the trivial subgroup `⊥`. -/
theorem fixedSubgroup_one : fixedSubgroup (1 : G →* G) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ (mem_fixedSubgroup.mp hx : 1 = x).symm

/-- The fixed subgroup of `F` is trivial if and only if `F` is fixed-point-free. -/
@[simp, grind =]
theorem fixedSubgroup_eq_bot_iff_fixedPointFree {F : G →* G} :
    fixedSubgroup F = ⊥ ↔ MonoidHom.FixedPointFree F :=
  ⟨fun h g hg ↦ Subgroup.mem_bot.mp (h ▸ mem_fixedSubgroup.mpr (hg : F g = g)),
    fun h ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ h g (mem_fixedSubgroup.mp hg)⟩

/-- The carrier of `fixedSubgroup F` is a subsingleton if and only if `F` is fixed-point-free. -/
theorem subsingleton_fixedSubgroup_iff_fixedPointFree {F : G →* G} :
    Subsingleton ↥(fixedSubgroup F) ↔ MonoidHom.FixedPointFree F := by
  rw [← fixedSubgroup_eq_bot_iff_fixedPointFree, Subgroup.eq_bot_iff_forall]
  exact ⟨fun h x hx ↦ congrArg Subtype.val (h.elim ⟨x, hx⟩ 1),
    fun h ↦ ⟨fun x y ↦ Subtype.ext ((h x x.property).trans (h y y.property).symm)⟩⟩

end Basic

end TauCeti

namespace MulAut

open TauCeti

section AutConj

variable {G : Type*} [Group G]

/-- Every group automorphism `φ : MulAut G` has the same fixed subgroup as its inverse `φ.symm`. -/
theorem fixedSubgroup_symm (φ : MulAut G) :
    fixedSubgroup (φ.symm : G →* G) = fixedSubgroup (φ : G →* G) := by
  ext x
  change φ.symm x = x ↔ φ x = x
  rw [MulEquiv.symm_apply_eq, eq_comm]

/-- The fixed subgroup of inner conjugation `MulAut.conj g` is the centralizer of `{g}`. -/
theorem fixedSubgroup_conj (g : G) :
    fixedSubgroup (MulAut.conj g : G →* G) = Subgroup.centralizer {g} := by
  ext x
  change g * x * g⁻¹ = x ↔ x ∈ Subgroup.centralizer {g}
  simp only [mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]

/-- The intersection of the fixed subgroups of `MulAut.conj g` over `g ∈ S` is the centralizer
`Subgroup.centralizer S`. -/
theorem iInf_fixedSubgroup_conj_mem (S : Set G) :
    (⨅ g ∈ S, fixedSubgroup (MulAut.conj g : G →* G)) = Subgroup.centralizer S := by
  ext x
  simp only [Subgroup.mem_iInf, fixedSubgroup_conj, Subgroup.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]

/-- The intersection of the fixed subgroups of `MulAut.conj g` over all `g : G` is the center
`Subgroup.center G`. -/
theorem iInf_fixedSubgroup_conj :
    (⨅ g : G, fixedSubgroup (MulAut.conj g : G →* G)) = Subgroup.center G := by
  ext x
  simp only [Subgroup.mem_iInf, fixedSubgroup_conj, Subgroup.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq, Subgroup.mem_center_iff]

/-- Conjugating an endomorphism `F` by an automorphism `α` maps `fixedSubgroup F` onto
`fixedSubgroup (α ∘ F ∘ α⁻¹)`. -/
theorem fixedSubgroup_conj_end (α : MulAut G) (F : G →* G) :
    fixedSubgroup ((α : G →* G).comp (F.comp (α.symm : G →* G))) =
      (fixedSubgroup F).map (α : G →* G) :=
  (map_fixedSubgroup_eq α (by ext x; simp)).symm

/-- Restricting an automorphism `α : MulAut G` induces a group isomorphism from `fixedSubgroup F`
onto the fixed subgroup of the conjugate endomorphism `α ∘ F ∘ α⁻¹`. -/
def fixedSubgroupConjEndMulEquiv (α : MulAut G) (F : G →* G) :
    ↥(fixedSubgroup F) ≃*
      ↥(fixedSubgroup ((α : G →* G).comp (F.comp (α.symm : G →* G)))) :=
  fixedSubgroupCongr α (by ext x; simp)

/-- Structural unfolding equation for `MulAut.fixedSubgroupConjEndMulEquiv`. -/
theorem fixedSubgroupConjEndMulEquiv_def (α : MulAut G) (F : G →* G) :
    fixedSubgroupConjEndMulEquiv α F = fixedSubgroupCongr α (by ext x; simp) := by
  rfl

/-- `MulAut.fixedSubgroupConjEndMulEquiv α F` acts as `α` on underlying elements of `G`. -/
@[simp, grind =]
theorem coe_fixedSubgroupConjEndMulEquiv_apply (α : MulAut G) (F : G →* G)
    (x : ↥(fixedSubgroup F)) :
    (fixedSubgroupConjEndMulEquiv α F x : G) = α (x : G) :=
  coe_fixedSubgroupCongr_apply α _ x

/-- The inverse of `MulAut.fixedSubgroupConjEndMulEquiv α F` acts as `α.symm` on underlying
elements of `G`. -/
@[simp, grind =]
theorem coe_fixedSubgroupConjEndMulEquiv_symm_apply (α : MulAut G) (F : G →* G)
    (y : ↥(fixedSubgroup ((α : G →* G).comp (F.comp (α.symm : G →* G))))) :
    ((fixedSubgroupConjEndMulEquiv α F).symm y : G) = α.symm (y : G) :=
  coe_fixedSubgroupCongr_symm_apply α _ y

end AutConj

end MulAut

namespace TauCeti

section Powers

variable {G : Type*} [Group G]

/-- Fixed subgroups of powers of `F : Monoid.End G` grow monotonically with respect to
divisibility: if `m ∣ n`, then `fixedSubgroup (F ^ m) ≤ fixedSubgroup (F ^ n)`. -/
theorem fixedSubgroup_pow_le_of_dvd (F : Monoid.End G) {m n : ℕ} (h : m ∣ n) :
    fixedSubgroup ((F ^ m : Monoid.End G) : G →* G) ≤
      fixedSubgroup ((F ^ n : Monoid.End G) : G →* G) := by
  rcases h with ⟨q, rfl⟩
  rw [pow_mul]
  exact fixedSubgroup_le_fixedSubgroup_pow (F ^ m) q

private theorem iterate_gcd_eq_self_of_injective {α : Type*} {f : α → α}
    (hf : Function.Injective f) (m n : ℕ) {x : α}
    (hm : f^[m] x = x) (hn : f^[n] x = x) : f^[m.gcd n] x = x := by
  induction hs : m + n using Nat.strongRecOn generalizing m n with
  | ind s ih =>
    rcases m with _ | m
    · simpa only [Nat.gcd_zero_left] using hn
    · rcases n with _ | n
      · simpa only [Nat.gcd_zero_right] using hm
      · rcases le_or_gt (m + 1) (n + 1) with hle | hgt
        · have hsub : f^[n + 1 - (m + 1)] x = x := hf.iterate (m + 1) <| by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hn, hm]
          rw [← Nat.gcd_sub_self_right hle]
          exact ih (m + 1 + (n + 1 - (m + 1))) (by omega) (m + 1) (n + 1 - (m + 1)) hm hsub rfl
        · have hle : n + 1 ≤ m + 1 := hgt.le
          have hsub : f^[m + 1 - (n + 1)] x = x := hf.iterate (n + 1) <| by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hm, hn]
          rw [← Nat.gcd_sub_self_left hle]
          exact ih (m + 1 - (n + 1) + (n + 1)) (by omega) (m + 1 - (n + 1)) (n + 1) hsub hn rfl

/-- Euclidean GCD intersection law for iterates of an injective group endomorphism:
`fixedSubgroup (F ^ m) ⊓ fixedSubgroup (F ^ n) = fixedSubgroup (F ^ m.gcd n)`. -/
theorem fixedSubgroup_pow_inf_eq_gcd (F : Monoid.End G) (hF : Function.Injective F) (m n : ℕ) :
    fixedSubgroup ((F ^ m : Monoid.End G) : G →* G) ⊓
        fixedSubgroup ((F ^ n : Monoid.End G) : G →* G) =
      fixedSubgroup ((F ^ m.gcd n : Monoid.End G) : G →* G) := by
  refine le_antisymm ?_
    (le_inf (fixedSubgroup_pow_le_of_dvd F (Nat.gcd_dvd_left m n))
      (fixedSubgroup_pow_le_of_dvd F (Nat.gcd_dvd_right m n)))
  intro x hx
  obtain ⟨hm, hn⟩ := Subgroup.mem_inf.mp hx
  have hm' : (⇑F)^[m] x = x :=
    (congrFun (Monoid.End.coe_pow G F m) x).symm.trans (mem_fixedSubgroup.mp hm)
  have hn' : (⇑F)^[n] x = x :=
    (congrFun (Monoid.End.coe_pow G F n) x).symm.trans (mem_fixedSubgroup.mp hn)
  exact mem_fixedSubgroup.mpr <|
    (congrFun (Monoid.End.coe_pow G F (m.gcd n)) x).trans
      (iterate_gcd_eq_self_of_injective hF m n hm' hn')

/-- For an injective group endomorphism `F` and coprime exponents `m` and `n`, the intersection of
`fixedSubgroup (F ^ m)` and `fixedSubgroup (F ^ n)` equals `fixedSubgroup F`. -/
theorem fixedSubgroup_pow_inf_eq_of_coprime (F : Monoid.End G) (hF : Function.Injective F)
    {m n : ℕ} (hcop : m.Coprime n) :
    fixedSubgroup ((F ^ m : Monoid.End G) : G →* G) ⊓
        fixedSubgroup ((F ^ n : Monoid.End G) : G →* G) =
      fixedSubgroup (F : G →* G) := by
  rw [fixedSubgroup_pow_inf_eq_gcd F hF m n, hcop.gcd_eq_one, pow_one]

/-- Any group endomorphism `F : Monoid.End G` satisfying `F ^ r = 1` for some `0 < r` is
bijective. -/
theorem bijective_of_pow_eq_one {F : Monoid.End G} {r : ℕ} (hr : 0 < r) (hFr : F ^ r = 1) :
    Function.Bijective F := by
  rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨k, rfl⟩
  have hleft : Function.LeftInverse (F ^ k : Monoid.End G) F := fun x ↦ by
    have h1 : (F ^ k * F : Monoid.End G) = 1 := by rw [← pow_succ, hFr]
    exact DFunLike.congr_fun h1 x
  have hright : Function.RightInverse (F ^ k : Monoid.End G) F := fun x ↦ by
    have h2 : (F * F ^ k : Monoid.End G) = 1 := by rw [← pow_succ', hFr]
    exact DFunLike.congr_fun h2 x
  exact ⟨hleft.injective, hright.surjective⟩

/-- If `F ^ r = 1` and `k.Coprime r` for `k, r : ℕ`, then `fixedSubgroup (F ^ k)` coincides with
`fixedSubgroup F`. -/
theorem fixedSubgroup_pow_eq_of_pow_eq_one_of_coprime {F : Monoid.End G} {k r : ℕ}
    (hFr : F ^ r = 1) (hcop : k.Coprime r) :
    fixedSubgroup ((F ^ k : Monoid.End G) : G →* G) = fixedSubgroup (F : G →* G) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [(Nat.coprime_zero_right k).mp hcop, pow_one]
  · have hinj : Function.Injective F :=
      (bijective_of_pow_eq_one (Nat.pos_of_ne_zero hr) hFr).injective
    have htop : fixedSubgroup ((F ^ r : Monoid.End G) : G →* G) = ⊤ := by
      rw [hFr]
      exact fixedSubgroup_id
    rw [← inf_top_eq (fixedSubgroup ((F ^ k : Monoid.End G) : G →* G)), ← htop,
      fixedSubgroup_pow_inf_eq_of_coprime F hinj hcop]

end Powers

end TauCeti

namespace MulAut

open TauCeti

section Powers

variable {G : Type*} [Group G]

private theorem coe_pow_eq_end_pow (φ : MulAut G) :
    ∀ n : ℕ,
      ((φ ^ n : MulAut G) : G →* G) =
        (((show Monoid.End G from (φ : G →* G)) ^ n : Monoid.End G) : G →* G)
  | 0 => rfl
  | n + 1 => by
    ext x
    change (φ ^ n * φ) x = (((show Monoid.End G from (φ : G →* G)) ^ n : Monoid.End G) (φ x))
    rw [MulAut.mul_def, MulEquiv.trans_apply]
    exact DFunLike.congr_fun (coe_pow_eq_end_pow φ n) (φ x)

/-- Euclidean GCD intersection law for powers of an automorphism `φ : MulAut G`:
`fixedSubgroup (φ ^ m) ⊓ fixedSubgroup (φ ^ n) = fixedSubgroup (φ ^ m.gcd n)`. -/
theorem fixedSubgroup_pow_inf_eq_gcd (φ : MulAut G) (m n : ℕ) :
    fixedSubgroup ((φ ^ m : MulAut G) : G →* G) ⊓
        fixedSubgroup ((φ ^ n : MulAut G) : G →* G) =
      fixedSubgroup ((φ ^ m.gcd n : MulAut G) : G →* G) := by
  rw [coe_pow_eq_end_pow φ m, coe_pow_eq_end_pow φ n, coe_pow_eq_end_pow φ (m.gcd n)]
  exact TauCeti.fixedSubgroup_pow_inf_eq_gcd (φ : G →* G) φ.injective m n

end Powers

end MulAut

namespace MonoidHom

open TauCeti

section Intertwining

variable {G G' : Type*} [Group G] [Group G']

/-- The restricted homomorphism `ψ.fixedSubgroupMap hψ` is injective if and only if `ψ.ker` and
`fixedSubgroup F` are disjoint. -/
theorem injective_fixedSubgroupMap_iff (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) :
    Function.Injective (ψ.fixedSubgroupMap hψ) ↔ Disjoint ψ.ker (fixedSubgroup F) := by
  rw [← ker_eq_bot_iff, ker_fixedSubgroupMap, Subgroup.subgroupOf_eq_bot]

/-- An injective homomorphism `ψ : G →* G'` intertwining `F` with `F'` reflects fixed points:
`(fixedSubgroup F').comap ψ = fixedSubgroup F`. -/
theorem comap_fixedSubgroup_of_injective (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ) :
    (fixedSubgroup F').comap ψ = fixedSubgroup F := by
  ext x
  simp only [Subgroup.mem_comap, mem_fixedSubgroup]
  have hx : ψ (F x) = F' (ψ x) := DFunLike.congr_fun hψ x
  rw [← hx, hinj.eq_iff]

/-- Restriction of a group endomorphism `E : G →* G` commuting with `F : G →* G` to an
endomorphism of `↥(fixedSubgroup F)`. -/
def restrictFixedSubgroup (E F : G →* G) (hEF : E.comp F = F.comp E) :
    ↥(fixedSubgroup F) →* ↥(fixedSubgroup F) :=
  E.fixedSubgroupMap hEF

/-- Structural unfolding equation for `MonoidHom.restrictFixedSubgroup`. -/
theorem restrictFixedSubgroup_def (E F : G →* G) (hEF : E.comp F = F.comp E) :
    E.restrictFixedSubgroup F hEF = E.fixedSubgroupMap hEF := by
  rfl

/-- `E.restrictFixedSubgroup F hEF` acts as `E` on underlying elements of `G`. -/
@[simp, grind =]
theorem coe_restrictFixedSubgroup_apply (E F : G →* G) (hEF : E.comp F = F.comp E)
    (x : ↥(fixedSubgroup F)) :
    (E.restrictFixedSubgroup F hEF x : G) = E (x : G) :=
  coe_fixedSubgroupMap_apply E hEF x

/-- The fixed subgroup of `E.restrictFixedSubgroup F hEF`, mapped into the ambient group `G`,
equals `fixedSubgroup F ⊓ fixedSubgroup E`. -/
theorem map_subtype_fixedSubgroup_restrictFixedSubgroup (E F : G →* G)
    (hEF : E.comp F = F.comp E) :
    (fixedSubgroup (E.restrictFixedSubgroup F hEF)).map (fixedSubgroup F).subtype =
      fixedSubgroup F ⊓ fixedSubgroup E :=
  map_subtype_fixedSubgroup_of_coe_eq (E.restrictFixedSubgroup F hEF) E
    (coe_restrictFixedSubgroup_apply E F hEF)

end Intertwining

end MonoidHom

namespace MulAut

open TauCeti

section Commuting

variable {G : Type*} [Group G]

/-- Restriction of an automorphism `α : MulAut G` commuting with `F : G →* G` to an automorphism
of `↥(fixedSubgroup F)`. -/
def restrictFixedSubgroup (α : MulAut G) (F : G →* G)
    (hαF : (α : G →* G).comp F = F.comp (α : G →* G)) : MulAut ↥(fixedSubgroup F) :=
  fixedSubgroupCongr α hαF

/-- Structural unfolding equation for `MulAut.restrictFixedSubgroup`. -/
theorem restrictFixedSubgroup_def (α : MulAut G) (F : G →* G)
    (hαF : (α : G →* G).comp F = F.comp (α : G →* G)) :
    α.restrictFixedSubgroup F hαF = fixedSubgroupCongr α hαF := by
  rfl

/-- `α.restrictFixedSubgroup F hαF` acts as `α` on underlying elements of `G`. -/
@[simp, grind =]
theorem coe_restrictFixedSubgroup_apply (α : MulAut G) (F : G →* G)
    (hαF : (α : G →* G).comp F = F.comp (α : G →* G)) (x : ↥(fixedSubgroup F)) :
    (α.restrictFixedSubgroup F hαF x : G) = α (x : G) :=
  coe_fixedSubgroupCongr_apply α hαF x

/-- The inverse of `α.restrictFixedSubgroup F hαF` acts as `α.symm` on underlying elements
of `G`. -/
@[simp, grind =]
theorem coe_restrictFixedSubgroup_symm_apply (α : MulAut G) (F : G →* G)
    (hαF : (α : G →* G).comp F = F.comp (α : G →* G)) (x : ↥(fixedSubgroup F)) :
    ((α.restrictFixedSubgroup F hαF).symm x : G) = α.symm (x : G) :=
  coe_fixedSubgroupCongr_symm_apply α hαF x

/-- The inverse of `α.restrictFixedSubgroup F hαF` is the restriction of `α.symm` to
`fixedSubgroup F`. -/
theorem restrictFixedSubgroup_symm (α : MulAut G) (F : G →* G)
    (hαF : (α : G →* G).comp F = F.comp (α : G →* G)) :
    (α.restrictFixedSubgroup F hαF).symm =
      restrictFixedSubgroup α.symm F (α.symm_comp_eq_comp_symm_iff.mpr hαF) :=
  fixedSubgroupCongr_symm α hαF

end Commuting

end MulAut

namespace MonoidHom

open TauCeti

section Prod

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- The fixed subgroup of a product endomorphism `F₁.prodMap F₂` on `G₁ × G₂` is the product
subgroup `(fixedSubgroup F₁).prod (fixedSubgroup F₂)`. -/
theorem fixedSubgroup_prodMap (F₁ : G₁ →* G₁) (F₂ : G₂ →* G₂) :
    fixedSubgroup (F₁.prodMap F₂) = (fixedSubgroup F₁).prod (fixedSubgroup F₂) := by
  ext ⟨x₁, x₂⟩
  change (F₁ x₁, F₂ x₂) = (x₁, x₂) ↔ x₁ ∈ fixedSubgroup F₁ ∧ x₂ ∈ fixedSubgroup F₂
  simp only [Prod.mk.injEq, mem_fixedSubgroup]

/-- Canonical group isomorphism from `↥(fixedSubgroup (F₁.prodMap F₂))` onto
`↥(fixedSubgroup F₁) × ↥(fixedSubgroup F₂)`. -/
def fixedSubgroupProdMapMulEquiv (F₁ : G₁ →* G₁) (F₂ : G₂ →* G₂) :
    ↥(fixedSubgroup (F₁.prodMap F₂)) ≃* ↥(fixedSubgroup F₁) × ↥(fixedSubgroup F₂) :=
  (MulEquiv.subgroupCongr (fixedSubgroup_prodMap F₁ F₂)).trans
    ((fixedSubgroup F₁).prodEquiv (fixedSubgroup F₂))

/-- Structural unfolding equation for `MonoidHom.fixedSubgroupProdMapMulEquiv`. -/
theorem fixedSubgroupProdMapMulEquiv_def (F₁ : G₁ →* G₁) (F₂ : G₂ →* G₂) :
    F₁.fixedSubgroupProdMapMulEquiv F₂ =
      (MulEquiv.subgroupCongr (fixedSubgroup_prodMap F₁ F₂)).trans
        ((fixedSubgroup F₁).prodEquiv (fixedSubgroup F₂)) := by
  rfl

/-- First coordinate of `F₁.fixedSubgroupProdMapMulEquiv F₂` coerced to `G₁`. -/
@[simp, grind =]
theorem coe_fst_fixedSubgroupProdMapMulEquiv_apply (F₁ : G₁ →* G₁) (F₂ : G₂ →* G₂)
    (x : ↥(fixedSubgroup (F₁.prodMap F₂))) :
    ((F₁.fixedSubgroupProdMapMulEquiv F₂ x).1 : G₁) = (x : G₁ × G₂).1 := by
  rfl

/-- Second coordinate of `F₁.fixedSubgroupProdMapMulEquiv F₂` coerced to `G₂`. -/
@[simp, grind =]
theorem coe_snd_fixedSubgroupProdMapMulEquiv_apply (F₁ : G₁ →* G₁) (F₂ : G₂ →* G₂)
    (x : ↥(fixedSubgroup (F₁.prodMap F₂))) :
    ((F₁.fixedSubgroupProdMapMulEquiv F₂ x).2 : G₂) = (x : G₁ × G₂).2 := by
  rfl

/-- The inverse of `F₁.fixedSubgroupProdMapMulEquiv F₂` pairs underlying elements in
`G₁ × G₂`. -/
@[simp, grind =]
theorem coe_fixedSubgroupProdMapMulEquiv_symm_apply (F₁ : G₁ →* G₁) (F₂ : G₂ →* G₂)
    (y : ↥(fixedSubgroup F₁) × ↥(fixedSubgroup F₂)) :
    ((F₁.fixedSubgroupProdMapMulEquiv F₂).symm y : G₁ × G₂) = ((y.1 : G₁), (y.2 : G₂)) := by
  rfl

end Prod

section Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A family `x : ∀ i, G i` lies in `fixedSubgroup (MonoidHom.piMap F)` if and only if each
coordinate `x i` lies in `fixedSubgroup (F i)`. -/
theorem mem_fixedSubgroup_piMap_iff {F : ∀ i, G i →* G i} {x : ∀ i, G i} :
    x ∈ fixedSubgroup (MonoidHom.piMap F) ↔ ∀ i, x i ∈ fixedSubgroup (F i) := by
  simp only [mem_fixedSubgroup, funext_iff, MonoidHom.piMap_apply]

/-- The fixed subgroup of `MonoidHom.piMap F` equals
`Subgroup.pi Set.univ (fun i ↦ fixedSubgroup (F i))`. -/
theorem fixedSubgroup_piMap (F : ∀ i, G i →* G i) :
    fixedSubgroup (MonoidHom.piMap F) = Subgroup.pi Set.univ fun i ↦ fixedSubgroup (F i) := by
  ext x
  simp only [mem_fixedSubgroup_piMap_iff, Subgroup.mem_pi, Set.mem_univ, forall_const]

/-- Canonical group isomorphism from `↥(fixedSubgroup (MonoidHom.piMap F))` onto the indexed
product of fixed subgroups `∀ i, ↥(fixedSubgroup (F i))`. -/
def fixedSubgroupPiMapMulEquiv (F : ∀ i, G i →* G i) :
    ↥(fixedSubgroup (MonoidHom.piMap F)) ≃* ∀ i, ↥(fixedSubgroup (F i)) where
  toFun x i := ⟨(x : ∀ i, G i) i, mem_fixedSubgroup_piMap_iff.mp x.property i⟩
  invFun y := ⟨fun i ↦ (y i : G i), mem_fixedSubgroup_piMap_iff.mpr fun i ↦ (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Structural unfolding equation for `MonoidHom.fixedSubgroupPiMapMulEquiv`. -/
theorem fixedSubgroupPiMapMulEquiv_def (F : ∀ i, G i →* G i) :
    MonoidHom.fixedSubgroupPiMapMulEquiv F =
      { toFun := fun x i ↦ ⟨(x : ∀ i, G i) i, mem_fixedSubgroup_piMap_iff.mp x.property i⟩
        invFun := fun y ↦ ⟨fun i ↦ (y i : G i),
          mem_fixedSubgroup_piMap_iff.mpr fun i ↦ (y i).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

/-- Coordinatewise evaluation of `MonoidHom.fixedSubgroupPiMapMulEquiv F` in `G i`. -/
@[simp, grind =]
theorem coe_fixedSubgroupPiMapMulEquiv_apply (F : ∀ i, G i →* G i)
    (x : ↥(fixedSubgroup (MonoidHom.piMap F))) (i : ι) :
    (MonoidHom.fixedSubgroupPiMapMulEquiv F x i : G i) = (x : ∀ i, G i) i := by
  rfl

/-- Coordinatewise evaluation of `(MonoidHom.fixedSubgroupPiMapMulEquiv F).symm` in `G i`. -/
@[simp, grind =]
theorem coe_fixedSubgroupPiMapMulEquiv_symm_apply (F : ∀ i, G i →* G i)
    (y : ∀ i, ↥(fixedSubgroup (F i))) (i : ι) :
    ((MonoidHom.fixedSubgroupPiMapMulEquiv F).symm y : ∀ i, G i) i = (y i : G i) := by
  rfl

end Pi

end MonoidHom

namespace TauCeti

section Witnesses

/-- Nontrivial witness exhibiting a fixed-point-free group automorphism: on `Multiplicative ℤ`,
inversion `invMonoidHom` has trivial fixed subgroup `⊥`. -/
theorem fixedSubgroup_inv_multiplicative_int_witness :
    Nontrivial (Multiplicative ℤ) ∧
      fixedSubgroup (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ) = ⊥ := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, ?_⟩
  rw [fixedSubgroup_eq_bot_iff_fixedPointFree]
  intro g hg
  apply Multiplicative.toAdd.injective
  have hneg : -Multiplicative.toAdd g = Multiplicative.toAdd g :=
    congrArg Multiplicative.toAdd (hg : g⁻¹ = g)
  rw [toAdd_one]
  omega

/-- Nontrivial witness exhibiting a proper intermediate fixed subgroup: on `Equiv.Perm (Fin 3)`,
inner conjugation by `Equiv.swap 0 1` has fixed subgroup strictly between `⊥` and `⊤`. -/
theorem fixedSubgroup_conj_perm_fin_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      fixedSubgroup
          (MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
            Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) ≠ ⊥ ∧
      fixedSubgroup
          (MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
            Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) ≠ ⊤ := by
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_, ?_⟩
  · intro hbot
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈
        fixedSubgroup
          (MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
            Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := by
      rw [mem_fixedSubgroup]
      decide
    have hone : Equiv.swap (0 : Fin 3) 1 = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) hone
  · intro htop
    have hmem : Equiv.swap (0 : Fin 3) 2 ∈
        fixedSubgroup
          (MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
            Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) :=
      htop ▸ Subgroup.mem_top _
    rw [mem_fixedSubgroup] at hmem
    exact (by decide :
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
        Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) (Equiv.swap 0 2) ≠ Equiv.swap 0 2) hmem

end Witnesses

end TauCeti
