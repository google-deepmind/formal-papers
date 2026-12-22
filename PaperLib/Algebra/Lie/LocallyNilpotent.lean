/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Algebra.Lie.Pi.Ideals
public import TauCeti.Algebra.Lie.Pi.Subdirect

/-!
# Locally Nilpotent Lie Algebras

This module develops the structure theory of locally nilpotent Lie rings and Lie algebras over
arbitrary commutative rings:

1. **Definition and base-ring invariance**:
   - `LieAlgebra.IsLocallyNilpotent`: a Lie ring `L` is locally nilpotent when every finite
     subset `s ⊆ L` generates a nilpotent `ℤ`-Lie subalgebra `LieSubalgebra.lieSpan ℤ L s`.
   - `LieSubalgebra.toSubmodule_lieSpan_eq_span_lieSpan_int` and
     `LieSubalgebra.isNilpotent_lieSpan_iff_int`: for any commutative ring `R` and `R`-Lie
     algebra `L`, `(LieSubalgebra.lieSpan R L s).toSubmodule` equals the `R`-linear span of
     `LieSubalgebra.lieSpan ℤ L s`, and nilpotency of `LieSubalgebra.lieSpan R L s` is invariant
     under changing the base ring between `R` and `ℤ`.
   - `LieAlgebra.isLocallyNilpotent_iff`, `LieAlgebra.isLocallyNilpotent_iff_finset`, and
     `LieAlgebra.IsLocallyNilpotent.isNilpotent_lieSpan`: characterizations over any base
     commutative ring `R`.
2. **Nilpotency implication and permanence**:
   - `LieAlgebra.instIsLocallyNilpotentOfIsNilpotent`: every nilpotent (and hence every abelian)
     Lie ring is locally nilpotent.
   - `Function.Injective.lieAlgebra_isLocallyNilpotent`,
     `Function.Surjective.lieAlgebra_isLocallyNilpotent`, and `LieEquiv.isLocallyNilpotent_iff`:
     transfer along injective and surjective Lie homomorphisms and Lie equivalences.
   - Permanence instances for `LieHom.range`, `LieSubalgebra`, `LieIdeal`, quotients `L ⧸ I`,
     binary products `L × L'`, and finite products `∀ i : ι, L i` (`[Finite ι]`).
3. **Local covering, directed unions, and Noetherian collapse**:
   - `LieAlgebra.isLocallyNilpotent_of_forall_finset_le` and
     `LieAlgebra.isLocallyNilpotent_of_directed_iSup_eq_top`: local finite-subset covering and
     directed-union criteria, together with `LieSubalgebra.coe_iSup_of_directed`.
   - `LieAlgebra.isNilpotent_of_isLocallyNilpotent_of_isNoetherian` and
     `LieAlgebra.isNilpotent_iff_isLocallyNilpotent_of_isNoetherian`: over a Noetherian `R`-module
     (in particular for finite-dimensional Lie algebras over fields), local nilpotency collapses
     to nilpotency.
4. **Pointwise adjoint nilpotency and eigenvalue obstructions**:
   - `LieAlgebra.exists_ad_pow_apply_eq_zero`: for any `x, y : L` in a locally nilpotent `R`-Lie
     algebra, some iterate `(ad R L x ^ k) y` vanishes.
   - `LieAlgebra.ad_pow_apply_of_lie_eq_smul`, `LieAlgebra.eq_zero_of_lie_eq_smul_of_isUnit`,
     `LieAlgebra.eq_zero_of_lie_eq_smul_of_isDomain`, and `LieAlgebra.eq_zero_of_lie_eq_smul`:
     eigenvalue obstructions forcing `y = 0` whenever `⁅x, y⁆ = c • y` with `c` a unit, or with
     `c ≠ 0` over an integral domain on a torsion-free module (and in particular over any field).
5. **Concrete `[Nontrivial R]` witnesses**:
   - `TauCeti.heisenberg R` is nontrivial, non-abelian, and locally nilpotent.
   - `TauCeti.LieAlgebra.AffineLine R` is nontrivial and solvable yet not locally nilpotent.

## Main definitions

* `LieAlgebra.IsLocallyNilpotent`: typeclass predicate asserting that every finite subset of a
  Lie ring `L` generates a nilpotent `ℤ`-Lie subalgebra.

## Main results

* `LieSubalgebra.toSubmodule_lieSpan_eq_span_lieSpan_int`,
  `LieSubalgebra.coe_lieSpan_eq_span_lieSpan_int`, `LieSubalgebra.isNilpotent_lieSpan_iff_int`:
  base-ring invariance of generated Lie subalgebras and their nilpotency.
* `LieAlgebra.isLocallyNilpotent_iff_int`, `LieAlgebra.isLocallyNilpotent_iff_finset_int`,
  `LieAlgebra.isLocallyNilpotent_iff`, `LieAlgebra.isLocallyNilpotent_iff_finset`,
  `LieAlgebra.IsLocallyNilpotent.isNilpotent_lieSpan`,
  `LieAlgebra.IsLocallyNilpotent.isNilpotent_lieSpan_finset`: subset and `Finset`
  characterizations over `ℤ` and arbitrary commutative rings `R`.
* `LieAlgebra.instIsLocallyNilpotentOfIsNilpotent`,
  `Function.Injective.lieAlgebra_isLocallyNilpotent`,
  `Function.Surjective.lieAlgebra_isLocallyNilpotent`, `LieEquiv.isLocallyNilpotent_iff`,
  `LieHom.instIsLocallyNilpotentRange`, `LieAlgebra.instIsLocallyNilpotentLieSubalgebra`,
  `LieAlgebra.instIsLocallyNilpotentLieIdeal`, `LieAlgebra.instIsLocallyNilpotentQuotient`,
  `LieAlgebra.isLocallyNilpotent_top_iff`, `LieAlgebra.instIsLocallyNilpotentProd`,
  `LieAlgebra.isLocallyNilpotent_prod_iff`, `LieAlgebra.instIsLocallyNilpotentPi`,
  `LieAlgebra.isLocallyNilpotent_pi_iff`: nilpotency implication and permanence properties.
* `LieSubalgebra.coe_iSup_of_directed`, `LieSubalgebra.mem_iSup_of_directed`,
  `LieAlgebra.isLocallyNilpotent_of_forall_finset_le`,
  `LieAlgebra.isLocallyNilpotent_of_directed_iSup_eq_top`,
  `LieAlgebra.isNilpotent_of_isLocallyNilpotent_of_isNoetherian`,
  `LieAlgebra.isNilpotent_iff_isLocallyNilpotent_of_isNoetherian`: directed unions and Noetherian
  equivalence with nilpotency.
* `LieAlgebra.exists_ad_pow_apply_eq_zero`, `LieAlgebra.ad_pow_apply_of_lie_eq_smul`,
  `LieAlgebra.eq_zero_of_lie_eq_smul_of_isUnit`,
  `LieAlgebra.eq_zero_of_lie_eq_smul_of_isDomain`, `LieAlgebra.eq_zero_of_lie_eq_smul`:
  pointwise adjoint nilpotency and eigenvalue obstructions.
* `LieAlgebra.nontrivial_heisenberg`, `LieAlgebra.isLocallyNilpotent_heisenberg`,
  `LieAlgebra.nontrivial_and_not_isLieAbelian_and_isLocallyNilpotent_heisenberg`,
  `LieAlgebra.isSolvable_affineLine`, `LieAlgebra.not_isLocallyNilpotent_affineLine`,
  `LieAlgebra.not_isNilpotent_affineLine`,
  `LieAlgebra.nontrivial_and_isSolvable_and_not_isLocallyNilpotent_affineLine`: concrete witnesses
  over any nontrivial commutative ring `R`.

## References

* R. K. Amayo and I. Stewart, *Infinite-dimensional Lie algebras*, Noordhoff International
  Publishing, Leyden, 1974, doi:10.1007/978-94-010-2305-4.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin, 1998, ISBN 3-540-64242-0.
* E. Schenkman, *"A theory of subinvariant Lie algebras"*, *Amer. Math. J.* **73** (1951),
  no. 2, 453–474, doi:10.2307/2372187.
* D. Efimov, M. Sydorov, K. Sysak, *On maximality of some solvable and locally nilpotent
  subalgebras of the Lie algebra $W_n(K)$*, arXiv:2310.05243 (2023) (source licensed under CC BY
  4.0).

## Tags

Lie algebra, locally nilpotent, nilpotent Lie algebra, Engel condition, Heisenberg Lie algebra,
affine-line Lie algebra
-/

public section

/-! ### Base-ring invariance of generated Lie subalgebras -/

namespace LieSubalgebra

section BaseRingSpan

variable (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

private theorem lieSpan_int_subset_lieSpan (s : Set L) :
    (lieSpan ℤ L s : Set L) ⊆ (lieSpan R L s : Set L) := by
  intro x hx
  induction hx using lieSpan_induction with
  | mem y hy => exact subset_lieSpan hy
  | zero => exact (lieSpan R L s).zero_mem
  | add _ _ _ _ hu hv => exact (lieSpan R L s).add_mem hu hv
  | smul n _ _ hu => exact zsmul_mem hu n
  | lie _ _ _ _ hu hv => exact (lieSpan R L s).lie_mem hu hv

/-- For any commutative ring `R`, `R`-Lie algebra `L`, and subset `s ⊆ L`, the underlying
`R`-submodule of `LieSubalgebra.lieSpan R L s` is the `R`-linear span of
`LieSubalgebra.lieSpan ℤ L s`. -/
theorem toSubmodule_lieSpan_eq_span_lieSpan_int (s : Set L) :
    (lieSpan R L s).toSubmodule = Submodule.span R (lieSpan ℤ L s : Set L) := by
  let W : Submodule R L := Submodule.span R (lieSpan ℤ L s : Set L)
  have hlie : ∀ {x y : L}, x ∈ W → y ∈ W → ⁅x, y⁆ ∈ W := by
    intro x y hx hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem u v hu hv => exact Submodule.subset_span ((lieSpan ℤ L s).lie_mem hu hv)
    | zero_left _ _ => simp
    | zero_right _ _ => simp
    | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie]; exact W.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add]; exact W.add_mem h₁ h₂
    | smul_left c _ _ _ _ h => rw [smul_lie]; exact W.smul_mem c h
    | smul_right c _ _ _ _ h => rw [lie_smul]; exact W.smul_mem c h
  let H : LieSubalgebra R L := { W with lie_mem' := hlie }
  have hle : lieSpan R L s ≤ H :=
    lieSpan_le.mpr (subset_lieSpan.trans Submodule.subset_span)
  exact le_antisymm hle (Submodule.span_le.mpr (lieSpan_int_subset_lieSpan R s))

/-- Set-level form of `LieSubalgebra.toSubmodule_lieSpan_eq_span_lieSpan_int`. -/
theorem coe_lieSpan_eq_span_lieSpan_int (s : Set L) :
    (lieSpan R L s : Set L) = (Submodule.span R (lieSpan ℤ L s : Set L) : Set L) :=
  congrArg SetLike.coe (toSubmodule_lieSpan_eq_span_lieSpan_int R s)

private theorem val_mem_span_lowerCentralSeries_lieSpan_int (s : Set L) (k : ℕ) :
    ∀ x ∈ LieModule.lowerCentralSeries R (lieSpan R L s) (lieSpan R L s) k,
      (x : L) ∈ Submodule.span R
        (Subtype.val ''
          (LieModule.lowerCentralSeries ℤ (lieSpan ℤ L s) (lieSpan ℤ L s) k :
            Set (lieSpan ℤ L s))) := by
  set HR := lieSpan R L s
  set HZ := lieSpan ℤ L s
  induction k with
  | zero =>
    intro x _
    have himg :
        Subtype.val '' (LieModule.lowerCentralSeries ℤ HZ HZ 0 : Set HZ) = (HZ : Set L) := by
      ext y
      simp
    rw [himg, ← toSubmodule_lieSpan_eq_span_lieSpan_int R s]
    exact x.property
  | succ k ih =>
    set Uk := Submodule.span R
      (Subtype.val '' (LieModule.lowerCentralSeries ℤ HZ HZ k : Set HZ))
    set Uk1 := Submodule.span R
      (Subtype.val '' (LieModule.lowerCentralSeries ℤ HZ HZ (k + 1) : Set HZ))
    have hmem_top : ∀ a : HR, (a : L) ∈ Submodule.span R (HZ : Set L) := by
      intro a
      rw [← toSubmodule_lieSpan_eq_span_lieSpan_int R s]
      exact a.property
    have hbracket : ∀ {u v : L}, u ∈ Submodule.span R (HZ : Set L) → v ∈ Uk → ⁅u, v⁆ ∈ Uk1 := by
      intro u v hu hv
      induction hu, hv using Submodule.span_induction₂ with
      | mem_mem a b ha hb =>
        obtain ⟨b', hb', rfl⟩ := hb
        refine Submodule.subset_span ⟨⁅(⟨a, ha⟩ : HZ), b'⁆, ?_, rfl⟩
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨a, ha⟩ : HZ)) hb'
      | zero_left _ _ => simp
      | zero_right _ _ => simp
      | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie]; exact Uk1.add_mem h₁ h₂
      | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add]; exact Uk1.add_mem h₁ h₂
      | smul_left c _ _ _ _ h => rw [smul_lie]; exact Uk1.smul_mem c h
      | smul_right c _ _ _ _ h => rw [lie_smul]; exact Uk1.smul_mem c h
    intro x hx
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨a, -, b, hb, rfl⟩ := hw
      exact hbracket (hmem_top a) (ih b hb)
    | zero => exact Uk1.zero_mem
    | add _ _ _ _ h₁ h₂ => exact Uk1.add_mem h₁ h₂
    | smul c _ _ h => exact Uk1.smul_mem c h

/-- For any commutative ring `R`, `R`-Lie algebra `L`, and subset `s ⊆ L`, the `R`-Lie subalgebra
generated by `s` is nilpotent if and only if the `ℤ`-Lie subalgebra generated by `s` is
nilpotent. -/
theorem isNilpotent_lieSpan_iff_int (s : Set L) :
    LieRing.IsNilpotent (lieSpan R L s) ↔ LieRing.IsNilpotent (lieSpan ℤ L s) := by
  constructor
  · intro hR
    let inclZ : lieSpan ℤ L s →ₗ⁅ℤ⁆ lieSpan R L s :=
      { toFun := fun x ↦ ⟨x.val, lieSpan_int_subset_lieSpan R s x.property⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl
        map_lie' := Subtype.ext rfl }
    have hinj : Function.Injective inclZ := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : lieSpan R L s ↦ z.val) h)
    exact hinj.lieAlgebra_isNilpotent
  · intro hZ
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℤ (lieSpan ℤ L s) (lieSpan ℤ L s)).mp hZ
    refine (LieModule.isNilpotent_iff R (lieSpan R L s) (lieSpan R L s)).mpr
      ⟨k, (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    have hmem := val_mem_span_lowerCentralSeries_lieSpan_int R s k x hx
    have himg :
        Subtype.val ''
          (LieModule.lowerCentralSeries ℤ (lieSpan ℤ L s) (lieSpan ℤ L s) k :
            Set (lieSpan ℤ L s)) ⊆ {(0 : L)} := by
      rintro _ ⟨y, hy, rfl⟩
      have hy0 : y = 0 := by simpa [hk] using hy
      simp [hy0]
    have hzero : (x : L) ∈ (⊥ : Submodule R L) := by
      rw [← Submodule.span_singleton_eq_bot.mpr rfl]
      exact Submodule.span_mono himg hmem
    rw [Submodule.mem_bot] at hzero
    exact Subtype.ext hzero

end BaseRingSpan

end LieSubalgebra

/-! ### Definition and characterizations of locally nilpotent Lie algebras -/

namespace LieAlgebra

/-- A Lie ring `L` is *locally nilpotent* if every finite subset `s ⊆ L` generates a nilpotent
`ℤ`-Lie subalgebra `LieSubalgebra.lieSpan ℤ L s`. By `LieAlgebra.isLocallyNilpotent_iff`, for any
commutative ring `R` and `R`-Lie algebra structure on `L`, this is equivalent to nilpotency of
`LieSubalgebra.lieSpan R L s` for every finite subset `s ⊆ L`. -/
@[mk_iff isLocallyNilpotent_iff_int]
class IsLocallyNilpotent (L : Type*) [LieRing L] : Prop where
  mk_int ::
  /-- Every finite subset of `L` generates a nilpotent `ℤ`-Lie subalgebra. -/
  isNilpotent_lieSpan_int :
    ∀ s : Set L, s.Finite → LieRing.IsNilpotent (LieSubalgebra.lieSpan ℤ L s)

/-- `Finset` characterization of `LieAlgebra.IsLocallyNilpotent` over `ℤ`. -/
theorem isLocallyNilpotent_iff_finset_int (L : Type*) [LieRing L] :
    IsLocallyNilpotent L ↔
      ∀ s : Finset L, LieRing.IsNilpotent (LieSubalgebra.lieSpan ℤ L (s : Set L)) := by
  rw [isLocallyNilpotent_iff_int]
  exact ⟨fun h s ↦ h s s.finite_toSet, fun h s hs ↦ hs.coe_toFinset ▸ h hs.toFinset⟩

/-- Base-ring invariance of local nilpotency: an `R`-Lie algebra `L` is locally nilpotent if and
only if every finite subset `s ⊆ L` generates a nilpotent `R`-Lie subalgebra
`LieSubalgebra.lieSpan R L s`. -/
theorem isLocallyNilpotent_iff (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] :
    IsLocallyNilpotent L ↔
      ∀ s : Set L, s.Finite → LieRing.IsNilpotent (LieSubalgebra.lieSpan R L s) := by
  rw [isLocallyNilpotent_iff_int]
  exact forall₂_congr fun s _ ↦ (LieSubalgebra.isNilpotent_lieSpan_iff_int R s).symm

/-- `Finset` characterization of `LieAlgebra.IsLocallyNilpotent` over any commutative ring `R`. -/
theorem isLocallyNilpotent_iff_finset (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] :
    IsLocallyNilpotent L ↔
      ∀ s : Finset L, LieRing.IsNilpotent (LieSubalgebra.lieSpan R L (s : Set L)) := by
  rw [isLocallyNilpotent_iff R]
  exact ⟨fun h s ↦ h s s.finite_toSet, fun h s hs ↦ hs.coe_toFinset ▸ h hs.toFinset⟩

/-- In a locally nilpotent `R`-Lie algebra `L`, every finite subset `s ⊆ L` generates a nilpotent
`R`-Lie subalgebra. -/
theorem IsLocallyNilpotent.isNilpotent_lieSpan (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] [IsLocallyNilpotent L] {s : Set L} (hs : s.Finite) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L s) :=
  (isLocallyNilpotent_iff R).mp ‹_› s hs

/-- `Finset` specialization of `LieAlgebra.IsLocallyNilpotent.isNilpotent_lieSpan`. -/
theorem IsLocallyNilpotent.isNilpotent_lieSpan_finset (R : Type*) [CommRing R] {L : Type*}
    [LieRing L] [LieAlgebra R L] [IsLocallyNilpotent L] (s : Finset L) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L (s : Set L)) :=
  IsLocallyNilpotent.isNilpotent_lieSpan R s.finite_toSet

/-- Every nilpotent Lie ring (and hence every abelian Lie ring) is locally nilpotent. -/
instance (priority := 100) instIsLocallyNilpotentOfIsNilpotent {L : Type*} [LieRing L]
    [LieRing.IsNilpotent L] : IsLocallyNilpotent L where
  isNilpotent_lieSpan_int s _ := by
    have hinj : Function.Injective (LieSubalgebra.lieSpan ℤ L s).incl := Subtype.val_injective
    exact hinj.lieAlgebra_isNilpotent

end LieAlgebra

/-! ### Permanence under morphisms, subobjects, quotients, and finite products -/

/-- An injective `R`-Lie algebra homomorphism into a locally nilpotent Lie algebra pulls back
local nilpotency to its domain. -/
theorem Function.Injective.lieAlgebra_isLocallyNilpotent {R L' L : Type*} [CommRing R]
    [LieRing L'] [LieAlgebra R L'] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsLocallyNilpotent L] {f : L' →ₗ⁅R⁆ L} (hf : Function.Injective f) :
    LieAlgebra.IsLocallyNilpotent L' := by
  rw [LieAlgebra.isLocallyNilpotent_iff R]
  intro s hs
  have hnil : LieRing.IsNilpotent (LieSubalgebra.lieSpan R L (f '' s)) :=
    LieAlgebra.IsLocallyNilpotent.isNilpotent_lieSpan R (hs.image f)
  rw [← LieSubalgebra.map_lieSpan] at hnil
  exact (((LieSubalgebra.lieSpan R L' s).equivMapOfInjective f hf)
    |>.nilpotent_iff_equiv_nilpotent).mpr hnil

/-- A surjective `R`-Lie algebra homomorphism out of a locally nilpotent Lie algebra pushes
forward local nilpotency to its codomain. -/
theorem Function.Surjective.lieAlgebra_isLocallyNilpotent {R L' L : Type*} [CommRing R]
    [LieRing L'] [LieAlgebra R L'] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsLocallyNilpotent L'] {f : L' →ₗ⁅R⁆ L} (hf : Function.Surjective f) :
    LieAlgebra.IsLocallyNilpotent L := by
  rw [LieAlgebra.isLocallyNilpotent_iff R]
  intro s hs
  have : Finite s := hs.to_subtype
  let liftFn : s → L' := fun y ↦ (hf y.val).choose
  let t : Set L' := Set.range liftFn
  have ht : t.Finite := Set.finite_range liftFn
  have hft : f '' t = s := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      exact (hf y).choose_spec.symm ▸ hy
    · intro hz
      exact ⟨liftFn ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, (hf z).choose_spec⟩
  have hmap : (LieSubalgebra.lieSpan R L' t).map f = LieSubalgebra.lieSpan R L s := by
    rw [LieSubalgebra.map_lieSpan, hft]
  let fRes : LieSubalgebra.lieSpan R L' t →ₗ⁅R⁆ LieSubalgebra.lieSpan R L s :=
    { toFun := fun x ↦ ⟨f x.val, hmap ▸ (LieSubalgebra.mem_map f _ _).mpr ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (f.map_add x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (f.map_smul c x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (f.map_lie x.val y.val) }
  have hfRes : Function.Surjective fRes := by
    rintro ⟨y, hy⟩
    rw [← hmap, LieSubalgebra.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hnil : LieRing.IsNilpotent (LieSubalgebra.lieSpan R L' t) :=
    LieAlgebra.IsLocallyNilpotent.isNilpotent_lieSpan R ht
  exact hfRes.lieAlgebra_isNilpotent

/-- An `R`-Lie algebra equivalence preserves local nilpotency in both directions. -/
theorem LieEquiv.isLocallyNilpotent_iff {R L' L : Type*} [CommRing R]
    [LieRing L'] [LieAlgebra R L'] [LieRing L] [LieAlgebra R L] (e : L' ≃ₗ⁅R⁆ L) :
    LieAlgebra.IsLocallyNilpotent L' ↔ LieAlgebra.IsLocallyNilpotent L :=
  ⟨fun _ ↦ e.surjective.lieAlgebra_isLocallyNilpotent,
    fun _ ↦ e.injective.lieAlgebra_isLocallyNilpotent⟩

/-- The range of a Lie algebra homomorphism out of a locally nilpotent Lie algebra is locally
nilpotent. -/
instance LieHom.instIsLocallyNilpotentRange {R L' L : Type*} [CommRing R]
    [LieRing L'] [LieAlgebra R L'] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsLocallyNilpotent L'] (f : L' →ₗ⁅R⁆ L) :
    LieAlgebra.IsLocallyNilpotent f.range :=
  f.surjective_rangeRestrict.lieAlgebra_isLocallyNilpotent

namespace LieAlgebra

section PermanenceInstances

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every Lie subalgebra of a locally nilpotent Lie algebra is locally nilpotent. -/
instance instIsLocallyNilpotentLieSubalgebra [IsLocallyNilpotent L] (S : LieSubalgebra R L) :
    IsLocallyNilpotent S := by
  have hinj : Function.Injective S.incl := Subtype.val_injective
  exact hinj.lieAlgebra_isLocallyNilpotent

/-- Every Lie ideal of a locally nilpotent Lie algebra is locally nilpotent. -/
instance instIsLocallyNilpotentLieIdeal [IsLocallyNilpotent L] (I : LieIdeal R L) :
    IsLocallyNilpotent I :=
  inferInstanceAs (IsLocallyNilpotent I.toLieSubalgebra)

/-- Every quotient of a locally nilpotent Lie algebra by a Lie ideal is locally nilpotent. -/
instance instIsLocallyNilpotentQuotient [IsLocallyNilpotent L] (I : LieIdeal R L) :
    IsLocallyNilpotent (L ⧸ I) :=
  I.surjective_mkQ.lieAlgebra_isLocallyNilpotent

/-- The top Lie subalgebra `⊤ : LieSubalgebra R L` is locally nilpotent if and only if `L` is
locally nilpotent. -/
@[simp]
theorem isLocallyNilpotent_top_iff :
    IsLocallyNilpotent (⊤ : LieSubalgebra R L) ↔ IsLocallyNilpotent L :=
  (LieSubalgebra.topEquiv (R := R) (L := L)).isLocallyNilpotent_iff

end PermanenceInstances

section FiniteProducts

private theorem map_mem_lowerCentralSeries_of_lieHom {M N : Type*} [LieRing M] [LieRing N]
    (f : M →ₗ⁅ℤ⁆ N) {k : ℕ} {x : M} (hx : x ∈ LieModule.lowerCentralSeries ℤ M M k) :
    f x ∈ LieModule.lowerCentralSeries ℤ N N k :=
  LieIdeal.map_lowerCentralSeries_le k (f := f)
    (LieSubmodule.subset_lieSpan (Submodule.mem_map_of_mem hx))

private theorem isNilpotent_prod {M₁ M₂ : Type*} [LieRing M₁] [LieRing M₂]
    [LieRing.IsNilpotent M₁] [LieRing.IsNilpotent M₂] : LieRing.IsNilpotent (M₁ × M₂) := by
  obtain ⟨k₁, hk₁⟩ := (LieModule.isNilpotent_iff ℤ M₁ M₁).mp ‹_›
  obtain ⟨k₂, hk₂⟩ := (LieModule.isNilpotent_iff ℤ M₂ M₂).mp ‹_›
  refine (LieModule.isNilpotent_iff ℤ (M₁ × M₂) (M₁ × M₂)).mpr
    ⟨max k₁ k₂, (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
  have h₁ : LieModule.lowerCentralSeries ℤ M₁ M₁ (max k₁ k₂) = ⊥ :=
    eq_bot_iff.mpr (hk₁ ▸ LieModule.antitone_lowerCentralSeries ℤ M₁ M₁ (Nat.le_max_left k₁ k₂))
  have h₂ : LieModule.lowerCentralSeries ℤ M₂ M₂ (max k₁ k₂) = ⊥ :=
    eq_bot_iff.mpr (hk₂ ▸ LieModule.antitone_lowerCentralSeries ℤ M₂ M₂ (Nat.le_max_right k₁ k₂))
  have hx₁ := map_mem_lowerCentralSeries_of_lieHom (LieHom.fst ℤ M₁ M₂) hx
  have hx₂ := map_mem_lowerCentralSeries_of_lieHom (LieHom.snd ℤ M₁ M₂) hx
  rw [h₁, LieSubmodule.mem_bot] at hx₁
  rw [h₂, LieSubmodule.mem_bot] at hx₂
  exact Prod.ext hx₁ hx₂

private theorem isNilpotent_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, LieRing (M i)]
    [∀ i, LieRing.IsNilpotent (M i)] : LieRing.IsNilpotent (∀ i, M i) := by
  cases nonempty_fintype ι
  have hex : ∀ i, ∃ k, LieModule.lowerCentralSeries ℤ (M i) (M i) k = ⊥ := fun i ↦
    (LieModule.isNilpotent_iff ℤ (M i) (M i)).mp inferInstance
  choose k hk using hex
  let K : ℕ := Finset.univ.sup k
  refine (LieModule.isNilpotent_iff ℤ (∀ i, M i) (∀ i, M i)).mpr
    ⟨K, (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ funext fun i ↦ ?_⟩
  have hxi := map_mem_lowerCentralSeries_of_lieHom (LieHom.proj (R := ℤ) i) hx
  have hiK : LieModule.lowerCentralSeries ℤ (M i) (M i) K = ⊥ :=
    eq_bot_iff.mpr
      (hk i ▸ LieModule.antitone_lowerCentralSeries ℤ (M i) (M i)
        (Finset.le_sup (Finset.mem_univ i)))
  rw [hiK, LieSubmodule.mem_bot, LieHom.proj_apply] at hxi
  exact hxi

/-- The binary product `L × L'` of two locally nilpotent Lie rings is locally nilpotent. -/
instance instIsLocallyNilpotentProd {L L' : Type*} [LieRing L] [LieRing L']
    [IsLocallyNilpotent L] [IsLocallyNilpotent L'] : IsLocallyNilpotent (L × L') where
  isNilpotent_lieSpan_int s hs := by
    let H₁ := LieSubalgebra.lieSpan ℤ L (Prod.fst '' s)
    let H₂ := LieSubalgebra.lieSpan ℤ L' (Prod.snd '' s)
    have : LieRing.IsNilpotent H₁ := IsLocallyNilpotent.isNilpotent_lieSpan ℤ (hs.image Prod.fst)
    have : LieRing.IsNilpotent H₂ := IsLocallyNilpotent.isNilpotent_lieSpan ℤ (hs.image Prod.snd)
    have : LieRing.IsNilpotent (H₁ × H₂) := isNilpotent_prod
    have hmem₁ : ∀ x ∈ LieSubalgebra.lieSpan ℤ (L × L') s, x.1 ∈ H₁ := fun x hx ↦ by
      rw [show H₁ = (LieSubalgebra.lieSpan ℤ (L × L') s).map (LieHom.fst ℤ L L') from
        (LieSubalgebra.map_lieSpan (f := LieHom.fst ℤ L L')).symm]
      exact (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩
    have hmem₂ : ∀ x ∈ LieSubalgebra.lieSpan ℤ (L × L') s, x.2 ∈ H₂ := fun x hx ↦ by
      rw [show H₂ = (LieSubalgebra.lieSpan ℤ (L × L') s).map (LieHom.snd ℤ L L') from
        (LieSubalgebra.map_lieSpan (f := LieHom.snd ℤ L L')).symm]
      exact (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩
    let emb : LieSubalgebra.lieSpan ℤ (L × L') s →ₗ⁅ℤ⁆ H₁ × H₂ :=
      { toFun := fun x ↦ (⟨x.val.1, hmem₁ x.val x.property⟩, ⟨x.val.2, hmem₂ x.val x.property⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := rfl }
    have hemb : Function.Injective emb := fun x y h ↦
      Subtype.ext (Prod.ext (congrArg (fun p ↦ (p.1 : L)) h) (congrArg (fun p ↦ (p.2 : L')) h))
    exact hemb.lieAlgebra_isNilpotent

/-- A binary product `L × L'` of Lie rings is locally nilpotent if and only if both `L` and `L'`
are locally nilpotent. -/
@[simp, grind =]
theorem isLocallyNilpotent_prod_iff {L L' : Type*} [LieRing L] [LieRing L'] :
    IsLocallyNilpotent (L × L') ↔ IsLocallyNilpotent L ∧ IsLocallyNilpotent L' :=
  ⟨fun _ ↦ ⟨(LieHom.inl_injective (R := ℤ) (L₁ := L) (L₂ := L')).lieAlgebra_isLocallyNilpotent,
      (LieHom.inr_injective (R := ℤ) (L₁ := L) (L₂ := L')).lieAlgebra_isLocallyNilpotent⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Any finite product `∀ i : ι, L i` of locally nilpotent Lie rings is locally nilpotent. -/
instance instIsLocallyNilpotentPi {ι : Type*} [Finite ι] {L : ι → Type*} [∀ i, LieRing (L i)]
    [∀ i, IsLocallyNilpotent (L i)] : IsLocallyNilpotent (∀ i, L i) where
  isNilpotent_lieSpan_int s hs := by
    let H : ∀ i, LieSubalgebra ℤ (L i) := fun i ↦
      LieSubalgebra.lieSpan ℤ (L i) ((LieHom.proj (R := ℤ) i) '' s)
    have : ∀ i, LieRing.IsNilpotent (H i) := fun i ↦
      IsLocallyNilpotent.isNilpotent_lieSpan ℤ (hs.image (LieHom.proj (R := ℤ) i))
    have : LieRing.IsNilpotent (∀ i, H i) := isNilpotent_pi
    have hmem : ∀ x ∈ LieSubalgebra.lieSpan ℤ (∀ i, L i) s, ∀ i, x i ∈ H i := fun x hx i ↦ by
      rw [show H i = (LieSubalgebra.lieSpan ℤ (∀ j, L j) s).map (LieHom.proj (R := ℤ) i) from
        (LieSubalgebra.map_lieSpan (f := LieHom.proj (R := ℤ) i)).symm]
      exact (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, LieHom.proj_apply i x⟩
    let emb : LieSubalgebra.lieSpan ℤ (∀ i, L i) s →ₗ⁅ℤ⁆ ∀ i, H i :=
      { toFun := fun x i ↦ ⟨x.val i, hmem x.val x.property i⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := rfl }
    have hemb : Function.Injective emb := fun x y h ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
    exact hemb.lieAlgebra_isNilpotent

/-- A finite product `∀ i : ι, L i` of Lie rings is locally nilpotent if and only if each factor
`L i` is locally nilpotent. -/
theorem isLocallyNilpotent_pi_iff {ι : Type*} [Finite ι] {L : ι → Type*} [∀ i, LieRing (L i)] :
    IsLocallyNilpotent (∀ i, L i) ↔ ∀ i, IsLocallyNilpotent (L i) := by
  classical
  refine ⟨fun _ i ↦ ?_, fun _ ↦ inferInstance⟩
  have hinj : Function.Injective (LieHom.single ℤ L i) := fun x y h ↦ by simpa using congrFun h i
  exact hinj.lieAlgebra_isLocallyNilpotent

end FiniteProducts

end LieAlgebra

/-! ### Local covering, directed unions, and Noetherian collapse -/

namespace LieSubalgebra

/-- The carrier of the supremum of a nonempty directed family of Lie subalgebras equals the
set-theoretic union of their carriers. -/
theorem coe_iSup_of_directed {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Nonempty ι] {S : ι → LieSubalgebra R L} (hdir : Directed (· ≤ ·) S) :
    ((⨆ i, S i : LieSubalgebra R L) : Set L) = ⋃ i, (S i : Set L) := by
  let U : LieSubalgebra R L :=
    { carrier := ⋃ i, (S i : Set L)
      zero_mem' := Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (S _).zero_mem⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨k, (S k).add_mem (hik hi) (hjk hj)⟩
      smul_mem' := fun c {x} hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨i, (S i).smul_mem c hi⟩
      lie_mem' := fun {x y} hx hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨k, (S k).lie_mem (hik hi) (hjk hj)⟩ }
  have hle : (⨆ i, S i : LieSubalgebra R L) ≤ U :=
    iSup_le fun i x hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩
  exact Set.Subset.antisymm hle (Set.iUnion_subset fun i ↦ le_iSup S i)

/-- Membership in the supremum of a nonempty directed family of Lie subalgebras reduces to
membership in one member of the family. -/
theorem mem_iSup_of_directed {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Nonempty ι] {S : ι → LieSubalgebra R L} (hdir : Directed (· ≤ ·) S) {x : L} :
    x ∈ (⨆ i, S i : LieSubalgebra R L) ↔ ∃ i, x ∈ S i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hdir, Set.mem_iUnion]
  rfl

end LieSubalgebra

namespace LieAlgebra

/-- **Local covering criterion**: if every finite subset of an `R`-Lie algebra `L` is contained in
some locally nilpotent `R`-Lie subalgebra `S i`, then `L` is locally nilpotent. -/
theorem isLocallyNilpotent_of_forall_finset_le {R L ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {S : ι → LieSubalgebra R L} (hS : ∀ i, IsLocallyNilpotent (S i))
    (hcov : ∀ F : Finset L, ∃ i, (F : Set L) ⊆ S i) : IsLocallyNilpotent L := by
  rw [isLocallyNilpotent_iff_finset R]
  intro F
  obtain ⟨i, hi⟩ := hcov F
  have : IsLocallyNilpotent (S i) := hS i
  let t : Set (S i) := Subtype.val ⁻¹' (F : Set L)
  have ht : t.Finite := F.finite_toSet.preimage Subtype.val_injective.injOn
  have hmap : (LieSubalgebra.lieSpan R (S i) t).map (S i).incl =
      LieSubalgebra.lieSpan R L (F : Set L) := by
    have himg : (Subtype.val '' t : Set L) = (F : Set L) := by
      ext x
      simp only [t, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hi hx, hx⟩⟩
    rw [LieSubalgebra.map_lieSpan, LieSubalgebra.coe_incl, himg]
  have hnil : LieRing.IsNilpotent (LieSubalgebra.lieSpan R (S i) t) :=
    IsLocallyNilpotent.isNilpotent_lieSpan R ht
  let f : LieSubalgebra.lieSpan R (S i) t →ₗ⁅R⁆ LieSubalgebra.lieSpan R L (F : Set L) :=
    { toFun := fun x ↦
        ⟨(x.val : L), hmap ▸ (LieSubalgebra.mem_map (S i).incl _ _).mpr ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← hmap, LieSubalgebra.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact hf.lieAlgebra_isNilpotent

/-- **Directed-union criterion**: if `L` is the supremum of a nonempty directed family of locally
nilpotent `R`-Lie subalgebras `S i`, then `L` is locally nilpotent. -/
theorem isLocallyNilpotent_of_directed_iSup_eq_top {R L ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Nonempty ι] {S : ι → LieSubalgebra R L} (hdir : Directed (· ≤ ·) S)
    (htop : ⨆ i, S i = ⊤) (hS : ∀ i, IsLocallyNilpotent (S i)) : IsLocallyNilpotent L := by
  classical
  refine isLocallyNilpotent_of_forall_finset_le hS fun F ↦ ?_
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert a F _ ih =>
    have ha : a ∈ (⨆ i, S i : LieSubalgebra R L) := htop.symm ▸ LieSubalgebra.mem_top a
    obtain ⟨i₁, hi₁⟩ := (LieSubalgebra.mem_iSup_of_directed hdir).mp ha
    obtain ⟨i₂, hi₂⟩ := ih
    obtain ⟨k, hk₁, hk₂⟩ := hdir i₁ i₂
    refine ⟨k, ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (hk₁ hi₁) (hi₂.trans hk₂)

/-- **Noetherian collapse**: every locally nilpotent `R`-Lie algebra `L` that is Noetherian as an
`R`-module (in particular any finite-dimensional locally nilpotent Lie algebra over a field) is
nilpotent. -/
theorem isNilpotent_of_isLocallyNilpotent_of_isNoetherian (R : Type*) [CommRing R] {L : Type*}
    [LieRing L] [LieAlgebra R L] [IsNoetherian R L] [IsLocallyNilpotent L] :
    LieRing.IsNilpotent L := by
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian (⊤ : Submodule R L)
  have htop : LieSubalgebra.lieSpan R L (F : Set L) = ⊤ := by
    rw [← LieSubalgebra.toSubmodule_eq_top, eq_top_iff, ← hF]
    exact LieSubalgebra.submodule_span_le_lieSpan
  have hnil : LieRing.IsNilpotent (LieSubalgebra.lieSpan R L (F : Set L)) :=
    IsLocallyNilpotent.isNilpotent_lieSpan_finset R F
  rw [htop] at hnil
  exact (LieSubalgebra.topEquiv (R := R) (L := L)).nilpotent_iff_equiv_nilpotent.mp hnil

/-- Over a Noetherian `R`-module `L`, nilpotency and local nilpotency of `L` coincide. -/
theorem isNilpotent_iff_isLocallyNilpotent_of_isNoetherian (R : Type*) [CommRing R] {L : Type*}
    [LieRing L] [LieAlgebra R L] [IsNoetherian R L] :
    LieRing.IsNilpotent L ↔ IsLocallyNilpotent L :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isNilpotent_of_isLocallyNilpotent_of_isNoetherian R⟩

end LieAlgebra

/-! ### Pointwise adjoint nilpotency and eigenvalue obstructions -/

namespace LieAlgebra

section AdjointAndEigenvalues

private theorem coe_ad_pow_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (H : LieSubalgebra R L) (u v : H) (n : ℕ) :
    (((ad R H u ^ n) v : H) : L) = (ad R L (u : L) ^ n) (v : L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ad_apply, ad_apply,
      LieSubalgebra.coe_bracket, ih]

/-- **Pointwise adjoint nilpotency**: in a locally nilpotent `R`-Lie algebra `L`, for every pair
of elements `x, y : L` there exists `k : ℕ` such that `(ad R L x ^ k) y = 0`. -/
theorem exists_ad_pow_apply_eq_zero (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] [IsLocallyNilpotent L] (x y : L) :
    ∃ k : ℕ, (ad R L x ^ k) y = 0 := by
  let H : LieSubalgebra R L := LieSubalgebra.lieSpan R L ({x, y} : Set L)
  have hfin : ({x, y} : Set L).Finite := (Set.finite_singleton y).insert x
  have : LieRing.IsNilpotent H := IsLocallyNilpotent.isNilpotent_lieSpan R hfin
  obtain ⟨k, hk⟩ := nilpotent_ad_of_nilpotent_algebra R H
  let x' : H := ⟨x, LieSubalgebra.subset_lieSpan (by simp)⟩
  let y' : H := ⟨y, LieSubalgebra.subset_lieSpan (by simp)⟩
  refine ⟨k, ?_⟩
  rw [← coe_ad_pow_apply H x' y' k, hk x', LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- If `⁅x, y⁆ = c • y` in an `R`-Lie algebra `L`, then `(ad R L x ^ k) y = (c ^ k) • y` for all
`k : ℕ`. -/
theorem ad_pow_apply_of_lie_eq_smul {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {x y : L} {c : R} (hxy : ⁅x, y⁆ = c • y) (k : ℕ) :
    (ad R L x ^ k) y = (c ^ k) • y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ad_apply, lie_smul, hxy, smul_smul, pow_succ]

/-- **Unit-eigenvalue obstruction**: if `⁅x, y⁆ = c • y` in a locally nilpotent `R`-Lie algebra
`L` and `c` is a unit in `R`, then `y = 0`. -/
theorem eq_zero_of_lie_eq_smul_of_isUnit {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsLocallyNilpotent L] {x y : L} {c : R} (hxy : ⁅x, y⁆ = c • y) (hc : IsUnit c) :
    y = 0 := by
  obtain ⟨k, hk⟩ := exists_ad_pow_apply_eq_zero R x y
  rw [ad_pow_apply_of_lie_eq_smul hxy k] at hk
  obtain ⟨u, hu⟩ := hc.pow k
  rw [← hu] at hk
  simpa [smul_smul] using congrArg ((↑u⁻¹ : R) • ·) hk

/-- **Domain torsion-free eigenvalue obstruction**: if `⁅x, y⁆ = c • y` with `c ≠ 0` in a locally
nilpotent `R`-Lie algebra `L` that is `R`-torsion-free over an integral domain `R`, then `y = 0`. -/
theorem eq_zero_of_lie_eq_smul_of_isDomain {R L : Type*} [CommRing R] [IsDomain R] [LieRing L]
    [LieAlgebra R L] [Module.IsTorsionFree R L] [IsLocallyNilpotent L] {x y : L} {c : R}
    (hxy : ⁅x, y⁆ = c • y) (hc : c ≠ 0) : y = 0 := by
  obtain ⟨k, hk⟩ := exists_ad_pow_apply_eq_zero R x y
  rw [ad_pow_apply_of_lie_eq_smul hxy k] at hk
  exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k hc)

/-- **Field eigenvalue obstruction**: over a field `K`, if `⁅x, y⁆ = c • y` with `c ≠ 0` in a
locally nilpotent `K`-Lie algebra `L`, then `y = 0`. -/
theorem eq_zero_of_lie_eq_smul {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsLocallyNilpotent L] {x y : L} {c : K} (hxy : ⁅x, y⁆ = c • y) (hc : c ≠ 0) :
    y = 0 :=
  eq_zero_of_lie_eq_smul_of_isUnit hxy (IsUnit.mk0 c hc)

end AdjointAndEigenvalues

end LieAlgebra

/-! ### Concrete nontrivial witnesses: Heisenberg and affine-line Lie algebras -/

namespace LieAlgebra

/-- Over any nontrivial commutative ring `R`, the `3`-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg R` is nontrivial. -/
theorem nontrivial_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (TauCeti.heisenberg R) :=
  ⟨⟨TauCeti.heisenbergZ R, 0, TauCeti.heisenbergZ_ne_zero⟩⟩

/-- The `3`-dimensional Heisenberg Lie algebra `TauCeti.heisenberg R` is locally nilpotent over
every commutative ring `R`. -/
theorem isLocallyNilpotent_heisenberg (R : Type*) [CommRing R] :
    IsLocallyNilpotent (TauCeti.heisenberg R) :=
  inferInstance

/-- **Positive non-abelian witness**: over any nontrivial commutative ring `R`,
`TauCeti.heisenberg R` is nontrivial, not abelian, and locally nilpotent. -/
theorem nontrivial_and_not_isLieAbelian_and_isLocallyNilpotent_heisenberg
    (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (TauCeti.heisenberg R) ∧ ¬ IsLieAbelian (TauCeti.heisenberg R) ∧
      IsLocallyNilpotent (TauCeti.heisenberg R) :=
  ⟨nontrivial_heisenberg R, TauCeti.not_isLieAbelian_heisenberg R, inferInstance⟩

/-- Over every commutative ring `R`, the `2`-dimensional affine-line Lie algebra
`TauCeti.LieAlgebra.AffineLine R` is solvable (its second derived ideal vanishes). -/
theorem isSolvable_affineLine (R : Type*) [CommRing R] :
    IsSolvable (TauCeti.LieAlgebra.AffineLine R) := by
  have h1 : derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 1 ≤
      TauCeti.LieAlgebra.AffineLine.translationIdeal R := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    exact fun u _ v _ ↦
      TauCeti.LieAlgebra.AffineLine.mem_translationIdeal.mpr
        (TauCeti.LieAlgebra.AffineLine.fst_lie u v)
  have h2 : derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 2 = ⊥ := by
    rw [eq_bot_iff]
    change ⁅derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 1,
      derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 1⁆ ≤ ⊥
    exact (LieSubmodule.mono_lie h1 h1).trans
      TauCeti.LieAlgebra.AffineLine.lie_translationIdeal_translationIdeal.le
  exact IsSolvable.mk h2

/-- **Negative witness**: over any nontrivial commutative ring `R`, the solvable `2`-dimensional
affine-line Lie algebra `TauCeti.LieAlgebra.AffineLine R` is not locally nilpotent, obstructed by
the unit-eigenvalue bracket `⁅dilation R, translation R⁆ = translation R`. -/
theorem not_isLocallyNilpotent_affineLine (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLocallyNilpotent (TauCeti.LieAlgebra.AffineLine R) := by
  intro hln
  have hlie :
      ⁅TauCeti.LieAlgebra.AffineLine.dilation R, TauCeti.LieAlgebra.AffineLine.translation R⁆ =
        (1 : R) • TauCeti.LieAlgebra.AffineLine.translation R := by
    rw [one_smul]
    exact TauCeti.LieAlgebra.AffineLine.lie_dilation_translation
  exact TauCeti.LieAlgebra.AffineLine.translation_ne_zero R
    (eq_zero_of_lie_eq_smul_of_isUnit hlie isUnit_one)

/-- Over any nontrivial commutative ring `R`, `TauCeti.LieAlgebra.AffineLine R` is not nilpotent. -/
theorem not_isNilpotent_affineLine (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ LieRing.IsNilpotent (TauCeti.LieAlgebra.AffineLine R) := fun _ ↦
  not_isLocallyNilpotent_affineLine R inferInstance

/-- **Solvable non-locally-nilpotent witness**: over any nontrivial commutative ring `R`,
`TauCeti.LieAlgebra.AffineLine R` is nontrivial and solvable yet not locally nilpotent. -/
theorem nontrivial_and_isSolvable_and_not_isLocallyNilpotent_affineLine
    (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (TauCeti.LieAlgebra.AffineLine R) ∧
      IsSolvable (TauCeti.LieAlgebra.AffineLine R) ∧
      ¬ IsLocallyNilpotent (TauCeti.LieAlgebra.AffineLine R) :=
  ⟨inferInstance, isSolvable_affineLine R, not_isLocallyNilpotent_affineLine R⟩

end LieAlgebra
