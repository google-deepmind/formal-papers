module

public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Frattini Subalgebra of a Lie Algebra

This module defines the Frattini subalgebra `LieAlgebra.frattini R L` of a Lie algebra `L` over
a commutative ring `R` as the infimum of all maximal proper Lie subalgebras (`IsCoatom M`),
develops its lattice, non-generating, surjective-pullback, equivalence-transport, abelian, and
derived-ideal containment APIs, proves **Marshall's theorem (1967)** for nilpotent Lie algebras
(together with the derived-quotient abelianity criterion), and verifies concrete witnesses on the
`3`-dimensional Heisenberg Lie algebra and the `2`-dimensional non-nilpotent solvable affine-line
Lie algebra.

## Main declarations

* `LieAlgebra.frattini`: the Frattini subalgebra `sInf { M : LieSubalgebra R L | IsCoatom M }`.
* `LieAlgebra.frattini_def`, `LieAlgebra.mem_frattini_iff`,
  `LieAlgebra.frattini_le_of_isCoatom`, `LieAlgebra.le_frattini_iff`,
  `LieAlgebra.frattini_nongenerating`, `LieAlgebra.frattini_le_comap_of_surjective`,
  `LieAlgebra.map_frattini_le_of_surjective`, `LieEquiv.map_frattini`:
  basic lattice, non-generation, homomorphism, and equivalence transport API.
* `LieAlgebra.frattini_eq_bot_of_isLieAbelian`, `LieAlgebra.frattini_le_derivedSeries_one`:
  vanishing for abelian Lie algebras and containment in the derived ideal over any field.
* `LieAlgebra.forall_lie_mem_of_isCoatom`, `LieAlgebra.finrank_quotient_of_isCoatom`,
  `LieAlgebra.derivedSeries_one_le_of_isCoatom`, `LieAlgebra.frattini_eq_derivedSeries_one`,
  `LieAlgebra.frattiniIdeal`, `LieAlgebra.frattiniIdeal_eq_derivedSeries_one`,
  `LieAlgebra.isLieAbelian_of_finrank_quot_derivedSeries_le_one`,
  `LieAlgebra.two_le_finrank_quot_derivedSeries_of_isNilpotent`,
  `LieAlgebra.three_le_finrank_of_isNilpotent`:
  Marshall's theorem (every maximal subalgebra of a nilpotent Lie algebra is a Lie ideal of
  codimension `1` over a field, and `frattini k L = derivedSeries k L 1`) and nilpotent
  nonabelian dimension lower bounds.
* `LieAlgebra.frattini_heisenberg_eq_center`, `LieAlgebra.finrank_frattini_heisenberg`:
  computation of the Frattini subalgebra of `TauCeti.heisenberg k` as its `1`-dimensional center.
* `TauCeti.LieAlgebra.AffineLine.frattini_eq_bot`,
  `TauCeti.LieAlgebra.AffineLine.derivedSeries_one_ne_bot`,
  `TauCeti.LieAlgebra.AffineLine.frattini_ne_derivedSeries_one`,
  `TauCeti.LieAlgebra.AffineLine.not_isNilpotent`:
  sharpness witness on `TauCeti.LieAlgebra.AffineLine k` showing nilpotency cannot be dropped.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

namespace LieAlgebra

section Basic

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The Frattini subalgebra** of a Lie algebra `L` over `R`: the intersection `sInf` of all
maximal proper Lie subalgebras of `L`. -/
def frattini : LieSubalgebra R L :=
  sInf { M : LieSubalgebra R L | IsCoatom M }

/-- Definitional unfolding of `LieAlgebra.frattini` as the infimum of all coatoms of
`LieSubalgebra R L`. -/
theorem frattini_def : frattini R L = sInf { M : LieSubalgebra R L | IsCoatom M } := by rfl

variable {R L}

/-- An element belongs to the Frattini subalgebra iff it lies in every maximal proper Lie
subalgebra. -/
@[simp, grind =]
theorem mem_frattini_iff {x : L} :
    x ∈ frattini R L ↔ ∀ M : LieSubalgebra R L, IsCoatom M → x ∈ M := by
  rw [frattini_def, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

/-- The Frattini subalgebra is contained in every maximal proper Lie subalgebra. -/
theorem frattini_le_of_isCoatom {M : LieSubalgebra R L} (hM : IsCoatom M) :
    frattini R L ≤ M := by
  rw [frattini_def]
  exact sInf_le hM

/-- A Lie subalgebra is contained in the Frattini subalgebra iff it is contained in every maximal
proper Lie subalgebra. -/
theorem le_frattini_iff {H : LieSubalgebra R L} :
    H ≤ frattini R L ↔ ∀ M : LieSubalgebra R L, IsCoatom M → H ≤ M := by
  rw [frattini_def]
  exact le_sInf_iff

/-- **Non-generation property of the Frattini subalgebra**: in a coatomic subalgebra lattice (for
instance, any Noetherian or finite-dimensional Lie algebra), if `H ⊔ frattini R L = ⊤`, then
`H = ⊤`. -/
theorem frattini_nongenerating [IsCoatomic (LieSubalgebra R L)] {H : LieSubalgebra R L}
    (h : H ⊔ frattini R L = ⊤) : H = ⊤ := by
  rcases IsCoatomic.eq_top_or_exists_le_coatom H with rfl | ⟨M, hM, hHM⟩
  · rfl
  · have hle : H ⊔ frattini R L ≤ M := sup_le hHM (frattini_le_of_isCoatom hM)
    rw [h, top_le_iff] at hle
    exact absurd hle hM.1

/-- Pullback along a surjective Lie algebra homomorphism preserves maximal proper Lie
subalgebras. -/
theorem isCoatom_comap_of_surjective {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) {M : LieSubalgebra R L'} (hM : IsCoatom M) :
    IsCoatom (M.comap f) := by
  refine ⟨fun htop ↦ hM.1 (eq_top_iff.mpr fun y _ ↦ ?_), fun K hMK ↦ eq_top_iff.mpr fun w _ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ M.comap f := htop ▸ LieSubalgebra.mem_top x
    exact (LieSubalgebra.mem_comap (K₂ := M) (f := f)).mp hx
  · have hlt : M < K.map f := by
      refine lt_of_le_of_ne (fun y hy ↦ ?_) (fun heq ↦ ?_)
      · obtain ⟨x, rfl⟩ := hf y
        exact (LieSubalgebra.mem_map f K (f x)).mpr ⟨x, hMK.le hy, rfl⟩
      · obtain ⟨x, hxK, hxM⟩ := exists_mem_notMem_of_lt hMK
        have hfx : f x ∈ M := heq ▸ (LieSubalgebra.mem_map f K (f x)).mpr ⟨x, hxK, rfl⟩
        exact hxM hfx
    have hmap : K.map f = ⊤ := hM.2 (K.map f) hlt
    have hfw : f w ∈ K.map f := hmap ▸ LieSubalgebra.mem_top (f w)
    obtain ⟨k, hkK, hfk⟩ := (LieSubalgebra.mem_map f K (f w)).mp hfw
    have hsub : w - k ∈ M.comap f := by
      rw [LieSubalgebra.mem_comap, map_sub, hfk, sub_self]
      exact M.zero_mem
    have hadd : (w - k) + k ∈ K := K.add_mem (hMK.le hsub) hkK
    simpa [sub_add_cancel] using hadd

/-- Under a surjective Lie algebra homomorphism `f : L →ₗ⁅R⁆ L'`, the Frattini subalgebra of `L`
maps into the Frattini subalgebra of `L'`. -/
theorem frattini_le_comap_of_surjective {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) :
    frattini R L ≤ (frattini R L').comap f := by
  intro x hx
  rw [LieSubalgebra.mem_comap, mem_frattini_iff]
  intro M hM
  exact (mem_frattini_iff.mp hx) (M.comap f) (isCoatom_comap_of_surjective hf hM)

/-- Image form of `LieAlgebra.frattini_le_comap_of_surjective`: for surjective `f : L →ₗ⁅R⁆ L'`,
`(frattini R L).map f ≤ frattini R L'`. -/
theorem map_frattini_le_of_surjective {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) :
    (frattini R L).map f ≤ frattini R L' :=
  LieSubalgebra.map_le_iff_le_comap.mpr (frattini_le_comap_of_surjective hf)

end Basic

end LieAlgebra

namespace LieEquiv

/-- A Lie algebra equivalence transports the Frattini subalgebra onto the Frattini subalgebra of
the target. -/
@[simp]
theorem map_frattini {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    (LieAlgebra.frattini R L).map e.toLieHom = LieAlgebra.frattini R L' := by
  refine le_antisymm (LieAlgebra.map_frattini_le_of_surjective e.surjective) ?_
  intro y hy
  rw [LieSubalgebra.mem_map]
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  have hsymm := LieAlgebra.frattini_le_comap_of_surjective (f := e.symm.toLieHom) e.symm.surjective
  exact hsymm hy

/-- Pulling back the Frattini subalgebra along a Lie algebra equivalence gives the Frattini
subalgebra of the source. -/
theorem comap_frattini {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    (LieAlgebra.frattini R L').comap e.toLieHom = LieAlgebra.frattini R L := by
  ext x
  rw [LieSubalgebra.mem_comap, ← e.map_frattini, LieSubalgebra.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

end LieEquiv

private lemma isCoatom_of_isCoatom_toSubmodule {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {M : LieSubalgebra R L} (hM : IsCoatom M.toSubmodule) :
    IsCoatom M := by
  refine ⟨fun h ↦ hM.1 (by simp [h]), fun K hMK ↦ ?_⟩
  have hlt : M.toSubmodule < K.toSubmodule :=
    lt_of_le_of_ne hMK.le fun h ↦ hMK.ne (LieSubalgebra.toSubmodule_injective h)
  exact LieSubalgebra.toSubmodule_injective (hM.2 K.toSubmodule hlt)

namespace LieAlgebra

section AbelianAndDerived

private lemma isLieAbelian_quot_derivedSeries_one (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsLieAbelian (L ⧸ derivedSeries R L 1) where
  trivial u v := by
    obtain ⟨x, rfl⟩ := (derivedSeries R L 1).surjective_mkQ u
    obtain ⟨y, rfl⟩ := (derivedSeries R L 1).surjective_mkQ v
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- **The Frattini subalgebra of any abelian Lie algebra over a field vanishes.** -/
@[simp]
theorem frattini_eq_bot_of_isLieAbelian (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [IsLieAbelian L] : frattini k L = ⊥ := by
  rw [LieSubalgebra.eq_bot_iff]
  intro x hx
  by_contra hx0
  obtain ⟨f, hfx⟩ := Module.Projective.exists_dual_ne_zero k hx0
  have hsurj : Function.Surjective f := fun c ↦
    ⟨(c / f x) • x, by simp [div_mul_cancel₀ _ hfx]⟩
  have hker : IsCoatom (LinearMap.ker f) := LinearMap.isCoatom_ker_of_surjective hsurj
  let M : LieSubalgebra k L :=
    { LinearMap.ker f with
      lie_mem' := fun {a b} _ _ ↦ by
        rw [trivial_lie_zero]
        exact (LinearMap.ker f).zero_mem }
  have hM : IsCoatom M := isCoatom_of_isCoatom_toSubmodule hker
  have hxM : x ∈ M := mem_frattini_iff.mp hx M hM
  exact hfx (LinearMap.mem_ker.mp hxM)

/-- Over any field `k`, the Frattini subalgebra of an arbitrary `k`-Lie algebra `L` is contained in
its derived ideal `derivedSeries k L 1`. -/
theorem frattini_le_derivedSeries_one (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] :
    frattini k L ≤ (derivedSeries k L 1).toLieSubalgebra := by
  let _ : IsLieAbelian (L ⧸ derivedSeries k L 1) := isLieAbelian_quot_derivedSeries_one k L
  have hle := frattini_le_comap_of_surjective (derivedSeries k L 1).surjective_mkQ
  rw [frattini_eq_bot_of_isLieAbelian k (L ⧸ derivedSeries k L 1)] at hle
  intro x hx
  have hmem := hle hx
  rw [LieSubalgebra.mem_comap, LieSubalgebra.mem_bot, LieIdeal.mkQ_eq_zero] at hmem
  exact hmem

end AbelianAndDerived

section Marshall

/-- **First part of Marshall's theorem**: in any nilpotent Lie algebra over a commutative ring,
every maximal proper Lie subalgebra `M` is a Lie ideal. -/
theorem forall_lie_mem_of_isCoatom {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] {M : LieSubalgebra R L} (hM : IsCoatom M) (x : L) {y : L}
    (hy : y ∈ M) : ⁅x, y⁆ ∈ M := by
  let _ : LieRing.IsNilpotent (⊤ : LieIdeal R L) :=
    (LieIdeal.topEquiv (R := R) (L := L)).nilpotent_iff_equiv_nilpotent.mpr inferInstance
  have hlt : M.toSubmodule < (⊤ : LieIdeal R L).toSubmodule :=
    lt_top_iff_ne_top.mpr fun h ↦ hM.1 (LieSubalgebra.toSubmodule_eq_top M |>.mp h)
  obtain ⟨z, -, hzM, hzm⟩ := LieIdeal.exists_mem_notMem_lie_mem_of_lt (⊤ : LieIdeal R L) hlt
  have hznorm : z ∈ M.normalizer :=
    (M.mem_normalizer_iff z).mpr fun w _ ↦ hzm w (LieSubmodule.mem_top w)
  have hlt_norm : M < M.normalizer :=
    lt_of_le_of_ne M.le_normalizer fun heq ↦ hzM (heq ▸ hznorm)
  have hnorm_top : M.normalizer = ⊤ := hM.2 M.normalizer hlt_norm
  exact M.ideal_in_normalizer (hnorm_top ▸ LieSubalgebra.mem_top x) hy

private def idealOfIsCoatom {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] {M : LieSubalgebra R L} (hM : IsCoatom M) : LieIdeal R L where
  __ := M.toSubmodule
  lie_mem {x _} hy := forall_lie_mem_of_isCoatom hM x hy

private lemma exists_span_top_quot_idealOfIsCoatom {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [LieRing.IsNilpotent L] {M : LieSubalgebra k L} (hM : IsCoatom M) :
    ∃ q : L ⧸ idealOfIsCoatom hM,
      q ≠ 0 ∧ (⊤ : Submodule k (L ⧸ idealOfIsCoatom hM)) = k ∙ q := by
  let I := idealOfIsCoatom hM
  obtain ⟨x, -, hxM⟩ := exists_mem_notMem_of_lt hM.lt_top
  let q : L ⧸ I := I.mkQ x
  have hq : q ≠ 0 := fun hq0 ↦ hxM ((I.mkQ_eq_zero).mp hq0)
  let KQ : LieSubalgebra k (L ⧸ I) := LieSubalgebra.lieSpan k (L ⧸ I) {q}
  let K : LieSubalgebra k L := KQ.comap I.mkQ
  have hMK : M ≤ K := fun y hy ↦ by
    change I.mkQ y ∈ KQ
    have hyI : y ∈ I := hy
    rw [(I.mkQ_eq_zero).mpr hyI]
    exact KQ.zero_mem
  have hxK : x ∈ K := by
    change I.mkQ x ∈ KQ
    exact LieSubalgebra.subset_lieSpan (Set.mem_singleton q)
  have hlt : M < K := lt_of_le_of_ne hMK fun heq ↦ hxM (heq ▸ hxK)
  have hKtop : K = ⊤ := hM.2 K hlt
  have hKQtop : KQ = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨w, rfl⟩ := I.surjective_mkQ z
    have hwK : w ∈ K := hKtop ▸ LieSubalgebra.mem_top w
    exact hwK
  have hspan : (KQ : Submodule k (L ⧸ I)) = k ∙ q :=
    LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun a ha b hb ↦ by
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb, lie_self]
  refine ⟨q, hq, ?_⟩
  rw [← hspan, hKQtop, LieSubalgebra.top_toSubmodule]

/-- **Second part of Marshall's theorem**: in a nilpotent Lie algebra over a field `k`, every
maximal proper Lie subalgebra `M` has codimension `1`. -/
theorem finrank_quotient_of_isCoatom {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing.IsNilpotent L] {M : LieSubalgebra k L} (hM : IsCoatom M) :
    Module.finrank k (L ⧸ M.toSubmodule) = 1 := by
  let I := idealOfIsCoatom hM
  obtain ⟨q, hq, htop⟩ := exists_span_top_quot_idealOfIsCoatom hM
  change Module.finrank k (L ⧸ I) = 1
  rw [← finrank_top k (L ⧸ I), htop, finrank_span_singleton hq]

/-- Every maximal proper Lie subalgebra of a nilpotent Lie algebra over a field contains the
first derived ideal `derivedSeries k L 1`. -/
theorem derivedSeries_one_le_of_isCoatom {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing.IsNilpotent L] {M : LieSubalgebra k L} (hM : IsCoatom M) :
    (derivedSeries k L 1).toLieSubalgebra ≤ M := by
  let I := idealOfIsCoatom hM
  obtain ⟨q, _, htop⟩ := exists_span_top_quot_idealOfIsCoatom hM
  have hle : derivedSeries k L 1 ≤ I := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [← LieIdeal.mkQ_eq_zero, LieHom.map_lie]
    have hxq : I.mkQ x ∈ k ∙ q := htop ▸ Submodule.mem_top
    have hyq : I.mkQ y ∈ k ∙ q := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxq
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hyq
    rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  exact hle

/-- In a nilpotent Lie algebra over a field `k`, the first derived ideal is contained in the
Frattini subalgebra. -/
theorem derivedSeries_one_le_frattini (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing.IsNilpotent L] :
    (derivedSeries k L 1).toLieSubalgebra ≤ frattini k L :=
  le_frattini_iff.mpr fun _ hM ↦ derivedSeries_one_le_of_isCoatom hM

/-- **Marshall's theorem (1967)**: for any nilpotent Lie algebra `L` over a field `k`, the
Frattini subalgebra coincides with the first derived ideal `derivedSeries k L 1`. -/
theorem frattini_eq_derivedSeries_one (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing.IsNilpotent L] :
    frattini k L = (derivedSeries k L 1).toLieSubalgebra :=
  le_antisymm (frattini_le_derivedSeries_one k L) (derivedSeries_one_le_frattini k L)

/-- For a nilpotent Lie algebra `L` over a commutative ring `R`, the Frattini subalgebra is a
Lie ideal of `L`, packaged as `LieIdeal R L`. -/
def frattiniIdeal (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] : LieIdeal R L where
  __ := (frattini R L).toSubmodule
  lie_mem {x _} hy :=
    mem_frattini_iff.mpr fun M hM ↦
      forall_lie_mem_of_isCoatom hM x (mem_frattini_iff.mp hy M hM)

/-- Underlying Lie subalgebra of `LieAlgebra.frattiniIdeal`. -/
@[simp]
theorem toLieSubalgebra_frattiniIdeal (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] :
    (frattiniIdeal R L).toLieSubalgebra = frattini R L := by
  ext x
  rfl

/-- Membership in `LieAlgebra.frattiniIdeal` coincides with membership in `LieAlgebra.frattini`. -/
@[simp, grind =]
theorem mem_frattiniIdeal_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] {x : L} :
    x ∈ frattiniIdeal R L ↔ x ∈ frattini R L :=
  Iff.rfl

/-- **Marshall's theorem (1967), ideal form**: for any nilpotent Lie algebra `L` over a field `k`,
the Frattini ideal coincides with `derivedSeries k L 1`. -/
theorem frattiniIdeal_eq_derivedSeries_one (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing.IsNilpotent L] :
    frattiniIdeal k L = derivedSeries k L 1 := by
  apply LieSubmodule.toSubmodule_injective
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    toLieSubalgebra_frattiniIdeal, frattini_eq_derivedSeries_one]

/-- A finite-dimensional nilpotent Lie algebra `L` whose derived quotient `L ⧸ derivedSeries k L 1`
has dimension at most `1` is abelian (since a single generator together with `frattini k L =
derivedSeries k L 1` generates `L`, so `frattini_nongenerating` forces `L` to be generated by one
element). -/
theorem isLieAbelian_of_finrank_quot_derivedSeries_le_one (k L : Type*) [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [LieRing.IsNilpotent L]
    (hdim : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) ≤ 1) :
    IsLieAbelian L := by
  have hcoat : IsCoatomic (LieSubalgebra k L) := by
    rw [isCoatomic_iff]
    intro H
    by_cases hH : H = ⊤
    · exact Or.inl hH
    · refine Or.inr ?_
      let P : ℕ → Prop := fun d ↦
        ∃ M : LieSubalgebra k L, H ≤ M ∧ M ≠ ⊤ ∧ Module.finrank k L - Module.finrank k M = d
      have hP : ∃ d, P d := ⟨_, H, le_rfl, hH, rfl⟩
      classical
      let d₀ := Nat.find hP
      obtain ⟨M, hHM, hMtop, hd₀⟩ := Nat.find_spec hP
      refine ⟨M, ⟨hMtop, fun K hMK ↦ ?_⟩, hHM⟩
      by_contra hKtop
      have hlt : M.toSubmodule < K.toSubmodule :=
        lt_of_le_of_ne hMK.le fun h ↦ hMK.ne (LieSubalgebra.toSubmodule_injective h)
      have hfin_lt : Module.finrank k M < Module.finrank k K :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hfin_le : Module.finrank k K ≤ Module.finrank k L := Submodule.finrank_le K.toSubmodule
      have hd_lt : Module.finrank k L - Module.finrank k K < d₀ := by omega
      exact Nat.find_min hP hd_lt ⟨K, le_trans hHM hMK.le, hKtop, rfl⟩
  have hsub : ∃ x : L, LieSubalgebra.lieSpan k L {x} ⊔ frattini k L = ⊤ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
    · have htop : (derivedSeries k L 1).toSubmodule = ⊤ := by
        rw [← Submodule.Quotient.subsingleton_iff]
        exact Module.finrank_zero_iff.mp h0
      refine ⟨0, ?_⟩
      rw [eq_top_iff]
      intro y _
      refine (le_sup_right : frattini k L ≤ LieSubalgebra.lieSpan k L {0} ⊔ frattini k L) ?_
      rw [frattini_eq_derivedSeries_one]
      change y ∈ (derivedSeries k L 1).toSubmodule
      rw [htop]
      exact Submodule.mem_top
    · obtain ⟨q, _, hqspan⟩ := finrank_eq_one_iff'.mp h1
      obtain ⟨x, rfl⟩ := (derivedSeries k L 1).surjective_mkQ q
      refine ⟨x, eq_top_iff.mpr fun y _ ↦ ?_⟩
      obtain ⟨a, ha⟩ := hqspan ((derivedSeries k L 1).mkQ y)
      have hdiff : y - a • x ∈ derivedSeries k L 1 := by
        rw [← (derivedSeries k L 1).mkQ_eq_zero, map_sub, map_smul, LieIdeal.mkQ_apply,
          ← LieIdeal.mkQ_apply, ← ha, sub_self]
      have hsub1 : a • x ∈ LieSubalgebra.lieSpan k L {x} :=
        (LieSubalgebra.lieSpan k L {x}).smul_mem a
          (LieSubalgebra.subset_lieSpan (Set.mem_singleton x))
      have hsub2 : y - a • x ∈ frattini k L := by
        rw [frattini_eq_derivedSeries_one]
        exact hdiff
      have hadd := (LieSubalgebra.lieSpan k L {x} ⊔ frattini k L).add_mem
        ((le_sup_left : LieSubalgebra.lieSpan k L {x} ≤
          LieSubalgebra.lieSpan k L {x} ⊔ frattini k L) hsub1)
        ((le_sup_right : frattini k L ≤
          LieSubalgebra.lieSpan k L {x} ⊔ frattini k L) hsub2)
      simpa [add_sub_cancel] using hadd
  obtain ⟨x, hx⟩ := hsub
  have htop : LieSubalgebra.lieSpan k L {x} = ⊤ := frattini_nongenerating hx
  refine ⟨fun a b ↦ ?_⟩
  have hcoe : (LieSubalgebra.lieSpan k L {x} : Submodule k L) = k ∙ x :=
    LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun u hu v hv ↦ by
      rw [Set.mem_singleton_iff] at hu hv
      rw [hu, hv, lie_self]
  have ha : a ∈ k ∙ x := by rw [← hcoe, htop]; trivial
  have hb : b ∈ k ∙ x := by rw [← hcoe, htop]; trivial
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- A finite-dimensional nonabelian nilpotent Lie algebra over a field `k` has derived quotient
dimension at least `2`. -/
theorem two_le_finrank_quot_derivedSeries_of_isNilpotent (k L : Type*) [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [LieRing.IsNilpotent L]
    (hnonab : ¬ IsLieAbelian L) :
    2 ≤ Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) := by
  by_contra hlt
  exact hnonab (isLieAbelian_of_finrank_quot_derivedSeries_le_one k L (by omega))

/-- A finite-dimensional nonabelian nilpotent Lie algebra over a field `k` has dimension at least
`3` (since `dim (L ⧸ L^2) ≥ 2` and `dim L^2 ≥ 1`). -/
theorem three_le_finrank_of_isNilpotent (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L) :
    3 ≤ Module.finrank k L := by
  have hq := Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
  have h2 := two_le_finrank_quot_derivedSeries_of_isNilpotent k L hnonab
  have hder : derivedSeries k L 1 ≠ ⊥ := by
    intro hbot
    rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
      lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv] at hbot
    exact hnonab hbot
  have hder_pos : 0 < Module.finrank k (derivedSeries k L 1).toSubmodule :=
    Nat.pos_of_ne_zero fun h0 ↦ hder <| (LieSubmodule.toSubmodule_eq_bot _).mp
      (Submodule.finrank_eq_zero.mp h0)
  omega

end Marshall

section HeisenbergWitness

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma derivedSeries_heisenberg_one_eq_lowerCentralSeries_one (R : Type*) [CommRing R] :
    derivedSeries R (TauCeti.heisenberg R) 1 =
      LieModule.lowerCentralSeries R (TauCeti.heisenberg R) (TauCeti.heisenberg R) 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

/-- **Heisenberg Frattini subalgebra**: over any field `k`, the Frattini subalgebra of the
`3`-dimensional Heisenberg Lie algebra `TauCeti.heisenberg k` equals its `1`-dimensional
center. -/
theorem frattini_heisenberg_eq_center (k : Type*) [Field k] :
    frattini k (TauCeti.heisenberg k) = (center k (TauCeti.heisenberg k)).toLieSubalgebra := by
  rw [frattini_eq_derivedSeries_one]
  apply LieSubalgebra.toSubmodule_injective
  rw [LieIdeal.toLieSubalgebra_toSubmodule, LieIdeal.toLieSubalgebra_toSubmodule,
    derivedSeries_heisenberg_one_eq_lowerCentralSeries_one,
    TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
    TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]

/-- Over any field `k`, the Frattini ideal of `TauCeti.heisenberg k` equals its center. -/
theorem frattiniIdeal_heisenberg_eq_center (k : Type*) [Field k] :
    frattiniIdeal k (TauCeti.heisenberg k) = center k (TauCeti.heisenberg k) := by
  rw [frattiniIdeal_eq_derivedSeries_one, derivedSeries_heisenberg_one_eq_lowerCentralSeries_one]
  apply LieSubmodule.toSubmodule_injective
  rw [TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
    TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]

/-- Over any field `k`, the Frattini subalgebra of `TauCeti.heisenberg k` has dimension `1`. -/
theorem finrank_frattini_heisenberg (k : Type*) [Field k] :
    Module.finrank k (frattini k (TauCeti.heisenberg k)) = 1 := by
  rw [frattini_heisenberg_eq_center]
  have hsub : ((center k (TauCeti.heisenberg k)).toLieSubalgebra :
      Submodule k (TauCeti.heisenberg k)) = k ∙ TauCeti.heisenbergZ k := by
    rw [LieIdeal.toLieSubalgebra_toSubmodule,
      TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
  change Module.finrank k ((center k (TauCeti.heisenberg k)).toLieSubalgebra :
      Submodule k (TauCeti.heisenberg k)) = 1
  rw [hsub, finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]

/-- Over any field `k`, the Frattini subalgebra of `TauCeti.heisenberg k` is nontrivial. -/
theorem frattini_heisenberg_ne_bot (k : Type*) [Field k] :
    frattini k (TauCeti.heisenberg k) ≠ ⊥ := by
  intro hbot
  have hz : TauCeti.heisenbergZ k ∈ frattini k (TauCeti.heisenberg k) := by
    rw [frattini_heisenberg_eq_center, LieIdeal.mem_toLieSubalgebra,
      ← LieSubmodule.mem_toSubmodule, TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [hbot, LieSubalgebra.mem_bot] at hz
  exact TauCeti.heisenbergZ_ne_zero hz

end HeisenbergWitness

end LieAlgebra

namespace TauCeti.LieAlgebra.AffineLine

private def fstKerSubalgebra (k : Type*) [Field k] : LieSubalgebra k (AffineLine k) where
  __ := LinearMap.ker (LinearMap.fst k k k)
  lie_mem' {u v} _ _ := by
    change (⁅u, v⁆ : AffineLine k).1 = 0
    exact fst_lie u v

private def sndKerSubalgebra (k : Type*) [Field k] : LieSubalgebra k (AffineLine k) where
  __ := LinearMap.ker (LinearMap.snd k k k)
  lie_mem' {u v} hu hv := by
    change (⁅u, v⁆ : AffineLine k).2 = 0
    have hu2 : u.2 = 0 := hu
    have hv2 : v.2 = 0 := hv
    rw [snd_lie, hu2, hv2, mul_zero, zero_mul, sub_zero]

private lemma isCoatom_fstKerSubalgebra (k : Type*) [Field k] :
    IsCoatom (fstKerSubalgebra k) :=
  isCoatom_of_isCoatom_toSubmodule
    (LinearMap.isCoatom_ker_of_surjective fun c ↦ ⟨(c, 0), rfl⟩)

private lemma isCoatom_sndKerSubalgebra (k : Type*) [Field k] :
    IsCoatom (sndKerSubalgebra k) :=
  isCoatom_of_isCoatom_toSubmodule
    (LinearMap.isCoatom_ker_of_surjective fun c ↦ ⟨(0, c), rfl⟩)

/-- **Triviality of the Frattini subalgebra of the affine-line Lie algebra**: over any field `k`,
the Frattini subalgebra of `TauCeti.LieAlgebra.AffineLine k` is `⊥`, witnessed by the two maximal
subalgebras `k ∙ translation k` and `k ∙ dilation k`. -/
@[simp]
theorem frattini_eq_bot (k : Type*) [Field k] :
    _root_.LieAlgebra.frattini k (AffineLine k) = ⊥ := by
  rw [LieSubalgebra.eq_bot_iff]
  intro u hu
  have hu1 : u ∈ fstKerSubalgebra k :=
    _root_.LieAlgebra.mem_frattini_iff.mp hu _ (isCoatom_fstKerSubalgebra k)
  have hu2 : u ∈ sndKerSubalgebra k :=
    _root_.LieAlgebra.mem_frattini_iff.mp hu _ (isCoatom_sndKerSubalgebra k)
  exact ext hu1 hu2

/-- Over any commutative ring `R`, the first derived ideal of `TauCeti.LieAlgebra.AffineLine R` is
the translation ideal `translationIdeal R`. -/
theorem derivedSeries_one_eq_translationIdeal (R : Type*) [CommRing R] :
    _root_.LieAlgebra.derivedSeries R (AffineLine R) 1 = translationIdeal R := by
  rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
    _root_.LieAlgebra.derivedSeriesOfIdeal_zero]
  refine le_antisymm ?_ ?_
  · rw [LieSubmodule.lie_le_iff]
    intro u _ v _
    exact mem_translationIdeal.mpr (fst_lie u v)
  · rw [← LieSubmodule.toSubmodule_le_toSubmodule, translationIdeal_toSubmodule,
      Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      ← lie_dilation_translation]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- Over any nontrivial commutative ring `R`, the first derived ideal of
`TauCeti.LieAlgebra.AffineLine R` is nonzero. -/
theorem derivedSeries_one_ne_bot (R : Type*) [CommRing R] [Nontrivial R] :
    _root_.LieAlgebra.derivedSeries R (AffineLine R) 1 ≠ ⊥ := by
  rw [derivedSeries_one_eq_translationIdeal]
  exact translationIdeal_ne_bot R

/-- **Sharpness counterexample for Marshall's theorem**: over any field `k`, the non-nilpotent
solvable Lie algebra `TauCeti.LieAlgebra.AffineLine k` satisfies `frattini = ⊥` while
`derivedSeries k (AffineLine k) 1 ≠ ⊥`, so the nilpotency hypothesis in
`LieAlgebra.frattini_eq_derivedSeries_one` cannot be omitted. -/
theorem frattini_ne_derivedSeries_one (k : Type*) [Field k] :
    _root_.LieAlgebra.frattini k (AffineLine k) ≠
      (_root_.LieAlgebra.derivedSeries k (AffineLine k) 1).toLieSubalgebra := by
  rw [frattini_eq_bot]
  intro h
  have hbot : _root_.LieAlgebra.derivedSeries k (AffineLine k) 1 = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    have hsub := congrArg LieSubalgebra.toSubmodule h.symm
    simpa [LieIdeal.toLieSubalgebra_toSubmodule, LieSubalgebra.bot_toSubmodule] using hsub
  exact derivedSeries_one_ne_bot k hbot

/-- Over any field `k`, `TauCeti.LieAlgebra.AffineLine k` is not nilpotent, deduced directly from
Marshall's theorem and `frattini_ne_derivedSeries_one`. -/
theorem not_isNilpotent (k : Type*) [Field k] : ¬ LieRing.IsNilpotent (AffineLine k) :=
  fun _ ↦ frattini_ne_derivedSeries_one k (_root_.LieAlgebra.frattini_eq_derivedSeries_one k _)

end TauCeti.LieAlgebra.AffineLine
