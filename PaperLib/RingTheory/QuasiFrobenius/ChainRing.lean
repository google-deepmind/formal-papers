module

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.SimpleModule.Socle

import PaperLib.RingTheory.LocalRing.Noncommutative
import PaperLib.RingTheory.Artinian.PrincipalIdeal
import PaperLib.RingTheory.QuasiFrobenius.Annihilator
import PaperLib.RingTheory.QuasiFrobenius.FaithWalker
import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import PaperLib.RingTheory.SimpleModule.Socle
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.Length

/-!
# Generator Ranks, Chain Rings, and Free Hulls

This module develops finite generator-rank bounds (`Submodule.spanFinrank`) over general rings and
principal left ideal rings, introduces left, right, and two-sided chain rings
(`Ring.IsLeftChainRing`, `Ring.IsRightChainRing`, `Ring.IsChainRing`), proves that every two-sided
chain ring is quasi-Frobenius (`Ring.IsQuasiFrobenius`), and establishes the socle-length formula
and existence of intersection-rank-preserving free hulls for submodules of finitely generated free
modules over a two-sided chain ring.

## Main declarations

* `Submodule.spanFinrank` API:
  `Submodule.spanFinrank_le_card_of_span_eq`, `Submodule.spanFinrank_top_eq_of_linearEquiv`,
  `Submodule.spanFinrank_sup_le`, `Submodule.spanFinrank_sup_span_singleton_le`,
  `Submodule.spanFinrank_pi_top_le`, `Submodule.exists_submodule_spanFinrank_eq`,
  `Submodule.exists_submodule_spanFinrank_eq_of_le_top`,
  `Submodule.exists_submodule_spanFinrank_pred_and_quotient_one`,
  `Submodule.spanFinrank_le_add_quotient`, `Submodule.spanFinrank_top_le_toNat_length`,
  `Submodule.spanFinrank_le_top`, `Submodule.spanFinrank_mono`,
  `Submodule.exists_superset_spanFinrank_eq`, `Submodule.spanFinrank_quotient_le_of_le`.
* Chain rings and structural properties:
  `Ring.IsLeftChainRing`, `Ring.isLeftChainRing_iff`, `Ring.IsRightChainRing`,
  `Ring.isRightChainRing_iff`, `Ring.IsChainRing`, `Ring.isChainRing_iff`,
  `RingEquiv.isLeftChainRing`, `RingEquiv.isLeftChainRing_iff`,
  `RingEquiv.isRightChainRing`, `RingEquiv.isRightChainRing_iff`,
  `RingEquiv.isChainRing`, `RingEquiv.isChainRing_iff`,
  `Ring.IsChainRing.instMulOpposite`, `Ring.IsLeftChainRing.isChainRing_of_commRing`,
  `Ring.IsLeftChainRing.instIsPrincipalIdealRing`, `Ring.IsLeftChainRing.le_total`,
  `Ring.IsLeftChainRing.finite_ideals`, `Ring.IsLeftChainRing.instIsNoetherianRing`,
  `Ring.IsLeftChainRing.instIsArtinianRing`, `Ring.IsLeftChainRing.isFiniteLength`,
  `Ring.IsLeftChainRing.isLocalRing`, `Ring.IsLeftChainRing.instIsTwoSided`,
  `Ring.IsRightChainRing.mul_mem_left`, `Ring.IsChainRing.instIsQuasiFrobenius`.
* Canonical instances and sharpness witnesses:
  `Ring.instIsLeftChainRingDivisionRing`, `Ring.instIsChainRingDivisionRing`,
  `Ring.instIsChainRingZModPrimePow`,
  `Ring.isChainRing_zmod_four_and_not_isSemisimpleRing`,
  `Ring.isQuasiFrobenius_and_pir_not_isLeftChainRing_zmod_two_prod`.
* Projective modules, socle lengths, and free hulls over two-sided chain rings:
  `Module.exists_fin_pi_linearEquiv_of_projective`,
  `Submodule.spanFinrank_fin_pi_of_isChainRing`,
  `Module.toNat_length_eq_spanFinrank_mul_of_projective`,
  `Submodule.spanFinrank_eq_socle_length_of_isChainRing`,
  `Submodule.exists_free_hull_and_socle_eq_of_isChainRing`,
  `Submodule.exists_free_hull_of_isChainRing`.

## References

* Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, Guangyue Han, *Generalized Rank Weight and
  Extended Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection Approach*,
  arXiv:2607.02377 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### 1. Finite generator rank (`Submodule.spanFinrank`) bounds -/

namespace Submodule

section Semiring

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Any finite generating set `S : Finset M` of a submodule `p` bounds `p.spanFinrank` above by
`S.card`. -/
theorem spanFinrank_le_card_of_span_eq {p : Submodule R M} {S : Finset M}
    (hS : Submodule.span R (S : Set M) = p) : p.spanFinrank ≤ S.card := by
  rw [← hS]
  exact (spanFinrank_span_le_ncard_of_finite S.finite_toSet).trans_eq (Set.ncard_coe_finset S)

/-- Linearly equivalent modules have the same top-submodule `spanFinrank`. -/
theorem spanFinrank_top_eq_of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) : (⊤ : Submodule R M).spanFinrank = (⊤ : Submodule R N).spanFinrank := by
  have hmap : (⊤ : Submodule R M).map (e : M →ₗ[R] N) = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  rw [← hmap, Submodule.spanFinrank_map_eq_of_injective (e : M →ₗ[R] N) e.injective]

/-- The `spanFinrank` of the supremum `A ⊔ B` of two finitely generated submodules is at most
`A.spanFinrank + B.spanFinrank`. -/
theorem spanFinrank_sup_le {A B : Submodule R M} (hA : A.FG) (hB : B.FG) :
    (A ⊔ B).spanFinrank ≤ A.spanFinrank + B.spanFinrank := by
  classical
  obtain ⟨SA, hcardA, hspanA⟩ := hA.exists_span_finset_card_eq_spanFinrank
  obtain ⟨SB, hcardB, hspanB⟩ := hB.exists_span_finset_card_eq_spanFinrank
  refine (spanFinrank_le_card_of_span_eq (S := SA ∪ SB) ?_).trans
    ((Finset.card_union_le SA SB).trans (by rw [hcardA, hcardB]))
  rw [Finset.coe_union, Submodule.span_union, hspanA, hspanB]

/-- Adjoining a single generator `x : M` to a finitely generated submodule `A` increases
`spanFinrank` by at most `1`. -/
theorem spanFinrank_sup_span_singleton_le {A : Submodule R M} (hA : A.FG) (x : M) :
    (A ⊔ Submodule.span R {x}).spanFinrank ≤ A.spanFinrank + 1 := by
  have h1 : (Submodule.span R ({x} : Set M)).spanFinrank ≤ 1 := by
    simpa using spanFinrank_le_card_of_span_eq (S := {x}) (p := Submodule.span R {x}) (by simp)
  exact (spanFinrank_sup_le hA (Submodule.fg_span_singleton x)).trans (Nat.add_le_add_left h1 _)

/-- The top-submodule `spanFinrank` of a finite product `Ω → M` of a finitely generated module `M`
is at most `Fintype.card Ω * (⊤ : Submodule R M).spanFinrank`. -/
theorem spanFinrank_pi_top_le {Ω : Type*} [Fintype Ω] [Module.Finite R M] :
    (⊤ : Submodule R (Ω → M)).spanFinrank ≤
      Fintype.card Ω * (⊤ : Submodule R M).spanFinrank := by
  classical
  obtain ⟨S, hcard, hspan⟩ :=
    (Module.Finite.fg_top (R := R) (M := M)).exists_span_finset_card_eq_spanFinrank
  let T : Finset (Ω → M) :=
    (Finset.univ ×ˢ S).image fun p : Ω × M ↦ LinearMap.single R (fun _ : Ω ↦ M) p.1 p.2
  have hTcard : T.card ≤ Fintype.card Ω * (⊤ : Submodule R M).spanFinrank := by
    calc T.card ≤ (Finset.univ ×ˢ S).card := Finset.card_image_le
      _ = Fintype.card Ω * (⊤ : Submodule R M).spanFinrank := by
        rw [Finset.card_product, Finset.card_univ, hcard]
  refine (spanFinrank_le_card_of_span_eq (S := T) ?_).trans hTcard
  refine top_unique fun f _ ↦ ?_
  have hf : f = ∑ i : Ω, LinearMap.single R (fun _ : Ω ↦ M) i (f i) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hfi : f i ∈ Submodule.span R (S : Set M) := hspan.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hfi
  intro x hx
  exact Submodule.subset_span (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩))

private theorem exists_finset_subset_span_spanFinrank_eq {p : Submodule R M} (hp : p.FG)
    {r : ℕ} (hr : r ≤ p.spanFinrank) :
    ∃ (S S₁ : Finset M), S₁ ⊆ S ∧ S.card = p.spanFinrank ∧ S₁.card = r ∧
      Submodule.span R (S : Set M) = p ∧
      (Submodule.span R (S₁ : Set M)).spanFinrank = r := by
  classical
  obtain ⟨S, hcard, hspan⟩ := hp.exists_span_finset_card_eq_spanFinrank
  obtain ⟨S₁, hS₁S, hS₁card⟩ := Finset.exists_subset_card_eq (hr.trans_eq hcard.symm)
  let D : Submodule R M := Submodule.span R (S₁ : Set M)
  have hD_fg : D.FG := ⟨S₁, rfl⟩
  have hD_le : D.spanFinrank ≤ r := (spanFinrank_le_card_of_span_eq rfl).trans_eq hS₁card
  have hD_ge : r ≤ D.spanFinrank := by
    obtain ⟨TD, hTDcard, hTDspan⟩ := hD_fg.exists_span_finset_card_eq_spanFinrank
    let U : Finset M := TD ∪ (S \ S₁)
    have hUspan : Submodule.span R (U : Set M) = p := by
      rw [Finset.coe_union, Submodule.span_union, hTDspan,
        show D = Submodule.span R (S₁ : Set M) from rfl, ← Submodule.span_union,
        ← Finset.coe_union, Finset.union_sdiff_of_subset hS₁S, hspan]
    have hle : p.spanFinrank ≤ D.spanFinrank + (p.spanFinrank - r) := by
      calc p.spanFinrank ≤ U.card := spanFinrank_le_card_of_span_eq hUspan
        _ ≤ TD.card + (S \ S₁).card := Finset.card_union_le _ _
        _ = D.spanFinrank + (p.spanFinrank - r) := by
          rw [hTDcard, Finset.card_sdiff_of_subset hS₁S, hcard, hS₁card]
    omega
  exact ⟨S, S₁, hS₁S, hcard, hS₁card, hspan, le_antisymm hD_le hD_ge⟩

/-- For any finitely generated submodule `p : Submodule R M` and any `r ≤ p.spanFinrank`, there
exists a finitely generated submodule `D ≤ p` with `D.spanFinrank = r`. -/
theorem exists_submodule_spanFinrank_eq {p : Submodule R M} (hp : p.FG) {r : ℕ}
    (hr : r ≤ p.spanFinrank) :
    ∃ D : Submodule R M, D ≤ p ∧ D.FG ∧ D.spanFinrank = r := by
  obtain ⟨S, S₁, hS₁S, _, _, hspan, hrank⟩ := exists_finset_subset_span_spanFinrank_eq hp hr
  exact ⟨Submodule.span R (S₁ : Set M),
    hspan ▸ Submodule.span_mono (Finset.coe_subset.mpr hS₁S), ⟨S₁, rfl⟩, hrank⟩

/-- For any finitely generated module `M` and any `r ≤ (⊤ : Submodule R M).spanFinrank`, there
exists a finitely generated submodule `D : Submodule R M` with `D.spanFinrank = r`. -/
theorem exists_submodule_spanFinrank_eq_of_le_top [Module.Finite R M] {r : ℕ}
    (hr : r ≤ (⊤ : Submodule R M).spanFinrank) :
    ∃ D : Submodule R M, D.FG ∧ D.spanFinrank = r := by
  obtain ⟨D, _, hDfg, hDrank⟩ := exists_submodule_spanFinrank_eq Module.Finite.fg_top hr
  exact ⟨D, hDfg, hDrank⟩

end Semiring

section Ring

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- For any finitely generated left `R`-module `M` with `1 ≤ (⊤ : Submodule R M).spanFinrank`,
there exists a finitely generated submodule `U : Submodule R M` with
`U.spanFinrank = (⊤ : Submodule R M).spanFinrank - 1` and
`(⊤ : Submodule R (M ⧸ U)).spanFinrank = 1`. -/
theorem exists_submodule_spanFinrank_pred_and_quotient_one [Module.Finite R M]
    (hpos : 1 ≤ (⊤ : Submodule R M).spanFinrank) :
    ∃ U : Submodule R M, U.FG ∧
      U.spanFinrank = (⊤ : Submodule R M).spanFinrank - 1 ∧
      (⊤ : Submodule R (M ⧸ U)).spanFinrank = 1 := by
  classical
  obtain ⟨S, S₁, hS₁S, hcard, hS₁card, hspan, hUrank⟩ :=
    exists_finset_subset_span_spanFinrank_eq (Module.Finite.fg_top (R := R) (M := M))
      (Nat.sub_le (⊤ : Submodule R M).spanFinrank 1)
  let U : Submodule R M := Submodule.span R (S₁ : Set M)
  have hcard_sdiff : (S \ S₁).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS₁S, hcard, hS₁card]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hQ_span : Submodule.span R ({U.mkQ x} : Set (M ⧸ U)) = ⊤ := by
    have hSU : S = S₁ ∪ {x} := by rw [← hx, Finset.union_sdiff_of_subset hS₁S]
    have hmap : Submodule.map U.mkQ (Submodule.span R (S : Set M)) = ⊤ := by
      rw [hspan, Submodule.map_top, LinearMap.range_eq_top.mpr U.mkQ_surjective]
    have hUbot : Submodule.map U.mkQ U = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ ⟨y, hy, hyz⟩ ↦
        hyz ▸ (Submodule.Quotient.mk_eq_zero U).mpr hy
    rw [hSU, Finset.coe_union, Submodule.span_union, Submodule.map_sup,
      show Submodule.span R (S₁ : Set M) = U from rfl, hUbot, bot_sup_eq,
      Finset.coe_singleton, Submodule.map_span, Set.image_singleton] at hmap
    exact hmap
  have hQ_le : (⊤ : Submodule R (M ⧸ U)).spanFinrank ≤ 1 := by
    simpa using spanFinrank_le_card_of_span_eq (S := {U.mkQ x}) (by simpa using hQ_span)
  have hQ_ne : (⊤ : Submodule R (M ⧸ U)).spanFinrank ≠ 0 := fun h0 ↦ by
    have htop_bot : (⊤ : Submodule R (M ⧸ U)) = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot Module.Finite.fg_top).mp h0
    have hsub : Subsingleton (M ⧸ U) := (Submodule.subsingleton_iff R).mp
      (subsingleton_of_bot_eq_top htop_bot.symm)
    have hUtop : U = ⊤ := Submodule.Quotient.subsingleton_iff.mp hsub
    have hle : (⊤ : Submodule R M).spanFinrank ≤ (⊤ : Submodule R M).spanFinrank - 1 :=
      hS₁card ▸ spanFinrank_le_card_of_span_eq hUtop
    omega
  exact ⟨U, ⟨S₁, rfl⟩, hUrank, by omega⟩

/-- Subadditivity of `spanFinrank` across a finitely generated submodule `K` and its quotient
`M ⧸ K` for a finitely generated left `R`-module `M`. -/
theorem spanFinrank_le_add_quotient [Module.Finite R M] (K : Submodule R M) (hK : K.FG) :
    (⊤ : Submodule R M).spanFinrank ≤ K.spanFinrank + (⊤ : Submodule R (M ⧸ K)).spanFinrank := by
  classical
  obtain ⟨SK, hcardK, hspanK⟩ := hK.exists_span_finset_card_eq_spanFinrank
  obtain ⟨SQ, hcardQ, hspanQ⟩ :=
    (Module.Finite.fg_top (R := R) (M := M ⧸ K)).exists_span_finset_card_eq_spanFinrank
  let s : (M ⧸ K) → M := Function.surjInv K.mkQ_surjective
  have hs : ∀ q : M ⧸ K, K.mkQ (s q) = q := Function.surjInv_eq K.mkQ_surjective
  let S : Finset M := SK ∪ SQ.image s
  have hScard : S.card ≤ K.spanFinrank + (⊤ : Submodule R (M ⧸ K)).spanFinrank :=
    (Finset.card_union_le _ _).trans
      (add_le_add hcardK.le (Finset.card_image_le.trans hcardQ.le))
  refine (spanFinrank_le_card_of_span_eq (S := S) ?_).trans hScard
  rw [Finset.coe_union, Submodule.span_union, hspanK]
  refine top_unique fun x _ ↦ ?_
  have hxQ : K.mkQ x ∈ Submodule.span R ((SQ.image s : Finset M).image K.mkQ : Set (M ⧸ K)) := by
    rw [Finset.image_image]
    have hSQ : SQ.image (K.mkQ ∘ s) = SQ := by ext q; simp [hs]
    rw [hSQ, hspanQ]; exact Submodule.mem_top
  rw [Finset.coe_image, ← Submodule.map_span] at hxQ
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hxQ
  have hxyK : x - y ∈ K := (Submodule.Quotient.mk_eq_zero K).mp
    (by change K.mkQ (x - y) = 0; rw [map_sub, hyx, sub_self])
  rw [show x = (x - y) + y from (sub_add_cancel x y).symm]
  exact Submodule.add_mem_sup hxyK hy

/-- For every finite-length left `R`-module `M`, the generator rank
`(⊤ : Submodule R M).spanFinrank` is bounded above by the composition length
`(Module.length R M).toNat`. -/
theorem spanFinrank_top_le_toNat_length (hM : IsFiniteLength R M) :
    (⊤ : Submodule R M).spanFinrank ≤ (Module.length R M).toNat := by
  induction hM with
  | @of_subsingleton M _ _ _ =>
    have hbot : (⊤ : Submodule R M) = ⊥ := Subsingleton.elim _ _
    rw [hbot, Submodule.spanFinrank_bot]
    exact Nat.zero_le _
  | @of_simple_quotient M _ _ N hS hN ih =>
    have hM' : IsFiniteLength R M := @IsFiniteLength.of_simple_quotient R _ M _ _ N hS hN
    have : IsNoetherian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM').1
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have : Nontrivial (M ⧸ N) := hS.nontrivial
    obtain ⟨q, hq0⟩ := exists_ne (0 : M ⧸ N)
    obtain ⟨x, hx⟩ := N.mkQ_surjective q
    have htop : N ⊔ Submodule.span R {x} = ⊤ := by
      have hco : IsCoatom N := isSimpleModule_iff_isCoatom.mp hS
      refine hco.2 (N ⊔ Submodule.span R {x}) (lt_of_le_of_ne le_sup_left fun hEq ↦ ?_)
      have hxN : x ∈ N := hEq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      exact hq0 (hx ▸ (Submodule.Quotient.mk_eq_zero N).mpr hxN)
    have hlen_eq : (Module.length R M).toNat = (Module.length R N).toNat + 1 := by
      have hexact : Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
        Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
          (LinearMap.exact_subtype_mkQ N)
      have hQ1 : Module.length R (M ⧸ N) = 1 := @Module.length_eq_one R (M ⧸ N) _ _ _ hS
      rw [hexact, hQ1, ENat.toNat_add (Module.length_ne_top_iff.mpr hN) ENat.one_ne_top,
        ENat.toNat_one]
    calc (⊤ : Submodule R M).spanFinrank
        = (N ⊔ Submodule.span R {x}).spanFinrank := by rw [htop]
      _ ≤ N.spanFinrank + 1 := spanFinrank_sup_span_singleton_le hN_fg x
      _ = (⊤ : Submodule R N).spanFinrank + 1 := by rw [Submodule.spanFinrank_top]
      _ ≤ (Module.length R N).toNat + 1 := Nat.add_le_add_right ih 1
      _ = (Module.length R M).toNat := hlen_eq.symm

end Ring

section PrincipalIdealRing

variable {R : Type u} {M : Type v} [Ring R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]

private theorem spanFinrank_le_fin :
    ∀ (n : ℕ) (K : Submodule R (Fin n → R)), K.spanFinrank ≤ n
  | 0, K => by
    have hbot : K = ⊥ := Subsingleton.elim _ _
    rw [hbot, Submodule.spanFinrank_bot]
  | n + 1, K => by
    let π₀ : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj (0 : Fin (n + 1))
    let I : Ideal R := K.map π₀
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
    have haI : a ∈ K.map π₀ := by
      change a ∈ I; rw [ha]; exact Submodule.mem_span_singleton_self a
    obtain ⟨v₀, hv₀K, hv₀⟩ := Submodule.mem_map.mp haI
    let ι : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) :=
      { toFun := fun w : Fin n → R ↦ Fin.cons (α := fun _ ↦ R) 0 w
        map_add' := fun x y ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
        map_smul' := fun r x ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i }
    let τ : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) :=
      { toFun := fun x i ↦ x i.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let K' : Submodule R (Fin n → R) := K.comap ι
    have hK'_fg : K'.FG := IsNoetherian.noetherian K'
    have hK_eq : K = K'.map ι ⊔ Submodule.span R {v₀} := by
      refine le_antisymm (fun y hy ↦ ?_)
        (sup_le (Submodule.map_le_iff_le_comap.mpr le_rfl)
          ((Submodule.span_singleton_le_iff_mem v₀ K).mpr hv₀K))
      have hy0 : π₀ y ∈ Submodule.span R {a} := ha ▸ ⟨y, hy, rfl⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy0
      let z : Fin (n + 1) → R := y - r • v₀
      have hzK : z ∈ K := sub_mem hy (K.smul_mem r hv₀K)
      have hz0 : z 0 = 0 := by change π₀ y - r • π₀ v₀ = 0; rw [hv₀, hr, sub_self]
      have hz_eq : ι (τ z) = z := by ext i; refine Fin.cases hz0.symm (fun _ ↦ rfl) i
      have hwK' : τ z ∈ K' := by change ι (τ z) ∈ K; rw [hz_eq]; exact hzK
      rw [show y = z + r • v₀ from (sub_add_cancel y (r • v₀)).symm]
      exact Submodule.add_mem_sup ⟨τ z, hwK', hz_eq⟩
        (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v₀))
    calc K.spanFinrank
        = (K'.map ι ⊔ Submodule.span R {v₀}).spanFinrank := by rw [← hK_eq]
      _ ≤ (K'.map ι).spanFinrank + 1 := spanFinrank_sup_span_singleton_le (hK'_fg.map ι) v₀
      _ ≤ K'.spanFinrank + 1 :=
          Nat.add_le_add_right (Submodule.spanFinrank_map_le_of_fg ι hK'_fg) 1
      _ ≤ n + 1 := Nat.add_le_add_right (spanFinrank_le_fin n K') 1

variable [Module.Finite R M]

/-- Over a principal left ideal ring `R`, every submodule `B` of a finitely generated left
`R`-module `M` satisfies `B.spanFinrank ≤ (⊤ : Submodule R M).spanFinrank`. -/
theorem spanFinrank_le_top (B : Submodule R M) :
    B.spanFinrank ≤ (⊤ : Submodule R M).spanFinrank := by
  let n : ℕ := (⊤ : Submodule R M).spanFinrank
  obtain ⟨f, hf⟩ :=
    (FG.spanFinrank_le_iff_exists_fin_generating_family
      (Module.Finite.fg_top (R := R) (M := M)) n).mp le_rfl
  let φ : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R f
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hf]
  have hmap : (B.comap φ).map φ = B := Submodule.map_comap_eq_of_surjective hφ B
  calc B.spanFinrank
      = ((B.comap φ).map φ).spanFinrank := by rw [hmap]
    _ ≤ (B.comap φ).spanFinrank :=
        Submodule.spanFinrank_map_le_of_fg φ (IsNoetherian.noetherian _)
    _ ≤ n := spanFinrank_le_fin n (B.comap φ)

/-- Monotonicity of `spanFinrank` for submodules `A ≤ B` of a finitely generated left `R`-module
`M` over a principal left ideal ring `R`. -/
theorem spanFinrank_mono {A B : Submodule R M} (h : A ≤ B) : A.spanFinrank ≤ B.spanFinrank := by
  have hmap : (A.comap B.subtype).map B.subtype = A := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr h]
  calc A.spanFinrank
      = ((A.comap B.subtype).map B.subtype).spanFinrank := by rw [hmap]
    _ = (A.comap B.subtype).spanFinrank :=
        Submodule.spanFinrank_map_eq_of_injective B.subtype B.injective_subtype
    _ ≤ (⊤ : Submodule R B).spanFinrank := spanFinrank_le_top (A.comap B.subtype)
    _ = B.spanFinrank := Submodule.spanFinrank_top B

/-- Over a principal left ideal ring `R`, for any submodule `U` of a finitely generated left
`R`-module `M` and any `l` with `U.spanFinrank ≤ l ≤ (⊤ : Submodule R M).spanFinrank`, there
exists a submodule `V` of `M` containing `U` with `V.spanFinrank = l`. -/
theorem exists_superset_spanFinrank_eq (U : Submodule R M) {l : ℕ}
    (hUl : U.spanFinrank ≤ l) (hlm : l ≤ (⊤ : Submodule R M).spanFinrank) :
    ∃ V : Submodule R M, U ≤ V ∧ V.spanFinrank = l := by
  classical
  obtain ⟨S, hSspan⟩ := Module.Finite.fg_top (R := R) (M := M)
  suffices ∀ (T : Finset M) (W : Submodule R M),
      W.spanFinrank ≤ l → l ≤ (W ⊔ Submodule.span R (T : Set M)).spanFinrank →
      ∃ V : Submodule R M, W ≤ V ∧ V.spanFinrank = l by
    refine this S U hUl ?_
    rw [hSspan, sup_top_eq]
    exact hlm
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro W hWl hlW
    rw [Finset.coe_empty, Submodule.span_empty, sup_bot_eq] at hlW
    exact ⟨W, le_rfl, le_antisymm hWl hlW⟩
  | insert x T _ ih =>
    intro W hWl hlW
    let W' : Submodule R M := W ⊔ Submodule.span R {x}
    have hW'step : W'.spanFinrank ≤ W.spanFinrank + 1 :=
      spanFinrank_sup_span_singleton_le (IsNoetherian.noetherian W) x
    by_cases hlt : l < W'.spanFinrank
    · exact ⟨W, le_rfl, by omega⟩
    · have hle : W'.spanFinrank ≤ l := not_lt.mp hlt
      have hsup : W' ⊔ Submodule.span R (T : Set M) =
          W ⊔ Submodule.span R ((insert x T : Finset M) : Set M) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]
      obtain ⟨V, hW'V, hV⟩ := ih W' hle (hsup.symm ▸ hlW)
      exact ⟨V, le_sup_left.trans hW'V, hV⟩

/-- Lower bound on the `spanFinrank` of a subquotient `V ⧸ U.comap V.subtype` for `U ≤ V`
submodules of a finitely generated module `M` over a principal left ideal ring `R`. -/
theorem spanFinrank_quotient_le_of_le {U V : Submodule R M} (hUV : U ≤ V) :
    V.spanFinrank - U.spanFinrank ≤ (⊤ : Submodule R (V ⧸ U.comap V.subtype)).spanFinrank := by
  have hle := spanFinrank_le_add_quotient (M := V) (U.comap V.subtype)
    (IsNoetherian.noetherian _)
  have hmap : (U.comap V.subtype).map V.subtype = U := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUV]
  have hU : (U.comap V.subtype).spanFinrank = U.spanFinrank := by
    rw [← Submodule.spanFinrank_map_eq_of_injective V.subtype V.injective_subtype, hmap]
  rw [Submodule.spanFinrank_top, hU] at hle
  omega

end PrincipalIdealRing

end Submodule

/-! ### 2. Left, right, and two-sided chain rings -/

namespace Ring

section Defs

variable (R : Type u) [Ring R]

/-- A ring `R` is a **left chain ring** if the set of its principal left ideals is finite and
linearly ordered by inclusion. -/
class IsLeftChainRing : Prop where
  /-- `R` has only finitely many principal left ideals. -/
  finite_isPrincipal : {I : Ideal R | Submodule.IsPrincipal I}.Finite
  /-- Any two principal left ideals of `R` are comparable under `≤`. -/
  le_or_le_of_isPrincipal :
    ∀ ⦃I₁ I₂ : Ideal R⦄, Submodule.IsPrincipal I₁ → Submodule.IsPrincipal I₂ →
      I₁ ≤ I₂ ∨ I₂ ≤ I₁

/-- A ring `R` is a **right chain ring** if its opposite ring `Rᵐᵒᵖ` is a left chain ring. -/
class IsRightChainRing : Prop where
  /-- The opposite ring `Rᵐᵒᵖ` is a left chain ring. -/
  isLeftChainRing_op : IsLeftChainRing Rᵐᵒᵖ

attribute [instance] IsRightChainRing.isLeftChainRing_op

/-- A ring `R` is a **two-sided chain ring** if it is both a left chain ring and a right chain
ring. -/
class IsChainRing : Prop extends IsLeftChainRing R, IsRightChainRing R

end Defs

section BasicAPI

variable {R : Type u} [Ring R]

/-- Characterization of `Ring.IsLeftChainRing R` in terms of finiteness and comparability of
principal left ideals. -/
theorem isLeftChainRing_iff :
    IsLeftChainRing R ↔
      {I : Ideal R | Submodule.IsPrincipal I}.Finite ∧
        ∀ ⦃I₁ I₂ : Ideal R⦄, Submodule.IsPrincipal I₁ → Submodule.IsPrincipal I₂ →
          I₁ ≤ I₂ ∨ I₂ ≤ I₁ :=
  ⟨fun h ↦ ⟨h.finite_isPrincipal, h.le_or_le_of_isPrincipal⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Characterization of `Ring.IsRightChainRing R` via `Rᵐᵒᵖ`. -/
theorem isRightChainRing_iff : IsRightChainRing R ↔ IsLeftChainRing Rᵐᵒᵖ :=
  ⟨fun h ↦ h.isLeftChainRing_op, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Ring.IsChainRing R` as the conjunction of left and right chain-ring
conditions. -/
theorem isChainRing_iff : IsChainRing R ↔ IsLeftChainRing R ∧ IsRightChainRing R :=
  ⟨fun h ↦ ⟨h.toIsLeftChainRing, h.toIsRightChainRing⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsLeftChainRing := h₁, toIsRightChainRing := h₂ }⟩

end BasicAPI

end Ring

namespace RingEquiv

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- Transport `Ring.IsLeftChainRing` along a ring isomorphism `R ≃+* S`. -/
protected theorem isLeftChainRing (e : R ≃+* S) [Ring.IsLeftChainRing R] :
    Ring.IsLeftChainRing S := by
  let f : S →ₛₗ[e.symm.toRingHom] R :=
    { toFun := e.symm, map_add' := e.symm.map_add, map_smul' := e.symm.map_mul }
  have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let φ : Ideal S ≃o Ideal R := Submodule.orderIsoMapComapOfBijective f e.symm.bijective
  have hprin : ∀ I : Ideal S, I.IsPrincipal → (φ I).IsPrincipal := fun I ⟨⟨a, ha⟩⟩ ↦
    ⟨e.symm a, le_antisymm
      (by rintro x ⟨y, hy, rfl⟩
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (ha ▸ hy)
          exact Submodule.mem_span_singleton.mpr ⟨e.symm r, (e.symm.map_mul r a).symm⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨a, ha ▸ Submodule.mem_span_singleton_self a, rfl⟩)⟩
  have hsub : φ '' {I : Ideal S | I.IsPrincipal} ⊆ {J : Ideal R | J.IsPrincipal} := by
    rintro _ ⟨I, hI, rfl⟩; exact hprin I hI
  refine ⟨((Ring.IsLeftChainRing.finite_isPrincipal (R := R)).subset hsub).of_finite_image
    φ.injective.injOn, fun I₁ I₂ h₁ h₂ ↦ ?_⟩
  simpa only [φ.le_iff_le] using
    Ring.IsLeftChainRing.le_or_le_of_isPrincipal (hprin I₁ h₁) (hprin I₂ h₂)

/-- Left chain-ring structure is invariant under ring isomorphism. -/
theorem isLeftChainRing_iff (e : R ≃+* S) : Ring.IsLeftChainRing R ↔ Ring.IsLeftChainRing S :=
  ⟨fun _ ↦ e.isLeftChainRing, fun _ ↦ e.symm.isLeftChainRing⟩

/-- Transport `Ring.IsRightChainRing` along a ring isomorphism `R ≃+* S`. -/
protected theorem isRightChainRing (e : R ≃+* S) [Ring.IsRightChainRing R] :
    Ring.IsRightChainRing S :=
  ⟨(RingEquiv.op e).isLeftChainRing⟩

/-- Right chain-ring structure is invariant under ring isomorphism. -/
theorem isRightChainRing_iff (e : R ≃+* S) : Ring.IsRightChainRing R ↔ Ring.IsRightChainRing S :=
  ⟨fun _ ↦ e.isRightChainRing, fun _ ↦ e.symm.isRightChainRing⟩

/-- Transport `Ring.IsChainRing` along a ring isomorphism `R ≃+* S`. -/
protected theorem isChainRing (e : R ≃+* S) [Ring.IsChainRing R] : Ring.IsChainRing S :=
  { toIsLeftChainRing := e.isLeftChainRing, toIsRightChainRing := e.isRightChainRing }

/-- Two-sided chain-ring structure is invariant under ring isomorphism. -/
theorem isChainRing_iff (e : R ≃+* S) : Ring.IsChainRing R ↔ Ring.IsChainRing S :=
  ⟨fun _ ↦ e.isChainRing, fun _ ↦ e.symm.isChainRing⟩

end RingEquiv

namespace Ring

section CommRingChain

/-- Over a commutative ring `R`, `Ring.IsLeftChainRing R` implies `Ring.IsChainRing R`. -/
theorem IsLeftChainRing.isChainRing_of_commRing {R : Type u} [CommRing R] [IsLeftChainRing R] :
    IsChainRing R where
  toIsLeftChainRing := inferInstance
  isLeftChainRing_op :=
    (RingEquiv.isLeftChainRing
      { MulOpposite.opEquiv (α := R) with
        map_mul' := fun x y ↦ by simp [mul_comm]
        map_add' := fun _ _ ↦ rfl })

end CommRingChain

section Structure

variable {R : Type u} [Ring R]

/-- If `R` is a two-sided chain ring, then `Rᵐᵒᵖ` is a two-sided chain ring. -/
instance IsChainRing.instMulOpposite [IsChainRing R] : IsChainRing Rᵐᵒᵖ where
  toIsLeftChainRing := inferInstance
  isLeftChainRing_op := (RingEquiv.opOp R).isLeftChainRing

private lemma exists_max_of_finset_total {α : Type*} [Preorder α] (F : Finset α)
    (hF : F.Nonempty) (htot : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ F, ∀ x ∈ F, x ≤ m := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx).le⟩
  | cons a G _ _ ih =>
    obtain ⟨m, hm, hmax⟩ := ih fun x hx y hy ↦
      htot x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy)
    rcases htot a (Finset.mem_cons_self a G) m (Finset.mem_cons_of_mem hm) with ham | hma
    · exact ⟨m, Finset.mem_cons_of_mem hm, fun x hx ↦
        (Finset.mem_cons.mp hx).elim (fun h ↦ h ▸ ham) (hmax x)⟩
    · exact ⟨a, Finset.mem_cons_self a G, fun x hx ↦
        (Finset.mem_cons.mp hx).elim (fun h ↦ h.le) fun hxG ↦ (hmax x hxG).trans hma⟩

/-- Every left chain ring is a principal left ideal ring (`IsPrincipalIdealRing R`). -/
instance IsLeftChainRing.instIsPrincipalIdealRing [IsLeftChainRing R] :
    IsPrincipalIdealRing R where
  principal I := by
    let S : Set (Ideal R) := {J : Ideal R | J.IsPrincipal ∧ J ≤ I}
    have hS_fin : S.Finite := IsLeftChainRing.finite_isPrincipal.subset fun _ h ↦ h.1
    have hbot : (⊥ : Ideal R) ∈ hS_fin.toFinset :=
      hS_fin.mem_toFinset.mpr ⟨⟨0, by simp⟩, bot_le⟩
    obtain ⟨J₀, hJ₀, hmax⟩ := exists_max_of_finset_total hS_fin.toFinset ⟨⊥, hbot⟩
      fun J₁ h₁ J₂ h₂ ↦ IsLeftChainRing.le_or_le_of_isPrincipal
        (hS_fin.mem_toFinset.mp h₁).1 (hS_fin.mem_toFinset.mp h₂).1
    obtain ⟨hJ₀_prin, hJ₀_le⟩ := hS_fin.mem_toFinset.mp hJ₀
    have hI_eq : I = J₀ := le_antisymm
      (fun x hx ↦ by
        have hxS : Submodule.span R {x} ∈ hS_fin.toFinset :=
          hS_fin.mem_toFinset.mpr ⟨⟨x, rfl⟩, (Submodule.span_singleton_le_iff_mem x I).mpr hx⟩
        exact hmax (Submodule.span R {x}) hxS (Submodule.mem_span_singleton_self x))
      hJ₀_le
    exact hI_eq ▸ hJ₀_prin

/-- In a left chain ring, any two left ideals are comparable under `≤`. -/
theorem IsLeftChainRing.le_total [IsLeftChainRing R] (I₁ I₂ : Ideal R) :
    I₁ ≤ I₂ ∨ I₂ ≤ I₁ :=
  IsLeftChainRing.le_or_le_of_isPrincipal
    (IsPrincipalIdealRing.principal I₁) (IsPrincipalIdealRing.principal I₂)

variable (R) in
/-- A left chain ring has only finitely many left ideals. -/
theorem IsLeftChainRing.finite_ideals [IsLeftChainRing R] :
    (Set.univ : Set (Ideal R)).Finite :=
  IsLeftChainRing.finite_isPrincipal.subset fun I _ ↦ IsPrincipalIdealRing.principal I

/-- Every left chain ring is left Noetherian. -/
instance IsLeftChainRing.instIsNoetherianRing [IsLeftChainRing R] : IsNoetherianRing R :=
  inferInstance

/-- Every left chain ring is left Artinian. -/
instance IsLeftChainRing.instIsArtinianRing [IsLeftChainRing R] : IsArtinianRing R := by
  have : Finite (Ideal R) := Set.finite_univ_iff.mp (IsLeftChainRing.finite_ideals R)
  exact isArtinianRing_iff.mpr Finite.to_wellFoundedLT

variable (R) in
/-- Every left chain ring has finite composition length as a left module over itself. -/
theorem IsLeftChainRing.isFiniteLength [IsLeftChainRing R] : IsFiniteLength R R :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

/-- Every nontrivial left chain ring is a local ring. -/
theorem IsLeftChainRing.isLocalRing [IsLeftChainRing R] [Nontrivial R] : IsLocalRing R := by
  rw [IsLocalRing.isLocalRing_iff_existsUnique_isMaximal_leftIdeal]
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  refine ⟨M, hM, fun M' hM' ↦ ?_⟩
  rcases IsLeftChainRing.le_total M' M with hle | hle
  · exact hM'.eq_of_le hM.ne_top hle
  · exact (hM.eq_of_le hM'.ne_top hle).symm

/-- In a left chain ring `R`, every left ideal `I : Ideal R` is a two-sided ideal. -/
instance IsLeftChainRing.instIsTwoSided [IsLeftChainRing R] (I : Ideal R) : I.IsTwoSided where
  mul_mem_of_left {x} r hx := by
    nontriviality R
    have : IsLocalRing R := IsLeftChainRing.isLocalRing (R := R)
    have hunit : ∀ u : Rˣ, x * u ∈ I := fun u ↦ by
      let ρ : R ≃ₗ[R] R :=
        { toFun := fun y ↦ y * u, invFun := fun y ↦ y * ↑u⁻¹
          map_add' := fun a b ↦ add_mul a b u, map_smul' := fun c a ↦ mul_assoc c a u
          left_inv := fun y ↦ by simp [mul_assoc], right_inv := fun y ↦ by simp [mul_assoc] }
      have hlen : Module.length R I = Module.length R ↥(Submodule.map ρ.toLinearMap I) :=
        (ρ.submoduleMap I).length_eq
      have hEq : I = Submodule.map ρ.toLinearMap I := by
        rcases IsLeftChainRing.le_total I (Submodule.map ρ.toLinearMap I) with hle | hle
        · exact Submodule.eq_of_le_of_length_eq hle Module.length_ne_top hlen
        · exact (Submodule.eq_of_le_of_length_eq hle Module.length_ne_top hlen.symm).symm
      have hmem : ρ x ∈ Submodule.map ρ.toLinearMap I := ⟨x, hx, rfl⟩
      rwa [← hEq] at hmem
    by_cases hr : IsUnit r
    · obtain ⟨u, rfl⟩ := hr; exact hunit u
    · obtain ⟨u, hu⟩ :=
        (IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel r 1)).resolve_left hr
      have hxu : x * (1 - r) ∈ I := hu ▸ hunit u
      simpa [mul_sub] using sub_mem hx hxu

/-- In a right chain ring `R`, every right ideal `J : Submodule Rᵐᵒᵖ R` is closed under left
multiplication by elements of `R`. -/
theorem IsRightChainRing.mul_mem_left [IsRightChainRing R] (J : Submodule Rᵐᵒᵖ R)
    (r : R) {x : R} (hx : x ∈ J) : r * x ∈ J := by
  let I : Ideal Rᵐᵒᵖ := J.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap
  have hrxI : MulOpposite.op x * MulOpposite.op r ∈ I :=
    Ideal.IsTwoSided.mul_mem_of_left (MulOpposite.op r) ⟨x, hx, rfl⟩
  obtain ⟨y, hyJ, hy⟩ := hrxI
  exact (MulOpposite.op_injective hy) ▸ hyJ

/-- Every two-sided chain ring is a quasi-Frobenius ring (`Ring.IsQuasiFrobenius R`). -/
instance IsChainRing.instIsQuasiFrobenius [IsChainRing R] : IsQuasiFrobenius R := by
  have : IsLeftSelfInjective R := IsLeftSelfInjective.of_baer fun I g ↦ by
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
    have haI : a ∈ I := ha.symm ▸ Submodule.mem_span_singleton_self a
    let b : R := g ⟨a, haI⟩
    have hrange_le : Module.length R (LinearMap.range g) ≤ Module.length R I :=
      Module.length_le_of_surjective g.rangeRestrict g.surjective_rangeRestrict
    have hle : LinearMap.range g ≤ I := by
      rcases IsLeftChainRing.le_total (LinearMap.range g) I with hle | hle
      · exact hle
      · have hI_le : Module.length R I ≤ Module.length R (LinearMap.range g) :=
          Module.length_le_of_injective (Submodule.inclusion hle)
            (Submodule.inclusion_injective hle)
        exact (Submodule.eq_of_le_of_length_eq hle Module.length_ne_top
          (le_antisymm hI_le hrange_le)).ge
    have hbI : b ∈ Submodule.span R {a} := ha ▸ hle ⟨⟨a, haI⟩, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hbI
    have hra : b ∈ Submodule.span Rᵐᵒᵖ {a} := by
      rw [← hr, smul_eq_mul]
      exact IsRightChainRing.mul_mem_left (Submodule.span Rᵐᵒᵖ {a}) r
        (Submodule.mem_span_singleton_self a)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hra
    change a * c.unop = b at hc
    refine ⟨LinearMap.mulRight R c.unop, fun x hx ↦ ?_⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (ha ▸ hx)
    have hgx : g ⟨s • a, hx⟩ = s • b := by simpa using g.map_smul s ⟨a, haI⟩
    change (s * a) * c.unop = g ⟨s • a, hx⟩
    rw [hgx, smul_eq_mul, ← hc, mul_assoc]
  exact IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective

end Structure

section Examples

/-- Every division ring is a left chain ring. -/
instance instIsLeftChainRingDivisionRing (D : Type u) [DivisionRing D] : IsLeftChainRing D where
  finite_isPrincipal := by
    refine ({⊥, ⊤} : Set (Ideal D)).toFinite.subset fun I _ ↦ ?_
    rcases eq_bot_or_eq_top I with rfl | rfl <;> simp
  le_or_le_of_isPrincipal I₁ _ _ _ :=
    (eq_bot_or_eq_top I₁).elim (fun h ↦ Or.inl (h ▸ bot_le)) (fun h ↦ Or.inr (h ▸ le_top))

/-- Every division ring is a two-sided chain ring. -/
instance instIsChainRingDivisionRing (D : Type u) [DivisionRing D] : IsChainRing D where
  toIsLeftChainRing := inferInstance
  isLeftChainRing_op := inferInstance

/-- Every prime-power residue ring `ZMod (p ^ m)` is a two-sided chain ring. -/
instance instIsChainRingZModPrimePow (p m : ℕ) [hp : Fact p.Prime] :
    IsChainRing (ZMod (p ^ m)) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hpow : ∀ I : Ideal (ZMod (p ^ m)), I.IsPrincipal →
      ∃ k : ℕ, I = Ideal.span {(p : ZMod (p ^ m)) ^ k} := by
    rintro I ⟨⟨x, rfl⟩⟩
    by_cases hx0 : x = 0
    · refine ⟨m, ?_⟩
      have hpm0 : ((p : ZMod (p ^ m)) ^ m) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hx0, hpm0]
    · have hval : x.val ≠ 0 := fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
      obtain ⟨k, q, hq, hkq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hval p hp.out.ne_one
      have hcop : (p ^ m).Coprime q := (hp.out.coprime_iff_not_dvd.mpr hq).pow_left m
      have hu : IsUnit (q : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime q (p ^ m)).mpr hcop.symm
      have hx_eq : x = (p : ZMod (p ^ m)) ^ k * (q : ZMod (p ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, hkq, Nat.cast_mul, Nat.cast_pow]
      exact ⟨k, hx_eq ▸ Ideal.span_singleton_mul_right_unit hu ((p : ZMod (p ^ m)) ^ k)⟩
  have : IsLeftChainRing (ZMod (p ^ m)) :=
    { finite_isPrincipal := Set.toFinite _
      le_or_le_of_isPrincipal := fun I₁ I₂ h₁ h₂ ↦ by
        obtain ⟨k₁, rfl⟩ := hpow I₁ h₁
        obtain ⟨k₂, rfl⟩ := hpow I₂ h₂
        rcases le_total k₁ k₂ with hle | hle
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          exact Or.inr ((Ideal.span_singleton_le_iff_mem _).mpr
            (pow_add (p : ZMod (p ^ m)) k₁ d ▸
              Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          exact Or.inl ((Ideal.span_singleton_le_iff_mem _).mpr
            (pow_add (p : ZMod (p ^ m)) k₂ d ▸
              Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))) }
  exact IsLeftChainRing.isChainRing_of_commRing

/-- `ZMod 4` is a two-sided chain ring that is not semisimple. -/
theorem isChainRing_zmod_four_and_not_isSemisimpleRing :
    IsChainRing (ZMod 4) ∧ ¬ IsSemisimpleRing (ZMod 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨instIsChainRingZModPrimePow 2 2, isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing.2⟩

/-- `ZMod 2 × ZMod 2` is a commutative quasi-Frobenius principal ideal ring that is not a left
chain ring, witnessing strictness of the inclusion of chain rings inside quasi-Frobenius principal
ideal rings. -/
theorem isQuasiFrobenius_and_pir_not_isLeftChainRing_zmod_two_prod :
    IsQuasiFrobenius (ZMod 2 × ZMod 2) ∧
      IsPrincipalIdealRing (ZMod 2 × ZMod 2) ∧
      ¬ IsLeftChainRing (ZMod 2 × ZMod 2) :=
  ⟨isQuasiFrobenius_prod_iff.mpr ⟨inferInstance, inferInstance⟩,
    PaperLib.ZMod.finite_pir_not_isLocalRing_prod_two_two.2.2.1,
    fun h ↦ PaperLib.ZMod.finite_pir_not_isLocalRing_prod_two_two.2.2.2
      (@IsLeftChainRing.isLocalRing (ZMod 2 × ZMod 2) _ h inferInstance)⟩

end Examples

end Ring

/-! ### 3. Projective modules, socle lengths, and free hulls over two-sided chain rings -/

section ChainRingModules

private theorem length_sup_le_add {R : Type u} [Ring R] {Q : Type v} [AddCommGroup Q] [Module R Q]
    (A B : Submodule R Q) :
    Module.length R ↥(A ⊔ B) ≤ Module.length R A + Module.length R B := by
  let f : A × B →ₗ[R] ↥(A ⊔ B) :=
    Submodule.inclusion le_sup_left ∘ₗ LinearMap.fst R A B +
      Submodule.inclusion le_sup_right ∘ₗ LinearMap.snd R A B
  have hf : Function.Surjective f := fun z ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.property
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  exact (Module.length_le_of_surjective f hf).trans_eq (Module.length_prod R A B)

private theorem jacobson_smul_socle_eq_zero {R : Type u} [Ring R]
    {D : Type v} [AddCommGroup D] [Module R D] {x : D} (hx : x ∈ TauCeti.socle R D)
    {r : R} (hr : r ∈ Ring.jacobson R) : r • x = 0 := by
  let A : Submodule R D :=
    { carrier := {z : D | ∀ s ∈ Ring.jacobson R, s • z = 0}
      add_mem' := fun ha hb s hs ↦ by rw [smul_add, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ ↦ smul_zero s
      smul_mem' := fun c {z} hz s hs ↦ by
        rw [← mul_smul]; exact hz (s * c) (Ideal.IsTwoSided.mul_mem_of_left c hs) }
  have hle : TauCeti.socle R D ≤ A := TauCeti.socle_le_iff.mpr fun S hS z hz s hs ↦ by
    have : IsSimpleModule R S := hS
    let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S ⟨z, hz⟩
    let K : Ideal R := LinearMap.ker φ
    have hker : Ring.jacobson R ≤ K := by
      rcases eq_bot_or_eq_top (LinearMap.range φ) with hbot | htop
      · have htop' : K = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp hbot)
        exact htop'.symm ▸ le_top
      · have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp htop
        have hS' : IsSimpleModule R (R ⧸ K) :=
          IsSimpleModule.congr (φ.quotKerEquivOfSurjective hsurj)
        have : K.IsMaximal := ⟨isSimpleModule_iff_isCoatom.mp hS'⟩
        exact Ring.jacobson_le_of_isMaximal K
    exact congrArg Subtype.val (hker hs)
  exact hle hx r hr

variable {R : Type u} [Ring R] [Ring.IsChainRing R]

private theorem toNat_length_socle_le_spanFinrank [Nontrivial R]
    {D : Type v} [AddCommGroup D] [Module R D] (hD : IsFiniteLength R D) :
    (Module.length R (TauCeti.socle R D)).toNat ≤ (⊤ : Submodule R D).spanFinrank := by
  classical
  have : IsNoetherian R D := (isFiniteLength_iff_isNoetherian_isArtinian.mp hD).1
  have : Module.Finite R D := ⟨IsNoetherian.noetherian ⊤⟩
  have : IsLocalRing R := Ring.IsLeftChainRing.isLocalRing (R := R)
  let Q := TauCeti.socle R D
  have hcyclic : ∀ x : Q, Module.length R ↥(Submodule.span R {x}) ≤ 1 := fun x ↦ by
    let φ : R →ₗ[R] ↥(Submodule.span R {x}) :=
      (LinearMap.toSpanSingleton R Q x).codRestrict (Submodule.span R {x})
        fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
    have hφ_surj : Function.Surjective φ := fun y ↦ by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.property
      exact ⟨r, Subtype.ext hr⟩
    have hker : Ring.jacobson R ≤ LinearMap.ker φ := fun r hr ↦ by
      rw [LinearMap.mem_ker]
      exact Subtype.ext (Subtype.ext (jacobson_smul_socle_eq_zero x.property hr))
    let ψ := (Ring.jacobson R).liftQ φ hker
    have hψ : Function.Surjective ψ := fun y ↦ by
      obtain ⟨r, hr⟩ := hφ_surj y
      exact ⟨Submodule.Quotient.mk r, hr⟩
    have hmax : (Ring.jacobson R).IsMaximal := inferInstance
    have : IsSimpleModule R (R ⧸ Ring.jacobson R) := isSimpleModule_iff_isCoatom.mpr hmax.out
    exact (Module.length_le_of_surjective ψ hψ).trans_eq
      (Module.length_eq_one R (R ⧸ Ring.jacobson R))
  have hfinset : ∀ T : Finset Q, Module.length R ↥(Submodule.span R (T : Set Q)) ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Submodule.span_empty, Module.length_bot]
      simp
    | insert x T hx ih =>
      rw [Finset.coe_insert, Submodule.span_insert, Finset.card_insert_of_notMem hx, Nat.cast_add,
        Nat.cast_one, add_comm (T.card : ℕ∞) 1]
      exact (length_sup_le_add _ _).trans (add_le_add (hcyclic x) ih)
  obtain ⟨T, hTcard, hTspan⟩ :=
    (IsNoetherian.noetherian (⊤ : Submodule R Q)).exists_span_finset_card_eq_spanFinrank
  have hQ_len : Module.length R Q ≤ ((⊤ : Submodule R Q).spanFinrank : ℕ∞) := by
    calc Module.length R Q
        = Module.length R (⊤ : Submodule R Q) := Module.length_top.symm
      _ = Module.length R ↥(Submodule.span R (T : Set Q)) := by rw [hTspan]
      _ ≤ T.card := hfinset T
      _ = (⊤ : Submodule R Q).spanFinrank := by rw [hTcard]
  have hQ_nat : (Module.length R Q).toNat ≤ Q.spanFinrank := by
    rw [← Submodule.spanFinrank_top Q]
    exact ENat.toNat_le_of_le_natCast hQ_len
  exact hQ_nat.trans (Submodule.spanFinrank_le_top Q)

/-- Every finite-length projective left module `H` over a nontrivial two-sided chain ring `R` is
linearly equivalent to a finite free module `Fin r → R`. -/
theorem Module.exists_fin_pi_linearEquiv_of_projective [Nontrivial R]
    (H : Type v) [AddCommGroup H] [Module R H] [Module.Projective R H]
    (hH : IsFiniteLength R H) :
    ∃ r : ℕ, Nonempty (H ≃ₗ[R] (Fin r → R)) := by
  suffices ∀ (n : ℕ) (H : Type v) [AddCommGroup H] [Module R H] [Module.Projective R H],
      IsFiniteLength R H → (Module.length R H).toNat = n →
      ∃ r : ℕ, Nonempty (H ≃ₗ[R] (Fin r → R)) from
    this (Module.length R H).toNat H hH rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ hHlen hn
    by_cases hsub : Subsingleton H
    · exact ⟨0, ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
                   map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
                   left_inv := fun x ↦ Subsingleton.elim _ x
                   right_inv := fun x ↦ Subsingleton.elim _ x }⟩⟩
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
      have : IsNoetherian R H := (isFiniteLength_iff_isNoetherian_isArtinian.mp hHlen).1
      have : IsArtinian R H := (isFiniteLength_iff_isNoetherian_isArtinian.mp hHlen).2
      obtain ⟨T₀, hT₀, _⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : Submodule R H)).resolve_left top_ne_bot
      have : IsSimpleModule R T₀ := isSimpleModule_iff_isAtom.mpr hT₀
      obtain ⟨e, he, _, _, ψ, _, hψ_inj⟩ :=
        Ring.exists_isPrimitiveIdempotent_injective_extension_of_baer
          (Module.Baer.of_projective (R := R) (P := H)) T₀.subtype T₀.injective_subtype
      have : IsLocalRing R := Ring.IsLeftChainRing.isLocalRing (R := R)
      have he1 : e = 1 :=
        (he.isIdempotentElem.eq_zero_or_eq_one_of_isLocalRing).resolve_left he.ne_zero
      let eI : R ≃ₗ[R] Ideal.span {e} :=
        Submodule.topEquiv.symm.trans
          (LinearEquiv.ofEq _ _ (by rw [he1, Ideal.span_singleton_one]))
      let ι : R →ₗ[R] H := ψ ∘ₗ eI.toLinearMap
      have hι_inj : Function.Injective ι := hψ_inj.comp eI.injective
      obtain ⟨ρ, hρι⟩ :=
        (Ring.IsLeftSelfInjective.baer_self (R := R)).extension_property ι hι_inj LinearMap.id
      have hρι_apply : ∀ r : R, ρ (ι r) = r := fun r ↦ LinearMap.congr_fun hρι r
      let K : Submodule R H := LinearMap.ker ρ
      let p : H →ₗ[R] K :=
        { toFun := fun h ↦ ⟨h - ι (ρ h), by simp [K, LinearMap.mem_ker, hρι_apply]⟩
          map_add' := fun x y ↦ by ext; simp [sub_add_sub_comm]
          map_smul' := fun r x ↦ by
            ext
            change r • x - ι (ρ (r • x)) = r • (x - ι (ρ x))
            rw [ρ.map_smul, ι.map_smul, smul_sub] }
      have hpK : p ∘ₗ K.subtype = LinearMap.id :=
        LinearMap.ext fun x ↦ Subtype.ext (by
          have hx0 : ρ x.val = 0 := x.property
          simp [p, hx0])
      have : Module.Projective R K := Module.Projective.of_split K.subtype p hpK
      have hKlen : IsFiniteLength R K :=
        isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
      let e_split : H ≃ₗ[R] R × K :=
        { toFun := fun h ↦ (ρ h, p h)
          invFun := fun q ↦ ι q.1 + q.2.val
          map_add' := fun x y ↦ by ext <;> simp
          map_smul' := fun r x ↦ by ext <;> simp
          left_inv := fun h ↦ by simp [p]
          right_inv := fun ⟨r, k⟩ ↦ by
            have hk0 : ρ k.val = 0 := k.property
            exact Prod.ext (by simp [hρι_apply, hk0])
              (Subtype.ext (by simp [p, hρι_apply, hk0])) }
      have hlen_H : (Module.length R H).toNat =
          (Module.length R R).toNat + (Module.length R K).toNat := by
        have hEq : Module.length R H = Module.length R R + Module.length R K :=
          e_split.length_eq.trans (Module.length_prod R R K)
        rw [hEq, ENat.toNat_add Module.length_ne_top Module.length_ne_top]
      have hR_pos : 0 < (Module.length R R).toNat :=
        ENat.toNat_pos (ne_of_gt Module.length_pos) Module.length_ne_top
      obtain ⟨r, ⟨eK⟩⟩ := ih (Module.length R K).toNat (by omega) K hKlen rfl
      refine ⟨r + 1, ⟨e_split.trans ((LinearEquiv.prodCongr (LinearEquiv.refl R R) eK).trans
        (Fin.consLinearEquiv R (fun _ : Fin (r + 1) ↦ R)))⟩⟩

private theorem isSimpleModule_socle_self [Nontrivial R] :
    IsSimpleModule R (TauCeti.socle R R) := by
  obtain ⟨S₀, hS₀, _⟩ := (eq_bot_or_exists_atom_le (⊤ : Ideal R)).resolve_left top_ne_bot
  have hS₀_sim : IsSimpleModule R S₀ := isSimpleModule_iff_isAtom.mpr hS₀
  have hEq : TauCeti.socle R R = S₀ := by
    refine le_antisymm (TauCeti.socle_le_iff.mpr fun S hS ↦ ?_) ?_
    · have hS_atom : IsAtom S := isSimpleModule_iff_isAtom.mp hS
      rcases Ring.IsLeftChainRing.le_total S S₀ with hle | hle
      · exact hle
      · exact ((hS_atom.le_iff.mp hle).resolve_left hS₀.1).ge
    · simpa only [Submodule.range_subtype] using
        TauCeti.range_le_socle_of_isSimpleModule S₀.subtype
  exact hEq ▸ hS₀_sim

private theorem length_socle_fin_pi [Nontrivial R] :
    ∀ r : ℕ, Module.length R (TauCeti.socle R (Fin r → R)) = r
  | 0 => by simp
  | r + 1 => by
    let e : (R × (Fin r → R)) ≃ₗ[R] (Fin (r + 1) → R) :=
      Fin.consLinearEquiv R (fun _ : Fin (r + 1) ↦ R)
    let e_prod : ↥((TauCeti.socle R R).prod (TauCeti.socle R (Fin r → R))) ≃ₗ[R]
        TauCeti.socle R R × TauCeti.socle R (Fin r → R) :=
      { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
        invFun := fun p ↦ ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have : IsSimpleModule R (TauCeti.socle R R) := isSimpleModule_socle_self
    calc Module.length R (TauCeti.socle R (Fin (r + 1) → R))
        = Module.length R (TauCeti.socle R (R × (Fin r → R))) :=
          (TauCeti.socleEquiv e).symm.length_eq
      _ = Module.length R ↥((TauCeti.socle R R).prod (TauCeti.socle R (Fin r → R))) :=
          (LinearEquiv.ofEq _ _ (TauCeti.socle_prod (R := R) (M := R) (N := Fin r → R))).length_eq
      _ = Module.length R (TauCeti.socle R R) + Module.length R (TauCeti.socle R (Fin r → R)) :=
          e_prod.length_eq.trans
            (Module.length_prod R (TauCeti.socle R R) (TauCeti.socle R (Fin r → R)))
      _ = (r + 1 : ℕ) := by
          rw [Module.length_eq_one, length_socle_fin_pi r, Nat.cast_add, Nat.cast_one, add_comm]

/-- Over a nontrivial two-sided chain ring `R`, the finite free module `Fin r → R` has
top-submodule `spanFinrank` equal to `r`. -/
theorem Submodule.spanFinrank_fin_pi_of_isChainRing [Nontrivial R] (r : ℕ) :
    (⊤ : Submodule R (Fin r → R)).spanFinrank = r := by
  have hle : (⊤ : Submodule R (Fin r → R)).spanFinrank ≤ r := by
    have h1 : (⊤ : Submodule R R).spanFinrank ≤ 1 := by
      simpa using Submodule.spanFinrank_le_card_of_span_eq (S := {(1 : R)})
        (by simp [Ideal.span_singleton_one])
    calc (⊤ : Submodule R (Fin r → R)).spanFinrank
        ≤ Fintype.card (Fin r) * (⊤ : Submodule R R).spanFinrank :=
          Submodule.spanFinrank_pi_top_le
      _ ≤ r * 1 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_left r h1
      _ = r := Nat.mul_one r
  have hfin : IsFiniteLength R (Fin r → R) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hge : r ≤ (⊤ : Submodule R (Fin r → R)).spanFinrank := by
    have hsoc : (Module.length R (TauCeti.socle R (Fin r → R))).toNat = r := by
      rw [length_socle_fin_pi r, ENat.toNat_natCast]
    calc r = (Module.length R (TauCeti.socle R (Fin r → R))).toNat := hsoc.symm
      _ ≤ (⊤ : Submodule R (Fin r → R)).spanFinrank := toNat_length_socle_le_spanFinrank hfin
  exact le_antisymm hle hge

/-- For any finite-length projective left module `H` over a nontrivial two-sided chain ring `R`,
`(Module.length R H).toNat = (⊤ : Submodule R H).spanFinrank * (Module.length R R).toNat` and
`(⊤ : Submodule R H).spanFinrank = (Module.length R (TauCeti.socle R H)).toNat`. -/
theorem Module.toNat_length_eq_spanFinrank_mul_of_projective [Nontrivial R]
    (H : Type v) [AddCommGroup H] [Module R H] [Module.Projective R H]
    (hH : IsFiniteLength R H) :
    (Module.length R H).toNat =
      (⊤ : Submodule R H).spanFinrank * (Module.length R R).toNat ∧
      (⊤ : Submodule R H).spanFinrank = (Module.length R (TauCeti.socle R H)).toNat := by
  obtain ⟨r, ⟨e⟩⟩ := Module.exists_fin_pi_linearEquiv_of_projective H hH
  have hrank : (⊤ : Submodule R H).spanFinrank = r :=
    (Submodule.spanFinrank_top_eq_of_linearEquiv e).trans
      (Submodule.spanFinrank_fin_pi_of_isChainRing r)
  have hsoc : (Module.length R (TauCeti.socle R H)).toNat = r := by
    rw [(TauCeti.socleEquiv e).length_eq, length_socle_fin_pi r, ENat.toNat_natCast]
  have hlen : (Module.length R H).toNat = r * (Module.length R R).toNat := by
    rw [e.length_eq, Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.toNat_mul, ENat.toNat_natCast]
  exact ⟨hlen.trans (hrank ▸ rfl), hrank.trans hsoc.symm⟩

private theorem exists_free_hull_fin_pi [Nontrivial R] {m : ℕ}
    (B : Submodule R (Fin m → R)) :
    B.spanFinrank = (Module.length R ↥(B ⊓ TauCeti.socle R (Fin m → R))).toNat ∧
      ∃ H : Submodule R (Fin m → R), Module.Free R H ∧ B ≤ H ∧
        H.spanFinrank = B.spanFinrank ∧
        B ⊓ TauCeti.socle R (Fin m → R) = H ⊓ TauCeti.socle R (Fin m → R) := by
  have : Module.Injective R (Fin m → R) :=
    (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ (Fin m → R)).mp inferInstance
  obtain ⟨H, hBH_range, hEnv⟩ :=
    B.subtype.exists_isInjectiveEnvelope_submodule B.injective_subtype
  have hBH : B ≤ H := by simpa only [Submodule.range_subtype] using hBH_range
  have : Module.Injective R H := hEnv.moduleInjective
  have : Module.Projective R H :=
    (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ H).mpr inferInstance
  have hH_len : IsFiniteLength R H :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨r, ⟨eH⟩⟩ := Module.exists_fin_pi_linearEquiv_of_projective H hH_len
  have : Module.Free R H := Module.Free.of_equiv eH.symm
  have h_soc_eq : B ⊓ TauCeti.socle R (Fin m → R) = H ⊓ TauCeti.socle R (Fin m → R) := by
    refine le_antisymm (inf_le_inf_right _ hBH) (le_inf ?_ inf_le_right)
    rw [← TauCeti.map_subtype_socle H]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := hEnv.isEssential_range.socle_le hy
    have hxy : (x : Fin m → R) = (y : Fin m → R) := congrArg Subtype.val hx
    change (y : Fin m → R) ∈ B
    rw [← hxy]
    exact x.property
  have hsoc_len : ∀ D : Submodule R (Fin m → R),
      (Module.length R (TauCeti.socle R D)).toNat =
        (Module.length R ↥(D ⊓ TauCeti.socle R (Fin m → R))).toNat := fun D ↦ by
    congr 1
    exact (((TauCeti.socle R D).equivMapOfInjective D.subtype D.injective_subtype).trans
      (LinearEquiv.ofEq _ _ (TauCeti.map_subtype_socle D))).length_eq
  have hH_rank : H.spanFinrank = (Module.length R ↥(H ⊓ TauCeti.socle R (Fin m → R))).toNat := by
    rw [← Submodule.spanFinrank_top H]
    exact (Module.toNat_length_eq_spanFinrank_mul_of_projective H hH_len).2.trans (hsoc_len H)
  have hB_len : IsFiniteLength R B :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hB_ge : (Module.length R ↥(B ⊓ TauCeti.socle R (Fin m → R))).toNat ≤ B.spanFinrank := by
    rw [← hsoc_len B, ← Submodule.spanFinrank_top B]
    exact toNat_length_socle_le_spanFinrank hB_len
  have hB_le : B.spanFinrank ≤ H.spanFinrank := Submodule.spanFinrank_mono hBH
  have hB_eq : B.spanFinrank = (Module.length R ↥(B ⊓ TauCeti.socle R (Fin m → R))).toNat := by
    rw [← h_soc_eq] at hH_rank; omega
  exact ⟨hB_eq, H, inferInstance, hBH, by rw [hH_rank, ← h_soc_eq, hB_eq], h_soc_eq⟩

private theorem exists_free_hull_and_socle_core [Nontrivial R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (B : Submodule R M) :
    B.spanFinrank = (Module.length R ↥(B ⊓ TauCeti.socle R M)).toNat ∧
      ∃ H : Submodule R M, Module.Free R H ∧ B ≤ H ∧
        H.spanFinrank = B.spanFinrank ∧
        B ⊓ TauCeti.socle R M = H ⊓ TauCeti.socle R M := by
  have hM_len : IsFiniteLength R M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨m, ⟨eM⟩⟩ := Module.exists_fin_pi_linearEquiv_of_projective M hM_len
  let B' : Submodule R (Fin m → R) := B.map eM.toLinearMap
  obtain ⟨hB'_eq, H', hH'free, hB'H', hH'rank, h_soc_eq'⟩ := exists_free_hull_fin_pi B'
  let H : Submodule R M := H'.map eM.symm.toLinearMap
  have hH_free : Module.Free R H := Module.Free.of_equiv (eM.symm.submoduleMap H')
  have hBB'_eq : B'.map eM.symm.toLinearMap = B := by
    ext x; simp [B']
  have hBH : B ≤ H := hBB'_eq ▸ Submodule.map_mono hB'H'
  have hB_rank : B'.spanFinrank = B.spanFinrank :=
    Submodule.spanFinrank_map_eq_of_injective eM.toLinearMap eM.injective
  have hH_rank : H.spanFinrank = H'.spanFinrank :=
    Submodule.spanFinrank_map_eq_of_injective eM.symm.toLinearMap eM.symm.injective
  have hmap_soc : ∀ D' : Submodule R (Fin m → R),
      (D' ⊓ TauCeti.socle R (Fin m → R)).map eM.symm.toLinearMap =
        D'.map eM.symm.toLinearMap ⊓ TauCeti.socle R M := fun D' ↦ by
    rw [Submodule.map_inf eM.symm.toLinearMap eM.symm.injective, TauCeti.socle_map_equiv eM.symm]
  have hB_soc_len :
      Module.length R ↥(B' ⊓ TauCeti.socle R (Fin m → R)) =
        Module.length R ↥(B ⊓ TauCeti.socle R M) :=
    ((eM.symm.submoduleMap (B' ⊓ TauCeti.socle R (Fin m → R))).trans
      (LinearEquiv.ofEq _ _ ((hmap_soc B').trans (by rw [hBB'_eq])))).length_eq
  have h_soc_eq : B ⊓ TauCeti.socle R M = H ⊓ TauCeti.socle R M := by
    have := congrArg (Submodule.map eM.symm.toLinearMap) h_soc_eq'
    rwa [hmap_soc B', hBB'_eq, hmap_soc H'] at this
  exact ⟨by rw [← hB_rank, hB'_eq, hB_soc_len], H, hH_free, hBH,
    by rw [hH_rank, hH'rank, hB_rank], h_soc_eq⟩

/-- Over a nontrivial two-sided chain ring `R`, the `spanFinrank` of any submodule `B` of a
finitely generated free left `R`-module `M` equals the composition length
`(Module.length R ↥(B ⊓ TauCeti.socle R M)).toNat`. -/
theorem Submodule.spanFinrank_eq_socle_length_of_isChainRing [Nontrivial R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (B : Submodule R M) :
    B.spanFinrank = (Module.length R ↥(B ⊓ TauCeti.socle R M)).toNat :=
  (exists_free_hull_and_socle_core B).1

/-- Over a nontrivial two-sided chain ring `R`, every submodule `B` of a finitely generated free
left `R`-module `M` is contained in a free submodule `H` with `H.spanFinrank = B.spanFinrank`,
`B ⊓ TauCeti.socle R M = H ⊓ TauCeti.socle R M`, and
`∀ V : Submodule R M, (B ⊓ V).spanFinrank = (H ⊓ V).spanFinrank`. -/
theorem Submodule.exists_free_hull_and_socle_eq_of_isChainRing [Nontrivial R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (B : Submodule R M) :
    ∃ H : Submodule R M, Module.Free R H ∧ B ≤ H ∧
      H.spanFinrank = B.spanFinrank ∧
      B ⊓ TauCeti.socle R M = H ⊓ TauCeti.socle R M ∧
      ∀ V : Submodule R M, (B ⊓ V).spanFinrank = (H ⊓ V).spanFinrank := by
  obtain ⟨_, H, hHfree, hBH, hHrank, hsoc⟩ := exists_free_hull_and_socle_core B
  refine ⟨H, hHfree, hBH, hHrank, hsoc, fun V ↦ ?_⟩
  rw [Submodule.spanFinrank_eq_socle_length_of_isChainRing (B ⊓ V),
    Submodule.spanFinrank_eq_socle_length_of_isChainRing (H ⊓ V)]
  have hEq : (B ⊓ V) ⊓ TauCeti.socle R M = (H ⊓ V) ⊓ TauCeti.socle R M := by
    rw [inf_right_comm B V, hsoc, inf_right_comm H V]
  rw [hEq]

/-- Over a two-sided chain ring `R`, every submodule `B` of a finitely generated free left
`R`-module `M` admits a free hull `H : Submodule R M` containing `B` with
`H.spanFinrank = B.spanFinrank` and
`∀ V : Submodule R M, (B ⊓ V).spanFinrank = (H ⊓ V).spanFinrank`. -/
theorem Submodule.exists_free_hull_of_isChainRing
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (B : Submodule R M) :
    ∃ H : Submodule R M, Module.Free R H ∧ B ≤ H ∧
      H.spanFinrank = B.spanFinrank ∧
      ∀ V : Submodule R M, (B ⊓ V).spanFinrank = (H ⊓ V).spanFinrank := by
  by_cases hnt : Nontrivial R
  · obtain ⟨H, hHfree, hBH, hHrank, _, hV⟩ :=
      Submodule.exists_free_hull_and_socle_eq_of_isChainRing B
    exact ⟨H, hHfree, hBH, hHrank, hV⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨⊤, Module.Free.of_equiv (Submodule.topEquiv (R := R) (M := M)).symm, le_top,
      by simp [Submodule.spanFinrank_subsingleton],
      fun _ ↦ by simp [Submodule.spanFinrank_subsingleton]⟩

end ChainRingModules
