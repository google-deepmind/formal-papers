module

public import PaperLib.LinearAlgebra.Projectivization.PlanarConic
public import PaperLib.LinearAlgebra.Projectivization.PseudoArc

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Odd-Order Planar-Arc Bound and Two-Subfield Rigidity for Desarguesian Spreads

This module establishes paper-independent finite projective geometry and quadratic endomorphism
algebra results proved strictly under standard Lean axioms:

1. **Bose's odd-order planar-arc bound**
   (`Projectivization.IsPlanarArc.ncard_le_card_add_one_of_odd`):
   over a finite field `F` of odd order, every planar arc `S ⊆ ℙ F V` (`dim_F V = 3`) has
   cardinality at most `Nat.card F + 1`.
2. **Desarguesian spread algebra embedding on a product**
   (`Projectivization.exists_algHom_of_subsetDesarguesianSpread_prod`):
   if a Desarguesian spread of `W × W` modeled on `Fin 2 → E` (`[E : F] = dim_F W = 2`) contains
   `W × {0}`, `{0} × W`, the diagonal, and the graphs `{(U r w, w)}` of endomorphisms
   `U : R → Module.End F W`, then all `U r` lie in the image of a common `F`-algebra embedding
   `E →ₐ[F] Module.End F W`.
3. **Quadratic subfield rigidity in `Module.End F W`**
   (`Projectivization.range_eq_of_mem_nonscalar_algHom`,
   `Projectivization.eq_of_two_subfields_double_ratio`):
   two distinct quadratic subfields `ψ₁(E), ψ₂(E) ⊆ Module.End F W` (`dim_F W = 2`) have tensor
   product spanning `Module.End F W`; consequently, any pair of non-scalar elements
   `(ψ₁ α₁, ψ₂ β₁)` and `(ψ₁ α₂, ψ₂ β₂)` whose ratios `ψ₁ αᵢ * (ψ₂ βᵢ)⁻¹` lie in a common
   quadratic subfield and whose shifted ratios `ψ₁ (αᵢ - 1) * (ψ₂ (βᵢ - 1))⁻¹` lie in a common
   quadratic subfield must satisfy `ψ₁ α₂ = ψ₁ α₁`.

## Main results

* `Projectivization.IsPlanarArc.ncard_le_card_add_one_of_odd`
* `Projectivization.exists_algHom_of_subsetDesarguesianSpread_prod`
* `Projectivization.range_eq_of_mem_nonscalar_algHom`
* `Projectivization.eq_of_two_subfields_double_ratio`

## References

* R. C. Bose, *Mathematical theory of the symmetrical factorial design*,
  Sankhyā **8** (1947), 107–166.
* S. Ball, M. Lavrauw, *Arcs in finite projective spaces*,
  EMS Surv. Math. Sci. **6** (2019), 133–172.
* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Projectivization

/-! ### 1. Bose's Odd-Order Planar-Arc Bound -/

section PlanarArcBounds

/-- **Bose's odd-order planar-arc bound**: over a finite field `F` of odd order, every planar arc
`S ⊆ ℙ F V` in a projective plane (`Module.finrank F V = 3`) has cardinality at most
`Nat.card F + 1`. -/
theorem IsPlanarArc.ncard_le_card_add_one_of_odd {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] (hV : Module.finrank F V = 3)
    (hodd : Odd (Nat.card F)) {S : Set (Projectivization F V)}
    (hS : IsPlanarArc S) :
    S.ncard ≤ Nat.card F + 1 := by
  classical
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite F
  have hle2 := hS.ncard_le_card_add_two hV
  have hlines := isPlanarArc_iff_forall_line_ncard_le_two.mp hS
  by_contra hgt
  have hcard : S.ncard = Nat.card F + 2 := by omega
  have hq3 : 3 ≤ Nat.card F := by
    have h2 := Finite.one_lt_card (α := F)
    obtain ⟨m, hm⟩ := hodd
    omega
  have hS_two : 2 ≤ S.ncard := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Set.exists_subset_card_eq hS_two
  obtain ⟨p₁, B, hp₁B, rfl, hBcard⟩ := (Set.ncard_eq_succ (Set.toFinite A)).mp hAcard
  obtain ⟨p₂, rfl⟩ := Set.ncard_eq_one.mp hBcard
  have hp₁S : p₁ ∈ S := hAsub (Set.mem_insert p₁ _)
  have hp₂S : p₂ ∈ S := hAsub (Set.mem_insert_of_mem p₁ rfl)
  have h12 : p₁ ≠ p₂ := fun h ↦ hp₁B (by simp [h])
  have hx_exists : ∃ x : Projectivization F V, x ∉ S := by
    induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
    induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
    have hv12 : v₁ + v₂ ≠ 0 := by
      intro h0
      have hv1_eq : v₁ = (-1 : F) • v₂ := by simpa using eq_neg_of_add_eq_zero_left h0
      exact h12 ((Projectivization.mk_eq_mk_iff' F v₁ v₂ hv₁ hv₂).mpr ⟨-1, hv1_eq.symm⟩)
    let x : Projectivization F V := Projectivization.mk F (v₁ + v₂) hv12
    have hx_ne1 : x ≠ Projectivization.mk F v₁ hv₁ := by
      intro h
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F (v₁ + v₂) v₁ hv12 hv₁).mp h
      have hv2_eq : v₂ = (a - 1) • v₁ := by
        rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' ha.symm
      exact h12 ((Projectivization.mk_eq_mk_iff' F v₂ v₁ hv₂ hv₁).mpr ⟨a - 1, hv2_eq.symm⟩).symm
    have hx_ne2 : x ≠ Projectivization.mk F v₂ hv₂ := by
      intro h
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F (v₁ + v₂) v₂ hv12 hv₂).mp h
      have hv1_eq : v₁ = (a - 1) • v₂ := by
        rw [sub_smul, one_smul]; exact eq_sub_of_add_eq ha.symm
      exact h12 ((Projectivization.mk_eq_mk_iff' F v₁ v₂ hv₁ hv₂).mpr ⟨a - 1, hv1_eq.symm⟩)
    have hx_join : x ∈ joinLine (Projectivization.mk F v₁ hv₁) (Projectivization.mk F v₂ hv₂) := by
      rw [← Subspace.mem_submodule_iff _ hv12, submodule_joinLine, submodule_mk, submodule_mk]
      exact Submodule.add_mem_sup (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    exact ⟨x, fun hxS ↦ isPlanarArc_iff.mp hS hp₁S hp₂S hxS h12 hx_ne1.symm hx_ne2.symm hx_join⟩
  obtain ⟨x, hxS⟩ := hx_exists
  have hline_two : ∀ p ∈ S, ∀ L ∈ linePencil p,
      ((L : Set (Projectivization F V)) ∩ S).ncard = 2 := by
    intro p hp L hLp
    let Pf : Finset (Subspace F V) := (Set.toFinite (linePencil p)).toFinset
    let f (M : Subspace F V) : Finset (Projectivization F V) :=
      (Set.toFinite (((M : Set (Projectivization F V)) ∩ S) \ {p})).toFinset
    have hdisj : (Pf : Set (Subspace F V)).PairwiseDisjoint f :=
      fun M₁ hM₁ M₂ hM₂ hne ↦ by
        change Disjoint (f M₁) (f M₂); rw [Finset.disjoint_left]; intro y hy₁ hy₂
        have h1 := (Set.Finite.mem_toFinset _).mp hy₁
        have h2 := (Set.Finite.mem_toFinset _).mp hy₂
        exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint p
          ((Set.Finite.mem_toFinset _).mp hM₁) ((Set.Finite.mem_toFinset _).mp hM₂) hne)
          ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
    have hbiUnion : Pf.biUnion f = (Set.toFinite (S \ {p})).toFinset := by
      ext y; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_sdiff,
        Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff, Pf, f]
      exact ⟨fun ⟨_, _, ⟨_, hyS⟩, hyp⟩ ↦ ⟨hyS, hyp⟩, fun ⟨hyS, hyp⟩ ↦
        ⟨joinLine p y, joinLine_mem_linePencil hyp, ⟨mem_joinLine_right p y, hyS⟩, hyp⟩⟩
    have hle1 : ∀ M ∈ Pf, (f M).card ≤ 1 := fun M hM ↦ by
      have hMp : M ∈ linePencil p := (Set.Finite.mem_toFinset _).mp hM
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      change (((M : Set (Projectivization F V)) ∩ S) \ {p}).ncard ≤ 1
      have hpMS : ({p} : Set (Projectivization F V)) ⊆ (M : Set _) ∩ S :=
        Set.singleton_subset_iff.mpr ⟨hMp.1, hp⟩
      rw [Set.ncard_sdiff hpMS (Set.toFinite _), Set.ncard_singleton]
      have h2 := hlines M hMp.2
      omega
    have hsum_eq : ∑ M ∈ Pf, (f M).card = ∑ _M ∈ Pf, 1 := by
      rw [← Finset.card_biUnion hdisj, hbiUnion, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp) (Set.toFinite _), Set.ncard_singleton,
        hcard, Finset.sum_const, smul_eq_mul, mul_one,
        ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_linePencil_plane_eq hV p]
      omega
    have hLmem : L ∈ Pf := (Set.Finite.mem_toFinset _).mpr hLp
    have hfL : (f L).card = 1 := by
      by_contra hne1
      have hlt : (f L).card < 1 := lt_of_le_of_ne (hle1 L hLmem) hne1
      have hstrict := Finset.sum_lt_sum hle1 ⟨L, hLmem, hlt⟩
      omega
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hfL
    have hpLS : ({p} : Set (Projectivization F V)) ⊆ (L : Set _) ∩ S :=
      Set.singleton_subset_iff.mpr ⟨hLp.1, hp⟩
    rw [Set.ncard_sdiff hpLS (Set.toFinite _), Set.ncard_singleton] at hfL
    have h1 : 1 ≤ ((L : Set (Projectivization F V)) ∩ S).ncard := by
      have := Set.ncard_le_ncard hpLS (Set.toFinite _)
      rwa [Set.ncard_singleton] at this
    omega
  let Px : Finset (Subspace F V) := (Set.toFinite (linePencil x)).toFinset
  let g (M : Subspace F V) : Finset (Projectivization F V) :=
    (Set.toFinite ((M : Set (Projectivization F V)) ∩ S)).toFinset
  have hdisj_x : (Px : Set (Subspace F V)).PairwiseDisjoint g :=
    fun M₁ hM₁ M₂ hM₂ hne ↦ by
      change Disjoint (g M₁) (g M₂); rw [Finset.disjoint_left]; intro y hy₁ hy₂
      have h1 := (Set.Finite.mem_toFinset _).mp hy₁
      have h2 := (Set.Finite.mem_toFinset _).mp hy₂
      have hyx : y ≠ x := fun h ↦ hxS (h ▸ h1.2)
      exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint x
        ((Set.Finite.mem_toFinset _).mp hM₁) ((Set.Finite.mem_toFinset _).mp hM₂) hne)
        ⟨h1.1, hyx⟩ ⟨h2.1, hyx⟩
  have hbiUnion_x : Px.biUnion g = (Set.toFinite S).toFinset := by
    ext y; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      SetLike.mem_coe, Px, g]
    refine ⟨fun ⟨_, _, _, hyS⟩ ↦ hyS, fun hyS ↦ ?_⟩
    have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
    exact ⟨joinLine x y, joinLine_mem_linePencil hyx, mem_joinLine_right x y, hyS⟩
  have heven_g : ∀ M ∈ Px, Even (g M).card := fun M hM ↦ by
    have hMx : M ∈ linePencil x := (Set.Finite.mem_toFinset _).mp hM
    by_cases hne : (g M).Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hp' := (Set.Finite.mem_toFinset _).mp hp
      have h2 := hline_two p hp'.2 M ⟨hp'.1, hMx.2⟩
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact ⟨1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩
  have heven_S : Even S.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hbiUnion_x, Finset.card_biUnion hdisj_x]
    exact Finset.even_sum _ heven_g
  rw [hcard] at heven_S
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨r, hr⟩ := heven_S
  omega

end PlanarArcBounds

/-! ### 2. Desarguesian Spread Algebra Embedding on a Product -/

section ProductSpreadAlgHom

/-- If a Desarguesian spread of `W × W` modeled on `Fin 2 → E` (`[E : F] = dim_F W = 2`)
contains `W × {0}`, `{0} × W`, the diagonal `{(w, w)}`, and the graphs `{(U r w, w)}` of a family
of endomorphisms `U : R → Module.End F W`, then all `U r` lie in the image of a single `F`-algebra
embedding `E →ₐ[F] Module.End F W`. -/
theorem exists_algHom_of_subsetDesarguesianSpread_prod {F E W R : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup W] [Module F W]
    (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    (U : R → Module.End F W)
    (hS : ∃ S : Set (Submodule F (W × W)), IsDesarguesianSpread E 2 S ∧
      LinearMap.range (LinearMap.inl F W W) ∈ S ∧
      LinearMap.range (LinearMap.inr F W W) ∈ S ∧
      LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id : W →ₗ[F] W × W) ∈ S ∧
      ∀ r : R, LinearMap.range (LinearMap.prod (U r) LinearMap.id : W →ₗ[F] W × W) ∈ S) :
    ∃ ψ : E →ₐ[F] Module.End F W, ∀ r : R, U r ∈ Set.range ψ := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨S, hSp, hinl, hinr, hdiag, hgraph⟩ := hS
  obtain ⟨e, rfl⟩ := (isDesarguesianSpread_iff E).mp hSp
  obtain ⟨U₀, hU₀, he₀⟩ := hinl
  obtain ⟨v₀, hv₀, rfl⟩ := mem_stdDesarguesianSpread.mp hU₀
  obtain ⟨U₁, hU₁, he₁⟩ := hinr
  obtain ⟨v₁, hv₁, rfl⟩ := mem_stdDesarguesianSpread.mp hU₁
  obtain ⟨U₂, hU₂, he₂⟩ := hdiag
  obtain ⟨v₂, hv₂, rfl⟩ := mem_stdDesarguesianSpread.mp hU₂
  have hli01 : LinearIndependent E ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hmem0 : e (c 0 • v₀) ∈ LinearMap.range (LinearMap.inl F W W) := by
      rw [← he₀]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ (c 0) (Submodule.subset_span rfl))
    have hmem1 : e (c 1 • v₁) ∈ LinearMap.range (LinearMap.inr F W W) := by
      rw [← he₁]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ (c 1) (Submodule.subset_span rfl))
    have hesum : e (c 0 • v₀) + e (c 1 • v₁) = 0 := by rw [← map_add, hsum, map_zero]
    obtain ⟨x, hx⟩ := hmem0; obtain ⟨y, hy⟩ := hmem1
    have hxy : (x, (0 : W)) + (0, y) = 0 := by
      rw [← hx, ← hy] at hesum; exact hesum
    have hx0 : x = 0 := by simpa using congr_arg Prod.fst hxy
    have hy0 : y = 0 := by simpa using congr_arg Prod.snd hxy
    have hc0 : c 0 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hx, hx0]; simp))).resolve_right hv₀
    have hc1 : c 1 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hy, hy0]; simp))).resolve_right hv₁
    intro i; fin_cases i <;> assumption
  let bE : Module.Basis (Fin 2) E (Fin 2 → E) :=
    basisOfLinearIndependentOfCardEqFinrank hli01 (by simp)
  have hb0 : bE 0 = v₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli01 _) 0
  have hb1 : bE 1 = v₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli01 _) 1
  let a : E := bE.repr v₂ 0
  let b : E := bE.repr v₂ 1
  have hv₂_eq : a • v₀ + b • v₁ = v₂ := by
    have := bE.sum_repr v₂; rw [Fin.sum_univ_two, hb0, hb1] at this; exact this
  have ha0 : a ≠ 0 := by
    intro ha; rw [ha, zero_smul, zero_add] at hv₂_eq
    have hmem : e v₂ ∈ LinearMap.range (LinearMap.inr F W W) := by
      rw [← he₁, ← hv₂_eq]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ b (Submodule.subset_span rfl))
    have hmemd : e v₂ ∈ LinearMap.range
        (LinearMap.prod LinearMap.id LinearMap.id : W →ₗ[F] W × W) := by
      rw [← he₂]; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨y, hy⟩ := hmem; obtain ⟨z, hz⟩ := hmemd
    have hz0 : z = 0 := congr_arg Prod.fst (hz.trans hy.symm)
    exact hv₂ (e.injective (by rw [← hz, hz0]; simp))
  have hb0' : b ≠ 0 := by
    intro hb'; rw [hb', zero_smul, add_zero] at hv₂_eq
    have hmem : e v₂ ∈ LinearMap.range (LinearMap.inl F W W) := by
      rw [← he₀, ← hv₂_eq]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ a (Submodule.subset_span rfl))
    have hmemd : e v₂ ∈ LinearMap.range
        (LinearMap.prod LinearMap.id LinearMap.id : W →ₗ[F] W × W) := by
      rw [← he₂]; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨x, hx⟩ := hmem; obtain ⟨z, hz⟩ := hmemd
    have hz0 : z = 0 := congr_arg Prod.snd (hz.trans hx.symm)
    exact hv₂ (e.injective (by rw [← hz, hz0]; simp))
  let g_lin : (Fin 2 → E) →ₗ[E] (Fin 2 → E) :=
    { toFun := fun x ↦ x 0 • (a • v₀) + x 1 • (b • v₁)
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun c x ↦ by simp [smul_add, mul_smul] }
  have hg_inj : Function.Injective g_lin := (injective_iff_map_eq_zero g_lin).mpr fun x hx ↦ by
    have hlin : (x 0 * a) • v₀ + (x 1 * b) • v₁ = 0 := by simpa [g_lin, mul_smul] using hx
    have hsum := Fintype.linearIndependent_iff.mp hli01 ![x 0 * a, x 1 * b]
      (by simpa [Fin.sum_univ_two] using hlin)
    ext i; fin_cases i
    · exact (mul_eq_zero.mp (hsum 0)).resolve_right ha0
    · exact (mul_eq_zero.mp (hsum 1)).resolve_right hb0'
  let g : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) := LinearEquiv.ofBijective g_lin
    ⟨hg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hg_inj⟩
  let e' : (Fin 2 → E) ≃ₗ[F] (W × W) := (g.restrictScalars F).trans e
  have he'_inl : ∀ x : E, (e' ![x, 0]).2 = 0 := fun x ↦ by
    have hmem : e' ![x, 0] ∈ LinearMap.range (LinearMap.inl F W W) := by
      rw [← he₀]; refine Submodule.mem_map_of_mem ?_
      change g ![x, 0] ∈ Submodule.span E {v₀}
      have hgx : g ![x, 0] = (x * a) • v₀ := by
        change x • (a • v₀) + (0 : E) • (b • v₁) = (x * a) • v₀
        rw [zero_smul, add_zero, smul_smul]
      rw [hgx]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem; simpa using congr_arg Prod.snd hu.symm
  have he'_inr : ∀ y : E, (e' ![0, y]).1 = 0 := fun y ↦ by
    have hmem : e' ![0, y] ∈ LinearMap.range (LinearMap.inr F W W) := by
      rw [← he₁]; refine Submodule.mem_map_of_mem ?_
      change g ![0, y] ∈ Submodule.span E {v₁}
      have hgy : g ![0, y] = (y * b) • v₁ := by
        change (0 : E) • (a • v₀) + y • (b • v₁) = (y * b) • v₁
        rw [zero_smul, zero_add, smul_smul]
      rw [hgy]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem; simpa using congr_arg Prod.fst hu.symm
  have he'_diag : ∀ x : E, (e' ![x, x]).1 = (e' ![x, x]).2 := fun x ↦ by
    have hmem : e' ![x, x] ∈ LinearMap.range
        (LinearMap.prod LinearMap.id LinearMap.id : W →ₗ[F] W × W) := by
      rw [← he₂]; refine Submodule.mem_map_of_mem ?_
      change g ![x, x] ∈ Submodule.span E {v₂}
      have hgx : g ![x, x] = x • v₂ := by
        change x • (a • v₀) + x • (b • v₁) = x • v₂; rw [← smul_add, hv₂_eq]
      rw [hgx]; exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem
    exact (congr_arg Prod.fst hu).symm.trans (congr_arg Prod.snd hu)
  let φ_lin : E →ₗ[F] W :=
    { toFun := fun x ↦ (e' ![x, 0]).1
      map_add' := fun x y ↦ by
        have h : (![x + y, 0] : Fin 2 → E) = ![x, 0] + ![y, 0] := by ext i; fin_cases i <;> simp
        rw [h, map_add]; rfl
      map_smul' := fun c x ↦ by
        have h : (![c • x, 0] : Fin 2 → E) = c • ![x, 0] := by ext i; fin_cases i <;> simp
        rw [h, map_smul]; rfl }
  have he'_eq : ∀ x y : E, e' ![x, y] = (φ_lin x, φ_lin y) := fun x y ↦ by
    have hxy : (![x, y] : Fin 2 → E) = ![x, 0] + ![0, y] := by ext i; fin_cases i <;> simp
    have hxx : (![y, y] : Fin 2 → E) = ![y, 0] + ![0, y] := by ext i; fin_cases i <;> simp
    have h2 : (e' ![0, y]).2 = φ_lin y := by
      have hd := he'_diag y; rw [hxx, map_add] at hd
      simp only [Prod.fst_add, Prod.snd_add, he'_inl, he'_inr, add_zero, zero_add] at hd
      exact hd.symm
    rw [hxy, map_add]
    exact Prod.ext (by simp [φ_lin, he'_inr]) (by simp [he'_inl, h2])
  have hφ_inj : Function.Injective φ_lin := (injective_iff_map_eq_zero φ_lin).mpr fun x hx ↦ by
    have h0 : e' ![x, 0] = 0 := by rw [he'_eq, hx, map_zero]; rfl
    simpa using congr_fun (e'.injective (h0.trans (map_zero e').symm)) 0
  let φ : E ≃ₗ[F] W := LinearEquiv.ofBijective φ_lin
    ⟨hφ_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hh.trans hW.symm)).mp hφ_inj⟩
  let ψ : E →ₐ[F] Module.End F W :=
    { toFun := fun α ↦ φ.toLinearMap.comp ((LinearMap.mulLeft F α).comp φ.symm.toLinearMap)
      map_one' := by ext w; simp
      map_mul' := fun α β ↦ by ext w; simp [LinearMap.mulLeft_apply]
      map_zero' := by ext w; simp
      map_add' := fun α β ↦ by ext w; simp [LinearMap.mulLeft_apply, add_mul]
      commutes' := fun c ↦ by
        ext w; change φ (algebraMap F E c * φ.symm w) = c • w
        rw [← Algebra.smul_def, map_smul, φ.apply_symm_apply] }
  refine ⟨ψ, fun r ↦ ?_⟩
  obtain ⟨Ur, hUr, her⟩ := hgraph r
  obtain ⟨vr, hvr, rfl⟩ := mem_stdDesarguesianSpread.mp hUr
  let wr : Fin 2 → E := g.symm vr
  have hwr0 : wr ≠ 0 := fun h ↦ hvr (by simpa [wr] using congr_arg g h)
  have her' : ((Submodule.span E {wr}).restrictScalars F).map e'.toLinearMap =
      LinearMap.range (LinearMap.prod (U r) LinearMap.id : W →ₗ[F] W × W) := by
    rw [← her]; ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨α, rfl⟩, hz⟩
      exact ⟨g (α • wr), ⟨α, by rw [map_smul, g.apply_symm_apply]⟩, hz⟩
    · rintro ⟨_, ⟨α, rfl⟩, hz⟩
      exact ⟨α • wr, ⟨α, rfl⟩, by
        change e (g (α • wr)) = z; rw [map_smul, g.apply_symm_apply]; exact hz⟩
  have hwr1 : wr 1 ≠ 0 := by
    intro h1
    have hwr_eq : wr = ![wr 0, 0] := by ext i; fin_cases i <;> simp [h1]
    have hmem : e' wr ∈ LinearMap.range (LinearMap.prod (U r) LinearMap.id : W →ₗ[F] W × W) := by
      rw [← her']; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨w, hw⟩ := hmem
    have h2 : w = 0 := by
      have := congr_arg Prod.snd hw; rw [hwr_eq, he'_eq, map_zero] at this; exact this
    exact hwr0 (e'.injective (by rw [← hw, h2]; simp))
  refine ⟨wr 0 * (wr 1)⁻¹, ?_⟩
  ext w
  let z : E := φ.symm w
  have hvec : (z * (wr 1)⁻¹) • wr = ![wr 0 * (wr 1)⁻¹ * z, z] := by
    ext i; fin_cases i
    · change (z * (wr 1)⁻¹) * wr 0 = wr 0 * (wr 1)⁻¹ * z; ring
    · change (z * (wr 1)⁻¹) * wr 1 = z; rw [mul_assoc, inv_mul_cancel₀ hwr1, mul_one]
  have hmem : e' ![wr 0 * (wr 1)⁻¹ * z, z] ∈
      LinearMap.range (LinearMap.prod (U r) LinearMap.id : W →ₗ[F] W × W) := by
    rw [← her', ← hvec]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  obtain ⟨u, hu⟩ := hmem
  rw [he'_eq] at hu
  have hu_eq : u = w := by
    have h2 := congr_arg Prod.snd hu
    change u = φ z at h2
    rw [h2, φ.apply_symm_apply]
  have h1 := congr_arg Prod.fst hu
  rw [hu_eq] at h1
  change φ (wr 0 * (wr 1)⁻¹ * z) = U r w
  exact h1.symm

end ProductSpreadAlgHom

/-! ### 3. Quadratic Subfield Rigidity in `Module.End F W` -/

section TwoSubfieldRigidity

private theorem sa_one_ne_zero {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (hW : Module.finrank F W = 2) : (1 : Module.End F W) ≠ 0 := fun h0 ↦ by
  have : Nontrivial W := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    have := Module.finrank_zero_of_subsingleton (R := F) (M := W); omega
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact hw (LinearMap.congr_fun h0 w)

private theorem sa_mem_span_one_of_nonscalar {F E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup W] [Module F W] (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    (ψ : E →ₐ[F] Module.End F W) {A X : Module.End F W}
    (hA : A ∈ Set.range ψ) (hAns : ¬ ∃ c : F, A = c • (1 : Module.End F W))
    (hX : X ∈ Set.range ψ) :
    ∃ c₀ c₁ : F, X = c₀ • (1 : Module.End F W) + c₁ • A := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have h10 := sa_one_ne_zero hW
  have : Nontrivial (Module.End F W) := ⟨⟨1, 0, h10⟩⟩
  have hli : LinearIndependent F ![(1 : Module.End F W), A] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • (1 : Module.End F W) + c 1 • A = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1; apply hAns; refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      have h2 := congr_arg ((c 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
      simpa [smul_smul, inv_mul_cancel₀ h1, neg_mul] using h2
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right h10
    intro i; fin_cases i <;> assumption
  let K : Submodule F (Module.End F W) := LinearMap.range ψ.toLinearMap
  have hKdim : Module.finrank F K = 2 := by
    rw [LinearMap.finrank_range_of_inj (RingHom.injective ψ.toRingHom), hh]
  have hspan_le : Submodule.span F {(1 : Module.End F W), A} ≤ K := by
    rw [Submodule.span_le]; rintro y (rfl | rfl); exacts [⟨1, map_one ψ⟩, hA]
  have hrange_pair : Set.range ![(1 : Module.End F W), A] = {1, A} := by
    ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  have hspan_eq : Submodule.span F ({(1 : Module.End F W), A} : Set _) = K := by
    have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq hspan_le
      (by rw [← hrange_pair, finrank_span_eq_card hli, Fintype.card_fin, hKdim])
  have hXmem : X ∈ Submodule.span F ({(1 : Module.End F W), A} : Set _) := by
    rw [hspan_eq]; exact hX
  obtain ⟨c₀, c₁, hXeq⟩ := Submodule.mem_span_pair.mp hXmem
  exact ⟨c₀, c₁, hXeq.symm⟩

/-- Two quadratic field embeddings `ψ₁, ψ₂ : E →ₐ[F] Module.End F W` (`[E : F] = dim_F W = 2`)
whose images share a non-scalar endomorphism have identical ranges. -/
theorem range_eq_of_mem_nonscalar_algHom {F E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup W] [Module F W] (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    (ψ₁ ψ₂ : E →ₐ[F] Module.End F W) {A : Module.End F W}
    (hA₁ : A ∈ Set.range ψ₁) (hA₂ : A ∈ Set.range ψ₂)
    (hAns : ¬ ∃ c : F, A = c • (1 : Module.End F W)) :
    Set.range ψ₁ = Set.range ψ₂ := by
  ext X; constructor
  · intro hX
    obtain ⟨c₀, c₁, rfl⟩ := sa_mem_span_one_of_nonscalar hh hW ψ₁ hA₁ hAns hX
    obtain ⟨α, rfl⟩ := hA₂
    exact ⟨algebraMap F E c₀ + algebraMap F E c₁ * α, by
      simp [map_add, Algebra.algebraMap_eq_smul_one]⟩
  · intro hX
    obtain ⟨c₀, c₁, rfl⟩ := sa_mem_span_one_of_nonscalar hh hW ψ₂ hA₂ hAns hX
    obtain ⟨α, rfl⟩ := hA₁
    exact ⟨algebraMap F E c₀ + algebraMap F E c₁ * α, by
      simp [map_add, Algebra.algebraMap_eq_smul_one]⟩

private theorem sa_linearIndep_four_of_range_ne {F E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup W] [Module F W] (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    {ψ₁ ψ₂ : E →ₐ[F] Module.End F W} (hne : Set.range ψ₁ ≠ Set.range ψ₂)
    {A B : Module.End F W} (hA : A ∈ Set.range ψ₁)
    (hAns : ¬ ∃ c : F, A = c • (1 : Module.End F W))
    (hB : B ∈ Set.range ψ₂) (hBns : ¬ ∃ c : F, B = c • (1 : Module.End F W))
    {c₀ c₁ c₂ c₃ : F}
    (h : c₀ • (1 : Module.End F W) + c₁ • A + c₂ • B + c₃ • (A * B) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h10 := sa_one_ne_zero hW
  by_cases hc₃ : c₃ = 0
  · rw [hc₃, zero_smul, add_zero] at h
    have hc₁ : c₁ = 0 := by
      by_contra h1
      have hA_in : A ∈ Set.range ψ₂ := by
        have hAeq : A = (-(c₁⁻¹ * c₀)) • (1 : Module.End F W) + (-(c₁⁻¹ * c₂)) • B := by
          have hstep : c₁ • A = (-c₀) • (1 : Module.End F W) + (-c₂) • B := by
            have hneg := eq_neg_of_add_eq_zero_left
              (show c₁ • A + (c₀ • (1 : Module.End F W) + c₂ • B) = 0 by rw [← h]; abel)
            rw [hneg, neg_add, neg_smul, neg_smul]
          have := congr_arg (c₁⁻¹ • ·) hstep
          simpa [smul_add, smul_smul, inv_mul_cancel₀ h1] using this
        obtain ⟨β, rfl⟩ := hB
        refine ⟨algebraMap F E (-(c₁⁻¹ * c₀)) + algebraMap F E (-(c₁⁻¹ * c₂)) * β, ?_⟩
        rw [hAeq]; simp [map_add, Algebra.algebraMap_eq_smul_one]
      exact hne (range_eq_of_mem_nonscalar_algHom hh hW ψ₁ ψ₂ hA hA_in hAns)
    rw [hc₁, zero_smul, add_zero] at h
    have hc₂ : c₂ = 0 := by
      by_contra h2; apply hBns; refine ⟨-(c₂⁻¹ * c₀), ?_⟩
      have hstep : c₂ • B = (-c₀) • (1 : Module.End F W) := by
        simpa [neg_smul] using eq_neg_of_add_eq_zero_right h
      have := congr_arg (c₂⁻¹ • ·) hstep
      simpa [smul_smul, inv_mul_cancel₀ h2] using this
    rw [hc₂, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right h10, hc₁, hc₂, hc₃⟩
  · exfalso
    obtain ⟨α, rfl⟩ := hA; obtain ⟨β, rfl⟩ := hB
    let a' : E := α + algebraMap F E (c₃⁻¹ * c₂)
    let b' : E := β + algebraMap F E (c₃⁻¹ * c₁)
    have ha'0 : a' ≠ 0 := fun ha' ↦ hAns ⟨-(c₃⁻¹ * c₂), by
      have hα : α = algebraMap F E (-(c₃⁻¹ * c₂)) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left ha'
      rw [hα, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
    set lam : F := c₃⁻¹ * c₁ * (c₃⁻¹ * c₂) - c₃⁻¹ * c₀
    have hfac : ψ₁ a' * ψ₂ b' = lam • (1 : Module.End F W) := by
      have hdiv : (c₃⁻¹ * c₀) • (1 : Module.End F W) + (c₃⁻¹ * c₁) • ψ₁ α +
          (c₃⁻¹ * c₂) • ψ₂ β + ψ₁ α * ψ₂ β = 0 := by
        have := congr_arg (c₃⁻¹ • ·) h
        simpa [smul_add, smul_smul, inv_mul_cancel₀ hc₃] using this
      have hexp : ψ₁ a' * ψ₂ b' = ψ₁ α * ψ₂ β + (c₃⁻¹ * c₁) • ψ₁ α +
          (c₃⁻¹ * c₂) • ψ₂ β + (c₃⁻¹ * c₁ * (c₃⁻¹ * c₂)) • (1 : Module.End F W) := by
        have ha'_eq : ψ₁ a' = ψ₁ α + (c₃⁻¹ * c₂) • (1 : Module.End F W) := by
          change ψ₁ (α + algebraMap F E (c₃⁻¹ * c₂)) = _
          rw [map_add, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        have hb'_eq : ψ₂ b' = ψ₂ β + (c₃⁻¹ * c₁) • (1 : Module.End F W) := by
          change ψ₂ (β + algebraMap F E (c₃⁻¹ * c₁)) = _
          rw [map_add, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        rw [ha'_eq, hb'_eq]
        simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          smul_smul]
        abel
      rw [hexp]
      have : ψ₁ α * ψ₂ β + (c₃⁻¹ * c₁) • ψ₁ α + (c₃⁻¹ * c₂) • ψ₂ β =
          -(c₃⁻¹ * c₀) • (1 : Module.End F W) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right (by rw [← hdiv]; abel)
      rw [this, ← add_smul]; congr 1; simp only [lam]; ring
    have hB_in : ψ₂ β ∈ Set.range ψ₁ := by
      have hinv : ψ₂ b' = ψ₁ (algebraMap F E lam * a'⁻¹) := by
        have hmul := congr_arg (ψ₁ a'⁻¹ * ·) hfac
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha'0, map_one, one_mul,
          mul_smul_comm, mul_one] at hmul
        rw [hmul, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]
      refine ⟨algebraMap F E lam * a'⁻¹ - algebraMap F E (c₃⁻¹ * c₁), ?_⟩
      rw [map_sub, ← hinv]
      change ψ₂ (β + algebraMap F E (c₃⁻¹ * c₁)) - ψ₁ (algebraMap F E (c₃⁻¹ * c₁)) = ψ₂ β
      rw [map_add, AlgHom.commutes, AlgHom.commutes, add_sub_cancel_right]
    exact hne (range_eq_of_mem_nonscalar_algHom hh hW ψ₁ ψ₂ hB_in ⟨β, rfl⟩ hBns)

private theorem sa_ratio_comm_implies_smul {F E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup W] [Module F W] (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    {ψ₁ ψ₂ ψ₃ : E →ₐ[F] Module.End F W} (hne : Set.range ψ₁ ≠ Set.range ψ₂)
    {α₁ α₂ β₁ β₂ : E}
    (hA₁ns : ¬ ∃ c : F, ψ₁ α₁ = c • (1 : Module.End F W))
    (hB₁ns : ¬ ∃ c : F, ψ₂ β₁ = c • (1 : Module.End F W))
    (hB₂ns : ¬ ∃ c : F, ψ₂ β₂ = c • (1 : Module.End F W))
    (hM₁ : ψ₁ α₁ * ψ₂ β₁⁻¹ ∈ Set.range ψ₃) (hM₂ : ψ₁ α₂ * ψ₂ β₂⁻¹ ∈ Set.range ψ₃) :
    ∃ c₁ : F, ψ₁ α₂ = c₁ • ψ₁ α₁ := by
  have hβ₁0 : β₁ ≠ 0 := fun h ↦ hB₁ns ⟨0, by simp [h]⟩
  have hβ₂0 : β₂ ≠ 0 := fun h ↦ hB₂ns ⟨0, by simp [h]⟩
  have hM₁ns : ¬ ∃ c : F, ψ₁ α₁ * ψ₂ β₁⁻¹ = c • (1 : Module.End F W) := by
    rintro ⟨c, hc⟩
    have hA_in : ψ₁ α₁ ∈ Set.range ψ₂ := by
      have hmul := congr_arg (· * ψ₂ β₁) hc
      rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hβ₁0, map_one, mul_one,
        smul_mul_assoc, one_mul] at hmul
      exact ⟨algebraMap F E c * β₁, by
        rw [hmul, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]⟩
    exact hne (range_eq_of_mem_nonscalar_algHom hh hW ψ₁ ψ₂ ⟨α₁, rfl⟩ hA_in hA₁ns)
  obtain ⟨u, v, huv⟩ := sa_mem_span_one_of_nonscalar hh hW ψ₃ hM₁ hM₁ns hM₂
  obtain ⟨c₀, c₁, hc⟩ := sa_mem_span_one_of_nonscalar hh hW ψ₁ ⟨α₁, rfl⟩ hA₁ns ⟨α₂, rfl⟩
  have hmul : ψ₁ α₂ * ψ₂ β₁ = u • (ψ₂ β₂ * ψ₂ β₁) + v • (ψ₁ α₁ * ψ₂ β₂) := by
    have h1 := congr_arg (· * (ψ₂ β₂ * ψ₂ β₁)) huv
    have hcomm : ψ₂ β₂ * ψ₂ β₁ = ψ₂ β₁ * ψ₂ β₂ := by rw [← map_mul, ← map_mul, mul_comm]
    have hL : (ψ₁ α₂ * ψ₂ β₂⁻¹) * (ψ₂ β₂ * ψ₂ β₁) = ψ₁ α₂ * ψ₂ β₁ := by
      rw [← mul_assoc, mul_assoc (ψ₁ α₂), ← map_mul, inv_mul_cancel₀ hβ₂0, map_one, mul_one]
    have hR : (ψ₁ α₁ * ψ₂ β₁⁻¹) * (ψ₂ β₂ * ψ₂ β₁) = ψ₁ α₁ * ψ₂ β₂ := by
      rw [hcomm, ← mul_assoc, mul_assoc (ψ₁ α₁), ← map_mul, inv_mul_cancel₀ hβ₁0, map_one, mul_one]
    rw [hL, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hR] at h1; exact h1
  obtain ⟨d₀, d₁, hd⟩ := sa_mem_span_one_of_nonscalar hh hW ψ₂ ⟨β₁, rfl⟩ hB₁ns ⟨β₂, rfl⟩
  obtain ⟨e₀, e₁, he⟩ := sa_mem_span_one_of_nonscalar hh hW ψ₂ ⟨β₁, rfl⟩ hB₁ns
    ⟨β₂ * β₁, map_mul ψ₂ β₂ β₁⟩
  have hzero : (-u * e₀) • (1 : Module.End F W) + (-v * d₀) • ψ₁ α₁ +
      (c₀ - u * e₁) • ψ₂ β₁ + (c₁ - v * d₁) • (ψ₁ α₁ * ψ₂ β₁) = 0 := by
    have hsub := sub_eq_zero.mpr hmul; rw [hc, he, hd] at hsub
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul] at hsub
    rw [← hsub]; simp only [sub_smul, neg_mul, neg_smul]; abel
  have ⟨h0, _, h2, _⟩ := sa_linearIndep_four_of_range_ne hh hW hne ⟨α₁, rfl⟩ hA₁ns ⟨β₁, rfl⟩
    hB₁ns hzero
  have hu_eq : c₀ • ψ₂ β₁ = u • (ψ₂ β₂ * ψ₂ β₁) := by
    rw [he, smul_add, smul_smul, smul_smul]
    have hu0 : u * e₀ = 0 := neg_eq_zero.mp (by simpa [neg_mul] using h0)
    rw [hu0, zero_smul, zero_add, sub_eq_zero.mp h2]
  have hc₀0 : c₀ = 0 := by
    have hmul_inv := congr_arg (· * ψ₂ β₁⁻¹) hu_eq
    rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel₀ hβ₁0, map_one,
      mul_one] at hmul_inv
    by_cases hu : u = 0
    · rw [hu, zero_smul] at hmul_inv
      exact (smul_eq_zero.mp hmul_inv).resolve_right (sa_one_ne_zero hW)
    · exfalso; apply hB₂ns; refine ⟨u⁻¹ * c₀, ?_⟩
      have := congr_arg (u⁻¹ • ·) hmul_inv.symm
      simpa [smul_smul, inv_mul_cancel₀ hu] using this
  rw [hc₀0, zero_smul, zero_add] at hc; exact ⟨c₁, hc⟩

/-- **Double-ratio rigidity for two distinct quadratic subfields**:
if `ψ₁, ψ₂ : E →ₐ[F] Module.End F W` (`[E : F] = dim_F W = 2`) have distinct ranges, and
non-scalar pairs `(ψ₁ α₁, ψ₂ β₁)` and `(ψ₁ α₂, ψ₂ β₂)` have ratios `ψ₁ αᵢ * (ψ₂ βᵢ)⁻¹` in a
common quadratic subfield `Set.range ψ₃` and shifted ratios `ψ₁ (αᵢ - 1) * (ψ₂ (βᵢ - 1))⁻¹` in a
common quadratic subfield `Set.range ψ₄`, then `ψ₁ α₂ = ψ₁ α₁`. -/
theorem eq_of_two_subfields_double_ratio {F E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup W] [Module F W] (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    {ψ₁ ψ₂ ψ₃ ψ₄ : E →ₐ[F] Module.End F W} (hne : Set.range ψ₁ ≠ Set.range ψ₂)
    {α₁ α₂ β₁ β₂ : E}
    (hA₁ns : ¬ ∃ c : F, ψ₁ α₁ = c • (1 : Module.End F W))
    (hB₁ns : ¬ ∃ c : F, ψ₂ β₁ = c • (1 : Module.End F W))
    (hB₂ns : ¬ ∃ c : F, ψ₂ β₂ = c • (1 : Module.End F W))
    (hM₁ : ψ₁ α₁ * ψ₂ β₁⁻¹ ∈ Set.range ψ₃) (hM₂ : ψ₁ α₂ * ψ₂ β₂⁻¹ ∈ Set.range ψ₃)
    (hN₁ : ψ₁ (α₁ - 1) * ψ₂ (β₁ - 1)⁻¹ ∈ Set.range ψ₄)
    (hN₂ : ψ₁ (α₂ - 1) * ψ₂ (β₂ - 1)⁻¹ ∈ Set.range ψ₄) :
    ψ₁ α₂ = ψ₁ α₁ := by
  have hsub_ns : ∀ {ψ : E →ₐ[F] Module.End F W} {x : E},
      (¬ ∃ c : F, ψ x = c • (1 : Module.End F W)) →
      (¬ ∃ c : F, ψ (x - 1) = c • (1 : Module.End F W)) := fun h ⟨c, hc⟩ ↦ h ⟨c + 1, by
    rw [map_sub, map_one] at hc; rw [add_smul, one_smul, ← hc, sub_add_cancel]⟩
  obtain ⟨c₁, hc₁⟩ := sa_ratio_comm_implies_smul hh hW hne hA₁ns hB₁ns hB₂ns hM₁ hM₂
  obtain ⟨c₁', hc₁'⟩ := sa_ratio_comm_implies_smul hh hW hne (hsub_ns hA₁ns) (hsub_ns hB₁ns)
    (hsub_ns hB₂ns) hN₁ hN₂
  rw [map_sub, map_sub, map_one, hc₁, smul_sub] at hc₁'
  have hdiff : (c₁' - 1) • (1 : Module.End F W) + (c₁ - c₁') • ψ₁ α₁ = 0 := by
    rw [sub_smul, sub_smul, one_smul]; rw [← sub_eq_zero.mpr hc₁']; abel
  have hc_eq : c₁ - c₁' = 0 := by
    by_contra hne'; apply hA₁ns; refine ⟨-((c₁ - c₁')⁻¹ * (c₁' - 1)), ?_⟩
    have := congr_arg ((c₁ - c₁')⁻¹ • ·) (eq_neg_of_add_eq_zero_right hdiff)
    simpa [smul_smul, inv_mul_cancel₀ hne', neg_mul] using this
  have hc1'_eq : c₁' - 1 = 0 := by
    rw [hc_eq, zero_smul, add_zero] at hdiff
    exact (smul_eq_zero.mp hdiff).resolve_right (sa_one_ne_zero hW)
  rw [hc₁, (sub_eq_zero.mp hc_eq).trans (sub_eq_zero.mp hc1'_eq), one_smul]

end TwoSubfieldRigidity

end Projectivization
