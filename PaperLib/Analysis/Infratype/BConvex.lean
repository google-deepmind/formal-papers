module

public import PaperLib.Analysis.Infratype.Basic

import PaperLib.Analysis.BanachLocalTheory.MaureyPisier
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Pisier's B-Convexity Equivalence, Finite-Codimensional Permanence, and Mazur `ε`-Orthogonality

This module establishes Pisier's characterization of B-convex normed spaces, permanence of
B-convexity and nontrivial Pisier infratype across subspaces of finite codimension, Mazur's theory
of `ε`-orthogonal subspaces, inductive extraction of finite-dimensional `ℓ¹`-block subspaces in
non-B-convex spaces, and concrete infinite-dimensional witnesses on `ℓ²(ℕ, ℝ)` and `ℓ¹(ℕ, ℝ)`:

1. **Pisier's B-convexity theorem (`PaperLib.Infratype.isBConvex_iff_hasNontrivialInfratype`,
   `PaperLib.Infratype.hasNontrivialInfratype_iff_exists_nontrivial_type`)**: equivalence over
   `ℝ` or `ℂ` between B-convexity (`¬ TauCeti.FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) E`),
   existence of a nontrivial Rademacher type `p ∈ (1, 2]`, and existence of a nontrivial Pisier
   infratype `p > 1` (building on `PaperLib.Infratype.isBConvex_iff_exists_hasType`).
2. **Finite-codimensional permanence
   (`PaperLib.Infratype.isBConvex_submodule_iff_of_finiteDimensional_quotient`,
   `PaperLib.Infratype.hasNontrivialInfratype_submodule_iff_of_finiteDimensional_quotient`)**: for
   any (not necessarily closed) `𝕜`-submodule `G ≤ E` with `FiniteDimensional 𝕜 (E ⧸ G)` (without
   assuming completeness of `E`), `G` is B-convex if and only if `E` is B-convex, via norm-closure
   transfer to `M = G.topologicalClosure` and topological splitting `E ≃L[𝕜] M × (E ⧸ M)`.
3. **Mazur `ε`-orthogonality (`PaperLib.Submodule.IsEpsOrthogonal`,
   `PaperLib.Submodule.IsEpsOrthogonal.inf_eq_bot`,
   `PaperLib.Submodule.IsEpsOrthogonal.quasiSymm`,
   `PaperLib.Submodule.exists_isEpsOrthogonal_of_finiteDimensional`)**: definition and
   monotonicity of `ε`-orthogonality `(1 - ε) * ‖y‖ ≤ ‖y + z‖` (`y ∈ Y`, `z ∈ Z`), trivial
   intersection `Z ⊓ Y = ⊥` for `ε < 1`, quantitative quasi-symmetry with parameter `1 / (2 - ε)`,
   and Mazur's Hahn–Banach sphere-covering construction of a finite-codimensional `ε`-orthogonal
   subspace `G ≤ Z` to any finite-dimensional subspace `Y`.
4. **Inductive `ℓ¹`-block subspace extraction and infinite-dimensional witnesses
   (`PaperLib.Infratype.exists_lp_one_block_subspaces_of_not_isBConvex`,
   `PaperLib.Infratype.exists_lp_one_block_subspaces_of_not_hasNontrivialInfratype`,
   `PaperLib.Infratype.isBConvex_lp_two_real`,
   `PaperLib.Infratype.exists_lp_one_block_subspaces_lp_one_real`)**: recursive construction of
   nested finite-codimensional subspaces `G_seq` and `PiLp 1`-isomorphic block subspaces
   `E_seq k ≤ G_seq k` of prescribed dimensions `d k` at Banach–Mazur distance `< 2` with
   `G_seq (k + 1)` `ε`-orthogonal to `⨆ i ≤ k, E_seq i`, instantiated on infinite-dimensional
   `lp (fun _ : ℕ ↦ ℝ) 1` alongside the positive infinite-dimensional witness
   `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main definitions

- `PaperLib.Submodule.IsEpsOrthogonal`.

## Main results

- `PaperLib.Infratype.isBConvex_iff_hasNontrivialInfratype`,
  `PaperLib.Infratype.hasNontrivialInfratype_iff_exists_nontrivial_type`.
- `PaperLib.Infratype.isBConvex_submodule_iff_of_finiteDimensional_quotient`,
  `PaperLib.Infratype.hasNontrivialInfratype_submodule_iff_of_finiteDimensional_quotient`.
- `PaperLib.Submodule.isEpsOrthogonal_def`, `PaperLib.Submodule.isEpsOrthogonal_iff`,
  `PaperLib.Submodule.IsEpsOrthogonal.mono_left`, `PaperLib.Submodule.IsEpsOrthogonal.mono_right`,
  `PaperLib.Submodule.IsEpsOrthogonal.mono_eps`, `PaperLib.Submodule.IsEpsOrthogonal.inf_eq_bot`,
  `PaperLib.Submodule.IsEpsOrthogonal.div_mul_norm_le_norm_add`,
  `PaperLib.Submodule.IsEpsOrthogonal.quasiSymm`,
  `PaperLib.Submodule.exists_isEpsOrthogonal_of_finiteDimensional`.
- `PaperLib.Infratype.exists_lp_one_block_subspaces_of_not_isBConvex`,
  `PaperLib.Infratype.exists_lp_one_block_subspaces_of_not_hasNontrivialInfratype`,
  `PaperLib.Infratype.not_finiteDimensional_lp`,
  `PaperLib.Infratype.not_finiteDimensional_lp_two_real`,
  `PaperLib.Infratype.hasInfratypeWith_two_lp_two_real`, `PaperLib.Infratype.isBConvex_lp_two_real`,
  `PaperLib.Infratype.exists_lp_one_block_subspaces_lp_one_real`.

## References

- Anatole Beck, *A convexity condition in Banach spaces and the strong law of large numbers*,
  Proc. Amer. Math. Soc. **13** (1962), 329--334, DOI `10.1090/s0002-9939-1962-0133857-9`.
- Daniel P. Giesy, *On a convexity condition in normed linear spaces*, Trans. Amer. Math. Soc.
  **125** (1966), 114--146, DOI `10.1090/s0002-9947-1966-0205031-7`.
- Gilles Pisier, *Martingales with values in uniformly convex spaces*, Israel J. Math. **20**
  (1975), 326--350, DOI `10.1007/bf02760337`.
- Bernard Maurey and Gilles Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. **58** (1976), 45--90,
  DOI `10.4064/sm-58-1-45-90`.
- Joram Lindenstrauss and Lior Tzafriri, *Classical Banach Spaces II*, Springer, Berlin--Heidelberg,
  1979, DOI `10.1007/978-3-662-35347-9`.
* Vladimir Kadets, Artur Kulykov, Olha Shevchenko, *Connection between the Riemann integrability
  of a multi-valued function and of its convex hull*, arXiv:2105.10681 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Infratype

/-! ### Pisier's B-convexity theorem -/

section PisierBConvex

private lemma hasNontrivialInfratype_of_exists_nontrivial_type {E : Type*}
    [SeminormedAddCommGroup E]
    (h : ∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, TauCeti.HasType E p C) :
    HasNontrivialInfratype E := by
  obtain ⟨p, hp₁, hp₂, C, hC⟩ := h
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp₂
  set r : ℝ := p.toReal
  have hr_gt1 : 1 < r := by
    simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp₁
  have hp_eq : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hp_top
  have hC' : TauCeti.HasType E (ENNReal.ofReal r) C := hp_eq.symm ▸ hC
  exact hasNontrivialInfratype_iff.2
    ⟨r, hr_gt1, HasType.hasInfratype hC' (zero_lt_one.trans hr_gt1)⟩

/-- **Pisier's B-convexity and nontrivial infratype equivalence.** A normed space `E` over `ℝ` or
`ℂ` is B-convex if and only if it has nontrivial Pisier infratype (`p > 1`). -/
theorem isBConvex_iff_hasNontrivialInfratype {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    IsBConvex 𝕜 E ↔ HasNontrivialInfratype E :=
  ⟨fun h ↦ hasNontrivialInfratype_of_exists_nontrivial_type
      (isBConvex_iff_exists_hasType.1 h),
   HasNontrivialInfratype.isBConvex⟩

/-- **Pisier's equivalence between nontrivial infratype and nontrivial Rademacher type.** A real
normed space `E` (and hence any normed space over `ℝ` or `ℂ`) has nontrivial Pisier infratype if
and only if it has Rademacher type `p` for some `p ∈ (1, 2]`. -/
theorem hasNontrivialInfratype_iff_exists_nontrivial_type {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    HasNontrivialInfratype E ↔ ∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, TauCeti.HasType E p C :=
  (isBConvex_iff_hasNontrivialInfratype (𝕜 := ℝ)).symm.trans
    (isBConvex_iff_exists_hasType (𝕜 := ℝ))

end PisierBConvex

/-! ### Finite-codimensional permanence of B-convexity -/

section FiniteCodimension

private lemma isBConvex_topologicalClosure {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {G : Submodule 𝕜 E} (hG : IsBConvex 𝕜 G) :
    IsBConvex 𝕜 G.topologicalClosure := by
  let M : Submodule 𝕜 E := G.topologicalClosure
  let j : G →ₗᵢ[𝕜] M :=
    { Submodule.inclusion G.le_topologicalClosure with
      norm_map' _ := rfl }
  have hd : DenseRange j := by
    refine Metric.denseRange_iff.2 fun m ε hε ↦ ?_
    have hm : (m : E) ∈ closure (G : Set E) := by
      rw [← G.topologicalClosure_coe]
      exact m.property
    obtain ⟨x, hxG, hdist⟩ := Metric.mem_closure_iff.1 hm ε hε
    exact ⟨⟨x, hxG⟩, hdist⟩
  rw [isBConvex_iff] at hG ⊢
  exact fun hFR ↦ hG (hFR.trans (j.finitelyRepresentable_of_denseRange hd))

private lemma hasType_prod {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {p : ℝ≥0∞} {C₀ C₁ : ℝ≥0} (hE : TauCeti.HasType E p C₀) (hF : TauCeti.HasType F p C₁) :
    TauCeti.HasType (E × F) p (C₀ + C₁) := by
  rw [TauCeti.hasType_iff] at hE hF ⊢
  intro n z
  let y₁ : Fin n → E := fun i ↦ (z i).1
  let y₂ : Fin n → F := fun i ↦ (z i).2
  have hR :
      TauCeti.rademacherSecondMoment z ≤
        TauCeti.rademacherSecondMoment y₁ + TauCeti.rademacherSecondMoment y₂ := by
    refine TauCeti.rademacherSecondMoment_le_of_sq_le
      (add_nonneg (TauCeti.rademacherSecondMoment_nonneg y₁)
        (TauCeti.rademacherSecondMoment_nonneg y₂)) ?_
    have hpt (ε : Fin n → ℤˣ) :
        ‖∑ i, ε i • z i‖ ^ 2 ≤ ‖∑ i, ε i • y₁ i‖ ^ 2 + ‖∑ i, ε i • y₂ i‖ ^ 2 := by
      have hfst : (∑ i, ε i • z i).1 = ∑ i, ε i • y₁ i := by
        simp [y₁, Prod.fst_sum, Units.smul_def]
      have hsnd : (∑ i, ε i • z i).2 = ∑ i, ε i • y₂ i := by
        simp [y₂, Prod.snd_sum, Units.smul_def]
      rw [Prod.norm_def, hfst, hsnd]
      rcases le_total ‖∑ i, ε i • y₁ i‖ ‖∑ i, ε i • y₂ i‖ with hle | hle
      · rw [max_eq_right hle]; nlinarith [sq_nonneg ‖∑ i, ε i • y₁ i‖]
      · rw [max_eq_left hle]; nlinarith [sq_nonneg ‖∑ i, ε i • y₂ i‖]
    calc 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • z i‖ ^ 2
        ≤ 𝔼 ε : Fin n → ℤˣ, (‖∑ i, ε i • y₁ i‖ ^ 2 + ‖∑ i, ε i • y₂ i‖ ^ 2) :=
          expect_le_expect fun ε _ ↦ hpt ε
      _ = TauCeti.rademacherSecondMoment y₁ ^ 2 + TauCeti.rademacherSecondMoment y₂ ^ 2 := by
          rw [expect_add_distrib, ← TauCeti.rademacherSecondMoment_sq,
            ← TauCeti.rademacherSecondMoment_sq]
      _ ≤ (TauCeti.rademacherSecondMoment y₁ + TauCeti.rademacherSecondMoment y₂) ^ 2 := by
          nlinarith [TauCeti.rademacherSecondMoment_nonneg y₁,
            TauCeti.rademacherSecondMoment_nonneg y₂]
  have hnorm₁ : ‖WithLp.toLp p y₁‖ ≤ ‖WithLp.toLp p z‖ :=
    PiLp.norm_mono fun i ↦ by rw [Prod.norm_def]; exact le_max_left _ _
  have hnorm₂ : ‖WithLp.toLp p y₂‖ ≤ ‖WithLp.toLp p z‖ :=
    PiLp.norm_mono fun i ↦ by rw [Prod.norm_def]; exact le_max_right _ _
  calc TauCeti.rademacherSecondMoment z
      ≤ TauCeti.rademacherSecondMoment y₁ + TauCeti.rademacherSecondMoment y₂ := hR
    _ ≤ C₀ * ‖WithLp.toLp p y₁‖ + C₁ * ‖WithLp.toLp p y₂‖ := add_le_add (hE n y₁) (hF n y₂)
    _ ≤ C₀ * ‖WithLp.toLp p z‖ + C₁ * ‖WithLp.toLp p z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm₁ C₀.coe_nonneg)
          (mul_le_mul_of_nonneg_left hnorm₂ C₁.coe_nonneg)
    _ = ↑(C₀ + C₁) * ‖WithLp.toLp p z‖ := by push_cast; ring

private lemma exists_hasType_of_finiteDimensional {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C₁ : ℝ≥0, TauCeti.HasType V p C₁ := by
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  let e : V ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    ((Module.finBasis 𝕜 V).equivFun.trans
      (WithLp.linearEquiv 2 𝕜 (Fin (Module.finrank 𝕜 V) → 𝕜)).symm).toContinuousLinearEquiv
  exact ⟨_, ((TauCeti.hasType_two_of_innerProductSpace 𝕜 _).mono_exponent hp₁
    hp₂).of_continuousLinearEquiv e⟩

private lemma continuousLinearEquiv_prod_quotient_of_isClosed {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (M : Submodule 𝕜 E) [IsClosed (M : Set E)]
    [FiniteDimensional 𝕜 (E ⧸ M)] :
    Nonempty (E ≃L[𝕜] M × (E ⧸ M)) := by
  let Q : E →L[𝕜] E ⧸ M :=
    M.mkQ.mkContinuous 1 fun x ↦ by simpa using Submodule.Quotient.norm_mk_le M x
  let b := Module.finBasis 𝕜 (E ⧸ M)
  choose v hv using fun i ↦ Submodule.Quotient.mk_surjective M (b i)
  let S₀ : (E ⧸ M) →ₗ[𝕜] E := b.constr 𝕜 v
  let S : (E ⧸ M) →L[𝕜] E := S₀.toContinuousLinearMap
  have hQS_id : M.mkQ.comp S₀ = LinearMap.id :=
    b.ext fun i ↦ by simp [S₀, hv i]
  have hQS (q : E ⧸ M) : Q (S q) = q :=
    LinearMap.congr_fun hQS_id q
  have hmem (x : E) : (ContinuousLinearMap.id 𝕜 E - S.comp Q) x ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Q (x - S (Q x)) = 0
    rw [map_sub, hQS, sub_self]
  let Φ : E →L[𝕜] M × (E ⧸ M) :=
    ((ContinuousLinearMap.id 𝕜 E - S.comp Q).codRestrict M hmem).prod Q
  let Ψ : M × (E ⧸ M) →L[𝕜] E :=
    M.subtypeL.comp (ContinuousLinearMap.fst 𝕜 M (E ⧸ M)) +
      S.comp (ContinuousLinearMap.snd 𝕜 M (E ⧸ M))
  have hleft (x : E) : Ψ (Φ x) = x := by
    change (x - S (Q x)) + S (Q x) = x
    exact sub_add_cancel x (S (Q x))
  have hright (w : M × (E ⧸ M)) : Φ (Ψ w) = w := by
    have hQw : Q ((w.1 : E) + S w.2) = w.2 := by
      rw [map_add, hQS]
      have hm0 : Q (w.1 : E) = 0 := (Submodule.Quotient.mk_eq_zero M).2 w.1.property
      rw [hm0, zero_add]
    ext
    · change ((w.1 : E) + S w.2) - S (Q ((w.1 : E) + S w.2)) = w.1
      rw [hQw, add_sub_cancel_right]
    · exact hQw
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap Φ Ψ
    (ContinuousLinearMap.ext hright) (ContinuousLinearMap.ext hleft)⟩

/-- **Finite-codimensional permanence of B-convexity.** For any (not necessarily closed) `𝕜`-linear
subspace `G` of a normed space `E` over `ℝ` or `ℂ` such that `E ⧸ G` is finite-dimensional, `G` is
B-convex if and only if `E` is B-convex. -/
theorem isBConvex_submodule_iff_of_finiteDimensional_quotient {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (G : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 (E ⧸ G)] :
    IsBConvex 𝕜 G ↔ IsBConvex 𝕜 E := by
  refine ⟨fun hG ↦ ?_, fun hE ↦ hE.submodule G⟩
  let M : Submodule 𝕜 E := G.topologicalClosure
  have : IsClosed (M : Set E) := G.isClosed_topologicalClosure
  have hM_bconv : IsBConvex 𝕜 M := isBConvex_topologicalClosure hG
  obtain ⟨p, hp₁, hp₂, C₀, hM_type⟩ := isBConvex_iff_exists_hasType.1 hM_bconv
  have hsurj : Function.Surjective (Submodule.factor G.le_topologicalClosure) :=
    Submodule.factor_surjective G.le_topologicalClosure
  have : FiniteDimensional 𝕜 (E ⧸ M) :=
    Module.Finite.of_surjective (Submodule.factor G.le_topologicalClosure) hsurj
  obtain ⟨C₁, hQ_type⟩ := exists_hasType_of_finiteDimensional (𝕜 := 𝕜) (V := E ⧸ M) hp₁.le hp₂
  obtain ⟨e⟩ := continuousLinearEquiv_prod_quotient_of_isClosed M
  have : Fact (1 ≤ p) := ⟨hp₁.le⟩
  exact isBConvex_iff_exists_hasType.2
    ⟨p, hp₁, hp₂, _, (hasType_prod hM_type hQ_type).of_continuousLinearEquiv e⟩

/-- **Finite-codimensional permanence of nontrivial Pisier infratype.** For any `𝕜`-linear subspace
`G` of a normed space `E` over `ℝ` or `ℂ` such that `E ⧸ G` is finite-dimensional, `G` has
nontrivial Pisier infratype if and only if `E` has nontrivial Pisier infratype. -/
theorem hasNontrivialInfratype_submodule_iff_of_finiteDimensional_quotient {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (G : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 (E ⧸ G)] :
    HasNontrivialInfratype G ↔ HasNontrivialInfratype E := by
  rw [← isBConvex_iff_hasNontrivialInfratype (𝕜 := 𝕜),
    ← isBConvex_iff_hasNontrivialInfratype (𝕜 := 𝕜),
    isBConvex_submodule_iff_of_finiteDimensional_quotient G]

end FiniteCodimension

end PaperLib.Infratype

/-! ### Mazur `ε`-orthogonality of subspaces -/

namespace PaperLib.Submodule

section Defs

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A submodule `Z` of a seminormed `𝕜`-module `E` is *`ε`-orthogonal to `Y`* if
`(1 - ε) * ‖y‖ ≤ ‖y + z‖` for all `y ∈ Y` and `z ∈ Z`. -/
def IsEpsOrthogonal (Z Y : Submodule 𝕜 E) (ε : ℝ) : Prop :=
  ∀ ⦃y : E⦄, y ∈ Y → ∀ ⦃z : E⦄, z ∈ Z → (1 - ε) * ‖y‖ ≤ ‖y + z‖

/-- Definitional expansion of `PaperLib.Submodule.IsEpsOrthogonal`. -/
theorem isEpsOrthogonal_def (Z Y : Submodule 𝕜 E) (ε : ℝ) :
    IsEpsOrthogonal Z Y ε ↔ ∀ ⦃y : E⦄, y ∈ Y → ∀ ⦃z : E⦄, z ∈ Z → (1 - ε) * ‖y‖ ≤ ‖y + z‖ :=
  Iff.rfl

/-- Characterization of `PaperLib.Submodule.IsEpsOrthogonal` by `(1 - ε) * ‖y‖ ≤ ‖y + z‖` for
`y ∈ Y` and `z ∈ Z`. -/
@[grind =]
theorem isEpsOrthogonal_iff {Z Y : Submodule 𝕜 E} {ε : ℝ} :
    IsEpsOrthogonal Z Y ε ↔ ∀ ⦃y : E⦄, y ∈ Y → ∀ ⦃z : E⦄, z ∈ Z → (1 - ε) * ‖y‖ ≤ ‖y + z‖ :=
  Iff.rfl

/-- `IsEpsOrthogonal` is antitonic in the first submodule `Z`. -/
theorem IsEpsOrthogonal.mono_left {Z Z' Y : Submodule 𝕜 E} {ε : ℝ}
    (h : IsEpsOrthogonal Z Y ε) (hZ : Z' ≤ Z) : IsEpsOrthogonal Z' Y ε :=
  fun _ hy _ hz ↦ h hy (hZ hz)

/-- `IsEpsOrthogonal` is antitonic in the second submodule `Y`. -/
theorem IsEpsOrthogonal.mono_right {Z Y Y' : Submodule 𝕜 E} {ε : ℝ}
    (h : IsEpsOrthogonal Z Y ε) (hY : Y' ≤ Y) : IsEpsOrthogonal Z Y' ε :=
  fun _ hy _ hz ↦ h (hY hy) hz

/-- Enlarging the parameter `ε` to `ε' ≥ ε` preserves `IsEpsOrthogonal`. -/
theorem IsEpsOrthogonal.mono_eps {Z Y : Submodule 𝕜 E} {ε ε' : ℝ}
    (h : IsEpsOrthogonal Z Y ε) (hε : ε ≤ ε') : IsEpsOrthogonal Z Y ε' :=
  fun y hy _ hz ↦ (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)).trans (h hy hz)

/-- **Reverse norm lower bound under `ε`-orthogonality.** If `ε < 1` and `Z` is `ε`-orthogonal to
`Y`, then `((1 - ε) / (2 - ε)) * ‖z‖ ≤ ‖y + z‖` for all `y ∈ Y` and `z ∈ Z`. -/
theorem IsEpsOrthogonal.div_mul_norm_le_norm_add {Z Y : Submodule 𝕜 E} {ε : ℝ}
    (h : IsEpsOrthogonal Z Y ε) (hε : ε < 1) {y z : E} (hy : y ∈ Y) (hz : z ∈ Z) :
    (1 - ε) / (2 - ε) * ‖z‖ ≤ ‖y + z‖ := by
  have h2 : 0 < 2 - ε := by linarith
  have hyz : (1 - ε) * ‖y‖ ≤ ‖y + z‖ := h hy hz
  have htri : ‖z‖ - ‖y‖ ≤ ‖y + z‖ := by
    have := norm_sub_le (y + z) y
    rw [add_sub_cancel_left] at this
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith

/-- **Quantitative quasi-symmetry of `ε`-orthogonality.** If `ε < 1` and `Z` is `ε`-orthogonal to
`Y`, then `Y` is `(1 / (2 - ε))`-orthogonal to `Z`. -/
theorem IsEpsOrthogonal.quasiSymm {Z Y : Submodule 𝕜 E} {ε : ℝ}
    (h : IsEpsOrthogonal Z Y ε) (hε : ε < 1) :
    IsEpsOrthogonal Y Z (1 / (2 - ε)) := by
  have h2 : 2 - ε ≠ 0 := by linarith
  intro z hz y hy
  have hrew : 1 - 1 / (2 - ε) = (1 - ε) / (2 - ε) := by field_simp [h2]; ring
  rw [hrew, add_comm]
  exact h.div_mul_norm_le_norm_add hε hy hz

end Defs

section Normed

/-- **Trivial intersection of `ε`-orthogonal subspaces.** In a normed module over a ring, if `ε < 1`
and `Z` is `ε`-orthogonal to `Y`, then `Z ⊓ Y = ⊥`. -/
theorem IsEpsOrthogonal.inf_eq_bot {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    {Z Y : Submodule 𝕜 E} {ε : ℝ} (h : IsEpsOrthogonal Z Y ε) (hε : ε < 1) :
    Z ⊓ Y = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  rw [_root_.Submodule.mem_bot]
  have h0 : (1 - ε) * ‖x‖ ≤ 0 := by
    simpa using h hx.2 (Z.neg_mem hx.1)
  have hnorm : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 (sub_pos.2 hε)
  exact norm_eq_zero.1 (le_antisymm hnorm (norm_nonneg x))

/-- **Mazur's finite-codimensional `ε`-orthogonal subspace theorem.** Given a normed space `E` over
`ℝ` or `ℂ`, a finite-dimensional subspace `Y ≤ E`, an arbitrary subspace `Z ≤ E`, and `ε > 0`,
there exists a subspace `G ≤ Z` of finite codimension in `Z` (`FiniteDimensional 𝕜 (Z ⧸ ...)`),
`ε`-orthogonal to `Y`, preserving finite codimension in `E` and infinite-dimensionality of `Z`. -/
theorem exists_isEpsOrthogonal_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Y Z : Submodule 𝕜 E) [FiniteDimensional 𝕜 Y]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Submodule 𝕜 E,
      G ≤ Z ∧
      FiniteDimensional 𝕜 (Z ⧸ G.comap Z.subtype) ∧
      IsEpsOrthogonal G Y ε ∧
      (FiniteDimensional 𝕜 (E ⧸ Z) → FiniteDimensional 𝕜 (E ⧸ G)) ∧
      (¬ FiniteDimensional 𝕜 Z → ¬ FiniteDimensional 𝕜 G) := by
  have : ProperSpace Y := FiniteDimensional.proper 𝕜 Y
  have hK : IsCompact (Metric.sphere (0 : Y) 1) := isCompact_sphere (0 : Y) 1
  obtain ⟨t, hts, hst⟩ :=
    hK.elim_nhds_subcover (fun y ↦ Metric.ball y ε) (fun y _ ↦ Metric.ball_mem_nhds y hε)
  have ht_norm (i : t) : ‖((i : Y) : E)‖ = 1 := by
    have hi : (i : Y) ∈ Metric.sphere (0 : Y) 1 := hts i.val i.property
    simpa [Metric.mem_sphere] using hi
  choose f hf_norm hf_eval using fun i : t ↦
    exists_dual_vector 𝕜 ((i : Y) : E) (by rw [ht_norm i]; exact one_ne_zero)
  let Λ : E →ₗ[𝕜] (t → 𝕜) := LinearMap.pi fun i : t ↦ (f i : E →ₗ[𝕜] 𝕜)
  let G : Submodule 𝕜 E := Z ⊓ LinearMap.ker Λ
  have hGZ : G ≤ Z := inf_le_left
  have hcomap_eq : G.comap Z.subtype = LinearMap.ker (Λ.comp Z.subtype) := by
    ext z
    simp [G]
  have hZ_quot_fin : FiniteDimensional 𝕜 (Z ⧸ G.comap Z.subtype) := by
    let eQ : (Z ⧸ G.comap Z.subtype) ≃ₗ[𝕜] LinearMap.range (Λ.comp Z.subtype) :=
      (_root_.Submodule.quotEquivOfEq _ _ hcomap_eq).trans (Λ.comp Z.subtype).quotKerEquivRange
    exact eQ.symm.finiteDimensional
  have hG_orth : IsEpsOrthogonal G Y ε := by
    intro y hy g hg
    by_cases hy0 : y = 0
    · simp [hy0]
    · set r : ℝ := ‖y‖
      have hr_pos : 0 < r := norm_pos_iff.2 hy0
      let u : Y := ⟨(r : 𝕜)⁻¹ • y, Y.smul_mem _ hy⟩
      have hu_mem : u ∈ Metric.sphere (0 : Y) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne', r]
      obtain ⟨y₀, hy₀_mem, hu_ball⟩ := Set.mem_iUnion₂.1 (hst hu_mem)
      let i : t := ⟨y₀, hy₀_mem⟩
      have hdist : ‖(u : E) - ((i : Y) : E)‖ < ε := by
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, i] using hu_ball
      have hfg : f i g = 0 := by
        have hg_ker : Λ g = 0 := hg.2
        exact congrFun hg_ker i
      have hfi_eval : f i ((i : Y) : E) = 1 := by
        simpa [ht_norm i] using hf_eval i
      have hdiff : ‖(1 : 𝕜) - f i (u : E)‖ ≤ ε := by
        calc ‖(1 : 𝕜) - f i (u : E)‖
            = ‖f i (((i : Y) : E) - (u : E))‖ := by rw [map_sub, hfi_eval]
          _ ≤ ‖f i‖ * ‖((i : Y) : E) - (u : E)‖ := (f i).le_opNorm _
          _ = ‖(u : E) - ((i : Y) : E)‖ := by rw [hf_norm i, one_mul, norm_sub_rev]
          _ ≤ ε := hdist.le
      have h1_le : 1 - ε ≤ ‖f i (u : E)‖ := by
        have htri := norm_add_le (f i (u : E)) ((1 : 𝕜) - f i (u : E))
        rw [add_sub_cancel, norm_one] at htri
        linarith
      have hfg_smul : f i ((u : E) + (r : 𝕜)⁻¹ • g) = f i (u : E) := by
        simp [hfg]
      have hscale_le : 1 - ε ≤ r⁻¹ * ‖y + g‖ := by
        calc 1 - ε
            ≤ ‖f i (u : E)‖ := h1_le
          _ = ‖f i ((u : E) + (r : 𝕜)⁻¹ • g)‖ := by rw [hfg_smul]
          _ ≤ ‖f i‖ * ‖(u : E) + (r : 𝕜)⁻¹ • g‖ := (f i).le_opNorm _
          _ = ‖(r : 𝕜)⁻¹ • (y + g)‖ := by rw [hf_norm i, one_mul, smul_add]
          _ = r⁻¹ * ‖y + g‖ := by
              rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos]
      exact mul_comm r (1 - ε) ▸ (le_inv_mul_iff₀ hr_pos).1 hscale_le
  have hE_quot_fin : FiniteDimensional 𝕜 (E ⧸ Z) → FiniteDimensional 𝕜 (E ⧸ G) := fun _ ↦ by
    let Ψ : E →ₗ[𝕜] (E ⧸ Z) × (t → 𝕜) := Z.mkQ.prod Λ
    have hker : G = LinearMap.ker Ψ := by
      ext x
      simp [G, Ψ, _root_.Submodule.ker_mkQ]
    let eE : (E ⧸ G) ≃ₗ[𝕜] LinearMap.range Ψ :=
      (_root_.Submodule.quotEquivOfEq _ _ hker).trans Ψ.quotKerEquivRange
    exact eE.symm.finiteDimensional
  have hZ_inf : ¬ FiniteDimensional 𝕜 Z → ¬ FiniteDimensional 𝕜 G := fun hZ_nfin hG_fin ↦ by
    let N : Submodule 𝕜 Z := G.comap Z.subtype
    let eNG : N ≃ₗ[𝕜] G :=
      { toFun z := ⟨z.val.val, z.property⟩
        invFun g := ⟨⟨g.val, hGZ g.property⟩, g.property⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have : FiniteDimensional 𝕜 N := eNG.symm.finiteDimensional
    let bQ := Module.finBasis 𝕜 (Z ⧸ N)
    choose w hw using fun j ↦ _root_.Submodule.Quotient.mk_surjective N (bQ j)
    let s : (Z ⧸ N) →ₗ[𝕜] Z := bQ.constr 𝕜 w
    have hs_id : N.mkQ.comp s = LinearMap.id := bQ.ext fun j ↦ by simp [s, hw j]
    have hcoprod_surj : Function.Surjective (N.subtype.coprod s) := fun z ↦ by
      have hzN : z - s (N.mkQ z) ∈ N := by
        rw [← _root_.Submodule.Quotient.mk_eq_zero]
        have hsz : N.mkQ (s (N.mkQ z)) = N.mkQ z := LinearMap.congr_fun hs_id (N.mkQ z)
        change N.mkQ (z - s (N.mkQ z)) = 0
        rw [map_sub, hsz, sub_self]
      refine ⟨(⟨z - s (N.mkQ z), hzN⟩, N.mkQ z), ?_⟩
      simp [sub_add_cancel]
    exact hZ_nfin (Module.Finite.of_surjective (N.subtype.coprod s) hcoprod_surj)
  exact ⟨G, hGZ, hZ_quot_fin, hG_orth, hE_quot_fin, hZ_inf⟩

end Normed

end PaperLib.Submodule

/-! ### Inductive `ℓ¹`-block subspace extraction and infinite-dimensional witnesses -/

namespace PaperLib.Infratype

open PaperLib

section BlockSubspaces

private lemma memℓp_lpOnePrefix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x : PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    Memℓp (fun k : ℕ ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0) 1 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
  have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
  simp [hnot]

private def lpOnePrefixₗᵢ (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 where
  toFun x := ⟨fun k ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0, memℓp_lpOnePrefix x⟩
  map_add' x y := by
    ext k
    change (if hk : k < n then (x + y).ofLp ⟨k, hk⟩ else 0) =
      (if hk : k < n then x.ofLp ⟨k, hk⟩ else 0) + (if hk : k < n then y.ofLp ⟨k, hk⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    ext k
    change (if hk : k < n then (c • x).ofLp ⟨k, hk⟩ else 0) =
      c • (if hk : k < n then x.ofLp ⟨k, hk⟩ else 0)
    split_ifs <;> simp
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal), PiLp.norm_eq_of_L1]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ ?_, ← Fin.sum_univ_eq_sum_range _ n]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    · have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
      simp [hnot]

private lemma exists_piLp_one_submodule_of_not_isBConvex {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {G : Submodule 𝕜 E} (hG : ¬ IsBConvex 𝕜 G) (n : ℕ) :
    ∃ W : Submodule 𝕜 E,
      W ≤ G ∧
      FiniteDimensional 𝕜 W ∧
      Nonempty (W ≃L[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) ∧
      TauCeti.banachMazurDist 𝕜 W (PiLp 1 (fun _ : Fin n ↦ 𝕜)) < 2 := by
  have hFR_lp : TauCeti.FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) G := by
    rwa [isBConvex_iff, not_not] at hG
  have hFR_fin : TauCeti.FinitelyRepresentable 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) G :=
    (lpOnePrefixₗᵢ 𝕜 n).finitelyRepresentable.trans hFR_lp
  let S : Submodule 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) := ⊤
  obtain ⟨W₀, ⟨e₀⟩, hdist₀⟩ :=
    TauCeti.finitelyRepresentable_iff_banachMazurDist_lt.1 hFR_fin S inferInstance 1 zero_lt_one
  let W : Submodule 𝕜 E := LinearMap.range (G.subtype.comp W₀.subtype)
  have hWG : W ≤ G := by
    rintro _ ⟨x, rfl⟩
    exact (x : G).property
  let u : W₀ ≃ₗᵢ[𝕜] W :=
    { LinearEquiv.ofInjective (G.subtype.comp W₀.subtype)
        (G.injective_subtype.comp W₀.injective_subtype) with
      norm_map' _ := rfl }
  let topLIE : S ≃ₗᵢ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜) :=
    { _root_.Submodule.topEquiv with norm_map' _ := rfl }
  let eW : W ≃L[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜) :=
    u.symm.toContinuousLinearEquiv.trans (e₀.symm.trans topLIE.toContinuousLinearEquiv)
  have hW_fin : FiniteDimensional 𝕜 W := eW.symm.toLinearEquiv.finiteDimensional
  have hdist : TauCeti.banachMazurDist 𝕜 W (PiLp 1 (fun _ : Fin n ↦ 𝕜)) < 2 := by
    rw [TauCeti.banachMazurDist_comm, ← topLIE.banachMazurDist_congr_left (F := W),
      ← u.banachMazurDist_congr_right (E := S)]
    simpa [one_add_one_eq_two] using hdist₀
  exact ⟨W, hWG, hW_fin, ⟨eW⟩, hdist⟩

/-- **Inductive `ℓ¹`-block subspace extraction in non-B-convex normed spaces.** Let `E` be a normed
space over `ℝ` or `ℂ` that is not B-convex, let `d : ℕ → ℕ` be any sequence of dimensions, and let
`ε > 0`. Then there exist sequences `E_seq` and `G_seq` of `𝕜`-linear subspaces of `E` with
`G_seq 0 = ⊤` such that for every `k : ℕ`:
- `E_seq k` is finite-dimensional and topologically linearly isomorphic to
  `PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)`;
- `E ⧸ G_seq k` is finite-dimensional;
- `G_seq (k + 1) ≤ G_seq k` and `E_seq k ≤ G_seq k`;
- `TauCeti.banachMazurDist 𝕜 (E_seq k) (PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) < 2`;
- `G_seq (k + 1)` is `ε`-orthogonal to `⨆ i ≤ k, E_seq i`. -/
theorem exists_lp_one_block_subspaces_of_not_isBConvex {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hE : ¬ IsBConvex 𝕜 E) (d : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E_seq G_seq : ℕ → Submodule 𝕜 E),
      G_seq 0 = ⊤ ∧
      ∀ k : ℕ,
        FiniteDimensional 𝕜 (E_seq k) ∧
        Nonempty (E_seq k ≃L[𝕜] PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) ∧
        FiniteDimensional 𝕜 (E ⧸ G_seq k) ∧
        G_seq (k + 1) ≤ G_seq k ∧
        E_seq k ≤ G_seq k ∧
        TauCeti.banachMazurDist 𝕜 (E_seq k) (PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) < 2 ∧
        Submodule.IsEpsOrthogonal (G_seq (k + 1)) (⨆ i ≤ k, E_seq i) ε := by
  let State := Σ (G : Submodule 𝕜 E) (S : Submodule 𝕜 E),
    PLift (FiniteDimensional 𝕜 (E ⧸ G) ∧ FiniteDimensional 𝕜 S)
  have hG_not (st : State) : ¬ IsBConvex 𝕜 st.1 := by
    have : FiniteDimensional 𝕜 (E ⧸ st.1) := st.2.2.down.1
    rwa [isBConvex_submodule_iff_of_finiteDimensional_quotient st.1]
  let pickE (k : ℕ) (st : State) : Submodule 𝕜 E :=
    Classical.choose (exists_piLp_one_submodule_of_not_isBConvex (hG_not st) (d k))
  have hpickE (k : ℕ) (st : State) :
      pickE k st ≤ st.1 ∧
      FiniteDimensional 𝕜 (pickE k st) ∧
      Nonempty (pickE k st ≃L[𝕜] PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) ∧
      TauCeti.banachMazurDist 𝕜 (pickE k st) (PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) < 2 :=
    Classical.choose_spec (exists_piLp_one_submodule_of_not_isBConvex (hG_not st) (d k))
  let step (k : ℕ) (st : State) : State := by
    have hS_fin : FiniteDimensional 𝕜 st.2.1 := st.2.2.down.2
    have hE_fin : FiniteDimensional 𝕜 (pickE k st) := (hpickE k st).2.1
    have hsup_fin : FiniteDimensional 𝕜 ((st.2.1 ⊔ pickE k st : Submodule 𝕜 E)) := inferInstance
    let hex := Submodule.exists_isEpsOrthogonal_of_finiteDimensional
      (st.2.1 ⊔ pickE k st) st.1 hε
    exact ⟨Classical.choose hex, st.2.1 ⊔ pickE k st,
      ⟨⟨(Classical.choose_spec hex).2.2.2.1 st.2.2.down.1, hsup_fin⟩⟩⟩
  let seq : ℕ → State :=
    Nat.rec ⟨⊤, ⊥, ⟨⟨inferInstance, inferInstance⟩⟩⟩ step
  let G_seq : ℕ → Submodule 𝕜 E := fun k ↦ (seq k).1
  let E_seq : ℕ → Submodule 𝕜 E := fun k ↦ pickE k (seq k)
  have hS_eq : ∀ k : ℕ, (seq k).2.1 = ⨆ i < k, E_seq i := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      change (seq k).2.1 ⊔ E_seq k = ⨆ i < k + 1, E_seq i
      rw [ih]
      refine le_antisymm
        (sup_le (iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup₂_of_le i (Nat.lt_succ_of_lt hi) le_rfl)
          (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl))
        (iSup_le fun i ↦ iSup_le fun hi ↦ ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact le_sup_of_le_left (le_iSup₂_of_le i hlt le_rfl)
      · exact le_sup_right
  refine ⟨E_seq, G_seq, rfl, fun k ↦ ?_⟩
  have hk := hpickE k (seq k)
  have hS_fin : FiniteDimensional 𝕜 (seq k).2.1 := (seq k).2.2.down.2
  have hE_fin : FiniteDimensional 𝕜 (E_seq k) := hk.2.1
  have hsup_fin : FiniteDimensional 𝕜 (((seq k).2.1 ⊔ E_seq k : Submodule 𝕜 E)) := inferInstance
  have hmazur := Classical.choose_spec
    (Submodule.exists_isEpsOrthogonal_of_finiteDimensional
      ((seq k).2.1 ⊔ E_seq k) (seq k).1 hε)
  have hsup_iSup : (seq k).2.1 ⊔ E_seq k = ⨆ i ≤ k, E_seq i := by
    rw [hS_eq k]
    refine le_antisymm
      (sup_le (iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup₂_of_le i hi.le le_rfl)
        (le_iSup₂_of_le k le_rfl le_rfl))
      (iSup_le fun i ↦ iSup_le fun hi ↦ ?_)
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup₂_of_le i hlt le_rfl)
  refine ⟨hk.2.1, hk.2.2.1, (seq k).2.2.down.1, hmazur.1, hk.1, hk.2.2.2, ?_⟩
  rw [← hsup_iSup]
  exact hmazur.2.2.1

/-- **Inductive `ℓ¹`-block subspace extraction in spaces without nontrivial infratype.** Let `E` be
a normed space over `ℝ` or `ℂ` lacking nontrivial Pisier infratype, let `d : ℕ → ℕ`, and let
`ε > 0`. Then `E` contains nested finite-codimensional subspaces `G_seq` (`G_seq 0 = ⊤`) and
finite-dimensional subspaces `E_seq k ≤ G_seq k` isomorphic to `PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)` at
Banach–Mazur distance `< 2` such that `G_seq (k + 1)` is `ε`-orthogonal to `⨆ i ≤ k, E_seq i`. -/
theorem exists_lp_one_block_subspaces_of_not_hasNontrivialInfratype (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hE : ¬ HasNontrivialInfratype E)
    (d : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E_seq G_seq : ℕ → Submodule 𝕜 E),
      G_seq 0 = ⊤ ∧
      ∀ k : ℕ,
        FiniteDimensional 𝕜 (E_seq k) ∧
        Nonempty (E_seq k ≃L[𝕜] PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) ∧
        FiniteDimensional 𝕜 (E ⧸ G_seq k) ∧
        G_seq (k + 1) ≤ G_seq k ∧
        E_seq k ≤ G_seq k ∧
        TauCeti.banachMazurDist 𝕜 (E_seq k) (PiLp 1 (fun _ : Fin (d k) ↦ 𝕜)) < 2 ∧
        Submodule.IsEpsOrthogonal (G_seq (k + 1)) (⨆ i ≤ k, E_seq i) ε :=
  exists_lp_one_block_subspaces_of_not_isBConvex
    (fun hB ↦ hE ((isBConvex_iff_hasNontrivialInfratype (𝕜 := 𝕜)).1 hB)) d hε

end BlockSubspaces

/-! ### Concrete infinite-dimensional positive (`ℓ²`) and negative (`ℓ¹`) witnesses -/

section Witnesses

/-- Every sequence space `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) over `ℝ` or `ℂ` is
infinite-dimensional. -/
theorem not_finiteDimensional_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
  fun h ↦ @TauCeti.not_finitelyRepresentable_lp_of_finiteDimensional 𝕜 _ _ p _ _ _ h
    (TauCeti.FinitelyRepresentable.refl 𝕜 _)

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  not_finiteDimensional_lp ℝ 2

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` has Pisier infratype `2` with constant
`1`. -/
theorem hasInfratypeWith_two_lp_two_real :
    HasInfratypeWith (lp (fun _ : ℕ ↦ ℝ) 2) 2 1 := by
  have htype : TauCeti.HasType (lp (fun _ : ℕ ↦ ℝ) 2) (ENNReal.ofReal 2) 1 := by
    simpa using TauCeti.hasType_lp_two_real
  simpa using HasType.hasInfratypeWith_of_pos htype zero_lt_two zero_lt_one

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is B-convex. -/
theorem isBConvex_lp_two_real : IsBConvex ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  hasInfratypeWith_two_lp_two_real.hasInfratype.isBConvex one_lt_two

/-- **Infinite-dimensional positive B-convexity witness (`ℓ²(ℕ, ℝ)`).** The sequence space
`lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional, is B-convex, and has Pisier infratype `2` with
constant `1`. -/
private theorem lp_two_real_bConvex_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    IsBConvex ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    HasInfratypeWith (lp (fun _ : ℕ ↦ ℝ) 2) 2 1 :=
  ⟨not_finiteDimensional_lp_two_real, isBConvex_lp_two_real, hasInfratypeWith_two_lp_two_real⟩

/-- **Dyadic `ℓ¹`-block subspace sequence in `lp (fun _ : ℕ ↦ ℝ) 1`.** For every `ε > 0`,
`lp (fun _ : ℕ ↦ ℝ) 1` contains nested finite-codimensional subspaces `G_seq` (`G_seq 0 = ⊤`) and
subspaces `E_seq k ≤ G_seq k` isomorphic to `PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ)` at Banach–Mazur
distance `< 2` such that `G_seq (k + 1)` is `ε`-orthogonal to `⨆ i ≤ k, E_seq i`. -/
theorem exists_lp_one_block_subspaces_lp_one_real {ε : ℝ} (hε : 0 < ε) :
    ∃ (E_seq G_seq : ℕ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)),
      G_seq 0 = ⊤ ∧
      ∀ k : ℕ,
        FiniteDimensional ℝ (E_seq k) ∧
        Nonempty (E_seq k ≃L[ℝ] PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ)) ∧
        FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1 ⧸ G_seq k) ∧
        G_seq (k + 1) ≤ G_seq k ∧
        E_seq k ≤ G_seq k ∧
        TauCeti.banachMazurDist ℝ (E_seq k) (PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ)) < 2 ∧
        Submodule.IsEpsOrthogonal (G_seq (k + 1)) (⨆ i ≤ k, E_seq i) ε :=
  exists_lp_one_block_subspaces_of_not_isBConvex not_isBConvex_lp_one (fun k ↦ 2 ^ k) hε

/-- **Infinite-dimensional negative B-convexity witness (`ℓ¹(ℕ, ℝ)`).** The sequence space
`lp (fun _ : ℕ ↦ ℝ) 1` is infinite-dimensional, is not B-convex, lacks infratype `p` for every
`p > 1`, and admits dyadic `ℓ¹`-isomorphic block subspace sequences for every `ε > 0`. -/
private theorem lp_one_real_not_bConvex_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
    ¬ IsBConvex ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
    ¬ HasNontrivialInfratype (lp (fun _ : ℕ ↦ ℝ) 1) ∧
    (∀ p : ℝ, 1 < p → ¬ HasInfratype (lp (fun _ : ℕ ↦ ℝ) 1) p) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ (E_seq G_seq : ℕ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)),
        G_seq 0 = ⊤ ∧
        ∀ k : ℕ,
          FiniteDimensional ℝ (E_seq k) ∧
          Nonempty (E_seq k ≃L[ℝ] PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ)) ∧
          FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1 ⧸ G_seq k) ∧
          G_seq (k + 1) ≤ G_seq k ∧
          E_seq k ≤ G_seq k ∧
          TauCeti.banachMazurDist ℝ (E_seq k) (PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ)) < 2 ∧
          Submodule.IsEpsOrthogonal (G_seq (k + 1)) (⨆ i ≤ k, E_seq i) ε) :=
  ⟨not_finiteDimensional_lp ℝ 1, not_isBConvex_lp_one, not_hasNontrivialInfratype_lp_one,
   fun _ hp ↦ not_hasInfratype_lp_one hp, fun hε ↦ exists_lp_one_block_subspaces_lp_one_real hε⟩

end Witnesses

end PaperLib.Infratype

end
