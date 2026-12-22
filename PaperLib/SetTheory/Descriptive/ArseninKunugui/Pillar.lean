module

public import PaperLib.SetTheory.Descriptive.BorelUniformization
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.SetTheory.Descriptive.ArseninKunugui.ProperSelection
import PaperLib.SetTheory.Descriptive.ArseninKunugui.SaintRaymond
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# The Arsenin–Kunugui Uniformization Theorem

This module proves the Arsenin–Kunugui Borel projection and uniformization theorem on arbitrary
Polish Borel spaces (Arsenin 1940; Kunugui 1940; Brown–Purves 1973, *Ann. Statist.* 1, 902–912,
Theorem 1; Saint Raymond 1976; Kechris 1995, *Classical Descriptive Set Theory*, Theorem 35.46):
every Borel subset $E \subseteq U \times V$ of a product of Polish Borel spaces whose vertical
sections $E_u = \{v \in V \mid (u, v) \in E\}$ are all $\sigma$-compact has a Borel measurable
first-coordinate projection $\mathrm{proj}_U(E)$ and admits a Borel measurable uniformization
$S \subseteq E$.

The proof embeds $U$ into $\mathbb{R}$ as a standard Borel space and $V$ topologically (hence
Borel measurably, by Lusin–Souslin) into the compact Polish Hilbert cube $[0, 1]^{\mathbb{N}}$,
applies Saint Raymond's compact-codomain Arsenin–Kunugui theorem on $\mathbb{R} \times
[0, 1]^{\mathbb{N}}$, pulls back the uniformization along the injective product Borel embedding,
and deduces measurability of $\mathrm{proj}_U(E)$ via Lusin–Souslin injective projection from the
uniformization.

## Main declarations

- `Descriptive.arsenin_kunugui_uniformization`: the Arsenin–Kunugui Borel projection and
  uniformization theorem for Borel sets with $\sigma$-compact vertical sections on Polish Borel
  spaces.

## References

* Julius Lohmann, Bernhard Schmitzer, Benedikt Wirth, *Formulation of branched transport as
  geometry optimization*, arXiv:2109.07820 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Descriptive

/-- **The Arsenin–Kunugui Uniformization Theorem** (Arsenin 1940; Kunugui 1940;
Brown–Purves 1973, *Ann. Statist.* 1, 902–912, Theorem 1; Kechris 1995, *Classical Descriptive
Set Theory*, Theorem 35.46): if `U` and `V` are Polish spaces and `E ⊆ U × V` is a Borel
measurable set whose vertical sections `{v : V | (u, v) ∈ E}` are $\sigma$-compact for every
`u : U`, then `Prod.fst '' E` is Borel measurable in `U` and `E` admits a Borel measurable
uniformization `S ⊆ E`. -/
theorem arsenin_kunugui_uniformization
    {U V : Type*} [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsSigmaCompact {v : V | (u, v) ∈ E}) :
    MeasurableSet (Prod.fst '' E) ∧
      ∃ S : Set (U × V), MeasurableSet S ∧ IsUniformization S E := by
  have : PolishSpace TopologicalSpace.HilbertCube := TopologicalSpace.polishSpace_hilbertCube
  let iU : U → ℝ := MeasureTheory.embeddingReal U
  have hiU : MeasurableEmbedding iU := MeasureTheory.measurableEmbedding_embeddingReal U
  obtain ⟨jV, hjV⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube V
  have hjV_me : MeasurableEmbedding jV := hjV.continuous.measurableEmbedding hjV.injective
  let Φ : U × V → ℝ × TopologicalSpace.HilbertCube := Prod.map iU jV
  have hΦ : MeasurableEmbedding Φ := hiU.prodMap hjV_me
  let E' : Set (ℝ × TopologicalSpace.HilbertCube) := Φ '' E
  have hE' : MeasurableSet E' := hΦ.measurableSet_image.mpr hE
  have hsec' : ∀ x : ℝ, IsSigmaCompact {y : TopologicalSpace.HilbertCube | (x, y) ∈ E'} := by
    intro x
    by_cases hx : ∃ u : U, iU u = x
    · obtain ⟨u, rfl⟩ := hx
      have hfib : {y : TopologicalSpace.HilbertCube | (iU u, y) ∈ E'} =
          jV '' {v : V | (u, v) ∈ E} := by
        ext y
        constructor
        · rintro ⟨⟨u', v⟩, hpE, hpEq⟩
          obtain ⟨hu', hv⟩ := Prod.ext_iff.mp hpEq
          have hu_eq : u' = u := hiU.injective hu'
          subst hu_eq
          exact ⟨v, hpE, hv⟩
        · rintro ⟨v, hvE, rfl⟩
          exact ⟨(u, v), hvE, rfl⟩
      rw [hfib]
      exact (hsec u).image hjV.continuous
    · have hfib : {y : TopologicalSpace.HilbertCube | (x, y) ∈ E'} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨⟨u, _⟩, _, hpEq⟩
        exact hx ⟨u, (Prod.ext_iff.mp hpEq).1⟩
      rw [hfib]
      exact isSigmaCompact_empty
  obtain ⟨_, S', hS'_meas, hS'_unif⟩ := arsenin_kunugui_of_compactSpace hE' hsec'
  obtain ⟨hS'_sub, hS'_dom, hS'_uniq⟩ := isUniformization_iff.mp hS'_unif
  let S : Set (U × V) := Φ ⁻¹' S'
  have hS_meas : MeasurableSet S := hS'_meas.preimage hΦ.measurable
  have hS_unif : IsUniformization S E := by
    refine isUniformization_iff.mpr ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hqE, hqEq⟩ := hS'_sub hp
      exact hΦ.injective hqEq ▸ hqE
    · rintro u ⟨v, huv⟩
      obtain ⟨y, hy⟩ := hS'_dom (iU u) ⟨jV v, ⟨(u, v), huv, rfl⟩⟩
      obtain ⟨⟨u', v'⟩, _, hpEq⟩ := hS'_sub hy
      obtain ⟨hu', rfl⟩ := Prod.ext_iff.mp hpEq
      have hu_eq : u' = u := hiU.injective hu'
      subst hu_eq
      exact ⟨v', hy⟩
    · intro u v₁ v₂ h₁ h₂
      exact hjV.injective (hS'_uniq h₁ h₂)
  exact ⟨hS_unif.measurableSet_fst_image hS_meas, S, hS_meas, hS_unif⟩

end Descriptive
