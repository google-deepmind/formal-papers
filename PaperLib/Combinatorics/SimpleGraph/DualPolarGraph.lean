module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.ClassicalPolarSpace
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod

/-!
# Dual Polar Graphs of Finite Classical Polar Spaces

Graph-theoretic and enumerative theory of dual polar graphs $\Delta(t, d, F)$ across all six
classical polar families (`symplectic`, `parabolic`, `hyperbolic`, `elliptic`, `hermitianEven`,
`hermitianOdd`) and all characteristics on `ClassicalPolarAmbient`, `IsSingularSubspace`, and
`IsGenerator`:
1. `PolarGenerator`, `PolarPanel`, `dualPolarGraph`, `isVertexTransitive_dualPolarGraph`,
   `dualPolarPencil`.
2. `exists_dualPolarPencil_inf_ne_bot`, `dist_dualPolarGraph`, `edist_dualPolarGraph`,
   `connected_dualPolarGraph`, `diam_dualPolarGraph`.
3. `dualPolarResidueCount`, `natCard_polarGenerator`, `card_generators_containing_singular`,
   `card_dualPolarPencil`, `card_polarPanel_mul_pencil`, `card_distSphereFinset_dualPolarGraph`,
   `card_opposite_generators`, `isDistanceRegular_dualPolarGraph`.
4. Concrete witnesses on $W(3, \mathbb{F}_2)$, $Q(4, \mathbb{F}_2)$, and $Q^+(3, \mathbb{F}_2)$
   under standard Lean axioms.

## References

* Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*,
  arXiv:2608.27788 (2026) (source licensed under CC BY 4.0).
-/

public section

open Projectivization

namespace SimpleGraph

/-! ### 1. Generators, Panels, Dual Polar Graph, and Vertex Transitivity -/

section Definitions
variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
  (ht : t.AdmissibleField F) (d : ℕ)
/-- Generators (maximal totally singular subspaces of vectorial dimension `d`) of `(F, t, d)`. -/
abbrev PolarGenerator := {W : Submodule F (ClassicalPolarAmbient F t d) // IsGenerator ht d W}

/-- Panels (totally singular subspaces of vectorial dimension `d - 1`) of `(F, t, d)`. -/
abbrev PolarPanel :=
  {H : Submodule F (ClassicalPolarAmbient F t d) //
    IsSingularSubspace ht d H ∧ Module.finrank F H = d - 1}

/-- Canonical `Fintype` instance on `SimpleGraph.PolarGenerator`. -/
noncomputable instance instFintypePolarGenerator : Fintype (PolarGenerator ht d) :=
  let _ : Finite (ClassicalPolarAmbient F t d) := Module.finite_of_finite F
  let _ : Finite (Submodule F (ClassicalPolarAmbient F t d)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  Fintype.ofFinite _

/-- Canonical `Fintype` instance on `SimpleGraph.PolarPanel`. -/
noncomputable instance instFintypePolarPanel : Fintype (PolarPanel ht d) :=
  let _ : Finite (ClassicalPolarAmbient F t d) := Module.finite_of_finite F
  let _ : Finite (Submodule F (ClassicalPolarAmbient F t d)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  Fintype.ofFinite _

/-- The **dual polar graph** on `PolarGenerator ht d`: `X ~ Y ↔ finrank (X ⊓ Y) + 1 = d`. -/
@[expose] def dualPolarGraph : SimpleGraph (PolarGenerator ht d) where
  Adj X Y := Module.finrank F ↥(X.val ⊓ Y.val) + 1 = d
  symm := ⟨fun _ _ h ↦ by rwa [inf_comm]⟩
  loopless := ⟨fun X h ↦ by rw [inf_idem, (isGenerator_iff ht d).mp X.property |>.2] at h; omega⟩

/-- Definitional unfolding of `SimpleGraph.dualPolarGraph` adjacency. -/
theorem dualPolarGraph_def :
    (dualPolarGraph ht d).Adj = fun X Y : PolarGenerator ht d ↦
      Module.finrank F ↥(X.val ⊓ Y.val) + 1 = d := rfl

/-- Adjacency characterization in `SimpleGraph.dualPolarGraph`. -/
@[simp, grind =]
theorem dualPolarGraph_adj {X Y : PolarGenerator ht d} :
    (dualPolarGraph ht d).Adj X Y ↔ Module.finrank F ↥(X.val ⊓ Y.val) + 1 = d := Iff.rfl

/-- At rank `d = 0`, `SimpleGraph.dualPolarGraph` is the edgeless graph `⊥`. -/
@[simp, grind =]
theorem dualPolarGraph_zero_eq_bot : dualPolarGraph ht 0 = ⊥ := by ext X Y; simp

/-- At rank `d = 1`, `SimpleGraph.dualPolarGraph` is the complete graph `⊤`. -/
@[simp, grind =]
theorem dualPolarGraph_one_eq_top : dualPolarGraph ht 1 = ⊤ := by
  ext X Y; rw [dualPolarGraph_adj, top_adj]
  refine ⟨fun h heq ↦ by
    subst heq; rw [inf_idem, ((isGenerator_iff ht 1).mp X.property).2] at h; omega, fun hne ↦ ?_⟩
  by_contra! hlt
  have h1 := ((isGenerator_iff ht 1).mp X.property).2; have h2 :=
      ((isGenerator_iff ht 1).mp Y.property).2
  have hm1 := Submodule.finrank_mono (inf_le_left : X.val ⊓ Y.val ≤ X.val)
  have hm2 := Submodule.finrank_mono (inf_le_right : X.val ⊓ Y.val ≤ Y.val)
  exact hne <| Subtype.ext <| (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega))

/-- The panel pencil `dualPolarPencil ht d H` of all generators containing a panel `H`. -/
noncomputable def dualPolarPencil (H : PolarPanel ht d) : Finset (PolarGenerator ht d) := by
  classical exact Finset.univ.filter fun W : PolarGenerator ht d ↦ H.val ≤ W.val

/-- Definitional `Finset.filter` characterization of `SimpleGraph.dualPolarPencil`. -/
theorem dualPolarPencil_def (H : PolarPanel ht d)
    [DecidablePred fun W : PolarGenerator ht d ↦ H.val ≤ W.val] :
    dualPolarPencil ht d H = Finset.univ.filter fun W : PolarGenerator ht d ↦ H.val ≤ W.val := by
  classical ext W; simp [dualPolarPencil]

/-- Membership in `dualPolarPencil ht d H` holds iff `H.1 ≤ W.1`. -/
@[simp, grind =]
theorem mem_dualPolarPencil {H : PolarPanel ht d} {W : PolarGenerator ht d} :
    W ∈ dualPolarPencil ht d H ↔ H.val ≤ W.val := by classical simp [dualPolarPencil]
end Definitions

section AutomorphismsAndTransitivity
variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
  (ht : t.AdmissibleField F) {d : ℕ}
/-- Every generator in `PolarGenerator ht d` is a totally singular subspace. -/
theorem PolarGenerator.isSingular (W : PolarGenerator ht d) : IsSingularSubspace ht d W.val :=
  ((isGenerator_iff ht d).mp W.property).1

/-- Every generator in `PolarGenerator ht d` has vectorial dimension `d`. -/
theorem PolarGenerator.finrank_eq (W : PolarGenerator ht d) : Module.finrank F W.val = d :=
  ((isGenerator_iff ht d).mp W.property).2

/-- Every panel in `PolarPanel ht d` is a totally singular subspace. -/
theorem PolarPanel.isSingular (H : PolarPanel ht d) : IsSingularSubspace ht d H.val := H.property.1

/-- Every panel in `PolarPanel ht d` has vectorial dimension `d - 1`. -/
theorem PolarPanel.finrank_eq (H : PolarPanel ht d) : Module.finrank F H.val = d - 1 := H.property.2

private lemma finrank_inf_lt_of_ne {X Y : PolarGenerator ht d} (hne : X ≠ Y) :
    Module.finrank F ↥(X.val ⊓ Y.val) < d := by
  by_contra! hge
  have hX := (Submodule.finrank_mono (inf_le_left : X.val ⊓ Y.val ≤ _)).trans_eq (X.finrank_eq ht)
  have hY := (Submodule.finrank_mono (inf_le_right : X.val ⊓ Y.val ≤ _)).trans_eq (Y.finrank_eq ht)
  exact hne <| Subtype.ext <|
    (Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [X.finrank_eq ht]; omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [Y.finrank_eq ht]; omega))

/-- Polar isometries of `ClassicalPolarAmbient F t d` act on `dualPolarGraph ht d`. -/
@[expose] def dualPolarGraphIsoOfPolarIsometry
    {Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d}
    (hΦ : IsPolarIsometry ht d Φ) : dualPolarGraph ht d ≃g dualPolarGraph ht d where
  toFun W := ⟨W.val.map Φ.toLinearMap, (isGenerator_iff ht d).mpr
    ⟨hΦ.map_isSingularSubspace_iff.mpr (W.isSingular ht),
      (LinearEquiv.finrank_map_eq Φ W.val).trans (W.finrank_eq ht)⟩⟩
  invFun W := ⟨W.val.map Φ.symm.toLinearMap, (isGenerator_iff ht d).mpr
    ⟨hΦ.symm.map_isSingularSubspace_iff.mpr (W.isSingular ht),
      (LinearEquiv.finrank_map_eq Φ.symm W.val).trans (W.finrank_eq ht)⟩⟩
  left_inv _ := Subtype.ext <| by ext; simp
  right_inv _ := Subtype.ext <| by ext; simp
  map_rel_iff' {X Y} := by
    change Module.finrank F ↥(X.val.map Φ.toLinearMap ⊓ Y.val.map Φ.toLinearMap) + 1 = d ↔
      Module.finrank F ↥(X.val ⊓ Y.val) + 1 = d
    rw [← Submodule.map_inf Φ.toLinearMap Φ.injective, LinearEquiv.finrank_map_eq]

/-- Forward action of `dualPolarGraphIsoOfPolarIsometry` on the underlying subspace. -/
@[simp, grind =]
theorem dualPolarGraphIsoOfPolarIsometry_apply_val
    {Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d}
    (hΦ : IsPolarIsometry ht d Φ) (W : PolarGenerator ht d) :
    (dualPolarGraphIsoOfPolarIsometry ht hΦ W).val = W.val.map Φ.toLinearMap := rfl

/-- Inverse action of `dualPolarGraphIsoOfPolarIsometry` on the underlying subspace. -/
@[simp, grind =]
theorem dualPolarGraphIsoOfPolarIsometry_symm_apply_val
    {Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d}
    (hΦ : IsPolarIsometry ht d Φ) (W : PolarGenerator ht d) :
    ((dualPolarGraphIsoOfPolarIsometry ht hΦ).symm W).val = W.val.map Φ.symm.toLinearMap := rfl

/-- `dualPolarGraph ht d` is vertex-transitive by Witt transitivity on generators. -/
theorem isVertexTransitive_dualPolarGraph : (dualPolarGraph ht d).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun X Y ↦
    let ⟨_, hΦ, hmap⟩ := exists_isPolarIsometry_map_generator_eq ht X.property Y.property
    ⟨dualPolarGraphIsoOfPolarIsometry ht hΦ, Subtype.ext hmap⟩

/-- Witt transitivity on incident `(generator, panel)` pairs in `dualPolarGraph ht d`. -/
theorem exists_dualPolarGraphIso_map_generator_and_panel_eq
    {X₁ X₂ : PolarGenerator ht d} {H₁ H₂ : PolarPanel ht d}
    (h₁ : H₁.val ≤ X₁.val) (h₂ : H₂.val ≤ X₂.val) :
    ∃ φ : dualPolarGraph ht d ≃g dualPolarGraph ht d,
      φ X₁ = X₂ ∧ ∀ W, H₁.val ≤ W.val ↔ H₂.val ≤ (φ W).val := by
  obtain ⟨Φ, hΦ, hX, hH⟩ :=
      exists_isPolarIsometry_map_generator_and_subspace_eq ht X₁.property X₂.property
    h₁ h₂ ((H₁.finrank_eq ht).trans (H₂.finrank_eq ht).symm)
  refine ⟨dualPolarGraphIsoOfPolarIsometry ht hΦ, Subtype.ext hX, fun W ↦ ?_⟩
  rw [dualPolarGraphIsoOfPolarIsometry_apply_val, ← hH]
  exact ⟨fun hle ↦ Submodule.map_mono hle, fun hle ↦ by
    simpa [Submodule.comap_map_eq_of_injective Φ.injective] using
      Submodule.comap_mono (f := Φ.toLinearMap) hle⟩
end AutomorphismsAndTransitivity

/-! ### 2. Opposite Generator, Gate Lemma, Metric, Connectedness, and Diameter -/

section OppStdGenerator
/-- Opposite standard generator `oppStdGenerator F t d = {(0, y, 0) | y : Fin d → F}`. -/
@[expose] def oppStdGenerator (F : Type*) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    Submodule F (ClassicalPolarAmbient F t d) where
  carrier := {v | v.1 = 0 ∧ v.2.2 = 0}
  add_mem' hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Membership characterization for `oppStdGenerator`. -/
@[simp, grind =]
theorem mem_oppStdGenerator_iff {F : Type*} [Field F] {t : ClassicalPolarType} {d : ℕ}
    {v : ClassicalPolarAmbient F t d} : v ∈ oppStdGenerator F t d ↔ v.1 = 0 ∧ v.2.2 = 0 := Iff.rfl

/-- `stdGenerator` and `oppStdGenerator` intersect trivially. -/
theorem stdGenerator_inf_oppStdGenerator_eq_bot (F : Type*) [Field F] (t : ClassicalPolarType)
    (d : ℕ) : stdGenerator F t d ⊓ oppStdGenerator F t d = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro v ⟨hvS, hvO⟩
  rw [SetLike.mem_coe, mem_stdGenerator_iff] at hvS
  rw [SetLike.mem_coe, mem_oppStdGenerator_iff] at hvO
  exact Prod.ext hvO.1 (Prod.ext hvS.1 hvS.2)
end OppStdGenerator

section MetricAndDiameter
variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
private lemma corePolarEval_zero_left (ht_ne : t ≠ .symplectic) (b : ClassicalPolarCore F t) :
    corePolarEval t ht 0 b = 0 := by
  have h := polarEval_zero_left ht 0 ((0, 0, b) : ClassicalPolarAmbient F t 0)
  rw [polarEval_def, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 ht_ne] at h; simpa using h

private lemma corePolarEval_zero_right (ht_ne : t ≠ .symplectic) (a : ClassicalPolarCore F t) :
    corePolarEval t ht a 0 = 0 := by
  have h := polarEval_zero_right ht 0 ((0, 0, a) : ClassicalPolarAmbient F t 0)
  rw [polarEval_def, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 ht_ne] at h; simpa using h

private lemma core_eq_zero_of_snd_fst_eq_zero {d : ℕ} {v : ClassicalPolarAmbient F t d}
    (hv21 : v.2.1 = 0) (hvs : isSingularVec ht d v) : v.2.2 = 0 :=
  ((mem_stdGenerator_iff).mp (mem_stdGenerator_of_mem_perp_of_isSingularVec ht
    ((mem_perpSubmodule_iff ht).mpr fun s hs ↦ by
      rw [mem_stdGenerator_iff] at hs; rw [polarEval_def]; split_ifs with hsym
      · simp [hs.1, hv21]
      · have h0 : polarInvolution ht ∘ (0 : Fin d → F) = 0 := funext fun _ ↦ map_zero _
        simp [hs.1, hs.2, h0, hv21, corePolarEval_zero_left ht hsym v.2.2]) hvs)).2

private lemma isSingularSubspace_oppStdGenerator (d : ℕ) :
    IsSingularSubspace ht d (oppStdGenerator F t d) := by
  rw [isSingularSubspace_iff]; intro u ⟨hu1, hu2⟩
  have hpair : ∀ w ∈ oppStdGenerator F t d, polarEval ht d u w = 0 := fun w ⟨hw1, _⟩ ↦ by
    rw [polarEval_def]; split_ifs with hsym
    · simp [hu1, hw1]
    · have h0 : polarInvolution ht ∘ (0 : Fin d → F) = 0 := funext fun _ ↦ map_zero _
      simp [hu1, hu2, hw1, h0, corePolarEval_zero_left ht hsym w.2.2]
  refine ⟨?_, hpair⟩
  by_cases hq : t.isQuadratic = true
  · rw [isSingularVec_of_isQuadratic ht hq, polarQuadForm_apply, hu1, hu2, zero_dotProduct,
      map_zero, add_zero]
  · by_cases hh : t.isHermitian = true
    · rw [isSingularVec_of_isHermitian ht hh]; exact hpair u ⟨hu1, hu2⟩
    · simp [isSingularVec_def, hq, hh]

/-- `oppStdGenerator F t d` is a generator of `ClassicalPolarAmbient F t d`. -/
theorem isGenerator_oppStdGenerator (d : ℕ) : IsGenerator ht d (oppStdGenerator F t d) := by
  rw [isGenerator_iff]; refine ⟨isSingularSubspace_oppStdGenerator ht d, ?_⟩
  let e : oppStdGenerator F t d ≃ₗ[F] (Fin d → F) :=
    ⟨⟨⟨fun v ↦ v.val.2.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun y ↦ ⟨(0, y, 0), rfl, rfl⟩,
      fun ⟨_, hv⟩ ↦ Subtype.ext (Prod.ext hv.1.symm (Prod.ext rfl hv.2.symm)), fun _ ↦ rfl⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private lemma isSingularSubspace_sup_of_le_perp {d : ℕ}
    {A B : Submodule F (ClassicalPolarAmbient F t d)} (hA : IsSingularSubspace ht d A)
    (hB : IsSingularSubspace ht d B) (hAB : B ≤ perpSubmodule ht d A) :
    IsSingularSubspace ht d (A ⊔ B) := by
  rw [isSingularSubspace_iff] at hA hB ⊢
  have hAB0 : ∀ a ∈ A, ∀ b ∈ B, polarEval ht d a b = 0 := fun a ha b hb ↦
    (mem_perpSubmodule_iff ht).mp (hAB hb) a ha
  intro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  refine ⟨isSingularVec_add_of_polarEval_eq_zero ht (hA a ha).1 (hB b hb).1 (hAB0 a ha b hb),
    fun y hy ↦ ?_⟩
  rcases Submodule.mem_sup.mp hy with ⟨a', ha', b', hb', rfl⟩
  rw [polarEval_add_left, polarEval_add_right, polarEval_add_right, (hA a ha).2 a' ha',
    hAB0 a ha b' hb', (polarEval_eq_zero_comm ht d a' b).mp (hAB0 a' ha' b hb),
    (hB b hb).2 b' hb', add_zero, add_zero]

private lemma le_perpSubmodule_of_le {d : ℕ} {A B : Submodule F (ClassicalPolarAmbient F t d)}
    (hB : IsSingularSubspace ht d B) (hAB : A ≤ B) : B ≤ perpSubmodule ht d A :=
  fun _ hw ↦ (mem_perpSubmodule_iff ht).mpr fun s hs ↦
    ((isSingularSubspace_iff ht d).mp hB s (hAB hs)).2 _ hw

private lemma inf_panel_inf_perp {d : ℕ} (H : PolarPanel ht d) (U : PolarGenerator ht d) :
    H.val ⊓ (U.val ⊓ perpSubmodule ht d H.val) = U.val ⊓ H.val :=
  le_antisymm (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
    (le_inf inf_le_right (le_inf inf_le_left
      (inf_le_right.trans (le_perpSubmodule_of_le ht (H.isSingular ht) le_rfl))))

private lemma finrank_inf_perpSubmodule_panel {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d)
    (U : PolarGenerator ht d) :
    Module.finrank F ↥(U.val ⊓ perpSubmodule ht d H.val) =
        Module.finrank F ↥(U.val ⊓ H.val) + 1 := by
  have hH_sing := H.isSingular ht; have hH_dim := H.finrank_eq ht
  have hU_sing := U.isSingular ht; have hU_dim := U.finrank_eq ht
  have hsup_le := finrank_le_of_isSingular (isSingularSubspace_sup_of_le_perp ht hH_sing
    (hU_sing.mono inf_le_left) inf_le_right)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.val (U.val ⊓ perpSubmodule ht d H.val)
  rw [inf_panel_inf_perp ht H U, hH_dim] at hmod
  have hHI_perp : perpSubmodule ht d H.val ≤ perpSubmodule ht d (U.val ⊓ H.val) := fun _ hv ↦
    (mem_perpSubmodule_iff ht).mpr fun s hs ↦ (mem_perpSubmodule_iff ht).mp hv s hs.2
  have hsup_perp := Submodule.finrank_mono
    (sup_le (le_perpSubmodule_of_le ht hU_sing inf_le_left) hHI_perp)
  have hp1 := finrank_perp_add_finrank_of_isSingular ht hH_sing
  have hp2 := finrank_perp_add_finrank_of_isSingular ht
    (hU_sing.mono (inf_le_left : U.val ⊓ H.val ≤ _))
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq U.val (perpSubmodule ht d H.val)
  rw [hU_dim] at hmod2; omega

private lemma isGenerator_gateGenerator {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d)
    (U : PolarGenerator ht d) : IsGenerator ht d (H.val ⊔ (U.val ⊓ perpSubmodule ht d H.val)) :=
  (isGenerator_iff ht d).mpr ⟨isSingularSubspace_sup_of_le_perp ht (H.isSingular ht)
    ((U.isSingular ht).mono inf_le_left) inf_le_right, by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.val (U.val ⊓ perpSubmodule ht d H.val)
    have hp := finrank_inf_perpSubmodule_panel ht hd H U
    rw [inf_panel_inf_perp ht H U, H.finrank_eq ht] at hmod; omega⟩

private noncomputable def gateGenerator {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d)
    (U : PolarGenerator ht d) : PolarGenerator ht d :=
  ⟨H.val ⊔ (U.val ⊓ perpSubmodule ht d H.val), isGenerator_gateGenerator ht hd H U⟩

private lemma gateGenerator_mem_pencil {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d)
    (U : PolarGenerator ht d) : gateGenerator ht hd H U ∈ dualPolarPencil ht d H :=
  (mem_dualPolarPencil ht d).mpr le_sup_left

private lemma finrank_inf_gateGenerator {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d)
    (U : PolarGenerator ht d) :
    Module.finrank F ↥(U.val ⊓ (gateGenerator ht hd H U).val) =
      Module.finrank F ↥(U.val ⊓ H.val) + 1 := by
  have hle_perp := le_perpSubmodule_of_le ht
    ((gateGenerator ht hd H U).isSingular ht) (le_sup_left : H.val ≤ _)
  rw [le_antisymm (inf_le_inf_left U.val hle_perp) (le_inf inf_le_left le_sup_right),
    finrank_inf_perpSubmodule_panel ht hd H U]

private lemma inf_eq_of_mem_dualPolarPencil_ne_gate {d : ℕ} (hd : 1 ≤ d) {H : PolarPanel ht d}
    {U W : PolarGenerator ht d} (hW : W ∈ dualPolarPencil ht d H)
    (hne : W ≠ gateGenerator ht hd H U) : U.val ⊓ W.val = U.val ⊓ H.val := by
  have hHW : H.val ≤ W.val := (mem_dualPolarPencil ht d).mp hW
  have hsub1 : U.val ⊓ H.val ≤ U.val ⊓ W.val := inf_le_inf_left U.val hHW
  have hne_sub : U.val ⊓ W.val ≠ U.val ⊓ perpSubmodule ht d H.val := fun heq ↦ hne <| Subtype.ext <|
    (Submodule.eq_of_le_of_finrank_eq
      (sup_le hHW (heq ▸ (inf_le_right : U.val ⊓ W.val ≤
          W.val)) : (gateGenerator ht hd H U).val ≤ W.val)
      (((gateGenerator ht hd H U).finrank_eq ht).trans (W.finrank_eq ht).symm)).symm
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (inf_le_inf_left U.val (le_perpSubmodule_of_le ht (W.isSingular ht) hHW)) hne_sub)
  rw [finrank_inf_perpSubmodule_panel ht hd H U] at hlt
  have hle_dim := Submodule.finrank_mono hsub1
  exact (Submodule.eq_of_le_of_finrank_eq hsub1 (by omega)).symm

/-- For `1 ≤ d`, every panel pencil meets every generator non-trivially. -/
theorem exists_dualPolarPencil_inf_ne_bot {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d)
    (U : PolarGenerator ht d) : ∃ W ∈ dualPolarPencil ht d H, W.val ⊓ U.val ≠ ⊥ := by
  refine ⟨gateGenerator ht hd H U, gateGenerator_mem_pencil ht hd H U, fun hbot ↦ ?_⟩
  have h := finrank_inf_gateGenerator ht hd H U; rw [inf_comm, hbot, finrank_bot] at h; omega

private lemma finrank_inf_le_add_one_of_adj {d : ℕ} {A B C : PolarGenerator ht d}
    (hadj : (dualPolarGraph ht d).Adj A B) :
    Module.finrank F ↥(B.val ⊓ C.val) ≤ Module.finrank F ↥(A.val ⊓ C.val) + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A.val ⊓ B.val) (B.val ⊓ C.val)
  have hsup := (Submodule.finrank_mono (sup_le (inf_le_right : A.val ⊓ B.val ≤ _)
    (inf_le_left : B.val ⊓ C.val ≤ _))).trans_eq (B.finrank_eq ht)
  have hinf := Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_right) : (A.val ⊓ B.val) ⊓ (B.val ⊓ C.val) ≤ A.val ⊓ C.val)
  rw [dualPolarGraph_adj] at hadj; omega

private lemma sub_finrank_inf_le_length_walk {d : ℕ} {X Y : PolarGenerator ht d}
    (w : (dualPolarGraph ht d).Walk X Y) : d - Module.finrank F ↥(X.val ⊓ Y.val) ≤ w.length := by
  induction w with
  | @nil U => rw [inf_idem, U.finrank_eq ht, Nat.sub_self]; exact Nat.zero_le _
  | @cons _ _ C hadj _ ih =>
    have := finrank_inf_le_add_one_of_adj ht (C := C) hadj; simp only [Walk.length_cons]; omega

private lemma exists_walk_dualPolarGraph_of_sub_eq {d : ℕ} :
    ∀ (k : ℕ) (X Y : PolarGenerator ht d),
      d - Module.finrank F ↥(X.val ⊓ Y.val) = k → ∃ w : (dualPolarGraph ht d).Walk X Y, w.length = k
  | 0, X, Y, hk => by
    have hle := (Submodule.finrank_mono (inf_le_left : X.val ⊓ Y.val ≤
        _)).trans_eq (X.finrank_eq ht)
    obtain rfl : X = Y := by by_contra hne; have := finrank_inf_lt_of_ne ht hne; omega
    exact ⟨.nil, rfl⟩
  | k + 1, X, Y, hk => by
    have hX_dim := X.finrank_eq ht
    have hle_X := (Submodule.finrank_mono (inf_le_left : X.val ⊓ Y.val ≤ _)).trans_eq hX_dim
    have hd : 1 ≤ d := by omega
    let I₀ := (X.val ⊓ Y.val).comap X.val.subtype
    have hI₀_dim : Module.finrank F I₀ = Module.finrank F ↥(X.val ⊓ Y.val) :=
      (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
    obtain ⟨H₀, hH₀_dim, hH₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq I₀ I₀ le_rfl
      (by rw [hX_dim, hI₀_dim]; omega :
        (d - 1) - Module.finrank F I₀ ≤ Module.finrank F X.val - Module.finrank F I₀)
    let H_sub := H₀.map X.val.subtype
    have hH_le : H_sub ≤ X.val := Submodule.map_subtype_le X.val H₀
    have hinf_le_H : X.val ⊓ Y.val ≤ H_sub := by
      have hm := Submodule.map_mono (f := X.val.subtype)
        (hH₀_inf ▸ (inf_le_left : H₀ ⊓ I₀ ≤ H₀) : I₀ ≤ H₀)
      rwa [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left] at hm
    have hH_dim : Module.finrank F H_sub = d - 1 := by
      rw [(Submodule.equivMapOfInjective X.val.subtype X.val.injective_subtype H₀).symm.finrank_eq,
        hH₀_dim, hI₀_dim]; omega
    let H : PolarPanel ht d := ⟨H_sub, (X.isSingular ht).mono hH_le, hH_dim⟩
    let X' := gateGenerator ht hd H Y
    have hH_inf_Y : Y.val ⊓ H.val = X.val ⊓ Y.val := by
      rw [inf_comm]
      exact le_antisymm (inf_le_inf_right Y.val hH_le) (le_inf hinf_le_H inf_le_right)
    have hX'Y : Module.finrank F ↥(X'.val ⊓ Y.val) = Module.finrank F ↥(X.val ⊓ Y.val) + 1 := by
      rw [inf_comm, finrank_inf_gateGenerator ht hd H Y, hH_inf_Y]
    have hne : X' ≠ X := fun heq ↦ by rw [heq, inf_comm] at hX'Y; omega
    have hlt : Module.finrank F ↥(X.val ⊓ X'.val) < d := finrank_inf_lt_of_ne ht hne.symm
    have hle_inf : H.val ≤ X.val ⊓ X'.val :=
      le_inf hH_le ((mem_dualPolarPencil ht d).mp (gateGenerator_mem_pencil ht hd H Y))
    have hge := Submodule.finrank_mono hle_inf; rw [hH_dim] at hge
    obtain ⟨w, hw⟩ := exists_walk_dualPolarGraph_of_sub_eq k X' Y (by omega)
    exact ⟨.cons ((dualPolarGraph_adj ht d).mpr (by omega)) w, by simp [hw]⟩

/-- The dual polar graph `dualPolarGraph ht d` is connected for every rank `d : ℕ`. -/
theorem connected_dualPolarGraph (d : ℕ) : (dualPolarGraph ht d).Connected := by
  let _ : Nonempty (PolarGenerator ht d) := ⟨⟨stdGenerator F t d, isGenerator_stdGenerator ht d⟩⟩
  exact Connected.mk fun X Y ↦
    let ⟨w, _⟩ := exists_walk_dualPolarGraph_of_sub_eq ht _ X Y rfl; ⟨w⟩

/-- Extended shortest-path distance in `dualPolarGraph ht d`. -/
@[simp, grind =]
theorem edist_dualPolarGraph {d : ℕ} (X Y : PolarGenerator ht d) :
    (dualPolarGraph ht d).edist X Y = (d - Module.finrank F ↥(X.val ⊓ Y.val) : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (sub_finrank_inf_le_length_walk ht w))
  obtain ⟨w, hw⟩ := exists_walk_dualPolarGraph_of_sub_eq ht _ X Y rfl
  exact (edist_le w).trans_eq (by simp [hw])

/-- Shortest-path distance in `dualPolarGraph ht d`: `dist X Y = d - finrank (X ⊓ Y)`. -/
@[simp, grind =]
theorem dist_dualPolarGraph {d : ℕ} (X Y : PolarGenerator ht d) :
    (dualPolarGraph ht d).dist X Y = d - Module.finrank F ↥(X.val ⊓ Y.val) := by
  rw [SimpleGraph.dist, edist_dualPolarGraph, ENat.toNat_natCast]

/-- Extended diameter of `dualPolarGraph ht d` equals `d`. -/
@[simp, grind =]
theorem ediam_dualPolarGraph (d : ℕ) : (dualPolarGraph ht d).ediam = d := by
  refine le_antisymm (ediam_le_of_edist_le fun X Y ↦ ?_) ?_
  · rw [edist_dualPolarGraph]; exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · let X₀ : PolarGenerator ht d := ⟨stdGenerator F t d, isGenerator_stdGenerator ht d⟩
    let Y₀ : PolarGenerator ht d := ⟨oppStdGenerator F t d, isGenerator_oppStdGenerator ht d⟩
    have hed : (dualPolarGraph ht d).edist X₀ Y₀ = d := by
      rw [edist_dualPolarGraph]; dsimp only [X₀, Y₀]
      rw [stdGenerator_inf_oppStdGenerator_eq_bot, finrank_bot, Nat.sub_zero]
    exact hed ▸ edist_le_ediam

/-- Diameter of `dualPolarGraph ht d` equals `d`. -/
@[simp, grind =]
theorem diam_dualPolarGraph (d : ℕ) : (dualPolarGraph ht d).diam = d := by
  rw [diam, ediam_dualPolarGraph, ENat.toNat_natCast]
end MetricAndDiameter

/-! ### 3. Singular-Subspace Enumerations, Intersection Numbers, and Distance Regularity -/

section EnumerationsAndDistanceRegularity
/-- Residue generator count $N_{\mathrm{rk}}(t, q) = \prod_{j=0}^{\mathrm{rk}-1}(q^e q^j + 1)$. -/
@[expose] def dualPolarResidueCount (q qPowE rk : ℕ) : ℕ :=
  ∏ j ∈ Finset.range rk, (qPowE * q ^ j + 1)

/-- Definitional expansion of `SimpleGraph.dualPolarResidueCount`. -/
theorem dualPolarResidueCount_def (q qPowE rk : ℕ) :
    dualPolarResidueCount q qPowE rk = ∏ j ∈ Finset.range rk, (qPowE * q ^ j + 1) := rfl

/-- At rank `0`, `dualPolarResidueCount q qPowE 0 = 1`. -/
@[simp, grind =]
theorem dualPolarResidueCount_zero (q qPowE : ℕ) : dualPolarResidueCount q qPowE 0 = 1 := by
  simp [dualPolarResidueCount]

/-- Step identity for `dualPolarResidueCount`. -/
theorem dualPolarResidueCount_succ (q qPowE rk : ℕ) :
    dualPolarResidueCount q qPowE (rk + 1) =
      dualPolarResidueCount q qPowE rk * (qPowE * q ^ rk + 1) := by
  simp [dualPolarResidueCount, Finset.prod_range_succ]

/-- Distance-$i$ sphere size $k_i = (q^e)^i q^{\binom{i}{2}} \binom{d}{i}_q$ in
$\Delta(t, d, q)$. -/
@[expose] def dualPolarSphereCard (q qPowE d i : ℕ) : ℕ :=
  qPowE ^ i * q ^ i.choose 2 * qBinom q d i

/-- Definitional expansion of `SimpleGraph.dualPolarSphereCard`. -/
theorem dualPolarSphereCard_def (q qPowE d i : ℕ) :
    dualPolarSphereCard q qPowE d i = qPowE ^ i * q ^ i.choose 2 * qBinom q d i := rfl

/-- Sphere `0` has cardinality `1`. -/
@[simp, grind =]
theorem dualPolarSphereCard_zero (q qPowE d : ℕ) : dualPolarSphereCard q qPowE d 0 = 1 := by
  simp [dualPolarSphereCard, qBinom_zero_right]

/-- Antipodal sphere `d` has cardinality `(qPowE)^d * q^(d.choose 2)`. -/
@[simp, grind =]
theorem dualPolarSphereCard_self (q qPowE d : ℕ) :
    dualPolarSphereCard q qPowE d d = qPowE ^ d * q ^ d.choose 2 := by
  simp [dualPolarSphereCard, qBinom_self]

/-- Out-of-range spheres (`d < i`) have cardinality `0`. -/
@[simp, grind =]
theorem dualPolarSphereCard_eq_zero_of_lt (q qPowE : ℕ) {d i : ℕ} (h : d < i) :
    dualPolarSphereCard q qPowE d i = 0 := by
  simp [dualPolarSphereCard, qBinom_eq_zero_of_lt q h]

/-- Canonical intersection array of $\Delta(t, d, \mathbb{F}_q)$. -/
@[expose] def dualPolarIntersectionArray (q qPowE d : ℕ) : IntersectionArray d where
  b i := qPowE * q ^ i.val * qBinom q (d - i.val) 1
  c i := qBinom q (i.val + 1) 1

/-- Definitional expansion of `SimpleGraph.dualPolarIntersectionArray`. -/
theorem dualPolarIntersectionArray_def (q qPowE d : ℕ) :
    dualPolarIntersectionArray q qPowE d =
      ⟨fun i ↦ qPowE * q ^ i.val * qBinom q (d - i.val) 1, fun i ↦ qBinom q (i.val + 1) 1⟩ := rfl

/-- Forward parameter `b` of `dualPolarIntersectionArray`. -/
@[simp, grind =]
theorem dualPolarIntersectionArray_b (q qPowE d : ℕ) (i : Fin d) :
    (dualPolarIntersectionArray q qPowE d).b i = qPowE * q ^ i.val * qBinom q (d - i.val) 1 := rfl

/-- Backward parameter `c` of `dualPolarIntersectionArray`. -/
@[simp, grind =]
theorem dualPolarIntersectionArray_c (q qPowE d : ℕ) (i : Fin d) :
    (dualPolarIntersectionArray q qPowE d).c i = qBinom q (i.val + 1) 1 := rfl

section SingularLineCounts

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)

private lemma natCard_eq_mul_of_equiv_sigma {α β : Type*} {B : β → Type*} [Fintype β]
    [∀ b, Finite (B b)] (e : α ≃ Σ b : β, B b) {c : ℕ} (hfib : ∀ b, Nat.card (B b) = c) :
    Nat.card α = Fintype.card β * c := by
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma natCard_ne_zero (α : Type*) [Fintype α] [Zero α] :
    Nat.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  classical
  have h1 : Fintype.card {x : α // x = 0} = 1 :=
    @Fintype.card_unique _ ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩ _
  simpa only [Nat.card_eq_fintype_card, ne_eq, h1] using Fintype.card_subtype_compl (· = (0 : α))

private lemma natCard_classicalPolarCore :
    Nat.card (ClassicalPolarCore F t) = Fintype.card F ^ t.coreDim := by
  have h2 := Module.natCard_eq_pow_finrank (K := F) (V := ClassicalPolarCore F t)
  rwa [finrank_classicalPolarCore F t, Nat.card_eq_fintype_card (α := F)] at h2

private lemma polarEval_zero_left_single {m : ℕ} (ht_ne : t ≠ .symplectic) (u y : Fin m → F)
    (c : ClassicalPolarCore F t) (j : Fin m) (a : F) :
    polarEval ht m (u, y, c) (Pi.single j a, 0, 0) = polarInvolution ht (y j) * a := by
  rw [polarEval_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht_ne, dotProduct_zero,
    corePolarEval_zero_right ht ht_ne c, dotProduct_single, Function.comp_apply, mul_comm,
    zero_add, add_zero]

private lemma natCard_fiber_isSingularVec_eq_qPowE {m : ℕ} (u y : Fin m → F) (j : Fin m)
    (hyj : y j ≠ 0) :
    Nat.card {ac : F × ClassicalPolarCore F t //
      isSingularVec ht m (u + Pi.single j ac.1, y, ac.2)} = t.qPowE (Fintype.card F) := by
  classical
  have hsplit : ∀ (a : F) (c : ClassicalPolarCore F t), (u + Pi.single j a, y, c) =
      ((u, y, c) : ClassicalPolarAmbient F t m) + (Pi.single j a, 0, 0) := fun _ _ ↦
    Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)
  by_cases hsym : t = .symplectic
  · subst hsym
    have heq : {ac : F × ClassicalPolarCore F .symplectic //
        isSingularVec ht m (u + Pi.single j ac.1, y, ac.2)} ≃
        F × ClassicalPolarCore F .symplectic :=
      ⟨(·.val), fun p ↦ ⟨p, isSingularVec_symplectic ht m _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, natCard_classicalPolarCore]
    simp
  · by_cases hq : t.isQuadratic = true
    · have hinv := polarInvolution_of_isHermitian_eq_false ht (by cases t <;> simp at hq ⊢)
      let f : ClassicalPolarCore F t → F := fun c ↦ -(y j)⁻¹ * polarQuadForm F t m (u, y, c)
      have hiff : ∀ a c, isSingularVec ht m (u + Pi.single j a, y, c) ↔ a = f c := fun a c ↦ by
        have hq0 : polarQuadForm F t m (Pi.single j a, 0, 0) = 0 := by
          rw [polarQuadForm_apply, dotProduct_zero, zero_add]; exact map_zero _
        rw [isSingularVec_of_isQuadratic ht hq, hsplit,
          QuadraticMap.map_add (polarQuadForm F t m), polar_polarQuadForm_eq_polarEval ht hq,
          hq0, add_zero, polarEval_zero_left_single ht hsym u y c j a, hinv, RingHom.id_apply]
        exact ⟨fun h0 ↦ by dsimp [f]; field_simp [hyj]; linear_combination h0,
          fun ha ↦ by subst ha; dsimp [f]; field_simp [hyj]; ring⟩
      have heq : {ac : F × ClassicalPolarCore F t //
          isSingularVec ht m (u + Pi.single j ac.1, y, ac.2)} ≃ ClassicalPolarCore F t :=
        ⟨(·.val.2), fun c ↦ ⟨(f c, c), (hiff (f c) c).mpr rfl⟩,
          fun ⟨⟨a, c⟩, hp⟩ ↦ Subtype.ext (Prod.ext ((hiff a c).mp hp).symm rfl), fun _ ↦ rfl⟩
      rw [Nat.card_congr heq, natCard_classicalPolarCore]; cases t <;> simp at hq ⊢
    · have hh : t.isHermitian = true := by cases t <;> simp at hsym hq ⊢
      let σ := polarInvolution ht; have hσ := isQuadraticInvolution_polarInvolution ht hh
      let L := σ.eqLocusField (RingHom.id F)
      have hL_card : Nat.card L = Nat.sqrt (Fintype.card F) := by
        rw [show Fintype.card F = Nat.card L ^ 2 from
          Nat.card_eq_fintype_card.symm.trans hσ.natCard_eq_natCard_eqLocusField_sq, Nat.sqrt_eq']
      have hsy_ne : σ (y j) ≠ 0 := by simpa [map_eq_zero_iff σ σ.injective] using hyj
      let tgt : ClassicalPolarCore F t → L := fun c ↦ ⟨-polarEval ht m (u, y, c) (u, y, c), by
        rw [RingHom.mem_eqLocusField, RingHom.id_apply, map_neg, map_polarEval,
          ite_eq_right_iff.mpr fun h ↦ absurd h hsym]⟩
      have hiff : ∀ a c, isSingularVec ht m (u + Pi.single j a, y, c) ↔
          σ.relTrace hσ.involutive (σ (y j) * a) = tgt c := fun a c ↦ by
        rw [isSingularVec_of_isHermitian ht hh, hsplit, polarEval_add_left, polarEval_add_right,
          polarEval_add_right]
        have hself : polarEval ht m (Pi.single j a, 0, 0) (Pi.single j a, 0, 0) = 0 :=
          ((isSingularSubspace_iff ht m).mp (isSingularSubspace_stdGenerator ht m) _
            ((mem_stdGenerator_iff).mpr ⟨rfl, rfl⟩)).2 _ ((mem_stdGenerator_iff).mpr ⟨rfl, rfl⟩)
        have hswap : polarEval ht m (Pi.single j a, 0, 0) (u, y, c) = σ (σ (y j) * a) := by
          have hmp := map_polarEval ht m (u, y, c) (Pi.single j a, 0, 0)
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hsym,
            polarEval_zero_left_single ht hsym u y c j a, eq_comm] at hmp
        rw [hself, add_zero, polarEval_zero_left_single ht hsym u y c j a, hswap,
          Subtype.ext_iff, RingHom.coe_relTrace_apply]
        exact ⟨fun h0 ↦ eq_neg_of_add_eq_zero_left (by linear_combination h0),
          fun h1 ↦ by linear_combination h1⟩
      have heq : {ac : F × ClassicalPolarCore F t //
          isSingularVec ht m (u + Pi.single j ac.1, y, ac.2)} ≃
          Σ c : ClassicalPolarCore F t, {z : F // σ.relTrace hσ.involutive z = tgt c} :=
        ⟨fun ⟨⟨a, c⟩, hp⟩ ↦ ⟨c, ⟨σ (y j) * a, (hiff a c).mp hp⟩⟩,
          fun ⟨c, ⟨z, hz⟩⟩ ↦ ⟨((σ (y j))⁻¹ * z, c), (hiff _ c).mpr <| by
            rwa [← mul_assoc, mul_inv_cancel₀ hsy_ne, one_mul]⟩,
          fun ⟨⟨a, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext
            (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hsy_ne, one_mul]) rfl,
          fun ⟨c, ⟨z, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq <| Subtype.ext <|
            by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hsy_ne, one_mul])⟩
      rw [natCard_eq_mul_of_equiv_sigma heq fun c ↦
          (hσ.natCard_relTrace_fiber (tgt c)).trans hL_card,
        ← Nat.card_eq_fintype_card, natCard_classicalPolarCore]; cases t <;> simp at hh ⊢

private lemma natCard_snd_fst_eq_ne_zero {m : ℕ} (y : Fin m → F) (hy : y ≠ 0) :
    Nat.card {xc : (Fin m → F) × ClassicalPolarCore F t // isSingularVec ht m (xc.1, y, xc.2)} =
      Fintype.card F ^ (m - 1) * t.qPowE (Fintype.card F) := by
  obtain ⟨j, hyj⟩ : ∃ j : Fin m, y j ≠ 0 := by by_contra! hall; exact hy (funext hall)
  let mkX : ({i : Fin m // i ≠ j} → F) → F → Fin m → F := fun x₀ a ↦
    (fun i ↦ if h : i = j then 0 else x₀ ⟨i, h⟩) + Pi.single j a
  have hrest : ∀ x₀ a, (fun i : {i : Fin m // i ≠ j} ↦ mkX x₀ a i.val) = x₀ :=
    fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ by simp [mkX, hi]
  have heta : ∀ x : Fin m → F, mkX (fun i ↦ x i.val) (x j) = x :=
    fun _ ↦ funext fun i ↦ by by_cases h : i = j <;> simp [mkX, h]
  have heq : {xc : (Fin m → F) × ClassicalPolarCore F t // isSingularVec ht m (xc.1, y, xc.2)} ≃
      Σ x₀ : ({i : Fin m // i ≠ j} → F),
        {ac : F × ClassicalPolarCore F t // isSingularVec ht m (mkX x₀ ac.1, y, ac.2)} :=
    ⟨fun ⟨⟨x, c⟩, hx⟩ ↦ ⟨fun i ↦ x i.val, ⟨(x j, c), by rwa [heta]⟩⟩,
      fun ⟨x₀, ⟨⟨a, c⟩, hx⟩⟩ ↦ ⟨(mkX x₀ a, c), hx⟩,
      fun ⟨⟨x, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (heta x) rfl),
      fun ⟨x₀, ⟨⟨a, c⟩, _⟩⟩ ↦ Sigma.ext (hrest x₀ a) ((Subtype.heq_iff_coe_eq fun _ ↦ by
        dsimp only; rw [hrest x₀ a]).mpr (Prod.ext (by dsimp [mkX]; simp) rfl))⟩
  have h1 : Fintype.card {x : Fin m // x = j} = 1 :=
    @Fintype.card_unique _ ⟨⟨⟨j, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩ _
  rw [natCard_eq_mul_of_equiv_sigma heq fun _ ↦ natCard_fiber_isSingularVec_eq_qPowE ht _ y j hyj,
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, h1]

private lemma isSingularSubspace_span_singleton {m : ℕ} {v : ClassicalPolarAmbient F t m}
    (hvs : isSingularVec ht m v) : IsSingularSubspace ht m (F ∙ v) :=
  (isSingularSubspace_iff ht m).mpr fun _ hu ↦ by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    refine ⟨isSingularVec_smul ht c hvs, fun _ hw ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨d, rfl⟩
    rw [polarEval_smul_left, polarEval_smul_right, isSingularVec_imp_polarEval_self ht hvs,
      mul_zero, mul_zero]

private lemma card_nonzero_fin_fun (m : ℕ) :
    Nat.card {x : Fin m → F // x ≠ 0} = Fintype.card F ^ m - 1 := by
  rw [natCard_ne_zero (Fin m → F), Fintype.card_fun, Fintype.card_fin]

private lemma natCard_nonzero_isSingularVec {m : ℕ} :
    Nat.card {v : ClassicalPolarAmbient F t m // isSingularVec ht m v ∧ v ≠ 0} =
      (Fintype.card F ^ m - 1) * (t.qPowE (Fintype.card F) * Fintype.card F ^ (m - 1) + 1) := by
  classical
  let S₀ := {v : ClassicalPolarAmbient F t m // isSingularVec ht m v ∧ v ≠ 0 ∧ v.2.1 = 0}
  let S₁ := {v : ClassicalPolarAmbient F t m // isSingularVec ht m v ∧ v ≠ 0 ∧ v.2.1 ≠ 0}
  have hp : {v : ClassicalPolarAmbient F t m // isSingularVec ht m v ∧ v ≠ 0} ≃ S₀ ⊕ S₁ :=
    ⟨fun ⟨v, hv, hn⟩ ↦ if hy : v.2.1 = 0 then .inl ⟨v, hv, hn, hy⟩ else .inr ⟨v, hv, hn, hy⟩,
      Sum.elim (fun v ↦ ⟨v.val, v.property.1, v.property.2.1⟩)
          (fun v ↦ ⟨v.val, v.property.1, v.property.2.1⟩),
      fun ⟨_, _, _⟩ ↦ by dsimp only; split_ifs <;> rfl,
      fun s ↦ by rcases s with ⟨_, _, _, hy⟩ | ⟨_, _, _, hy⟩ <;> simp [hy]⟩
  have h0 : S₀ ≃ {x : Fin m → F // x ≠ 0} :=
    ⟨fun ⟨v, hv, hne, hy⟩ ↦ ⟨v.1, fun hx ↦ hne <|
        Prod.ext hx (Prod.ext hy (core_eq_zero_of_snd_fst_eq_zero ht hy hv))⟩,
      fun ⟨x, hx⟩ ↦ ⟨(x, 0, 0), ((isSingularSubspace_iff ht m).mp
        (isSingularSubspace_stdGenerator ht m) _ ((mem_stdGenerator_iff).mpr ⟨rfl, rfl⟩)).1,
        fun h0 ↦ hx (congrArg Prod.fst h0), rfl⟩,
      fun ⟨v, hv, _, hy⟩ ↦ Subtype.ext <| Prod.ext rfl (Prod.ext hy.symm
        (core_eq_zero_of_snd_fst_eq_zero ht hy hv).symm), fun _ ↦ rfl⟩
  have h1 : S₁ ≃ Σ y : {y : Fin m → F // y ≠ 0},
      {xc : (Fin m → F) × ClassicalPolarCore F t // isSingularVec ht m (xc.1, y.val, xc.2)} :=
    ⟨fun ⟨v, hv, _, hy⟩ ↦ ⟨⟨v.2.1, hy⟩, ⟨(v.1, v.2.2), hv⟩⟩,
      fun ⟨⟨y, hy⟩, ⟨⟨x, c⟩, hx⟩⟩ ↦ ⟨(x, y, c), hx, fun h0 ↦ hy (congrArg (·.2.1) h0), hy⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc0 : Nat.card S₀ = Fintype.card F ^ m - 1 :=
    (Nat.card_congr h0).trans (card_nonzero_fin_fun m)
  have hc1 : Nat.card S₁ =
      (Fintype.card F ^ m - 1) * (Fintype.card F ^ (m - 1) * t.qPowE (Fintype.card F)) := by
    rw [natCard_eq_mul_of_equiv_sigma h1 fun y ↦ natCard_snd_fst_eq_ne_zero ht y.val y.property,
      ← Nat.card_eq_fintype_card, card_nonzero_fin_fun]
  rw [Nat.card_congr hp, Nat.card_sum, hc0, hc1]; ring

private lemma natCard_singular_line {m : ℕ} :
    Nat.card {L : Submodule F (ClassicalPolarAmbient F t m) //
      IsSingularSubspace ht m L ∧ Module.finrank F L = 1} =
      qBinom (Fintype.card F) m 1 *
        (t.qPowE (Fintype.card F) * Fintype.card F ^ (m - 1) + 1) := by
  classical
  let Lines := {L : Submodule F (ClassicalPolarAmbient F t m) //
    IsSingularSubspace ht m L ∧ Module.finrank F L = 1}
  have heq : (Σ L : Lines, {v : ClassicalPolarAmbient F t m // v ∈ L.val ∧ v ≠ 0}) ≃
      {v : ClassicalPolarAmbient F t m // isSingularVec ht m v ∧ v ≠ 0} :=
    ⟨fun ⟨L, ⟨v, hvL, hv0⟩⟩ ↦ ⟨v, ((isSingularSubspace_iff ht m).mp L.property.1 v hvL).1, hv0⟩,
      fun ⟨v, hvs, hv0⟩ ↦ ⟨⟨F ∙ v, isSingularSubspace_span_singleton ht hvs,
        finrank_span_singleton hv0⟩, ⟨v, Submodule.mem_span_singleton_self v, hv0⟩⟩,
      fun ⟨⟨L, _, hLd⟩, ⟨v, hvL, hv0⟩⟩ ↦ by
        have hsp : F ∙ v = L := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
          ((finrank_span_singleton hv0).trans hLd.symm)
        exact Sigma.ext (Subtype.ext hsp) (by subst hsp; rfl), fun _ ↦ rfl⟩
  have hfib : ∀ L : Lines,
      Nat.card {v : ClassicalPolarAmbient F t m // v ∈ L.val ∧ v ≠ 0} = Fintype.card F - 1 :=
    fun L ↦ by
      have heqL : {v : ClassicalPolarAmbient F t m // v ∈ L.val ∧ v ≠ 0} ≃ {x : L.val // x ≠ 0} :=
        ⟨fun v ↦ ⟨⟨v.val, v.property.1⟩, fun h ↦ v.property.2 (congrArg Subtype.val h)⟩,
          fun x ↦ ⟨x.val.val, x.val.property, fun h ↦ x.property
              (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heqL, natCard_ne_zero L.val, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := L.val), L.property.2, pow_one,
        Nat.card_eq_fintype_card]
  have hc := natCard_eq_mul_of_equiv_sigma heq.symm hfib
  rw [natCard_nonzero_isSingularVec ht, ← Nat.card_eq_fintype_card (α := Lines),
    ← qBinom_one_right_mul_sub_one (Fintype.card F) m] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Fintype.one_lt_card) (by rw [← hc]; ring)

end SingularLineCounts

section PrefixReductionAndCounts

private lemma dotProduct_sub_eq_of_vanish {F : Type*} [Field F] {d r : ℕ} (hr : r ≤ d)
    (x y : Fin d → F) (hy : ∀ i : Fin d, i.val < r → y i = 0) :
    dotProduct x y = dotProduct (fun k : Fin (d - r) ↦ x ⟨r + k.val, by omega⟩)
      (fun k : Fin (d - r) ↦ y ⟨r + k.val, by omega⟩) := by
  let emb : Fin (d - r) ↪ Fin d :=
    ⟨fun k ↦ ⟨r + k.val, by omega⟩, fun _ _ h ↦ by simp only [Fin.ext_iff] at h ⊢; omega⟩
  have hsum : ∑ i ∈ Finset.univ.map emb, x i * y i = ∑ i : Fin d, x i * y i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      have hilt : i.val < r := by
        by_contra! hge
        exact hi (Finset.mem_map.mpr ⟨⟨i.val - r, by omega⟩, Finset.mem_univ _,
          Fin.ext (by change r + (i.val - r) = i.val; omega)⟩)
      rw [hy i hilt, mul_zero]
  rw [dotProduct, ← hsum, Finset.sum_map]; rfl

private def stdPrefixProj (F : Type*) [Field F] (t : ClassicalPolarType) (d r : ℕ) :
    ClassicalPolarAmbient F t d →ₗ[F] ClassicalPolarAmbient F t (d - r) where
  toFun v := (fun k ↦ v.1 ⟨r + k.val, by omega⟩, fun k ↦ v.2.1 ⟨r + k.val, by omega⟩, v.2.2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma stdPrefixProj_apply {F : Type*} [Field F] {t : ClassicalPolarType} {d r : ℕ}
    (v : ClassicalPolarAmbient F t d) :
    stdPrefixProj F t d r v = (fun k : Fin (d - r) ↦ v.1 ⟨r + k.val, by omega⟩,
      fun k : Fin (d - r) ↦ v.2.1 ⟨r + k.val, by omega⟩, v.2.2) := rfl

private def stdPrefixLift (F : Type*) [Field F] (t : ClassicalPolarType) (d r : ℕ) :
    ClassicalPolarAmbient F t (d - r) →ₗ[F] ClassicalPolarAmbient F t d where
  toFun w := (fun i ↦ if h : r ≤ i.val then w.1 ⟨i.val - r, by omega⟩ else 0,
    fun i ↦ if h : r ≤ i.val then w.2.1 ⟨i.val - r, by omega⟩ else 0, w.2.2)
  map_add' _ _ := Prod.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp)
    (Prod.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp) rfl)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp)
    (Prod.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp) rfl)

private lemma stdPrefixProj_stdPrefixLift {F : Type*} [Field F] {t : ClassicalPolarType} {d r : ℕ}
    (w : ClassicalPolarAmbient F t (d - r)) :
    stdPrefixProj F t d r (stdPrefixLift F t d r w) = w :=
  Prod.ext (funext fun _ ↦ by simp [stdPrefixProj, stdPrefixLift])
    (Prod.ext (funext fun _ ↦ by simp [stdPrefixProj, stdPrefixLift]) rfl)

private lemma stdPrefixProj_of_mem_stdSingularPrefix {F : Type*} [Field F]
    {t : ClassicalPolarType} {d r : ℕ} {s : ClassicalPolarAmbient F t d}
    (hs : s ∈ stdSingularPrefix F t d r) : stdPrefixProj F t d r s = 0 := by
  rw [mem_stdSingularPrefix_iff] at hs
  exact Prod.ext (funext fun k ↦ hs.1 ⟨r + k.val, by omega⟩ (by simp))
    (Prod.ext (funext fun k ↦ by simp [stdPrefixProj, hs.2.1]) hs.2.2)

private lemma finrank_sup_stdPrefixLift {F : Type*} [Field F] {t : ClassicalPolarType}
    {d r : ℕ} (hr : r ≤ d) (W' : Submodule F (ClassicalPolarAmbient F t (d - r))) :
    Module.finrank F ↥(stdSingularPrefix F t d r ⊔ W'.map (stdPrefixLift F t d r)) =
      r + Module.finrank F W' := by
  have hinj : Function.Injective (stdPrefixLift F t d r) := fun _ _ h ↦ by
    simpa only [stdPrefixProj_stdPrefixLift] using congrArg (stdPrefixProj F t d r) h
  have hdisj : stdSingularPrefix F t d r ⊓ W'.map (stdPrefixLift F t d r) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro v ⟨hv1, _, _, rfl⟩
    have h0 := stdPrefixProj_of_mem_stdSingularPrefix hv1
    rw [stdPrefixProj_stdPrefixLift] at h0; rw [h0, map_zero]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (stdSingularPrefix F t d r) (W'.map (stdPrefixLift F t d r))
  rwa [hdisj, finrank_bot, add_zero, finrank_stdSingularPrefix (F := F) t hr,
    (Submodule.equivMapOfInjective (stdPrefixLift F t d r) hinj W').symm.finrank_eq] at hmod

private lemma map_sup_stdPrefixProj_lift {F : Type*} [Field F] {t : ClassicalPolarType}
    {d r : ℕ} (W' : Submodule F (ClassicalPolarAmbient F t (d - r))) :
    (stdSingularPrefix F t d r ⊔ W'.map (stdPrefixLift F t d r)).map (stdPrefixProj F t d r) =
      W' :=
  le_antisymm
    (by rintro _ ⟨v, hv, rfl⟩; rcases Submodule.mem_sup.mp hv with ⟨s, hs, _, ⟨w, hw, rfl⟩, rfl⟩
        rwa [map_add, stdPrefixProj_of_mem_stdSingularPrefix hs,
          stdPrefixProj_stdPrefixLift, zero_add])
    (fun w hw ↦ ⟨stdPrefixLift F t d r w, Submodule.mem_sup_right (Submodule.mem_map_of_mem hw),
      stdPrefixProj_stdPrefixLift w⟩)

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)

private lemma mem_perp_stdSingularPrefix_iff {d r : ℕ} {v : ClassicalPolarAmbient F t d} :
    v ∈ perpSubmodule ht d (stdSingularPrefix F t d r) ↔ ∀ i : Fin d, i.val < r → v.2.1 i = 0 := by
  have hcomp0 : polarInvolution ht ∘ (0 : Fin d → F) = 0 := funext fun _ ↦ map_zero _
  rw [mem_perpSubmodule_iff]; refine ⟨fun hv i hi ↦ ?_, fun hv s hs ↦ ?_⟩
  · have h0 := hv (Pi.single i 1, 0, 0) ((mem_stdSingularPrefix_iff).mpr
      ⟨fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by rw [h] at hj; omega) _, rfl, rfl⟩)
    rw [polarEval_def] at h0; split_ifs at h0 with hsym
    · simpa [single_dotProduct] using h0
    · have hcomp : polarInvolution ht ∘ (Pi.single i (1 : F) : Fin d → F) = Pi.single i 1 :=
        funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      simpa [hcomp, hcomp0, single_dotProduct, corePolarEval_zero_left ht hsym v.2.2] using h0
  · rw [mem_stdSingularPrefix_iff] at hs
    have hdot1 : ∀ x : Fin d → F, (∀ i : Fin d, r ≤ i.val → x i = 0) → dotProduct x v.2.1 = 0 :=
      fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i.val < r <;> [rw [hv i hi, mul_zero]; rw [hx i (not_lt.mp hi), zero_mul]]
    rw [polarEval_def]; split_ifs with hsym
    · rw [hdot1 s.1 hs.1, hs.2.1, zero_dotProduct, sub_zero]
    · rw [hdot1 _ (fun i hi ↦ by simp [hs.1 i hi]), hs.2.1, hcomp0, zero_dotProduct, add_zero,
        hs.2.2, corePolarEval_zero_left ht hsym v.2.2, add_zero]

private lemma polarEval_stdPrefixProj {d r : ℕ} (hr : r ≤ d) {u v : ClassicalPolarAmbient F t d}
    (hu : u ∈ perpSubmodule ht d (stdSingularPrefix F t d r))
    (hv : v ∈ perpSubmodule ht d (stdSingularPrefix F t d r)) :
    polarEval ht (d - r) (stdPrefixProj F t d r u) (stdPrefixProj F t d r v) =
      polarEval ht d u v := by
  rw [mem_perp_stdSingularPrefix_iff] at hu hv
  rw [polarEval_def, polarEval_def, stdPrefixProj_apply, stdPrefixProj_apply]; split_ifs
  · rw [dotProduct_sub_eq_of_vanish hr u.1 v.2.1 hv, dotProduct_comm u.2.1 v.1,
      dotProduct_sub_eq_of_vanish hr v.1 u.2.1 hu,
      dotProduct_comm (fun k : Fin (d - r) ↦ v.1 ⟨r + k.val, by omega⟩)]
  · rw [dotProduct_sub_eq_of_vanish hr (polarInvolution ht ∘ u.1) v.2.1 hv,
      dotProduct_comm (polarInvolution ht ∘ u.2.1) v.1,
      dotProduct_sub_eq_of_vanish hr v.1 (polarInvolution ht ∘ u.2.1)
        (fun i hi ↦ by simp [hu i hi]),
      dotProduct_comm (fun k : Fin (d - r) ↦ v.1 ⟨r + k.val, by omega⟩)]; rfl

private lemma isSingularVec_stdPrefixProj_iff {d r : ℕ} (hr : r ≤ d)
    {u : ClassicalPolarAmbient F t d} (hu : u ∈ perpSubmodule ht d (stdSingularPrefix F t d r)) :
    isSingularVec ht (d - r) (stdPrefixProj F t d r u) ↔ isSingularVec ht d u := by
  by_cases hq : t.isQuadratic = true
  · rw [isSingularVec_of_isQuadratic ht hq, isSingularVec_of_isQuadratic ht hq,
      polarQuadForm_apply, polarQuadForm_apply, stdPrefixProj_apply,
      dotProduct_sub_eq_of_vanish hr u.1 u.2.1 ((mem_perp_stdSingularPrefix_iff ht).mp hu)]
  · by_cases hh : t.isHermitian = true
    · rw [isSingularVec_of_isHermitian ht hh, isSingularVec_of_isHermitian ht hh,
        polarEval_stdPrefixProj ht hr hu hu]
    · simp [isSingularVec_def, hq, hh]

private lemma sup_map_stdPrefixProj_lift {d r : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F t d)} (hRW : stdSingularPrefix F t d r ≤ W)
    (hWp : W ≤ perpSubmodule ht d (stdSingularPrefix F t d r)) :
    stdSingularPrefix F t d r ⊔ (W.map (stdPrefixProj F t d r)).map (stdPrefixLift F t d r) =
      W := by
  have hd : ∀ v ∈ W, v - stdPrefixLift F t d r (stdPrefixProj F t d r v) ∈
      stdSingularPrefix F t d r :=
    fun v hv ↦ (mem_stdSingularPrefix_iff).mpr
      ⟨fun i hi ↦ by simp [stdPrefixLift, stdPrefixProj, hi], funext fun i ↦ by
        by_cases hi : r ≤ i.val
        · simp [stdPrefixLift, stdPrefixProj, hi]
        · simp [stdPrefixLift, hi, (mem_perp_stdSingularPrefix_iff ht).mp (hWp hv) i
            (not_le.mp hi)], sub_self _⟩
  refine le_antisymm (sup_le hRW ?_) fun v hv ↦ ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hs := Submodule.sub_mem W hv (hRW (hd v hv)); rwa [sub_sub_cancel] at hs
  rw [show v = (v - stdPrefixLift F t d r (stdPrefixProj F t d r v)) +
      stdPrefixLift F t d r (stdPrefixProj F t d r v) by abel]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hd v hv))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)))

private lemma isSingularSubspace_map_stdPrefixProj {d r : ℕ} (hr : r ≤ d)
    {W : Submodule F (ClassicalPolarAmbient F t d)} (hRW : stdSingularPrefix F t d r ≤ W)
    (hW : IsSingularSubspace ht d W) :
    IsSingularSubspace ht (d - r) (W.map (stdPrefixProj F t d r)) := by
  have hWp := le_perpSubmodule_of_le ht hW hRW; rw [isSingularSubspace_iff]
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(isSingularVec_stdPrefixProj_iff ht hr (hWp hu)).mpr
    ((isSingularSubspace_iff ht d).mp hW u hu).1, fun _ ⟨v, hv, hrv⟩ ↦ ?_⟩
  rw [← hrv, polarEval_stdPrefixProj ht hr (hWp hu) (hWp hv)]
  exact ((isSingularSubspace_iff ht d).mp hW u hu).2 v hv

private lemma isSingularSubspace_sup_stdPrefixLift {d r : ℕ} (hr : r ≤ d)
    {W' : Submodule F (ClassicalPolarAmbient F t (d - r))}
    (hW' : IsSingularSubspace ht (d - r) W') :
    IsSingularSubspace ht d (stdSingularPrefix F t d r ⊔ W'.map (stdPrefixLift F t d r)) := by
  have hmem : ∀ w, stdPrefixLift F t d r w ∈ perpSubmodule ht d (stdSingularPrefix F t d r) :=
    fun w ↦ (mem_perp_stdSingularPrefix_iff ht).mpr fun i hi ↦ by
      simp [stdPrefixLift, not_le_of_gt hi]
  refine isSingularSubspace_sup_of_le_perp ht
    ((isSingularSubspace_stdGenerator ht d).mono (stdSingularPrefix_le_stdGenerator F t d r))
    ((isSingularSubspace_iff ht d).mpr ?_) (by rintro _ ⟨w, _, rfl⟩; exact hmem w)
  rintro _ ⟨u, hu, rfl⟩; have hup := hmem u
  refine ⟨(isSingularVec_stdPrefixProj_iff ht hr hup).mp (by
    rw [stdPrefixProj_stdPrefixLift]; exact ((isSingularSubspace_iff ht _).mp hW' u hu).1),
    fun _ ⟨v, hv, hrv⟩ ↦ ?_⟩
  rw [← hrv, ← polarEval_stdPrefixProj ht hr hup (hmem v),
    stdPrefixProj_stdPrefixLift, stdPrefixProj_stdPrefixLift]
  exact ((isSingularSubspace_iff ht _).mp hW' u hu).2 v hv

private def stdPrefixGeneratorEquiv {d r : ℕ} (hr : r ≤ d) :
    {W : PolarGenerator ht d // stdSingularPrefix F t d r ≤ W.val} ≃ PolarGenerator ht (d - r) where
  toFun W := ⟨W.val.val.map (stdPrefixProj F t d r), (isGenerator_iff ht _).mpr
    ⟨isSingularSubspace_map_stdPrefixProj ht hr W.property (W.val.isSingular ht), by
      have hdim : r + Module.finrank F ↥(W.val.val.map (stdPrefixProj F t d r)) = d := by
        rw [← finrank_sup_stdPrefixLift hr, sup_map_stdPrefixProj_lift ht W.property
          (le_perpSubmodule_of_le ht (W.val.isSingular ht) W.property), W.val.finrank_eq ht]
      omega⟩⟩
  invFun W' := ⟨⟨stdSingularPrefix F t d r ⊔ W'.val.map (stdPrefixLift F t d r),
    (isGenerator_iff ht _).mpr ⟨isSingularSubspace_sup_stdPrefixLift ht hr (W'.isSingular ht),
      by rw [finrank_sup_stdPrefixLift hr, W'.finrank_eq ht]; omega⟩⟩, le_sup_left⟩
  left_inv W := Subtype.ext <| Subtype.ext (sup_map_stdPrefixProj_lift ht W.property
    (le_perpSubmodule_of_le ht (W.val.isSingular ht) W.property))
  right_inv W' := Subtype.ext (map_sup_stdPrefixProj_lift W'.val)

private lemma equiv_generators_containing_singular {d : ℕ}
    {R : Submodule F (ClassicalPolarAmbient F t d)} (hR : IsSingularSubspace ht d R) :
    Nonempty ({W : PolarGenerator ht d // R ≤ W.val} ≃
      PolarGenerator ht (d - Module.finrank F R)) := by
  obtain ⟨Φ, hΦ, hmap⟩ := exists_isPolarIsometry_map_eq_stdSingularPrefix ht hR
  let φ := dualPolarGraphIsoOfPolarIsometry ht hΦ
  have h1 : {W : PolarGenerator ht d // R ≤ W.val} ≃
      {W : PolarGenerator ht d // stdSingularPrefix F t d (Module.finrank F R) ≤ W.val} :=
    ⟨fun ⟨W, hRW⟩ ↦ ⟨φ W, hmap ▸ Submodule.map_mono hRW⟩,
      fun ⟨W, hSW⟩ ↦ ⟨φ.symm W, by
        have hWW : (W.val.map Φ.symm.toLinearMap).map Φ.toLinearMap = W.val := by ext x; simp
        rwa [dualPolarGraphIsoOfPolarIsometry_symm_apply_val,
          ← Submodule.map_le_map_iff_of_injective Φ.injective, hmap, hWW]⟩,
      fun ⟨W, _⟩ ↦ Subtype.ext (φ.symm_apply_apply W),
      fun ⟨W, _⟩ ↦ Subtype.ext (φ.apply_symm_apply W)⟩
  exact ⟨h1.trans (stdPrefixGeneratorEquiv ht (finrank_le_of_isSingular hR))⟩

/-- Total number of generators of `(F, t, d)` equals `dualPolarResidueCount q (t.qPowE q) d`. -/
theorem natCard_polarGenerator (d : ℕ) :
    Fintype.card (PolarGenerator ht d) =
      dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F)) d := by
  classical
  induction d with
  | zero =>
    have hu : Unique (PolarGenerator ht 0) :=
      ⟨⟨⟨⊥, (isGenerator_iff ht 0).mpr ⟨isSingularSubspace_bot ht 0, finrank_bot _ _⟩⟩⟩,
        fun W ↦ Subtype.ext (Submodule.finrank_eq_zero.mp (W.finrank_eq ht))⟩
    rw [@Fintype.card_unique _ hu, dualPolarResidueCount_zero]
  | succ d ih =>
    let q := Fintype.card F
    let Lines := {L : Submodule F (ClassicalPolarAmbient F t (d + 1)) //
      IsSingularSubspace ht (d + 1) L ∧ Module.finrank F L = 1}
    let Pairs := {p : Lines × PolarGenerator ht (d + 1) // p.1.val ≤ p.2.val}
    have hL_card : Nat.card Lines = qBinom q (d + 1) 1 * (t.qPowE q * q ^ d + 1) := by
      simpa only [Nat.add_sub_cancel] using natCard_singular_line ht (m := d + 1)
    have hPR : Pairs ≃ Σ W : PolarGenerator ht (d + 1),
        {L : Submodule F (ClassicalPolarAmbient F t (d + 1)) //
          L ≤ W.val ∧ Module.finrank F L = 1} :=
      ⟨fun ⟨⟨L, W⟩, h⟩ ↦ ⟨W, ⟨L.val, h, L.property.2⟩⟩,
        fun ⟨W, ⟨L, h, hd⟩⟩ ↦ ⟨⟨⟨L, (W.isSingular ht).mono h, hd⟩, W⟩, h⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hPL : Pairs ≃ Σ L : Lines, {W : PolarGenerator ht (d + 1) // L.val ≤ W.val} :=
      ⟨fun ⟨⟨L, W⟩, h⟩ ↦ ⟨L, ⟨W, h⟩⟩, fun ⟨L, ⟨W, h⟩⟩ ↦ ⟨⟨L, W⟩, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hlhs : Nat.card Pairs = Fintype.card (PolarGenerator ht (d + 1)) * qBinom q (d + 1) 1 :=
      natCard_eq_mul_of_equiv_sigma hPR fun W ↦ by
        rw [Submodule.natCard_le_and_finrank_eq W.val 1, W.finrank_eq ht, Nat.card_eq_fintype_card]
    have hrhs : Nat.card Pairs =
        (qBinom q (d + 1) 1 * (t.qPowE q * q ^ d + 1)) * Fintype.card (PolarGenerator ht d) := by
      rw [natCard_eq_mul_of_equiv_sigma hPL fun L ↦ by
        obtain ⟨e⟩ := equiv_generators_containing_singular ht L.property.1
        rw [Nat.card_congr e, L.property.2, Nat.add_sub_cancel, Nat.card_eq_fintype_card],
        ← Nat.card_eq_fintype_card, hL_card]
    have hcancel : Fintype.card (PolarGenerator ht (d + 1)) =
        (t.qPowE q * q ^ d + 1) * Fintype.card (PolarGenerator ht d) :=
      Nat.eq_of_mul_eq_mul_right (Nat.qBinom_pos q (by omega) : 0 < qBinom q (d + 1) 1)
        (by rw [hlhs.symm.trans hrhs]; ring)
    rw [hcancel, ih, dualPolarResidueCount_succ, mul_comm]

/-- Generators containing a singular subspace `R` have cardinality `N_{d - finrank R}`. -/
theorem card_generators_containing_singular {d : ℕ}
    {R : Submodule F (ClassicalPolarAmbient F t d)} (hR : IsSingularSubspace ht d R)
    [DecidablePred fun W : PolarGenerator ht d ↦ R ≤ W.val] :
    (Finset.univ.filter fun W : PolarGenerator ht d ↦ R ≤ W.val).card =
      dualPolarResidueCount (Fintype.card F) (t.qPowE (Fintype.card F))
        (d - Module.finrank F R) := by
  obtain ⟨e⟩ := equiv_generators_containing_singular ht hR
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_eq_fintype_card, natCard_polarGenerator]

/-- Every panel pencil of `dualPolarGraph ht d` (`1 ≤ d`) has cardinality `t.qPowE q + 1`. -/
@[simp, grind =]
theorem card_dualPolarPencil {d : ℕ} (hd : 1 ≤ d) (H : PolarPanel ht d) :
    (dualPolarPencil ht d H).card = t.qPowE (Fintype.card F) + 1 := by
  classical
  rw [dualPolarPencil_def, card_generators_containing_singular ht (H.isSingular ht),
    H.finrank_eq ht, show d - (d - 1) = 1 by omega,
    dualPolarResidueCount_def, Finset.prod_range_one, pow_zero, mul_one]

/-- Double-counting identity `|Panels| * (q^e + 1) = |Generators| * qBinom q d 1` (`1 ≤ d`). -/
theorem card_polarPanel_mul_pencil {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (PolarPanel ht d) * (t.qPowE (Fintype.card F) + 1) =
      Fintype.card (PolarGenerator ht d) * qBinom (Fintype.card F) d 1 := by
  classical
  let Flags := {p : PolarPanel ht d × PolarGenerator ht d // p.1.val ≤ p.2.val}
  have hL : Flags ≃
      Σ H : PolarPanel ht d, {W : PolarGenerator ht d // W ∈ dualPolarPencil ht d H} :=
    ⟨fun ⟨⟨H, W⟩, h⟩ ↦ ⟨H, ⟨W, (mem_dualPolarPencil ht d).mpr h⟩⟩,
      fun ⟨H, ⟨W, h⟩⟩ ↦ ⟨⟨H, W⟩, (mem_dualPolarPencil ht d).mp h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hR : Flags ≃ Σ W : PolarGenerator ht d,
      {H : Submodule F (ClassicalPolarAmbient F t d) // H ≤ W.val ∧ Module.finrank F H = d - 1} :=
    ⟨fun ⟨⟨H, W⟩, h⟩ ↦ ⟨W, ⟨H.val, h, H.property.2⟩⟩,
      fun ⟨W, ⟨H, hle, hdim⟩⟩ ↦ ⟨⟨⟨H, (W.isSingular ht).mono hle, hdim⟩, W⟩, hle⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlhs : Nat.card Flags = Fintype.card (PolarPanel ht d) * (t.qPowE (Fintype.card F) + 1) :=
    natCard_eq_mul_of_equiv_sigma hL fun H ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_dualPolarPencil ht hd H]
  have hrhs : Nat.card Flags = Fintype.card (PolarGenerator ht d) * qBinom (Fintype.card F) d 1 :=
    natCard_eq_mul_of_equiv_sigma hR fun W ↦ by
      rw [Submodule.natCard_le_and_finrank_eq W.val (d - 1), W.finrank_eq ht,
        Nat.card_eq_fintype_card, ← qBinom_symm (Fintype.card F) hd]
  exact hlhs.symm.trans hrhs

end PrefixReductionAndCounts

section DistanceRegularityAndSpheres

variable {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)

private lemma finrank_inf_eq_sub_dist {d : ℕ} (U Y : PolarGenerator ht d) :
    Module.finrank F ↥(U.val ⊓ Y.val) = d - (dualPolarGraph ht d).dist U Y := by
  have hle := (Submodule.finrank_mono (inf_le_left : U.val ⊓ Y.val ≤ _)).trans_eq (U.finrank_eq ht)
  rw [dist_dualPolarGraph]; omega

private lemma neighborSphereCount_of_const_fibers {d : ℕ} (hd : 1 ≤ d)
    (U Y : PolarGenerator ht d) (j c₁ c₀ : ℕ) [Fintype {H : PolarPanel ht d // H.val ≤ Y.val}]
    [DecidablePred fun H : {H : PolarPanel ht d // H.val ≤ Y.val} ↦ U.val ⊓ Y.val ≤ H.val.val]
    (h1 : ∀ H : {H : PolarPanel ht d // H.val ≤ Y.val}, U.val ⊓ Y.val ≤ H.val.val →
      Nat.card {Z : PolarGenerator ht d //
        H.val.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = j} = c₁)
    (h0 : ∀ H : {H : PolarPanel ht d // H.val ≤ Y.val}, ¬ (U.val ⊓ Y.val ≤ H.val.val) →
      Nat.card {Z : PolarGenerator ht d //
        H.val.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = j} = c₀) :
    (dualPolarGraph ht d).neighborSphereCount U Y j =
      (Finset.univ.filter fun H : {H : PolarPanel ht d // H.val ≤ Y.val} ↦
        U.val ⊓ Y.val ≤ H.val.val).card * c₁ +
      (Finset.univ.filter fun H : {H : PolarPanel ht d // H.val ≤ Y.val} ↦
        ¬ (U.val ⊓ Y.val ≤ H.val.val)).card * c₀ := by
  classical
  let N := {Z : PolarGenerator ht d //
    (dualPolarGraph ht d).Adj Y Z ∧ (dualPolarGraph ht d).dist U Z = j}
  have hdim : ∀ {H : PolarPanel ht d} {Z : PolarGenerator ht d},
      H.val ≤ Y.val → H.val ≤ Z.val → Z ≠ Y → Module.finrank F ↥(Y.val ⊓ Z.val) + 1 = d :=
    fun {H _} hHY hHZ hZY ↦ by
      have h1 := Submodule.finrank_mono (le_inf hHY hHZ)
      have h2 := finrank_inf_lt_of_ne ht hZY.symm; rw [H.finrank_eq ht] at h1; omega
  have heq : N ≃ Σ H : {H : PolarPanel ht d // H.val ≤ Y.val},
      {Z : PolarGenerator ht d // H.val.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = j} :=
    ⟨fun ⟨Z, hadj, hdz⟩ ↦ ⟨⟨⟨Y.val ⊓ Z.val, (Y.isSingular ht).mono inf_le_left,
        by rw [dualPolarGraph_adj] at hadj; omega⟩, inf_le_left⟩,
        ⟨Z, inf_le_right, ((dualPolarGraph ht d).ne_of_adj hadj).symm, hdz⟩⟩,
      fun ⟨⟨_, hHY⟩, ⟨Z, hHZ, hZY, hdz⟩⟩ ↦
        ⟨Z, (dualPolarGraph_adj ht d).mpr (hdim hHY hHZ hZY), hdz⟩, fun _ ↦ rfl,
      fun ⟨⟨H, hHY⟩, ⟨Z, hHZ, hZY, _⟩⟩ ↦ by
        have hHeq : Y.val ⊓ Z.val = H.val := (Submodule.eq_of_le_of_finrank_eq (le_inf hHY hHZ)
          (by have := hdim hHY hHZ hZY; rw [H.finrank_eq ht]; omega)).symm
        exact Sigma.ext (Subtype.ext (Subtype.ext hHeq))
          ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hHeq]).mpr rfl)⟩
  have hN : {Z : PolarGenerator ht d //
      Z ∈ (dualPolarGraph ht d).neighborSphereFinset U Y j} ≃ N :=
    ⟨fun ⟨Z, hZ⟩ ↦ ⟨Z, ((connected_dualPolarGraph ht d).mem_neighborSphereFinset_iff).mp hZ⟩,
      fun ⟨Z, hZ⟩ ↦ ⟨Z, ((connected_dualPolarGraph ht d).mem_neighborSphereFinset_iff).mpr hZ⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [neighborSphereCount_eq_card_neighborSphereFinset, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card, Nat.card_congr (hN.trans heq), Nat.card_sigma,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun H : {H : PolarPanel ht d // H.val ≤ Y.val} ↦ U.val ⊓ Y.val ≤ H.val.val),
    Finset.sum_congr rfl fun H hH ↦ h1 H (Finset.mem_filter.mp hH).2,
    Finset.sum_congr rfl fun H hH ↦ h0 H (Finset.mem_filter.mp hH).2,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]

private lemma natCard_fiber_of_inf_le {d : ℕ} (hd : 1 ≤ d) {U Y : PolarGenerator ht d}
    {H : PolarPanel ht d} (hHY : H.val ≤ Y.val) (hUHY : U.val ⊓ Y.val ≤ H.val)
    {i : ℕ} (hdist : (dualPolarGraph ht d).dist U Y = i) :
    Nat.card {Z : PolarGenerator ht d //
        H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i - 1} = 1 ∧
      Nat.card {Z : PolarGenerator ht d //
        H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i + 1} = 0 := by
  classical
  have hi_pos : 1 ≤ i := by
    by_contra! hi0; have hUY0 : (dualPolarGraph ht d).dist U Y = 0 := by omega
    obtain rfl := (connected_dualPolarGraph ht d).dist_eq_zero_iff.mp hUY0
    have hle := Submodule.finrank_mono (inf_idem (a := U.val) ▸ hUHY)
    rw [U.finrank_eq ht, H.finrank_eq ht] at hle; omega
  have hUY_dim := finrank_inf_eq_sub_dist ht U Y; rw [hdist] at hUY_dim
  have hi_le : i ≤ d := by rw [← hdist, dist_dualPolarGraph]; exact Nat.sub_le _ _
  have hUH_eq : U.val ⊓ H.val = U.val ⊓ Y.val :=
    le_antisymm (inf_le_inf_left U.val hHY) (le_inf inf_le_left hUHY)
  let G₀ := gateGenerator ht hd H U
  have hG₀_dim : Module.finrank F ↥(U.val ⊓ G₀.val) = d - i + 1 := by
    rw [finrank_inf_gateGenerator ht hd H U, hUH_eq, hUY_dim]
  have hother : ∀ Z, H.val ≤ Z.val → Z ≠ G₀ → (dualPolarGraph ht d).dist U Z = i :=
      fun Z hHZ hZG ↦ by
    rw [dist_dualPolarGraph, inf_eq_of_mem_dualPolarPencil_ne_gate ht hd
      ((mem_dualPolarPencil ht d).mpr hHZ) hZG, hUH_eq, hUY_dim]; omega
  have hu : Unique {Z : PolarGenerator ht d //
      H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i - 1} :=
    ⟨⟨⟨G₀, (mem_dualPolarPencil ht d).mp (gateGenerator_mem_pencil ht hd H U),
        fun heq ↦ by rw [heq, hUY_dim] at hG₀_dim; omega,
        by rw [dist_dualPolarGraph, hG₀_dim]; omega⟩⟩,
      fun ⟨Z, hHZ, _, hZ⟩ ↦ Subtype.ext <| by by_contra hZG; have := hother Z hHZ hZG; omega⟩
  have hemp : IsEmpty {Z : PolarGenerator ht d //
      H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i + 1} :=
    ⟨fun ⟨Z, hHZ, _, hZ⟩ ↦ by
      by_cases hZG : Z = G₀
      · subst hZG; rw [dist_dualPolarGraph, hG₀_dim] at hZ; omega
      · have := hother Z hHZ hZG; omega⟩
  exact ⟨Nat.card_unique, Nat.card_of_isEmpty⟩

private lemma natCard_fiber_of_not_inf_le {d : ℕ} (hd : 1 ≤ d) {U Y : PolarGenerator ht d}
    {H : PolarPanel ht d} (hHY : H.val ≤ Y.val) (hnUHY : ¬ (U.val ⊓ Y.val ≤ H.val))
    {i : ℕ} (hdist : (dualPolarGraph ht d).dist U Y = i) :
    (1 ≤ i → Nat.card {Z : PolarGenerator ht d //
        H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i - 1} = 0) ∧
      Nat.card {Z : PolarGenerator ht d //
        H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i + 1} =
        t.qPowE (Fintype.card F) := by
  classical
  have hUY_dim := finrank_inf_eq_sub_dist ht U Y; rw [hdist] at hUY_dim
  have hY_gate : Y = gateGenerator ht hd H U := by_contra fun hne ↦ hnUHY <| by
    rw [inf_eq_of_mem_dualPolarPencil_ne_gate ht hd ((mem_dualPolarPencil ht d).mpr hHY) hne]
    exact inf_le_right
  have hgate := finrank_inf_gateGenerator ht hd H U; rw [← hY_gate, hUY_dim] at hgate
  have hother : ∀ Z, H.val ≤ Z.val → Z ≠ Y → (dualPolarGraph ht d).dist U Z = i + 1 :=
    fun Z hHZ hZY ↦ by
      rw [dist_dualPolarGraph, inf_eq_of_mem_dualPolarPencil_ne_gate ht hd
        ((mem_dualPolarPencil ht d).mpr hHZ) (hY_gate ▸ hZY)]; omega
  refine ⟨fun _ ↦ @Nat.card_of_isEmpty _
    ⟨fun ⟨Z, hHZ, hZY, _⟩ ↦ by have := hother Z hHZ hZY; omega⟩, ?_⟩
  have heq : {Z : PolarGenerator ht d //
      H.val ≤ Z.val ∧ Z ≠ Y ∧ (dualPolarGraph ht d).dist U Z = i + 1} ≃
      {Z : PolarGenerator ht d // Z ∈ (dualPolarPencil ht d H).erase Y} :=
    ⟨fun ⟨Z, hHZ, hZY, _⟩ ↦ ⟨Z, Finset.mem_erase.mpr ⟨hZY, (mem_dualPolarPencil ht d).mpr hHZ⟩⟩,
      fun ⟨Z, hZ⟩ ↦ let h := Finset.mem_erase.mp hZ
        ⟨Z, (mem_dualPolarPencil ht d).mp h.2, h.1,
          hother Z ((mem_dualPolarPencil ht d).mp h.2) h.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem ((mem_dualPolarPencil ht d).mpr hHY),
    card_dualPolarPencil ht hd H, Nat.add_sub_cancel]

private lemma natCard_panel_le_inf_eq {d : ℕ} (hd : 1 ≤ d) (U Y : PolarGenerator ht d)
    {i : ℕ} (hdist : (dualPolarGraph ht d).dist U Y = i) :
    Nat.card {H : {H : PolarPanel ht d // H.val ≤ Y.val} // U.val ⊓ Y.val ≤ H.val.val} =
      qBinom (Fintype.card F) i 1 := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain rfl := (connected_dualPolarGraph ht d).dist_eq_zero_iff.mp hdist
    have hemp : IsEmpty {H : {H : PolarPanel ht d // H.val ≤ U.val} // U.val ⊓ U.val ≤ H.val.val} :=
      ⟨fun ⟨⟨H, _⟩, hle⟩ ↦ by
        have := Submodule.finrank_mono (inf_idem (a := U.val) ▸ hle)
        rw [U.finrank_eq ht, H.finrank_eq ht] at this; omega⟩
    exact Nat.card_of_isEmpty.trans (qBinom_zero_left_succ _ 0).symm
  · have hUY_dim := finrank_inf_eq_sub_dist ht U Y; rw [hdist] at hUY_dim
    have hi_le : i ≤ d := by rw [← hdist, dist_dualPolarGraph]; exact Nat.sub_le _ _
    have heq : {H : {H : PolarPanel ht d // H.val ≤ Y.val} // U.val ⊓ Y.val ≤ H.val.val} ≃
        {H : Submodule F (ClassicalPolarAmbient F t d) // U.val ⊓ Y.val ≤ H ∧ H ≤ Y.val ∧
          Module.finrank F H = Module.finrank F ↥(U.val ⊓ Y.val) + (i - 1)} :=
      ⟨fun ⟨⟨H, hHY⟩, hUH⟩ ↦ ⟨H.val, hUH, hHY, by rw [H.finrank_eq ht]; omega⟩,
        fun ⟨H, hUH, hHY, hHdim⟩ ↦ ⟨⟨⟨H, (Y.isSingular ht).mono hHY, by omega⟩, hHY⟩, hUH⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq,
      Submodule.natCard_le_and_le_and_finrank_eq (inf_le_right : U.val ⊓ Y.val ≤ Y.val) (i - 1),
      Y.finrank_eq ht, hUY_dim, Nat.card_eq_fintype_card, show d - (d - i) = i by omega,
      ← qBinom_symm (Fintype.card F) hi]

private def panelSubspaceEquiv {d : ℕ} (Y : PolarGenerator ht d) :
    {H : PolarPanel ht d // H.val ≤ Y.val} ≃
      {H : Submodule F (ClassicalPolarAmbient F t d) // H ≤ Y.val ∧ Module.finrank F H = d - 1} :=
  ⟨fun ⟨H, hHY⟩ ↦ ⟨H.val, hHY, H.finrank_eq ht⟩,
    fun ⟨H, hHY, hdim⟩ ↦ ⟨⟨H, (Y.isSingular ht).mono hHY, hdim⟩, hHY⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `dualPolarGraph ht d` is distance-regular of valency `q^e * [d]_q` and diameter `d`. -/
theorem isDistanceRegular_dualPolarGraph (d : ℕ) :
    (dualPolarGraph ht d).IsDistanceRegular
      (t.qPowE (Fintype.card F) * qBinom (Fintype.card F) d 1) d
      (dualPolarIntersectionArray (Fintype.card F) (t.qPowE (Fintype.card F)) d) := by
  classical
  let q := Fintype.card F
  have hc_spec : ∀ ⦃U Y : PolarGenerator ht d⦄ (i : Fin d),
      (dualPolarGraph ht d).dist U Y = i.val + 1 →
      (dualPolarGraph ht d).neighborSphereCount U Y i.val =
        (dualPolarIntersectionArray q (t.qPowE q) d).c i := fun U Y i huv ↦ by
    have hd : 1 ≤ d := i.pos
    rw [neighborSphereCount_of_const_fibers ht hd U Y i.val 1 0
        (fun H hH ↦ by simpa only [Nat.add_sub_cancel] using
          (natCard_fiber_of_inf_le ht hd H.property hH huv).1)
        (fun H hH ↦ by simpa only [Nat.add_sub_cancel] using
          (natCard_fiber_of_not_inf_le ht hd H.property hH huv).1 (by omega)),
      mul_one, mul_zero, add_zero, Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter.trans
        (and_iff_right (Finset.mem_univ _))) |>.symm,
      ← Nat.card_eq_fintype_card, natCard_panel_le_inf_eq ht hd U Y huv,
      dualPolarIntersectionArray_c]
  have hb_spec : ∀ ⦃U Y : PolarGenerator ht d⦄ (i : Fin d),
      (dualPolarGraph ht d).dist U Y = i.val →
      (dualPolarGraph ht d).neighborSphereCount U Y (i.val + 1) =
        (dualPolarIntersectionArray q (t.qPowE q) d).b i := fun U Y i huv ↦ by
    have hd : 1 ≤ d := i.pos
    rw [neighborSphereCount_of_const_fibers ht hd U Y (i.val + 1) 0 (t.qPowE q)
        (fun H hH ↦ (natCard_fiber_of_inf_le ht hd H.property hH huv).2)
        (fun H hH ↦ (natCard_fiber_of_not_inf_le ht hd H.property hH huv).2), mul_zero, zero_add]
    have htot : Fintype.card {H : PolarPanel ht d // H.val ≤ Y.val} = qBinom q d 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (panelSubspaceEquiv ht Y),
        Submodule.natCard_le_and_finrank_eq Y.val (d - 1), Y.finrank_eq ht,
        Nat.card_eq_fintype_card, ← qBinom_symm q hd]
    have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun H : {H : PolarPanel ht d // H.val ≤ Y.val} ↦ U.val ⊓ Y.val ≤ H.val.val)
    rw [Finset.card_univ, htot, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_panel_le_inf_eq ht hd U Y huv] at hcompl
    change qBinom q i.val 1 + _ = qBinom q d 1 at hcompl
    have hsplit : qBinom q d 1 = qBinom q i.val 1 + q ^ i.val * qBinom q (d - i.val) 1 := by
      rw [qBinom_one_right, qBinom_one_right, qBinom_one_right]
      conv_lhs => rw [← Nat.add_sub_of_le i.isLt.le, Finset.sum_range_add]
      rw [Finset.mul_sum]; simp_rw [pow_add]
    have hcard : (Finset.univ.filter fun H : {H : PolarPanel ht d // H.val ≤ Y.val} ↦
        ¬ (U.val ⊓ Y.val ≤ H.val.val)).card = q ^ i.val * qBinom q (d - i.val) 1 := by omega
    rw [hcard, dualPolarIntersectionArray_b]; ring
  refine ⟨connected_dualPolarGraph ht d, fun v ↦ ?_, diam_dualPolarGraph ht d, hc_spec, hb_spec⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hbot : (dualPolarGraph ht 0).neighborSet v = ∅ := by ext w; simp
    rw [hbot, Set.ncard_empty, qBinom_zero_left_succ, mul_zero]
  · have hb0 := hb_spec (U := v) (Y := v) ⟨0, hd⟩ dist_self
    rwa [neighborSphereCount_def, distSphere_one, Set.inter_self, dualPolarIntersectionArray_b,
      pow_zero, mul_one, Nat.sub_zero] at hb0

private lemma card_distSphere_adj_count {d : ℕ} (U : PolarGenerator ht d)
    (hDR : (dualPolarGraph ht d).IsDistanceRegular
      (t.qPowE (Fintype.card F) * qBinom (Fintype.card F) d 1) d
      (dualPolarIntersectionArray (Fintype.card F) (t.qPowE (Fintype.card F)) d))
    (j k m : ℕ) (hfib : ∀ Y : {Y // Y ∈ (dualPolarGraph ht d).distSphereFinset U j},
      ((dualPolarGraph ht d).neighborSphereFinset U Y.val k).card = m) :
    Nat.card {p : PolarGenerator ht d × PolarGenerator ht d //
        (dualPolarGraph ht d).dist U p.1 = j ∧ (dualPolarGraph ht d).dist U p.2 = k ∧
          (dualPolarGraph ht d).Adj p.1 p.2} =
      ((dualPolarGraph ht d).distSphereFinset U j).card * m := by
  let G := dualPolarGraph ht d
  let e : {p : PolarGenerator ht d × PolarGenerator ht d //
        G.dist U p.1 = j ∧ G.dist U p.2 = k ∧ G.Adj p.1 p.2} ≃
      Σ Y : {Y // Y ∈ G.distSphereFinset U j}, {Z // Z ∈ G.neighborSphereFinset U Y.val k} :=
    ⟨fun ⟨⟨Y, Z⟩, hY, hZ, ha⟩ ↦ ⟨⟨Y, (hDR.connected.mem_distSphereFinset_iff).mpr hY⟩,
        ⟨Z, (hDR.connected.mem_neighborSphereFinset_iff).mpr ⟨ha, hZ⟩⟩⟩,
      fun ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩ ↦ let h1 := (hDR.connected.mem_neighborSphereFinset_iff).mp hZ
        ⟨⟨Y, Z⟩, (hDR.connected.mem_distSphereFinset_iff).mp hY, h1.2, h1.1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc := natCard_eq_mul_of_equiv_sigma e fun Y ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hfib Y]
  rwa [Fintype.card_coe] at hc

/-- Exact cardinality of every distance sphere `distSphereFinset U i` in `dualPolarGraph ht d`. -/
theorem card_distSphereFinset_dualPolarGraph (d : ℕ) (U : PolarGenerator ht d) (i : ℕ) :
    ((dualPolarGraph ht d).distSphereFinset U i).card =
      dualPolarSphereCard (Fintype.card F) (t.qPowE (Fintype.card F)) d i := by
  classical
  let q := Fintype.card F; let G := dualPolarGraph ht d
  have hDR := isDistanceRegular_dualPolarGraph ht d
  induction i with
  | zero => rw [distSphereFinset_zero, Finset.card_singleton, dualPolarSphereCard_zero]
  | succ i ih =>
    by_cases hi : i < d
    · let E := {p : PolarGenerator ht d × PolarGenerator ht d //
        G.dist U p.1 = i ∧ G.dist U p.2 = i + 1 ∧ G.Adj p.1 p.2}
      have hlhs : Nat.card E =
          (G.distSphereFinset U i).card * (t.qPowE q * q ^ i * qBinom q (d - i) 1) :=
        card_distSphere_adj_count ht U hDR i (i + 1) _ fun ⟨Y, hY⟩ ↦ by
          rw [← neighborSphereCount_eq_card_neighborSphereFinset]
          exact (hDR.b_spec ⟨i, hi⟩ ((hDR.connected.mem_distSphereFinset_iff).mp hY)).trans
            (dualPolarIntersectionArray_b q (t.qPowE q) d ⟨i, hi⟩)
      have hswapE : E ≃ {p : PolarGenerator ht d × PolarGenerator ht d //
          G.dist U p.1 = i + 1 ∧ G.dist U p.2 = i ∧ G.Adj p.1 p.2} :=
        ⟨fun ⟨⟨Y, Z⟩, hY, hZ, ha⟩ ↦ ⟨(Z, Y), hZ, hY, ha.symm⟩,
          fun ⟨⟨Z, Y⟩, hZ, hY, ha⟩ ↦ ⟨(Y, Z), hY, hZ, ha.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hrhs : Nat.card E = (G.distSphereFinset U (i + 1)).card * qBinom q (i + 1) 1 := by
        rw [Nat.card_congr hswapE]
        exact card_distSphere_adj_count ht U hDR (i + 1) i _ fun ⟨Z, hZ⟩ ↦ by
          rw [← neighborSphereCount_eq_card_neighborSphereFinset]
          exact (hDR.c_spec ⟨i, hi⟩ ((hDR.connected.mem_distSphereFinset_iff).mp hZ)).trans
            (dualPolarIntersectionArray_c q (t.qPowE q) d ⟨i, hi⟩)
      have hbinom : qBinom q d (i + 1) * qBinom q (i + 1) 1 = qBinom q d i * qBinom q (d - i) 1 :=
        Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))) <| by
          rw [mul_assoc, qBinom_one_right_mul_sub_one, qBinom_mul_pow_sub_one q d i,
            ← qBinom_one_right_mul_sub_one, ← mul_assoc]
      have hchoose : (i + 1).choose 2 = i.choose 2 + i := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
      refine Nat.eq_of_mul_eq_mul_right (Nat.qBinom_pos q (by omega) : 0 < qBinom q (i + 1) 1) ?_
      calc (G.distSphereFinset U (i + 1)).card * qBinom q (i + 1) 1
          = Nat.card E := hrhs.symm
        _ = (G.distSphereFinset U i).card * (t.qPowE q * q ^ i * qBinom q (d - i) 1) := hlhs
        _ = dualPolarSphereCard q (t.qPowE q) d i *
            (t.qPowE q * q ^ i * qBinom q (d - i) 1) := by rw [ih]
        _ = t.qPowE q ^ (i + 1) * q ^ (i + 1).choose 2 *
            (qBinom q d i * qBinom q (d - i) 1) := by
          rw [dualPolarSphereCard_def, pow_succ, hchoose, pow_add]; ring
        _ = dualPolarSphereCard q (t.qPowE q) d (i + 1) * qBinom q (i + 1) 1 := by
          rw [← hbinom, dualPolarSphereCard_def]; ring
    · rw [dualPolarSphereCard_eq_zero_of_lt q (t.qPowE q) (by omega), Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro Z hZ; rw [mem_distSphereFinset] at hZ
      have hed : G.edist U Z ≤ d := (ediam_dualPolarGraph ht d) ▸ edist_le_ediam
      rw [hZ] at hed; have hle : i + 1 ≤ d := Nat.cast_le.mp hed; omega

/-- Exact count of generators at maximum distance `d` (opposite) from `U` equals `k_d`. -/
theorem card_opposite_generators {d : ℕ} (U : PolarGenerator ht d)
    [DecidablePred fun W : PolarGenerator ht d ↦ (dualPolarGraph ht d).dist U W = d] :
    (Finset.univ.filter fun W : PolarGenerator ht d ↦ (dualPolarGraph ht d).dist U W = d).card =
      t.qPowE (Fintype.card F) ^ d * Fintype.card F ^ d.choose 2 := by
  have hset : (Finset.univ.filter fun W : PolarGenerator ht d ↦
      (dualPolarGraph ht d).dist U W = d) = (dualPolarGraph ht d).distSphereFinset U d := by
    ext W; simp [(connected_dualPolarGraph ht d).mem_distSphereFinset_iff]
  rw [hset, card_distSphereFinset_dualPolarGraph, dualPolarSphereCard_self]

end DistanceRegularityAndSpheres
end EnumerationsAndDistanceRegularity

/-! ### 4. Concrete Witnesses -/
section ConcreteWitnesses
/-- `ZMod 2` is admissible for `symplectic`. -/
theorem admissibleField_symplectic_zmod_two :
    ClassicalPolarType.symplectic.AdmissibleField (ZMod 2) :=
  ClassicalPolarType.admissibleField_iff.mpr (by decide)

/-- `ZMod 2` is admissible for `parabolic`. -/
theorem admissibleField_parabolic_zmod_two :
    ClassicalPolarType.parabolic.AdmissibleField (ZMod 2) :=
  ClassicalPolarType.admissibleField_iff.mpr (by decide)

/-- `ZMod 2` is admissible for `hyperbolic`. -/
theorem admissibleField_hyperbolic_zmod_two :
    ClassicalPolarType.hyperbolic.AdmissibleField (ZMod 2) :=
  ClassicalPolarType.admissibleField_iff.mpr (by decide)

/-- Witness on $W(3, \mathbb{F}_2)$: total generator count $N_2 = 15$. -/
theorem card_polarGenerator_symplectic_zmod_two :
    Fintype.card (PolarGenerator admissibleField_symplectic_zmod_two 2) = 15 := by
  rw [natCard_polarGenerator, dualPolarResidueCount_def, ZMod.card,
    ClassicalPolarType.qPowE_symplectic]; decide

/-- Witness on $W(3, \mathbb{F}_2)$: every panel pencil has cardinality `3`. -/
theorem card_dualPolarPencil_symplectic_zmod_two
    (H : PolarPanel admissibleField_symplectic_zmod_two 2) :
    (dualPolarPencil admissibleField_symplectic_zmod_two 2 H).card = 3 := by
  rw [card_dualPolarPencil _ (by decide), ZMod.card, ClassicalPolarType.qPowE_symplectic]

/-- Witness on $W(3, \mathbb{F}_2)$: every generator has `8` opposite generators ($k_2 = 8$). -/
theorem card_opposite_generators_symplectic_zmod_two
    (U : PolarGenerator admissibleField_symplectic_zmod_two 2)
    [DecidablePred fun W : PolarGenerator admissibleField_symplectic_zmod_two 2 ↦
      (dualPolarGraph admissibleField_symplectic_zmod_two 2).dist U W = 2] :
    (Finset.univ.filter fun W ↦
      (dualPolarGraph admissibleField_symplectic_zmod_two 2).dist U W = 2).card = 8 := by
  rw [card_opposite_generators, ZMod.card, ClassicalPolarType.qPowE_symplectic]; decide

/-- Witness on parabolic $Q(4, \mathbb{F}_2)$: exact diameter equals `2`. -/
theorem diam_dualPolarGraph_parabolic_zmod_two :
    (dualPolarGraph admissibleField_parabolic_zmod_two 2).diam = 2 := diam_dualPolarGraph _ 2

/-- Witness on hyperbolic $Q^+(3, \mathbb{F}_2)$: total generator count $N_2 = 6$. -/
theorem card_polarGenerator_hyperbolic_zmod_two :
    Fintype.card (PolarGenerator admissibleField_hyperbolic_zmod_two 2) = 6 := by
  rw [natCard_polarGenerator, dualPolarResidueCount_def, ZMod.card,
    ClassicalPolarType.qPowE_hyperbolic]; decide
end ConcreteWitnesses
end SimpleGraph
