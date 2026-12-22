module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Matroid
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Rank

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear Representations of Zaslavsky Frame Matroids

Zaslavsky's linear representation theorem for frame matroids of finite `Kˣ`-gain graphs on
`TauCeti.SerreGraph`: every frame matroid `Γ.frameMatroid ψ hψ` over the multiplicative group `Kˣ`
of a field `K` equals `Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ`, and is therefore
linearly representable over `K` (`Matroid.IsRepresentableOver K`).

## Main declarations

* `Matroid.vectorMatroid_eq_of_exists_unit_smul`, `Matroid.vectorMatroid_mapEquiv`:
  unit-scaling invariance and equivalence transport for `Matroid.vectorMatroid`.
* `TauCeti.SerreGraph.gainDartVec`, `TauCeti.SerreGraph.chooseDart`,
  `TauCeti.SerreGraph.gainEdgeVec`, `TauCeti.SerreGraph.gainDartVec_rev`,
  `TauCeti.SerreGraph.span_gainEdgeVec_independent_of_rep`,
  `TauCeti.SerreGraph.span_gainEdgeVec_eq_span_edgePreimageDarts`,
  `TauCeti.SerreGraph.gainIncidenceMap`, `TauCeti.SerreGraph.gainCoboundaryMap`.
* `TauCeti.SerreGraph.harmonicSubspace`,
  `TauCeti.SerreGraph.ker_gainCoboundaryMap_eq_harmonicSubspace`,
  `TauCeti.SerreGraph.harmonicSubspace_eq_zero_of_not_isBalancedComponent`,
  `TauCeti.SerreGraph.harmonicSubspaceEquiv`, `TauCeti.SerreGraph.finrank_harmonicSubspace_eq`.
* `TauCeti.SerreGraph.finrank_span_gainEdgeVec_add_balancedComponentCount`,
  `TauCeti.SerreGraph.finrank_span_gainEdgeVec_eq_frameRank`,
  `TauCeti.SerreGraph.vectorMatroid_gainEdgeVec_rk_eq`,
  `TauCeti.SerreGraph.isFrameIndep_iff_linearIndepOn_gainEdgeVec`,
  `TauCeti.SerreGraph.vectorMatroid_gainEdgeVec_eq_frameMatroid`,
  `TauCeti.SerreGraph.frameMatroid_indep_iff_linearIndepOn_gainEdgeVec`,
  `TauCeti.SerreGraph.frameMatroid_isRepresentableOver`.
* `TauCeti.SerreGraph.ofDirected`, `TauCeti.SerreGraph.ofDirectedEdgeEquiv`,
  `TauCeti.SerreGraph.ofDirectedGain`, `TauCeti.SerreGraph.isGainAssignment_ofDirectedGain`,
  `TauCeti.SerreGraph.directedGainVec`,
  `TauCeti.SerreGraph.ofDirected_frameMatroid_mapEquiv_eq_vectorMatroid`,
  `TauCeti.SerreGraph.ofDirectedFrameMatroidIso`,
  `TauCeti.SerreGraph.ofDirected_frameMatroid_mapEquiv_restrict`.
* `TauCeti.SerreGraph.roseMixedRatGain_loop_witness`,
  `TauCeti.SerreGraph.dipole_frame_separation_witness`.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph

universe u v w

/-! ### 1. Unit-Scaling Invariance and Equivalence Transport of Vector Matroids -/

namespace Matroid

section VectorMatroidEquiv

variable {α β K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma linearIndependent_of_exists_unit_smul {ι : Type*} {f g : ι → V}
    (h : ∀ i, ∃ u : Kˣ, g i = (u : K) • f i) (hf : LinearIndependent K f) :
    LinearIndependent K g := by
  classical
  choose u hu using h
  rw [linearIndependent_iff'] at hf ⊢
  intro s c hsum i hi
  have hsum' : ∑ j ∈ s, (c j * (u j : K)) • f j = 0 := by
    convert hsum using 2 with j _; rw [hu j, smul_smul]
  exact (mul_eq_zero.mp (hf s (fun j ↦ c j * (u j : K)) hsum' i hi)).resolve_right
    (Units.ne_zero (u i))

/-- Scaling each vector in `E` by a unit of `K` preserves `Matroid.vectorMatroid K v E`. -/
theorem vectorMatroid_eq_of_exists_unit_smul {v₁ v₂ : α → V} {E : Set α}
    (h : ∀ a ∈ E, ∃ u : Kˣ, v₂ a = (u : K) • v₁ a) :
    vectorMatroid K v₂ E = vectorMatroid K v₁ E := by
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun h₂ ↦ linearIndependent_of_exists_unit_smul (fun x ↦ ?_) h₂,
    fun h₁ ↦ linearIndependent_of_exists_unit_smul (fun x ↦ h x.val (hIE x.property)) h₁⟩
  obtain ⟨u, hu⟩ := h x.val (hIE x.property)
  exact ⟨u⁻¹, by rw [hu, smul_smul, Units.inv_mul, one_smul]⟩

/-- Transporting `Matroid.vectorMatroid K v E` along an equivalence `f : α ≃ β` yields
`Matroid.vectorMatroid K (v ∘ f.symm) (f '' E)`. -/
theorem vectorMatroid_mapEquiv (v : α → V) (E : Set α) (f : α ≃ β) :
    (vectorMatroid K v E).mapEquiv f = vectorMatroid K (v ∘ f.symm) (f '' E) := by
  refine ext_indep (by simp [mapEquiv]) fun I hIE ↦ ?_
  rw [mapEquiv_ground_eq, vectorMatroid_ground] at hIE
  have hpre : f.symm '' I ⊆ E := by
    rintro _ ⟨b, hb, rfl⟩; obtain ⟨a, ha, rfl⟩ := hIE hb; simpa using ha
  rw [mapEquiv_indep_iff, vectorMatroid_indep_iff, vectorMatroid_indep_iff,
    and_iff_right hIE, and_iff_right hpre]
  let e : ↑(f.symm '' I) ≃ ↑I :=
    { toFun := fun x ↦ ⟨f x.val, by rcases x.property with ⟨b, hb, hbx⟩; rwa [← hbx,
        f.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨f.symm y.val, ⟨y.val, y.property, rfl⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (f.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (f.apply_symm_apply y) }
  have hcomp : (fun x : ↑(f.symm '' I) ↦ v x.val) = (fun y : ↑I ↦ (v ∘ f.symm) y.val) ∘ e :=
    funext fun ⟨x, _⟩ ↦ by simp [e]
  rw [hcomp]; exact linearIndependent_equiv e

end VectorMatroidEquiv

end Matroid

/-! ### 2. Gain-Incidence Vectors, Coboundary Maps, and Orientation Invariance -/

namespace TauCeti.SerreGraph

section GainIncidenceRing

variable (Γ : SerreGraph.{u, v}) {K : Type w} [Ring K]

/-- Gain-incidence vector of a dart `e : Γ.E` in `Γ.V →₀ K`:
`v_ψ(e) = ψ(e) • δ_{tgt e} - δ_{src e}`. Pairing against `η : Γ.V → K` yields
`ψ(e) * η(tgt e) - η(src e)`, matching `ψ(e) = η(src e) * (η(tgt e))⁻¹`. -/
noncomputable def gainDartVec (ψ : Γ.E → Kˣ) (e : Γ.E) : Γ.V →₀ K :=
  Finsupp.single (Γ.tgt e) (ψ e : K) - Finsupp.single (Γ.src e) (1 : K)

theorem gainDartVec_def (ψ : Γ.E → Kˣ) (e : Γ.E) :
    Γ.gainDartVec ψ e =
      Finsupp.single (Γ.tgt e) (ψ e : K) - Finsupp.single (Γ.src e) (1 : K) := rfl

theorem gainDartVec_apply [DecidableEq Γ.V] (ψ : Γ.E → Kˣ) (e : Γ.E) (v : Γ.V) :
    Γ.gainDartVec ψ e v =
      (if Γ.tgt e = v then (ψ e : K) else 0) - (if Γ.src e = v then (1 : K) else 0) := by
  simp only [gainDartVec, FunLike.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  congr 1 <;> exact if_congr eq_comm rfl rfl

/-- On a loop dart (`Γ.src e = Γ.tgt e`), `gainDartVec` collapses to a single-vertex vector. -/
theorem gainDartVec_of_loop (ψ : Γ.E → Kˣ) {e : Γ.E} (hloop : Γ.src e = Γ.tgt e) :
    Γ.gainDartVec ψ e = Finsupp.single (Γ.src e) ((ψ e : K) - 1) := by
  rw [gainDartVec_def, ← hloop, ← Finsupp.single_sub]

/-- On a loop dart (`Γ.src e = Γ.tgt e`), `gainDartVec` vanishes if and only if `ψ e = 1`. -/
theorem gainDartVec_of_loop_eq_zero_iff (ψ : Γ.E → Kˣ) {e : Γ.E} (hloop : Γ.src e = Γ.tgt e) :
    Γ.gainDartVec ψ e = 0 ↔ ψ e = 1 := by
  rw [Γ.gainDartVec_of_loop ψ hloop, Finsupp.single_eq_zero, sub_eq_zero, Units.val_eq_one]

/-- On a non-loop dart (`Γ.src e ≠ Γ.tgt e`) over a nontrivial ring, `gainDartVec` is nonzero. -/
theorem gainDartVec_ne_zero_of_src_ne_tgt [Nontrivial K] (ψ : Γ.E → Kˣ) {e : Γ.E}
    (hne : Γ.src e ≠ Γ.tgt e) : Γ.gainDartVec ψ e ≠ 0 := by
  classical
  intro h0
  have hv := congrArg (fun f : Γ.V →₀ K ↦ f (Γ.src e)) h0
  simp [gainDartVec_apply, hne.symm] at hv

/-- Reversing a dart under a gain assignment scales `gainDartVec` by the unit `-(ψ e)⁻¹`. -/
theorem gainDartVec_rev {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ) (e : Γ.E) :
    Γ.gainDartVec ψ (Γ.rev e) = ((-(ψ e)⁻¹ : Kˣ) : K) • Γ.gainDartVec ψ e := by
  rw [gainDartVec_def, gainDartVec_def, Γ.tgt_rev, Γ.src_rev, hψ e, Units.val_neg, neg_smul,
    smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    Units.inv_mul, mul_one, neg_sub]

/-- Any two darts representing the same geometric edge differ by a unit scalar multiple. -/
theorem exists_unit_smul_gainDartVec_eq {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    {d₁ d₂ : Γ.E} (heq : Γ.edge d₁ = Γ.edge d₂) :
    ∃ u : Kˣ, Γ.gainDartVec ψ d₂ = (u : K) • Γ.gainDartVec ψ d₁ := by
  rcases (Γ.edge_eq_iff d₁ d₂).mp heq with rfl | hrev
  · exact ⟨1, by simp⟩
  · have hd₂ : d₂ = Γ.rev d₁ := by rw [hrev, Γ.rev_rev]
    subst hd₂; exact ⟨-(ψ d₁)⁻¹, Γ.gainDartVec_rev hψ d₁⟩

/-- Chosen representative dart of a geometric edge `q : Γ.Edge` via `Γ.edge_surjective`. -/
noncomputable def chooseDart (q : Γ.Edge) : Γ.E := Classical.choose (Γ.edge_surjective q)

@[simp, grind =]
theorem edge_chooseDart (q : Γ.Edge) : Γ.edge (Γ.chooseDart q) = q :=
  Classical.choose_spec (Γ.edge_surjective q)

/-- Gain-incidence vector of a geometric edge `q : Γ.Edge`, evaluated on `Γ.chooseDart q`. -/
noncomputable def gainEdgeVec (ψ : Γ.E → Kˣ) (q : Γ.Edge) : Γ.V →₀ K :=
  Γ.gainDartVec ψ (Γ.chooseDart q)

theorem gainEdgeVec_def (ψ : Γ.E → Kˣ) (q : Γ.Edge) :
    Γ.gainEdgeVec ψ q = Γ.gainDartVec ψ (Γ.chooseDart q) := rfl

/-- `gainDartVec ψ e` is a unit scalar multiple of `gainEdgeVec ψ (Γ.edge e)`. -/
theorem exists_unit_smul_gainDartVec_gainEdgeVec {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (e : Γ.E) : ∃ u : Kˣ, Γ.gainDartVec ψ e = (u : K) • Γ.gainEdgeVec ψ (Γ.edge e) :=
  Γ.exists_unit_smul_gainDartVec_eq hψ (Γ.edge_chooseDart (Γ.edge e))

/-- `gainEdgeVec ψ (Γ.edge e)` is a unit scalar multiple of `gainDartVec ψ e`. -/
theorem exists_unit_smul_gainEdgeVec_gainDartVec {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (e : Γ.E) : ∃ u : Kˣ, Γ.gainEdgeVec ψ (Γ.edge e) = (u : K) • Γ.gainDartVec ψ e :=
  Γ.exists_unit_smul_gainDartVec_eq hψ (Γ.edge_chooseDart (Γ.edge e)).symm

/-- On a loop dart (`Γ.src e = Γ.tgt e`), `gainEdgeVec ψ (Γ.edge e) = 0 ↔ ψ e = 1`. -/
theorem gainEdgeVec_of_loop_eq_zero_iff {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    {e : Γ.E} (hloop : Γ.src e = Γ.tgt e) :
    Γ.gainEdgeVec ψ (Γ.edge e) = 0 ↔ ψ e = 1 := by
  obtain ⟨u, hu⟩ := Γ.exists_unit_smul_gainEdgeVec_gainDartVec hψ e
  rw [hu, ← Γ.gainDartVec_of_loop_eq_zero_iff ψ hloop]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, smul_zero]⟩
  simpa [smul_smul] using congrArg (fun x : Γ.V →₀ K ↦ ((u⁻¹ : Kˣ) : K) • x) h0

/-- On a non-loop dart (`Γ.src e ≠ Γ.tgt e`) over a nontrivial ring, `gainEdgeVec` is nonzero. -/
theorem gainEdgeVec_ne_zero_of_src_ne_tgt [Nontrivial K] {ψ : Γ.E → Kˣ}
    (hψ : Γ.IsGainAssignment ψ) {e : Γ.E} (hne : Γ.src e ≠ Γ.tgt e) :
    Γ.gainEdgeVec ψ (Γ.edge e) ≠ 0 := by
  obtain ⟨u, hu⟩ := Γ.exists_unit_smul_gainEdgeVec_gainDartVec hψ e
  intro h0; rw [hu] at h0
  exact Γ.gainDartVec_ne_zero_of_src_ne_tgt ψ hne
    (by simpa [smul_smul] using congrArg (fun x : Γ.V →₀ K ↦ ((u⁻¹ : Kˣ) : K) • x) h0)

/-- The `K`-linear span of gain-incidence vectors over `F : Set Γ.Edge` is independent of the
choice of orientation/representative section `rep : Γ.Edge → Γ.E`. -/
theorem span_gainEdgeVec_independent_of_rep {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) (rep : Γ.Edge → Γ.E) (hrep : ∀ q ∈ F, Γ.edge (rep q) = q) :
    span K ((fun q ↦ Γ.gainDartVec ψ (rep q)) '' F) = span K (Γ.gainEdgeVec ψ '' F) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨q, hqF, rfl⟩
    obtain ⟨u, hu⟩ := Γ.exists_unit_smul_gainDartVec_eq hψ
      ((Γ.edge_chooseDart q).trans (hrep q hqF).symm)
    rw [SetLike.mem_coe]; dsimp only; rw [hu]
    exact smul_mem _ _ (subset_span ⟨q, hqF, rfl⟩)
  · rintro _ ⟨q, hqF, rfl⟩
    obtain ⟨u, hu⟩ := Γ.exists_unit_smul_gainDartVec_eq hψ
      ((hrep q hqF).trans (Γ.edge_chooseDart q).symm)
    rw [SetLike.mem_coe, gainEdgeVec_def, hu]
    exact smul_mem _ _ (subset_span ⟨q, hqF, rfl⟩)

/-- The `K`-linear span of `gainEdgeVec ψ '' F` equals the span of `gainDartVec ψ` over the full
reversal-closed preimage dart set `Γ.edgePreimageDarts F`. -/
theorem span_gainEdgeVec_eq_span_edgePreimageDarts {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) :
    span K (Γ.gainEdgeVec ψ '' F) = span K (Γ.gainDartVec ψ '' Γ.edgePreimageDarts F) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨q, hqF, rfl⟩
    exact subset_span ⟨Γ.chooseDart q, by rwa [mem_edgePreimageDarts_iff, edge_chooseDart], rfl⟩
  · rintro _ ⟨e, heF, rfl⟩
    obtain ⟨u, hu⟩ := Γ.exists_unit_smul_gainDartVec_gainEdgeVec hψ e
    rw [SetLike.mem_coe, hu]; exact smul_mem _ _ (subset_span ⟨Γ.edge e, heF, rfl⟩)

/-- The gain-incidence linear map `(Γ.Edge →₀ K) →ₗ[K] (Γ.V →₀ K)` sending each basis edge `q` to
its gain-incidence vector `Γ.gainEdgeVec ψ q`. -/
noncomputable def gainIncidenceMap (ψ : Γ.E → Kˣ) : (Γ.Edge →₀ K) →ₗ[K] (Γ.V →₀ K) :=
  Finsupp.linearCombination K (Γ.gainEdgeVec ψ)

theorem gainIncidenceMap_def (ψ : Γ.E → Kˣ) :
    Γ.gainIncidenceMap ψ = Finsupp.linearCombination K (Γ.gainEdgeVec ψ) := rfl

@[simp, grind =]
theorem gainIncidenceMap_single (ψ : Γ.E → Kˣ) (q : Γ.Edge) (c : K) :
    Γ.gainIncidenceMap ψ (Finsupp.single q c) = c • Γ.gainEdgeVec ψ q := by simp [gainIncidenceMap]

/-- The range of `gainIncidenceMap` is the `K`-span of all edge incidence vectors. -/
theorem range_gainIncidenceMap (ψ : Γ.E → Kˣ) :
    LinearMap.range (Γ.gainIncidenceMap ψ) = span K (Set.range (Γ.gainEdgeVec ψ)) := by
  simpa [gainIncidenceMap] using Finsupp.range_linearCombination (R := K) (v := Γ.gainEdgeVec ψ)

end GainIncidenceRing

section GainIncidenceCommRing

variable (Γ : SerreGraph.{u, v}) {K : Type w} [CommRing K]

@[simp]
theorem linearCombination_gainDartVec (ψ : Γ.E → Kˣ) (η : Γ.V → K) (e : Γ.E) :
    Finsupp.linearCombination K η (Γ.gainDartVec ψ e) = (ψ e : K) * η (Γ.tgt e) - η (Γ.src e) := by
  simp [gainDartVec_def]

@[simp]
theorem linearCombination_gainEdgeVec (ψ : Γ.E → Kˣ) (η : Γ.V → K) (q : Γ.Edge) :
    Finsupp.linearCombination K η (Γ.gainEdgeVec ψ q) =
      (ψ (Γ.chooseDart q) : K) * η (Γ.tgt (Γ.chooseDart q)) - η (Γ.src (Γ.chooseDart q)) :=
  Γ.linearCombination_gainDartVec ψ η (Γ.chooseDart q)

/-- The gain coboundary linear map `(Γ.V → K) →ₗ[K] (F → K)` evaluating vertex potentials against
each edge incidence vector in `F : Set Γ.Edge`. -/
noncomputable def gainCoboundaryMap (ψ : Γ.E → Kˣ) (F : Set Γ.Edge) : (Γ.V → K) →ₗ[K] (F → K) where
  toFun η q :=
    (ψ (Γ.chooseDart q.val) : K) * η (Γ.tgt (Γ.chooseDart q.val)) - η (Γ.src (Γ.chooseDart q.val))
  map_add' _ _ := by ext q; dsimp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext q; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem gainCoboundaryMap_def (ψ : Γ.E → Kˣ) (F : Set Γ.Edge) (η : Γ.V → K) (q : F) :
    Γ.gainCoboundaryMap ψ F η q =
      (ψ (Γ.chooseDart q.val) : K) * η (Γ.tgt (Γ.chooseDart q.val)) -
          η (Γ.src (Γ.chooseDart q.val)) :=
  rfl

@[simp, grind =]
theorem gainCoboundaryMap_apply (ψ : Γ.E → Kˣ) (F : Set Γ.Edge) (η : Γ.V → K) (q : F) :
    Γ.gainCoboundaryMap ψ F η q = Finsupp.linearCombination K η (Γ.gainEdgeVec ψ q.val) :=
  (Γ.linearCombination_gainEdgeVec ψ η q.val).symm

end GainIncidenceCommRing

/-! ### 3. Harmonic Potentials and the Left-Kernel Dimension Theorem -/

section HarmonicSubspace

variable (Γ : SerreGraph.{u, v}) {K : Type w} [CommRing K]

/-- Space of `F`-harmonic vertex potentials: functions `η : Γ.V → K` satisfying
`(ψ e : K) * η (Γ.tgt e) = η (Γ.src e)` on every dart `e ∈ Γ.edgePreimageDarts F`. -/
def harmonicSubspace (ψ : Γ.E → Kˣ) (F : Set Γ.Edge) : Submodule K (Γ.V → K) where
  carrier := {η : Γ.V → K | ∀ e ∈ Γ.edgePreimageDarts F, (ψ e : K) * η (Γ.tgt e) = η (Γ.src e)}
  add_mem' h₁ h₂ e he := by dsimp only [Pi.add_apply]; rw [mul_add, h₁ e he, h₂ e he]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} h e he := by dsimp only [Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm, h e he]

@[simp, grind =]
theorem mem_harmonicSubspace_iff {ψ : Γ.E → Kˣ} {F : Set Γ.Edge} {η : Γ.V → K} :
    η ∈ Γ.harmonicSubspace ψ F ↔
      ∀ e ∈ Γ.edgePreimageDarts F, (ψ e : K) * η (Γ.tgt e) = η (Γ.src e) := Iff.rfl

/-- Under a gain assignment `ψ`, membership in `harmonicSubspace ψ F` is equivalent to vanishing
under pairing against `gainEdgeVec ψ q` for every `q ∈ F`. -/
theorem mem_harmonicSubspace_iff_forall_edge {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    {F : Set Γ.Edge} {η : Γ.V → K} :
    η ∈ Γ.harmonicSubspace ψ F ↔
      ∀ q ∈ F, Finsupp.linearCombination K η (Γ.gainEdgeVec ψ q) = 0 := by
  refine ⟨fun hη q hqF ↦ ?_, fun hη e heF ↦ ?_⟩
  · rw [Γ.linearCombination_gainEdgeVec, sub_eq_zero]
    exact hη (Γ.chooseDart q) (by rwa [mem_edgePreimageDarts_iff, edge_chooseDart])
  · obtain ⟨u, hu⟩ := Γ.exists_unit_smul_gainDartVec_gainEdgeVec hψ e
    have h0 : Finsupp.linearCombination K η (Γ.gainDartVec ψ e) = 0 := by
      rw [hu, map_smul, hη (Γ.edge e) heF, smul_zero]
    rwa [Γ.linearCombination_gainDartVec, sub_eq_zero] at h0

/-- The kernel of `gainCoboundaryMap ψ F` equals `harmonicSubspace ψ F`. -/
theorem ker_gainCoboundaryMap_eq_harmonicSubspace {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) : LinearMap.ker (Γ.gainCoboundaryMap ψ F) = Γ.harmonicSubspace ψ F := by
  ext η
  rw [LinearMap.mem_ker, funext_iff, Γ.mem_harmonicSubspace_iff_forall_edge hψ]
  simp only [Pi.zero_apply, gainCoboundaryMap_apply, Subtype.forall]

/-- Along any path `p : Γ.Path u v` supported in `Γ.edgePreimageDarts F`, an `F`-harmonic function
`η` satisfies `(Γ.pathGain ψ p).val * η v = η u`. -/
theorem harmonicSubspace_pathGain_mul {ψ : Γ.E → Kˣ} {F : Set Γ.Edge} {η : Γ.V → K}
    (hη : η ∈ Γ.harmonicSubspace ψ F) {u v : Γ.V} (p : Γ.Path u v)
    (hp : ∀ e ∈ Path.darts Γ p, e ∈ Γ.edgePreimageDarts F) :
    ((Γ.pathGain ψ p : Kˣ) : K) * η v = η u := by
  induction p with
  | nil => simp
  | @cons b c q e ih =>
    have hstep : (ψ e.val : K) * η c = η b := by
      have := hη e.val (hp e.val (by simp)); rwa [e.property.1, e.property.2] at this
    rw [pathGain_cons, Units.val_mul, mul_assoc, hstep, ih fun d hd ↦ hp d (by simp [hd])]

private lemma restrictEdges_pathGain_mul {ψ : Γ.E → Kˣ} {F : Set Γ.Edge}
    (C : (Γ.toGraph.restrict F).ConnectedComponent) (f : Γ.V → K)
    (hf : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e ∈ V(C.val) →
      (ψ e : K) * f (Γ.tgt e) = f (Γ.src e))
    {a b : Γ.V} (ha : a ∈ V(C.val)) (p : (Γ.restrictEdges F).Path a b) :
    ((Γ.pathGain ψ ((Γ.restrictInclusion (Γ.edgePreimageDarts F)
      (fun _ he ↦ Γ.rev_mem_edgePreimageDarts he)).toPrefunctor.mapPath p) : Kˣ) : K) *
        f b = f a := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hx : x ∈ V(C.val) := C.property.isClosedSubgraph.mem_vertexSet_of_reachable ha
      ((Γ.toGraph_restrict_reachable_iff F a x).mpr ⟨q⟩)
    rcases e with ⟨⟨d, hdF⟩, hsrc, htgt⟩
    have hsrc' : Γ.src d = x := hsrc
    have htgt' : Γ.tgt d = y := htgt
    have hstep : (ψ d : K) * f y = f x := by
      have := hf d hdF (hsrc'.symm ▸ hx); rwa [hsrc', htgt'] at this
    rw [Prefunctor.mapPath_cons, pathGain_cons, Hom.toPrefunctor_map_val,
      restrictInclusion_mapE, Units.val_mul, mul_assoc, hstep, ih]

/-- Every `F`-harmonic potential vanishes identically on every unbalanced connected component of
`Γ.toGraph.restrict F`. -/
theorem harmonicSubspace_eq_zero_of_not_isBalancedComponent [IsDomain K] {ψ : Γ.E → Kˣ}
    {F : Set Γ.Edge} {η : Γ.V → K} (hη : η ∈ Γ.harmonicSubspace ψ F)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) (hunbal : ¬ Γ.IsBalancedComponent ψ F C)
    {v : Γ.V} (hv : v ∈ V(C.val)) : η v = 0 := by
  rw [isBalancedComponent_iff, isBalancedOn_iff] at hunbal; push Not at hunbal
  obtain ⟨u, c, hc, hne⟩ := hunbal
  have hu : u ∈ V(C.val) := by
    cases c with
    | nil => exact (hne (Γ.pathGain_nil ψ u)).elim
    | @cons b _ q e =>
      have he := hc e.val (by simp)
      have ht := (Γ.src_mem_iff_tgt_mem_of_mem_edgePreimageDarts C he.1).mp he.2
      rwa [e.property.2] at ht
  have hmul := Γ.harmonicSubspace_pathGain_mul hη c fun e he ↦ (hc e he).1
  have hsub : (((Γ.pathGain ψ c : Kˣ) : K) - 1) * η u = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  have hne' : ((Γ.pathGain ψ c : Kˣ) : K) - 1 ≠ 0 := fun h0 ↦
    hne (Units.val_eq_one.mp (sub_eq_zero.mp h0))
  have hηu : η u = 0 := (mul_eq_zero.mp hsub).resolve_left hne'
  obtain ⟨p⟩ := (Γ.toGraph_restrict_reachable_iff F v u).mp
    ((C.property.connected.reachable hv hu).mono C.property.le)
  have hvu := Γ.restrictEdges_pathGain_mul C η (fun e he _ ↦ hη e he) hv p
  rw [hηu, mul_zero] at hvu; exact hvu.symm

/-- On a connected component `C` with a factoring potential `η₀ : Γ.V → Kˣ`, any `F`-harmonic
potential `η` is determined on `V(C.1)` by its value at `u ∈ V(C.1)`. -/
theorem harmonicSubspace_eq_potential_mul_of_mem {ψ : Γ.E → Kˣ} {F : Set Γ.Edge}
    {η : Γ.V → K} (hη : η ∈ Γ.harmonicSubspace ψ F)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) {η₀ : Γ.V → Kˣ}
    (hη₀ : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e ∈ V(C.val) →
      ψ e = η₀ (Γ.src e) * (η₀ (Γ.tgt e))⁻¹)
    {u v : Γ.V} (hu : u ∈ V(C.val)) (hv : v ∈ V(C.val)) :
    η v = ((η₀ v * (η₀ u)⁻¹ : Kˣ) : K) * η u := by
  obtain ⟨p⟩ := (Γ.toGraph_restrict_reachable_iff F v u).mp
    ((C.property.connected.reachable hv hu).mono C.property.le)
  have hη_eq := Γ.restrictEdges_pathGain_mul C η (fun e he _ ↦ hη e he) hv p
  let f₀ : Γ.V → K := fun w ↦ ((η₀ w * (η₀ u)⁻¹ : Kˣ) : K)
  have hf₀ : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e ∈ V(C.val) →
      (ψ e : K) * f₀ (Γ.tgt e) = f₀ (Γ.src e) := fun e he hs ↦ by
    dsimp only [f₀]; rw [← Units.val_mul, hη₀ e he hs]; congr 1; rw [mul_assoc, inv_mul_cancel_left]
  have hf₀_eq := Γ.restrictEdges_pathGain_mul C f₀ hf₀ hv p
  have hf₀_u : f₀ u = 1 := by simp [f₀]
  rw [hf₀_u, mul_one] at hf₀_eq; rw [← hη_eq, hf₀_eq]

/-- **Harmonic Potential Equivalence**: over any integral domain `K` and gain assignment `ψ`, the
`K`-module of `F`-harmonic potentials `Γ.harmonicSubspace ψ F` is linearly isomorphic to the space
of `K`-valued functions on the `ψ`-balanced connected components of `Γ.toGraph.restrict F`. -/
noncomputable def harmonicSubspaceEquiv [IsDomain K] {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) :
    Γ.harmonicSubspace ψ F ≃ₗ[K]
      ({C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} → K) := by
  classical
  let baseVert (C : (Γ.toGraph.restrict F).ConnectedComponent) : Γ.V :=
    Classical.choose C.property.nonempty
  have baseVert_mem (C : (Γ.toGraph.restrict F).ConnectedComponent) : baseVert C ∈ V(C.val) :=
    Classical.choose_spec C.property.nonempty
  let basePot (C : (Γ.toGraph.restrict F).ConnectedComponent)
      (hC : Γ.IsBalancedComponent ψ F C) (v : Γ.V) : Kˣ :=
    let η₀ := Classical.choose ((isBalancedComponent_iff_exists_potential hψ C).mp hC)
    η₀ v * (η₀ (baseVert C))⁻¹
  have basePot_self (C : (Γ.toGraph.restrict F).ConnectedComponent)
      (hC : Γ.IsBalancedComponent ψ F C) : basePot C hC (baseVert C) = 1 := by simp [basePot]
  have basePot_fac (C : (Γ.toGraph.restrict F).ConnectedComponent)
      (hC : Γ.IsBalancedComponent ψ F C) {e : Γ.E}
      (he : e ∈ Γ.edgePreimageDarts F) (hs : Γ.src e ∈ V(C.val)) :
      ψ e = basePot C hC (Γ.src e) * (basePot C hC (Γ.tgt e))⁻¹ := by
    have hspec := Classical.choose_spec ((isBalancedComponent_iff_exists_potential hψ C).mp hC)
    dsimp only [basePot]
    rw [hspec e he hs, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  refine
    { toFun := fun η C ↦ η.val (baseVert C.val)
      invFun := fun f ↦
        ⟨fun v ↦
          let Cv := (Γ.toGraph.restrict F).connectedComponentOf v (by simp)
          if h : Γ.IsBalancedComponent ψ F Cv then (basePot Cv h v : K) * f ⟨Cv, h⟩ else 0, ?_⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun η ↦ ?_
      right_inv := fun f ↦ ?_ }
  · intro e he
    have hlink : (Γ.toGraph.restrict F).IsLink (Γ.edge e) (Γ.src e) (Γ.tgt e) :=
      ⟨he, Γ.toGraph_isLink_edge_src_tgt e⟩
    have hCeq : (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e) (by simp) =
        (Γ.toGraph.restrict F).connectedComponentOf (Γ.tgt e) (by simp) :=
      (Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simp) (by simp)).mpr
        hlink.reachable
    dsimp only; rw [← hCeq]
    set Cs := (Γ.toGraph.restrict F).connectedComponentOf (Γ.src e) (by simp)
    by_cases hbal : Γ.IsBalancedComponent ψ F Cs
    · simp only [hbal, ↓reduceDIte]
      have hs : Γ.src e ∈ V(Cs.val) := Graph.mem_vertexSet_connectedComponentOf_self (by simp)
      rw [← mul_assoc, ← Units.val_mul, basePot_fac Cs hbal he hs, inv_mul_cancel_right]
    · simp [hbal]
  · apply Subtype.ext; ext v; dsimp only
    set Cv := (Γ.toGraph.restrict F).connectedComponentOf v (by simp)
    have hv : v ∈ V(Cv.val) := Graph.mem_vertexSet_connectedComponentOf_self (by simp)
    by_cases hbal : Γ.IsBalancedComponent ψ F Cv
    · simp only [hbal, ↓reduceDIte]
      have hpot := Γ.harmonicSubspace_eq_potential_mul_of_mem η.property Cv
        (fun e he hs ↦ basePot_fac Cv hbal he hs) (baseVert_mem Cv) hv
      rw [basePot_self Cv hbal, inv_one, mul_one] at hpot; exact hpot.symm
    · simp only [hbal, ↓reduceDIte]
      exact (Γ.harmonicSubspace_eq_zero_of_not_isBalancedComponent η.property Cv hbal hv).symm
  · ext ⟨C, hC⟩; dsimp only
    have hCeq : (Γ.toGraph.restrict F).connectedComponentOf (baseVert C) (by simp) = C :=
      Graph.ConnectedComponent.eq_of_mem_of_mem
        (Graph.mem_vertexSet_connectedComponentOf_self (by simp)) (baseVert_mem C)
    simp only [hCeq, hC, ↓reduceDIte, basePot_self C hC, Units.val_one, one_mul]

@[simp]
theorem harmonicSubspaceEquiv_apply [IsDomain K] {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) (η : Γ.harmonicSubspace ψ F)
    (C : {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C}) :
    Γ.harmonicSubspaceEquiv hψ F η C = η.val (Classical.choose C.val.property.nonempty) := rfl

end HarmonicSubspace

/-! ### 4. Zaslavsky's Representation Theorem for Frame Matroids -/

section ZaslavskyRepresentation

variable (Γ : SerreGraph.{u, v}) {K : Type w} [Field K]

/-- On a finite-vertex Serre graph `Γ`, the `K`-dimension of `harmonicSubspace ψ F` equals the
balanced component count `Γ.balancedComponentCount ψ F`. -/
theorem finrank_harmonicSubspace_eq [Finite Γ.V] {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) :
    Module.finrank K ↥(Γ.harmonicSubspace ψ F) = Γ.balancedComponentCount ψ F := by
  have : Finite V(Γ.toGraph.restrict F) := by
    rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
  have : Finite (Γ.toGraph.restrict F).ConnectedComponent := inferInstance
  let _ : Fintype {C : (Γ.toGraph.restrict F).ConnectedComponent // Γ.IsBalancedComponent ψ F C} :=
    Fintype.ofFinite _
  rw [(Γ.harmonicSubspaceEquiv hψ F).finrank_eq, Module.finrank_pi,
    balancedComponentCount_def, Nat.card_eq_fintype_card]

private noncomputable def dualFinsuppEquiv : (Γ.V → K) ≃ₗ[K] Module.Dual K (Γ.V →₀ K) where
  toFun η := Finsupp.linearCombination K η
  invFun φ v := φ (Finsupp.single v 1)
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  left_inv _ := by ext v; simp
  right_inv _ := by ext v; simp

private noncomputable def harmonicEquivDualAnn {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (F : Set Γ.Edge) :
    Γ.harmonicSubspace ψ F ≃ₗ[K] (span K (Γ.gainEdgeVec ψ '' F)).dualAnnihilator :=
  (dualFinsuppEquiv Γ (K := K)).submoduleMap (Γ.harmonicSubspace ψ F) |>.trans <|
    LinearEquiv.ofEq _ _ <| by
      ext φ; simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator]
      refine ⟨?_, ?_⟩
      · rintro ⟨η, hη, rfl⟩ x hx
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
          (fun _ _ _ h₁ ↦ by rw [map_smul, h₁, smul_zero]) hx
        rintro _ ⟨q, hqF, rfl⟩
        exact (Γ.mem_harmonicSubspace_iff_forall_edge hψ).mp hη q hqF
      · intro hφ
        refine ⟨(dualFinsuppEquiv Γ (K := K)).symm φ, ?_,
          (dualFinsuppEquiv Γ (K := K)).apply_symm_apply φ⟩
        rw [Γ.mem_harmonicSubspace_iff_forall_edge hψ]
        intro q hqF
        exact (DFunLike.congr_fun ((dualFinsuppEquiv Γ (K := K)).apply_symm_apply φ)
          (Γ.gainEdgeVec ψ q)).trans (hφ (Γ.gainEdgeVec ψ q) (subset_span ⟨q, hqF, rfl⟩))

/-- **Rank-Nullity for Gain-Incidence Spans**: on a finite-vertex Serre graph `Γ`,
`finrank (span K (gainEdgeVec ψ '' F)) + balancedComponentCount ψ F = Nat.card Γ.V`. -/
theorem finrank_span_gainEdgeVec_add_balancedComponentCount [Finite Γ.V] {ψ : Γ.E → Kˣ}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) :
    Module.finrank K ↥(span K (Γ.gainEdgeVec ψ '' F)) + Γ.balancedComponentCount ψ F =
      Nat.card Γ.V := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let S : Subspace K (Γ.V →₀ K) := span K (Γ.gainEdgeVec ψ '' F)
  have hdim : Module.finrank K (Γ.V →₀ K) = Nat.card Γ.V := by
    rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rwa [← (harmonicEquivDualAnn Γ hψ F).finrank_eq, Γ.finrank_harmonicSubspace_eq hψ F,
    hdim] at hann

/-- **Zaslavsky Rank Identity**: on a finite-vertex Serre graph `Γ`, the `K`-dimension of the
span of `Γ.gainEdgeVec ψ '' F` equals Zaslavsky's frame rank `Γ.frameRank ψ F`. -/
theorem finrank_span_gainEdgeVec_eq_frameRank [Finite Γ.V] {ψ : Γ.E → Kˣ}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) :
    Module.finrank K ↥(span K (Γ.gainEdgeVec ψ '' F)) = Γ.frameRank ψ F := by
  have h1 := Γ.finrank_span_gainEdgeVec_add_balancedComponentCount hψ F
  have h2 := Γ.balancedComponentCount_add_frameRank ψ F
  omega

/-- The rank function of `Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ` equals
`Γ.frameRank ψ` on every subset `F : Set Γ.Edge` (assuming only `[Finite Γ.V]`). -/
theorem vectorMatroid_gainEdgeVec_rk_eq [Finite Γ.V] {ψ : Γ.E → Kˣ}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) :
    (Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ).rk F = Γ.frameRank ψ F := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  have h := Matroid.vectorMatroid_rk_eq_finrank K (Γ.gainEdgeVec ψ) Set.univ F
  rw [inter_univ] at h; exact h.trans (Γ.finrank_span_gainEdgeVec_eq_frameRank hψ F)

/-- Replacing `Γ.gainEdgeVec ψ` with any section `rep : Γ.Edge → Γ.E`
(`∀ q ∈ E, Γ.edge (rep q) = q`) leaves `Matroid.vectorMatroid` unchanged. -/
theorem vectorMatroid_gainDartVec_section_eq {ψ : Γ.E → Kˣ} (hψ : Γ.IsGainAssignment ψ)
    (E : Set Γ.Edge) (rep : Γ.Edge → Γ.E) (hrep : ∀ q ∈ E, Γ.edge (rep q) = q) :
    Matroid.vectorMatroid K (fun q ↦ Γ.gainDartVec ψ (rep q)) E =
      Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) E :=
  Matroid.vectorMatroid_eq_of_exists_unit_smul fun q hqE ↦
    Γ.exists_unit_smul_gainDartVec_eq hψ ((Γ.edge_chooseDart q).trans (hrep q hqE).symm)

/-- **Frame Independence via Linear Independence**: on any finite-vertex Serre graph `Γ` (even with
infinitely many edges), `Γ.IsFrameIndep ψ F ↔ LinearIndepOn K (Γ.gainEdgeVec ψ) F`. -/
theorem isFrameIndep_iff_linearIndepOn_gainEdgeVec [Finite Γ.V] {ψ : Γ.E → Kˣ}
    (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) :
    Γ.IsFrameIndep ψ F ↔ LinearIndepOn K (Γ.gainEdgeVec ψ) F := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let N := Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ
  have hind_iff : N.Indep F ↔ LinearIndepOn K (Γ.gainEdgeVec ψ) F := by
    rw [show N = Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ from rfl,
      Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ F)]
  rw [← hind_iff]
  refine ⟨fun hF ↦ ?_, fun hInd ↦ ?_⟩
  · have hFfin : F.Finite := hF.finite
    have hrk : N.rk F = F.ncard := by
      rw [Γ.vectorMatroid_gainEdgeVec_rk_eq hψ F]
      exact (Γ.frameRank_eq_ncard_iff_isFrameIndep hψ hFfin).mpr hF
    rw [← N.nullity_eq_zero_iff_indep (subset_univ F) hFfin, Matroid.nullity_def,
      show N.E = Set.univ from rfl, inter_univ, hrk, Nat.sub_self]
  · have hFfin : F.Finite := Matroid.Indep.isRkFinite_iff_finite (M := N) hInd |>.mp
      (Matroid.vectorMatroid_isRkFinite K (Γ.gainEdgeVec ψ) Set.univ F)
    rw [← Γ.frameRank_eq_ncard_iff_isFrameIndep hψ hFfin, ← Γ.vectorMatroid_gainEdgeVec_rk_eq hψ F]
    exact Matroid.Indep.rk_eq_ncard (M := N) hInd

/-- **Zaslavsky's Vector-Matroid Representation Theorem**: for any finite Serre graph `Γ` and
`Kˣ`-gain assignment `ψ` over a field `K`, `Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ`
equals Zaslavsky's frame matroid `Γ.frameMatroid ψ hψ`. -/
theorem vectorMatroid_gainEdgeVec_eq_frameMatroid [Finite Γ.V] [Finite Γ.E]
    (ψ : Γ.E → Kˣ) (hψ : Γ.IsGainAssignment ψ) :
    Matroid.vectorMatroid K (Γ.gainEdgeVec ψ) Set.univ = Γ.frameMatroid ψ hψ := by
  refine Matroid.ext_indep rfl fun F _ ↦ ?_
  rw [Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ F),
    Γ.frameMatroid_indep_iff ψ hψ, Γ.isFrameIndep_iff_linearIndepOn_gainEdgeVec hψ F]

/-- A subset `F : Set Γ.Edge` is independent in `Γ.frameMatroid ψ hψ` if and only if
`Γ.gainEdgeVec ψ` is `K`-linearly independent on `F`. -/
theorem frameMatroid_indep_iff_linearIndepOn_gainEdgeVec [Finite Γ.V] [Finite Γ.E]
    (ψ : Γ.E → Kˣ) (hψ : Γ.IsGainAssignment ψ) (F : Set Γ.Edge) :
    (Γ.frameMatroid ψ hψ).Indep F ↔ LinearIndepOn K (Γ.gainEdgeVec ψ) F := by
  rw [Γ.frameMatroid_indep_iff ψ hψ, Γ.isFrameIndep_iff_linearIndepOn_gainEdgeVec hψ F]

/-- **Zaslavsky Representability Theorem**: for every finite Serre graph `Γ` and `Kˣ`-gain
assignment `ψ` over a field `K`, `Γ.frameMatroid ψ hψ` is linearly representable over `K`. -/
theorem frameMatroid_isRepresentableOver [Finite Γ.V] [Finite Γ.E]
    (ψ : Γ.E → Kˣ) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.frameMatroid ψ hψ).IsRepresentableOver K :=
  Matroid.IsRepresentableOver.of_vectorMatroid
    (Γ.vectorMatroid_gainEdgeVec_eq_frameMatroid ψ hψ).symm

end ZaslavskyRepresentation

/-! ### 5. Directed Multigraph Constructor and Gain Transport -/

section OfDirected

variable {V : Type u} {E : Type v}

/-- Construct a `SerreGraph` from an oriented multigraph `(V, E, src, tgt)` by adjoining a
reversed dart `(e, false)` for every forward dart `(e, true)`. -/
def ofDirected (src tgt : E → V) : SerreGraph.{u, v} where
  V := V
  E := E × Bool
  src d := if d.2 then src d.1 else tgt d.1
  rev d := (d.1, !d.2)
  rev_rev := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  rev_ne := fun ⟨_, b⟩ ↦ by cases b <;> simp

@[simp, grind =] theorem ofDirected_rev (src tgt : E → V) (d : E × Bool) :
    (ofDirected src tgt).rev d = (d.1, !d.2) := rfl

@[simp, grind =] theorem ofDirected_src_true (src tgt : E → V) (e : E) :
    (ofDirected src tgt).src (e, true) = src e := rfl

@[simp, grind =] theorem ofDirected_src_false (src tgt : E → V) (e : E) :
    (ofDirected src tgt).src (e, false) = tgt e := rfl

@[simp, grind =] theorem ofDirected_tgt_true (src tgt : E → V) (e : E) :
    (ofDirected src tgt).tgt (e, true) = tgt e := rfl

@[simp, grind =] theorem ofDirected_tgt_false (src tgt : E → V) (e : E) :
    (ofDirected src tgt).tgt (e, false) = src e := rfl

/-- If `V` is finite, `(ofDirected src tgt).V` is finite. -/
instance instFiniteOfDirectedV (src tgt : E → V) [Finite V] : Finite (ofDirected src tgt).V :=
  ‹Finite V›

/-- If `E` is finite, `(ofDirected src tgt).E` is finite. -/
instance instFiniteOfDirectedE (src tgt : E → V) [Finite E] : Finite (ofDirected src tgt).E :=
  inferInstanceAs (Finite (E × Bool))

/-- Explicit bijection `(ofDirected src tgt).Edge ≃ E` identifying reversal pairs
`{(e, true), (e, false)}` with the original directed edge type `E`. -/
noncomputable def ofDirectedEdgeEquiv (src tgt : E → V) : (ofDirected src tgt).Edge ≃ E where
  toFun q := ((ofDirected src tgt).chooseDart q).1
  invFun e := (ofDirected src tgt).edge (e, true)
  left_inv q := by
    change (ofDirected src tgt).edge (((ofDirected src tgt).chooseDart q).1, true) = q
    have hd := (ofDirected src tgt).edge_chooseDart q
    rcases heq : (ofDirected src tgt).chooseDart q with ⟨e, b⟩
    rw [heq] at hd
    cases b
    · rw [← hd]; exact ((ofDirected src tgt).edge_rev (e, true)).symm
    · exact hd
  right_inv e := by
    rcases ((ofDirected src tgt).edge_eq_iff _ (e, true)).mp
      ((ofDirected src tgt).edge_chooseDart ((ofDirected src tgt).edge (e, true))) with h | h
    · exact congrArg Prod.fst h
    · simpa [ofDirected_rev] using congrArg Prod.fst h

@[simp, grind =]
theorem ofDirectedEdgeEquiv_apply_edge (src tgt : E → V) (d : E × Bool) :
    ofDirectedEdgeEquiv src tgt ((ofDirected src tgt).edge d) = d.1 := by
  dsimp only [ofDirectedEdgeEquiv]
  rcases ((ofDirected src tgt).edge_eq_iff _ d).mp
    ((ofDirected src tgt).edge_chooseDart ((ofDirected src tgt).edge d)) with h | h
  · exact congrArg Prod.fst h
  · simpa [ofDirected_rev] using congrArg Prod.fst h

@[simp, grind =]
theorem ofDirectedEdgeEquiv_symm_apply (src tgt : E → V) (e : E) :
    (ofDirectedEdgeEquiv src tgt).symm e = (ofDirected src tgt).edge (e, true) := rfl

/-- Extend a forward-edge gain map `g : E → G` to a dart gain map on `E × Bool` assigning `g e` to
`(e, true)` and `(g e)⁻¹` to `(e, false)`. -/
def ofDirectedGain {G : Type w} [Group G] (g : E → G) : E × Bool → G :=
  fun d ↦ if d.2 then g d.1 else (g d.1)⁻¹

theorem ofDirectedGain_def {G : Type w} [Group G] (g : E → G) (d : E × Bool) :
    ofDirectedGain g d = if d.2 then g d.1 else (g d.1)⁻¹ := rfl

@[simp, grind =] theorem ofDirectedGain_true {G : Type w} [Group G] (g : E → G) (e : E) :
    ofDirectedGain g (e, true) = g e := rfl

@[simp, grind =] theorem ofDirectedGain_false {G : Type w} [Group G] (g : E → G) (e : E) :
    ofDirectedGain g (e, false) = (g e)⁻¹ := rfl

/-- `ofDirectedGain g` is always a valid `G`-gain assignment on `ofDirected src tgt`. -/
theorem isGainAssignment_ofDirectedGain {G : Type w} [Group G] (src tgt : E → V) (g : E → G) :
    (ofDirected src tgt).IsGainAssignment (ofDirectedGain g) := by
  rintro ⟨e, _ | _⟩ <;> simp [ofDirectedGain]

/-- Direct gain-incidence vector of a directed edge `e : E` in `V →₀ K`:
`g(e) • δ_{tgt e} - δ_{src e}`. -/
noncomputable def directedGainVec {K : Type w} [Ring K] (src tgt : E → V) (g : E → Kˣ)
    (e : E) : V →₀ K :=
  Finsupp.single (tgt e) (g e : K) - Finsupp.single (src e) (1 : K)

theorem directedGainVec_def {K : Type w} [Ring K] (src tgt : E → V) (g : E → Kˣ) (e : E) :
    directedGainVec src tgt g e =
      Finsupp.single (tgt e) (g e : K) - Finsupp.single (src e) (1 : K) := rfl

@[simp, grind =]
theorem directedGainVec_eq_gainDartVec {K : Type w} [Ring K] (src tgt : E → V)
    (g : E → Kˣ) (e : E) :
    directedGainVec src tgt g e = (ofDirected src tgt).gainDartVec (ofDirectedGain g) (e, true) :=
  rfl

/-- Transporting the frame matroid of `ofDirected src tgt` along `ofDirectedEdgeEquiv` yields the
exact vector matroid `Matroid.vectorMatroid K (directedGainVec src tgt g) Set.univ` on `E`. -/
theorem ofDirected_frameMatroid_mapEquiv_eq_vectorMatroid {K : Type w} [Field K]
    [Finite V] [Finite E] (src tgt : E → V) (g : E → Kˣ) :
    ((ofDirected src tgt).frameMatroid (ofDirectedGain g)
      (isGainAssignment_ofDirectedGain src tgt g)).mapEquiv (ofDirectedEdgeEquiv src tgt) =
      Matroid.vectorMatroid K (directedGainVec src tgt g) Set.univ := by
  let Γ := ofDirected src tgt
  let ψ : Γ.E → Kˣ := ofDirectedGain g
  let hψ : Γ.IsGainAssignment ψ := isGainAssignment_ofDirectedGain src tgt g
  rw [(Γ.vectorMatroid_gainEdgeVec_eq_frameMatroid ψ hψ).symm, Matroid.vectorMatroid_mapEquiv,
    Equiv.image_eq_preimage_symm, preimage_univ]
  exact Matroid.vectorMatroid_eq_of_exists_unit_smul fun e _ ↦
    Γ.exists_unit_smul_gainEdgeVec_gainDartVec hψ (e, true)

/-- Bundled matroid isomorphism between the frame matroid of `ofDirected src tgt` and the vector
matroid of `directedGainVec src tgt g` on `E`. -/
noncomputable def ofDirectedFrameMatroidIso {K : Type w} [Field K]
    [Finite V] [Finite E] (src tgt : E → V) (g : E → Kˣ) :
    ((ofDirected src tgt).frameMatroid (ofDirectedGain g)
      (isGainAssignment_ofDirectedGain src tgt g)).Iso
      (Matroid.vectorMatroid K (directedGainVec src tgt g) Set.univ) :=
  Matroid.Iso.ofEquiv (ofDirected_frameMatroid_mapEquiv_eq_vectorMatroid src tgt g)

/-- Restriction of the transported `ofDirected` frame matroid to any edge subset `S : Set E`
equals `Matroid.vectorMatroid K (directedGainVec src tgt g) S`. -/
theorem ofDirected_frameMatroid_mapEquiv_restrict {K : Type w} [Field K]
    [Finite V] [Finite E] (src tgt : E → V) (g : E → Kˣ) (S : Set E) :
    (((ofDirected src tgt).frameMatroid (ofDirectedGain g)
      (isGainAssignment_ofDirectedGain src tgt g)).mapEquiv
        (ofDirectedEdgeEquiv src tgt)).restrict S =
      Matroid.vectorMatroid K (directedGainVec src tgt g) S := by
  rw [ofDirected_frameMatroid_mapEquiv_eq_vectorMatroid,
    Matroid.vectorMatroid_restrict K (directedGainVec src tgt g) (subset_univ S)]

end OfDirected

/-! ### 6. Concrete Positive and Negative Witnesses over `ℚ` -/

section Witnesses

/-- Mixed `ℚˣ`-gain assignment on `SerreGraph.rose (Fin 2)` assigning `-1` to petal `0`
(unbalanced loop) and `1` to petal `1` (balanced loop). -/
def roseMixedRatGain : (rose (Fin 2)).E → ℚˣ := fun e ↦ if e.1 = 0 then -1 else 1

theorem roseMixedRatGain_def :
    roseMixedRatGain = fun e : (rose (Fin 2)).E ↦ if e.1 = 0 then (-1 : ℚˣ) else 1 := rfl

@[simp, grind =] theorem roseMixedRatGain_apply (e : (rose (Fin 2)).E) :
    roseMixedRatGain e = if e.1 = 0 then -1 else 1 := rfl

/-- `roseMixedRatGain` is a valid `ℚˣ`-gain assignment on `SerreGraph.rose (Fin 2)`. -/
theorem isGainAssignment_roseMixedRatGain : (rose (Fin 2)).IsGainAssignment roseMixedRatGain := by
  rintro ⟨a, b⟩; fin_cases a <;> cases b <;> simp [roseMixedRatGain]

/-- **Rose Loop Separation Witness**: on `SerreGraph.rose (Fin 2)` over `ℚ`, the balanced loop
`roseLoopEdge 1` has `gainEdgeVec = 0` (dependent), whereas the unbalanced loop `roseLoopEdge 0`
has `gainEdgeVec ≠ 0` (independent), and the frame matroid is `ℚ`-representable. -/
theorem roseMixedRatGain_loop_witness :
    let Γ := rose (Fin 2)
    let M := Γ.frameMatroid roseMixedRatGain isGainAssignment_roseMixedRatGain
    Γ.gainEdgeVec roseMixedRatGain (roseLoopEdge 1) = 0 ∧
      Γ.gainEdgeVec roseMixedRatGain (roseLoopEdge 0) ≠ 0 ∧
      ¬ M.Indep {roseLoopEdge 1} ∧ M.Indep {roseLoopEdge 0} ∧ M.IsRepresentableOver ℚ := by
  dsimp only
  let Γ := rose (Fin 2)
  have hloop0 : Γ.src ((0, true) : Γ.E) = Γ.tgt ((0, true) : Γ.E) := rfl
  have hloop1 : Γ.src ((1, true) : Γ.E) = Γ.tgt ((1, true) : Γ.E) := rfl
  have hne0 : roseMixedRatGain ((0, true) : Γ.E) ≠ 1 := fun h ↦ by
    have hval := congrArg Units.val h; norm_num [roseMixedRatGain] at hval
  have heq1 : roseMixedRatGain ((1, true) : Γ.E) = 1 := by simp [roseMixedRatGain]
  refine ⟨(Γ.gainEdgeVec_of_loop_eq_zero_iff isGainAssignment_roseMixedRatGain hloop1).mpr heq1,
    fun h0 ↦ hne0 ((Γ.gainEdgeVec_of_loop_eq_zero_iff isGainAssignment_roseMixedRatGain hloop0).mp
      h0), ?_, ?_,
    Γ.frameMatroid_isRepresentableOver roseMixedRatGain isGainAssignment_roseMixedRatGain⟩
  · rw [roseLoopEdge_def, Γ.frameMatroid_indep_singleton_of_loop_iff roseMixedRatGain
      isGainAssignment_roseMixedRatGain hloop1]; exact not_not.mpr heq1
  · rw [roseLoopEdge_def, Γ.frameMatroid_indep_singleton_of_loop_iff roseMixedRatGain
      isGainAssignment_roseMixedRatGain hloop0]; exact hne0

/-- 2-vertex, 2-edge dipole Serre graph with vertex type `Bool` (`Nontrivial`) and two parallel
edges `Fin 2` (`Nontrivial`) directed from `false` to `true`. -/
def dipoleGraph : SerreGraph.{0, 0} :=
  ofDirected (V := Bool) (E := Fin 2) (fun _ ↦ false) (fun _ ↦ true)

/-- The vertex type of `dipoleGraph` is finite (`Bool`). -/
instance instFiniteDipoleGraphV : Finite dipoleGraph.V := inferInstanceAs (Finite Bool)

/-- The dart type of `dipoleGraph` is finite (`Fin 2 × Bool`). -/
instance instFiniteDipoleGraphE : Finite dipoleGraph.E := inferInstanceAs (Finite (Fin 2 × Bool))

/-- The vertex type of `dipoleGraph` is nontrivial (`Bool`). -/
instance instNontrivialDipoleGraphV : Nontrivial dipoleGraph.V := inferInstanceAs (Nontrivial Bool)

/-- The geometric edge type of `dipoleGraph` is nontrivial (`Fin 2`). -/
instance instNontrivialDipoleGraphEdge : Nontrivial dipoleGraph.Edge :=
  (ofDirectedEdgeEquiv (V := Bool) (E := Fin 2) (fun _ ↦ false) (fun _ ↦ true)).nontrivial

/-- Balanced `ℚˣ`-gain on `dipoleGraph`: both parallel edges carry gain `1`. -/
def dipoleBalancedGain : Fin 2 → ℚˣ := fun _ ↦ 1

theorem dipoleBalancedGain_def : dipoleBalancedGain = fun _ : Fin 2 ↦ (1 : ℚˣ) := rfl

@[simp, grind =] theorem dipoleBalancedGain_apply (i : Fin 2) : dipoleBalancedGain i = 1 := rfl

/-- Unbalanced `ℚˣ`-gain on `dipoleGraph`: edge `0` has gain `1` and edge `1` has gain `-1`. -/
def dipoleUnbalancedGain : Fin 2 → ℚˣ := fun i ↦ if i = 0 then 1 else -1

theorem dipoleUnbalancedGain_def :
    dipoleUnbalancedGain = fun i : Fin 2 ↦ if i = 0 then (1 : ℚˣ) else -1 := rfl

@[simp, grind =] theorem dipoleUnbalancedGain_apply (i : Fin 2) :
    dipoleUnbalancedGain i = if i = 0 then 1 else -1 := rfl

/-- **Nontrivial 2-Vertex Dipole Separation Witness**: on `dipoleGraph` over `ℚ`, the balanced
gain `(1, 1)` yields dependent parallel edges of rank `1` (`finrank harmonicSubspace = 1`),
whereas the unbalanced gain `(1, -1)` yields linearly independent edges of rank `2`
(`finrank harmonicSubspace = 0`), with both frame matroids `ℚ`-representable. -/
theorem dipole_frame_separation_witness :
    let src : Fin 2 → Bool := fun _ ↦ false
    let tgt : Fin 2 → Bool := fun _ ↦ true
    let ψBal := ofDirectedGain dipoleBalancedGain
    let hBal := isGainAssignment_ofDirectedGain src tgt dipoleBalancedGain
    let ψUnbal := ofDirectedGain dipoleUnbalancedGain
    let hUnbal := isGainAssignment_ofDirectedGain src tgt dipoleUnbalancedGain
    (¬ LinearIndepOn ℚ (directedGainVec src tgt dipoleBalancedGain) Set.univ ∧
      dipoleGraph.frameRank ψBal Set.univ = 1 ∧
      Module.finrank ℚ ↥(dipoleGraph.harmonicSubspace ψBal Set.univ) = 1 ∧
      (dipoleGraph.frameMatroid ψBal hBal).IsRepresentableOver ℚ) ∧
    (LinearIndepOn ℚ (directedGainVec src tgt dipoleUnbalancedGain) Set.univ ∧
      dipoleGraph.frameRank ψUnbal Set.univ = 2 ∧
      Module.finrank ℚ ↥(dipoleGraph.harmonicSubspace ψUnbal Set.univ) = 0 ∧
      (dipoleGraph.frameMatroid ψUnbal hUnbal).IsRepresentableOver ℚ) := by
  dsimp only
  let src : Fin 2 → Bool := fun _ ↦ false
  let tgt : Fin 2 → Bool := fun _ ↦ true
  let ψBal : dipoleGraph.E → ℚˣ := ofDirectedGain dipoleBalancedGain
  let hBal : dipoleGraph.IsGainAssignment ψBal :=
    isGainAssignment_ofDirectedGain src tgt dipoleBalancedGain
  let ψUnbal : dipoleGraph.E → ℚˣ := ofDirectedGain dipoleUnbalancedGain
  let hUnbal : dipoleGraph.IsGainAssignment ψUnbal :=
    isGainAssignment_ofDirectedGain src tgt dipoleUnbalancedGain
  have hBal_dep : ¬ LinearIndepOn ℚ (directedGainVec src tgt dipoleBalancedGain) Set.univ :=
    fun hli ↦ (show (⟨0, mem_univ _⟩ : (Set.univ : Set (Fin 2))) ≠ ⟨1, mem_univ _⟩ by decide)
      (hli.injective (rfl : directedGainVec src tgt dipoleBalancedGain 0 =
        directedGainVec src tgt dipoleBalancedGain 1))
  have hBal_harm : Module.finrank ℚ ↥(dipoleGraph.harmonicSubspace ψBal Set.univ) = 1 := by
    let e : dipoleGraph.harmonicSubspace ψBal Set.univ ≃ₗ[ℚ] ℚ :=
      { toFun := fun η ↦ η.val false
        invFun := fun c ↦ ⟨fun _ ↦ c, by rintro ⟨i, b⟩ _; fin_cases i <;> cases b <;> simp [ψBal]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun η ↦ by
          apply Subtype.ext; ext v; cases v
          · rfl
          · have h0 := η.property (0, true) (mem_univ _)
            change (1 : ℚ) * η.val true = η.val false at h0; simpa using h0.symm
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hcardV : Nat.card dipoleGraph.V = 2 := by change Nat.card Bool = 2; simp
  have hBal_rk : dipoleGraph.frameRank ψBal Set.univ = 1 := by
    have := dipoleGraph.finrank_harmonicSubspace_eq hBal Set.univ
    have := dipoleGraph.balancedComponentCount_add_frameRank ψBal Set.univ; omega
  have hUnbal_harm : Module.finrank ℚ ↥(dipoleGraph.harmonicSubspace ψUnbal Set.univ) = 0 := by
    suffices hbot : dipoleGraph.harmonicSubspace ψUnbal Set.univ = ⊥ by rw [hbot, finrank_bot]
    rw [eq_bot_iff]; intro η hη; change η = 0
    have h0 := hη (0, true) (mem_univ _); have h1 := hη (1, true) (mem_univ _)
    change (1 : ℚ) * η true = η false at h0; change (-1 : ℚ) * η true = η false at h1
    have htrue : η true = 0 := by linarith
    have hfalse : η false = 0 := by linarith
    ext v; cases v
    · exact hfalse
    · exact htrue
  have hUnbal_rk : dipoleGraph.frameRank ψUnbal Set.univ = 2 := by
    have := dipoleGraph.finrank_harmonicSubspace_eq hUnbal Set.univ
    have := dipoleGraph.balancedComponentCount_add_frameRank ψUnbal Set.univ; omega
  have hUnbal_ind : LinearIndepOn ℚ (directedGainVec src tgt dipoleUnbalancedGain) Set.univ := by
    have heqv := ofDirected_frameMatroid_mapEquiv_eq_vectorMatroid src tgt dipoleUnbalancedGain
    have hcardE : (Set.univ : Set dipoleGraph.Edge).ncard = 2 := by
      rw [Set.ncard_univ, show dipoleGraph = ofDirected src tgt from rfl,
        Nat.card_congr (ofDirectedEdgeEquiv src tgt)]; simp
    have hInd_frame : (dipoleGraph.frameMatroid ψUnbal hUnbal).Indep Set.univ := by
      rw [dipoleGraph.frameMatroid_indep_iff ψUnbal hUnbal,
        ← dipoleGraph.frameRank_eq_ncard_iff_isFrameIndep hUnbal finite_univ, hUnbal_rk, hcardE]
    have hInd_vec : (Matroid.vectorMatroid ℚ (directedGainVec src tgt dipoleUnbalancedGain)
        Set.univ).Indep Set.univ := by
      rw [← heqv, Matroid.mapEquiv_indep_iff, Equiv.image_eq_preimage_symm, preimage_univ]
      exact hInd_frame
    exact (Matroid.vectorMatroid_indep_iff_linearIndepOn.mp hInd_vec).2
  exact ⟨⟨hBal_dep, hBal_rk, hBal_harm, dipoleGraph.frameMatroid_isRepresentableOver ψBal hBal⟩,
    ⟨hUnbal_ind, hUnbal_rk, hUnbal_harm,
      dipoleGraph.frameMatroid_isRepresentableOver ψUnbal hUnbal⟩⟩

end Witnesses

end TauCeti.SerreGraph
