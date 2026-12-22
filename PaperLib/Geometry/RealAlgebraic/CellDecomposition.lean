module

public import TauCeti.Geometry.RealAlgebraic.CAD.Lazard.Existence
public import TauCeti.Geometry.RealAlgebraic.Nash.Inverse
public import TauCeti.Geometry.RealAlgebraic.Nash.Submanifold
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.RealAlgebraic.Nash.Comp

/-!
# Nash Submanifolds, Nash Diffeomorphisms, and Open-Cube Cell Decomposition

This module develops embedded Nash submanifolds `RealAlgebraic.IsNashSubmanifold`, Nash
diffeomorphisms `RealAlgebraic.IsNashDiffeomorphismOn` / `RealAlgebraic.IsNashDiffeomorphic`, and
the open-hypercube Nash cell decomposition of semialgebraic sets in $\mathbb{R}^n$
(Bochnak–Coste–Roy, *Real Algebraic Geometry*, Proposition 2.9.10):

- **Open hypercubes and centered Nash charts** (`RealAlgebraic.openCube`,
  `RealAlgebraic.IsNashChart`, `RealAlgebraic.IsNashSubmanifold`): a $d$-dimensional Nash
  submanifold $M \subseteq \mathbb{R}^n$ is a nonempty semialgebraic subset with $d \le n$
  admitting around every $x \in M$ an open partial homeomorphism $e$ of $\mathbb{R}^n$ with open
  semialgebraic source and target, $e(x) = 0$, semialgebraic graphs, and real-analytic forward
  and inverse maps straightening $M \cap e.\text{source}$ to $(\mathbb{R}^d \times \{0\}) \cap
  e.\text{target}$.
- **Nash diffeomorphisms and immersion straightening** (`RealAlgebraic.IsNashDiffeomorphismOn`,
  `RealAlgebraic.IsNashDiffeomorphic`, `RealAlgebraic.exists_isNashChart_of_injective_fderiv`,
  `RealAlgebraic.isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen`):
  equivalence-relation closure, real-analyticity and non-singularity on open domains,
  semialgebraic dimension agreement $\dim(M) = d$, and construction of centered Nash charts for
  images of open semialgebraic domains under Nash embeddings with analytic left inverses.
- **Open-cube Nash cell decomposition** (`RealAlgebraic.exists_isCAD_nash_openCube`,
  `TauCeti.IsSemialgebraic.exists_nash_openCube_partition`): every finite polynomial family in
  $\mathbb{R}[X_1, \dots, X_n]$ admits a sign-invariant cylindrical algebraic decomposition whose
  cells are Nash submanifolds Nash-diffeomorphic to open hypercubes $(-1, 1)^d$, and consequently
  every semialgebraic set $A \subseteq \mathbb{R}^n$ is a finite pairwise-disjoint union of Nash
  submanifolds $M_i$ Nash-diffeomorphic to $(-1, 1)^{d_i}$.

## Main declarations

- `RealAlgebraic.openCube`: the standard open hypercube $(-1, 1)^d \subseteq \mathbb{R}^d$.
- `RealAlgebraic.IsNashChart`, `RealAlgebraic.IsNashSubmanifold`: Nash straightening charts and
  $d$-dimensional Nash submanifolds in $\mathbb{R}^n$.
- `RealAlgebraic.IsNashDiffeomorphismOn`, `RealAlgebraic.IsNashDiffeomorphic`: Nash diffeomorphisms
  and Nash diffeomorphism equivalence between subsets of real coordinate spaces.
- `RealAlgebraic.isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen`: image of a nonempty
  open semialgebraic domain under a Nash map with an analytic left inverse is a Nash submanifold
  Nash-diffeomorphic to the domain.
- `RealAlgebraic.exists_isCAD_nash_openCube`: sign-invariant cylindrical algebraic decomposition
  into Nash cells Nash-diffeomorphic to open hypercubes.
- `TauCeti.IsSemialgebraic.exists_nash_openCube_partition`: Bochnak–Coste–Roy Proposition 2.9.10
  decomposing any semialgebraic subset $A \subseteq \mathbb{R}^n$ into finitely many pairwise
  disjoint Nash submanifolds Nash-diffeomorphic to open hypercubes.

## References

* Dimitrios Vavitsas, Konstantinos Zarvalis, *Non-cyclicity and polynomials in Dirichlet-type
  spaces of the unit ball*, arXiv:2405.03020 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MvPolynomial Set TauCeti Topology

namespace RealAlgebraic

/-! ### Open hypercubes in $\mathbb{R}^d$ -/

section OpenCube

/-- The standard open hypercube $(-1, 1)^d \subseteq \mathbb{R}^d$ (`Fin d → ℝ`). -/
@[expose] def openCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ fun _ ↦ Ioo (-1 : ℝ) 1

/-- Explicit set-builder formula for `RealAlgebraic.openCube`. -/
theorem openCube_def (d : ℕ) : openCube d = Set.pi univ fun _ ↦ Ioo (-1 : ℝ) 1 :=
  rfl

/-- Coordinatewise membership characterization for `RealAlgebraic.openCube`. -/
@[simp, grind =]
theorem mem_openCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ openCube d ↔ ∀ i : Fin d, -1 < x i ∧ x i < 1 := by
  simp [openCube]

/-- The origin $0 \in \mathbb{R}^d$ belongs to `openCube d`. -/
theorem zero_mem_openCube (d : ℕ) : (0 : Fin d → ℝ) ∈ openCube d := by
  simp

/-- For every $d \in \mathbb{N}$, `openCube d` is nonempty. -/
theorem openCube_nonempty (d : ℕ) : (openCube d).Nonempty :=
  ⟨0, zero_mem_openCube d⟩

/-- In dimension $0$, `openCube 0` is the whole space `Fin 0 → ℝ`. -/
@[simp]
theorem openCube_zero : openCube 0 = (univ : Set (Fin 0 → ℝ)) := by
  ext x; simp

/-- `openCube d` is open in `Fin d → ℝ`. -/
theorem isOpen_openCube (d : ℕ) : IsOpen (openCube d) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

/-- `openCube d` is a semialgebraic subset of `Fin d → ℝ`. -/
theorem isSemialgebraic_openCube (d : ℕ) : IsSemialgebraic (openCube d) := by
  have heq : openCube d = ⋂ i : Fin d,
      ({x : Fin d → ℝ | eval x (C (-1 : ℝ)) < eval x (X i)} ∩
        {x : Fin d → ℝ | eval x (X i) < eval x (C (1 : ℝ))}) := by
    ext x; simp [mem_openCube_iff]
  rw [heq]
  exact IsSemialgebraic.iInter fun i ↦
    (isSemialgebraic_eval_lt (C (-1)) (X i)).inter (isSemialgebraic_eval_lt (X i) (C 1))

/-- `openCube d` is a $d$-dimensional real-analytic submanifold of `Fin d → ℝ`. -/
theorem isAnalyticSubmanifold_openCube (d : ℕ) : IsAnalyticSubmanifold d (openCube d) :=
  (isOpen_openCube d).isAnalyticSubmanifold (openCube_nonempty d)

/-- `openCube d` has semialgebraic dimension $d$. -/
@[simp]
theorem semialgebraicDim_openCube (d : ℕ) : semialgebraicDim (openCube d) = d :=
  (isOpen_openCube d).semialgebraicDim_eq (openCube_nonempty d)

/-- Splitting coordinates along `Fin.cons` / `Fin.tail` identifies `openCube (d + 1)` with
$(-1, 1) \times (-1, 1)^d$. -/
theorem mem_openCube_succ_iff {d : ℕ} {w : Fin (d + 1) → ℝ} :
    w ∈ openCube (d + 1) ↔ w 0 ∈ Ioo (-1 : ℝ) 1 ∧ Fin.tail w ∈ openCube d := by
  rw [mem_openCube_iff, Fin.forall_fin_succ]
  simp [Fin.tail, mem_Ioo]

end OpenCube

/-! ### Centered Nash charts and Nash submanifolds -/

section NashSubmanifold

variable {m n d d' : ℕ}

/-- A *Nash chart* of $M \subseteq \mathbb{R}^n$ in dimension $d$ is an analytic straightening chart
`e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)` (`TauCeti.IsAnalyticChart d M e`) whose forward
and inverse maps have semialgebraic graphs over their open semialgebraic source and target. -/
structure IsNashChart (d : ℕ) (M : Set (Fin n → ℝ))
    (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) : Prop where
  /-- Underlying real-analytic straightening chart. -/
  isAnalyticChart : IsAnalyticChart d M e
  /-- Semialgebraicity of `e` on `e.source` (in particular `e.source` is semialgebraic). -/
  isSemialgebraicOn : IsSemialgebraicOn e e.source
  /-- Semialgebraicity of `e.symm` on `e.target` (in particular `e.target` is semialgebraic). -/
  isSemialgebraicOn_symm : IsSemialgebraicOn e.symm e.target

/-- Unfolding characterization of `TauCeti.IsNashChart`. -/
@[simp, grind =]
theorem isNashChart_iff {M : Set (Fin n → ℝ)}
    {e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} :
    IsNashChart d M e ↔
      IsAnalyticChart d M e ∧ IsSemialgebraicOn e e.source ∧
        IsSemialgebraicOn e.symm e.target :=
  ⟨fun h ↦ ⟨h.isAnalyticChart, h.isSemialgebraicOn, h.isSemialgebraicOn_symm⟩, fun h ↦ ⟨h.1, h.2.1,
    h.2.2⟩⟩

namespace IsNashChart

variable {M T U : Set (Fin n → ℝ)} {e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}

/-- A Nash chart is a Nash map on its open source. -/
theorem nashOnSubmanifold (he : IsNashChart d M e) : NashOnSubmanifold n e e.source :=
  ⟨e.open_source.analyticOnSubmanifold_iff.2 he.isAnalyticChart.analyticOnNhd,
    he.isSemialgebraicOn⟩

/-- The inverse of a Nash chart is a Nash map on its open target. -/
theorem nashOnSubmanifold_symm (he : IsNashChart d M e) :
    NashOnSubmanifold n e.symm e.target :=
  ⟨e.open_target.analyticOnSubmanifold_iff.2 he.isAnalyticChart.analyticOnNhd_symm,
    he.isSemialgebraicOn_symm⟩

/-- Forward straightening identity matching Bochnak–Coste–Roy Definition 2.9.9: `e.symm` maps
$(\mathbb{R}^d \times \{0\}) \cap e.\text{target}$ onto $M \cap e.\text{source}$. -/
theorem symm_image_eq (he : IsNashChart d M e) :
    e.symm '' ({y : Fin n → ℝ | ∀ i : Fin n, d ≤ i.val → y i = 0} ∩ e.target) =
      M ∩ e.source := by
  rw [inter_comm, inter_comm M]
  exact he.isAnalyticChart.isImage.symm.image_eq

/-- Restricting a Nash chart to an open semialgebraic set `U` yields a Nash chart of `M ∩ U`. -/
theorem restrOpen_inter (he : IsNashChart d M e) (hU : IsOpen U) (hUs : IsSemialgebraic U) :
    IsNashChart d (M ∩ U) (e.restrOpen U hU) := by
  have hsrc : (e.restrOpen U hU).source = e.source ∩ U := e.restrOpen_source U hU
  have hsemi : IsSemialgebraicOn (e.restrOpen U hU) (e.restrOpen U hU).source := by
    rw [e.coe_restrOpen hU, hsrc]
    exact he.isSemialgebraicOn.mono (he.isSemialgebraicOn.isSemialgebraic.inter hUs)
      inter_subset_left
  exact ⟨he.isAnalyticChart.restrOpen_inter hU, hsemi,
    (e.restrOpen U hU).toPartialEquiv.isSemialgebraicOn_symm hsemi⟩

/-- A Nash chart of `M ∩ U` whose source lies in `U` is a Nash chart of `M`. -/
theorem of_inter (he : IsNashChart d (M ∩ U) e) (hU : e.source ⊆ U) : IsNashChart d M e :=
  ⟨(isAnalyticChart_inter_iff (inter_subset_left.trans hU)).1 he.isAnalyticChart,
    he.isSemialgebraicOn, he.isSemialgebraicOn_symm⟩

end IsNashChart

/-- A subset $M \subseteq \mathbb{R}^n$ is a $d$-dimensional *Nash submanifold* if $M$ is nonempty
and semialgebraic, $d \le n$, and around every point $x \in M$ there exists a centered Nash chart
`e` with $x \in e.\text{source}$ and $e(x) = 0$ (so $\phi = e.\text{symm}$ satisfies $\phi(0) = x$
and $\phi((\mathbb{R}^d \times \{0\}) \cap \Omega) = M \cap \Omega'$). -/
structure IsNashSubmanifold (d : ℕ) (M : Set (Fin n → ℝ)) : Prop where
  /-- A Nash submanifold is nonempty. -/
  nonempty : M.Nonempty
  /-- Dimension bound $d \le n$. -/
  le : d ≤ n
  /-- Global semialgebraicity of $M \subseteq \mathbb{R}^n$. -/
  isSemialgebraic : IsSemialgebraic M
  /-- Centered Nash straightening chart at every point $x \in M$. -/
  exists_isNashChart : ∀ x ∈ M, ∃ e, x ∈ e.source ∧ e x = 0 ∧ IsNashChart d M e

/-- Unfolding characterization of `TauCeti.IsNashSubmanifold`. -/
@[simp, grind =]
theorem isNashSubmanifold_iff {M : Set (Fin n → ℝ)} :
    IsNashSubmanifold d M ↔
      M.Nonempty ∧ d ≤ n ∧ IsSemialgebraic M ∧
        ∀ x ∈ M, ∃ e, x ∈ e.source ∧ e x = 0 ∧ IsNashChart d M e :=
  ⟨fun h ↦ ⟨h.nonempty, h.le, h.isSemialgebraic, h.exists_isNashChart⟩, fun h ↦ ⟨h.1, h.2.1,
    h.2.2.1,
    h.2.2.2⟩⟩

/-- Every $d$-dimensional Nash submanifold is a $d$-dimensional real-analytic submanifold. -/
theorem IsNashSubmanifold.isAnalyticSubmanifold {M : Set (Fin n → ℝ)}
    (hM : IsNashSubmanifold d M) : IsAnalyticSubmanifold d M :=
  ⟨hM.nonempty, hM.le, fun x hx ↦
    let ⟨e, hxe, _, he⟩ := hM.exists_isNashChart x hx
    ⟨e, hxe, he.isAnalyticChart⟩⟩

/-- Every $d$-dimensional real-analytic submanifold `S ⊆ ℝⁿ` has `semialgebraicDim S = d`. -/
theorem IsAnalyticSubmanifold.semialgebraicDim_eq {S : Set (Fin n → ℝ)}
    (hS : IsAnalyticSubmanifold d S) : semialgebraicDim S = d := by
  have chart_emb : ∀ (x : Fin n → ℝ) (hx : x ∈ S), ∃ U : Set S, IsOpen U ∧
      (⟨x, hx⟩ : S) ∈ U ∧ ∃ f : U → Fin d → ℝ, IsOpenEmbedding f := by
    intro x hx
    obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x hx
    let U : Set S := Subtype.val ⁻¹' e.source
    have hUo : IsOpen U := e.open_source.preimage continuous_subtypeVal
    let V : Set (Fin d → ℝ) := firstCoords ℝ d n ⁻¹' e.target
    have hVo : IsOpen V := e.open_target.preimage (firstCoords ℝ d n).continuous
    have hfwd_maps : MapsTo (fun z : U ↦ firstCoords ℝ n d (e z.val.val)) univ V := by
      rintro z -
      change firstCoords ℝ d n (firstCoords ℝ n d (e z.val.val)) ∈ e.target
      rw [he.firstCoords_firstCoords_apply z.property z.val.property]
      exact e.map_source z.property
    have hinv_S (u : V) : e.symm (firstCoords ℝ d n u.val) ∈ S :=
      (he.mem_iff (e.map_target u.property)).2 fun i hi ↦ by
        rw [e.right_inv u.property]; exact firstCoords_apply_of_le u.val hi
    let fwd : U → V := fun z ↦ ⟨firstCoords ℝ n d (e z.val.val), hfwd_maps (mem_univ z)⟩
    let inv : V → U :=
      fun u ↦ ⟨⟨e.symm (firstCoords ℝ d n u.val), hinv_S u⟩, e.map_target u.property⟩
    have hcont_fwd : Continuous fwd :=
      (((firstCoords ℝ n d).continuous.comp_continuousOn
        (e.continuousOn.comp
          (continuous_subtypeVal.comp continuous_subtypeVal).continuousOn
          fun z _ ↦ z.property)).mapsToRestrict hfwd_maps).comp
        (Homeomorph.Set.univ U).symm.continuous
    have hcont_inv_S : Continuous (fun u : V ↦ (⟨e.symm (firstCoords ℝ d n u.val),
      hinv_S u⟩ : S)) :=
      ((e.continuousOn_symm.comp
        ((firstCoords ℝ d n).continuous.comp continuous_subtypeVal).continuousOn
        fun u _ ↦ u.property).mapsToRestrict (fun u _ ↦ hinv_S u)).comp
        (Homeomorph.Set.univ V).symm.continuous
    have hcont_inv : Continuous inv := hcont_inv_S.subtype_mk fun u ↦ e.map_target u.property
    have hhomeo : U ≃ₜ V :=
      { toFun := fwd
        invFun := inv
        left_inv := fun z ↦ Subtype.ext <| Subtype.ext <|
          he.symm_firstCoords_firstCoords_apply z.property z.val.property
        right_inv := fun u ↦ Subtype.ext <| by
          simp only [fwd, inv]
          rw [e.right_inv u.property, firstCoords_firstCoords_of_le hS.le]
        continuous_toFun := hcont_fwd
        continuous_invFun := hcont_inv }
    exact ⟨U, hUo, hxe, Subtype.val ∘ hhomeo, hVo.isOpenEmbedding_subtypeVal.comp
      hhomeo.isOpenEmbedding⟩
  refine le_antisymm (semialgebraicDim_le_iff.2 fun t ht htne k f hf ↦ ?_) ?_
  · obtain ⟨y, hyt⟩ := htne
    obtain ⟨U, hUo, hyU, g, hg⟩ := chart_emb y (ht hyt)
    let W : Set t := inclusion ht ⁻¹' U
    have hWo : IsOpen W := hUo.preimage (continuous_inclusion ht)
    have : Nonempty W := ⟨⟨⟨y, hyt⟩, hyU⟩⟩
    let j : W → U := U.codRestrict (inclusion ht ∘ Subtype.val) fun z ↦ z.property
    have hj : IsEmbedding j :=
      ((IsEmbedding.inclusion ht).comp IsEmbedding.subtypeVal).codRestrict _ _
    have hle := (hf.comp hWo.isOpenEmbedding_subtypeVal).finrank_le_of_isEmbedding
      (hg.isEmbedding.comp hj)
    simp only [Module.finrank_fin_fun] at hle
    exact_mod_cast hle
  · obtain ⟨x, hx⟩ := hS.nonempty
    obtain ⟨U, _, hxU, g, hg⟩ := chart_emb x hx
    have : Nonempty U := ⟨⟨⟨x, hx⟩, hxU⟩⟩
    exact le_semialgebraicDim (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      (by rintro _ ⟨z, rfl⟩; exact z.val.property) hg

/-- Every $d$-dimensional Nash submanifold `M ⊆ ℝⁿ` has `semialgebraicDim M = d`. -/
theorem IsNashSubmanifold.semialgebraicDim_eq {M : Set (Fin n → ℝ)}
    (hM : IsNashSubmanifold d M) : semialgebraicDim M = d :=
  RealAlgebraic.IsAnalyticSubmanifold.semialgebraicDim_eq hM.isAnalyticSubmanifold

/-- Every nonempty open semialgebraic subset $U \subseteq \mathbb{R}^n$ is an $n$-dimensional Nash
submanifold. -/
theorem isNashSubmanifold_of_isOpen {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hUs : IsSemialgebraic U) (hne : U.Nonempty) : IsNashSubmanifold n U := by
  refine ⟨hne, le_rfl, hUs, fun x hx ↦ ?_⟩
  let tr := (Homeomorph.addRight (-x)).toOpenPartialHomeomorph
  let e := (OpenPartialHomeomorph.refl (Fin n → ℝ)).restrOpen U hU |>.trans tr
  have hsrc : e.source = U := by simp [e, tr]
  have hsemi : IsSemialgebraicOn e e.source := by
    rw [hsrc]
    refine (isSemialgebraicOn_eval (fun i ↦ X i - C (x i)) hUs).congr fun y _ ↦ ?_
    ext i; simp [e, tr, sub_eq_add_neg]
  refine ⟨e, by simp [hsrc, hx], by simp [e, tr], ⟨⟨?_, ?_, ?_⟩, hsemi,
    e.toPartialEquiv.isSemialgebraicOn_symm hsemi⟩⟩
  · intro y _
    change AnalyticAt ℝ (fun z : Fin n → ℝ ↦ z + -x) y
    exact analyticAt_id.add analyticAt_const
  · intro y _
    change AnalyticAt ℝ (fun z : Fin n → ℝ ↦ z - -x) y
    exact analyticAt_id.sub analyticAt_const
  · intro y hy
    rw [hsrc] at hy
    exact ⟨fun _ ↦ hy, fun _ (i : Fin n) hi ↦ absurd hi (not_le.2 i.isLt)⟩

/-- The open hypercube `openCube d` is a $d$-dimensional Nash submanifold of `Fin d → ℝ`. -/
theorem isNashSubmanifold_openCube (d : ℕ) : IsNashSubmanifold d (openCube d) :=
  isNashSubmanifold_of_isOpen (isOpen_openCube d) (isSemialgebraic_openCube d) (openCube_nonempty d)

/-- Every singleton `{a} ⊆ ℝⁿ` is a $0$-dimensional Nash submanifold. -/
theorem isNashSubmanifold_singleton (a : Fin n → ℝ) :
    IsNashSubmanifold 0 ({a} : Set (Fin n → ℝ)) := by
  have hsa : IsSemialgebraic ({a} : Set (Fin n → ℝ)) := by
    convert IsSemialgebraic.iInter fun i : Fin n ↦ isSemialgebraic_eval_eq (X i) (C (a i)) using 1
    ext x; simp [funext_iff]
  refine ⟨singleton_nonempty a, n.zero_le, hsa, fun x hx ↦ ?_⟩
  rw [mem_singleton_iff.1 hx]
  let e := (Homeomorph.addRight (-a)).toOpenPartialHomeomorph
  have hsemi : IsSemialgebraicOn e e.source := by
    change IsSemialgebraicOn (fun y : Fin n → ℝ ↦ y + -a) univ
    refine (isSemialgebraicOn_eval (fun i ↦ X i - C (a i)) isSemialgebraic_univ).congr fun y _ ↦ ?_
    ext i; simp [sub_eq_add_neg]
  refine ⟨e, mem_univ a, by simp [e], ⟨⟨fun _ _ ↦ analyticAt_id.add analyticAt_const,
    fun _ _ ↦ analyticAt_id.sub analyticAt_const, fun y _ ↦ ?_⟩, hsemi,
    e.toPartialEquiv.isSemialgebraicOn_symm hsemi⟩⟩
  simp [e, ← sub_eq_add_neg, sub_eq_zero, funext_iff]

/-- Non-tautology witness: the empty subset of `ℝⁿ` is never a Nash submanifold. -/
theorem not_isNashSubmanifold_empty (d n : ℕ) :
    ¬ IsNashSubmanifold d (∅ : Set (Fin n → ℝ)) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- The integer locus `{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}` is not semialgebraic. -/
private lemma not_isSemialgebraic_setOf_exists_int_fin_one :
    ¬ IsSemialgebraic {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} := by
  intro hsemi
  have hfin : {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}.Finite := by
    obtain ⟨𝒞, h𝒞, hadapt⟩ := hsemi.exists_isCAD_subset_or_disjoint
    rw [← h𝒞.sUnion_sep_subset hadapt]
    refine (h𝒞.finite.subset (sep_subset _ _)).sUnion fun E hE ↦ ?_
    refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
    obtain ⟨kx, hkx⟩ := hE.2 hx
    obtain ⟨ky, hky⟩ := hE.2 hy
    ext i
    rw [Subsingleton.elim i 0]
    by_contra hne
    have hconnE := (h𝒞.isConnected hE.1).image _ (continuous_apply 0).continuousOn
    have hord := hconnE.isPreconnected.ordConnected
    have hmx : min (kx : ℝ) (ky : ℝ) ∈ (fun z : Fin 1 → ℝ ↦ z 0) '' E := by
      rcases le_total (kx : ℝ) (ky : ℝ) with hle | hle
      · rw [min_eq_left hle, ← hkx]; exact mem_image_of_mem _ hx
      · rw [min_eq_right hle, ← hky]; exact mem_image_of_mem _ hy
    have hMy : max (kx : ℝ) (ky : ℝ) ∈ (fun z : Fin 1 → ℝ ↦ z 0) '' E := by
      rcases le_total (kx : ℝ) (ky : ℝ) with hle | hle
      · rw [max_eq_right hle, ← hky]; exact mem_image_of_mem _ hy
      · rw [max_eq_left hle, ← hkx]; exact mem_image_of_mem _ hx
    have hklt : min kx ky < max kx ky := by
      have : kx ≠ ky := fun hk ↦ hne (hkx.trans (congrArg Int.cast hk |>.trans hky.symm))
      omega
    have hgap : (min (kx : ℝ) (ky : ℝ)) + 1 ≤ max (kx : ℝ) (ky : ℝ) := by
      have h1 : min kx ky + 1 ≤ max kx ky := hklt
      have h2 : ((min kx ky + 1 : ℤ) : ℝ) ≤ ((max kx ky : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa [Int.cast_min, Int.cast_max] using h2
    have hmid : (min (kx : ℝ) (ky : ℝ) + (1 / 2 : ℝ)) ∈ (fun z : Fin 1 → ℝ ↦ z 0) '' E :=
      hord.out hmx hMy ⟨by linarith, by linarith⟩
    obtain ⟨z, hzE, hz0⟩ := hmid
    obtain ⟨kz, hkz⟩ := hE.2 hzE
    have hmul : ((2 * (kz - min kx ky) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : 2 * (kz - min kx ky) = 1 := Int.cast_injective hmul
    omega
  have : Finite {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} := hfin.to_subtype
  have hinj : Function.Injective (fun k : ℤ ↦
      (⟨fun _ ↦ (k : ℝ), ⟨k, rfl⟩⟩ : {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k})) :=
    fun a b hab ↦ Int.cast_injective (congrFun (congrArg Subtype.val hab) 0)
  have : Finite ℤ := Finite.of_injective _ hinj
  exact _root_.not_finite ℤ

/-- Non-tautology witness on `Fin 1 → ℝ`: the integer locus
`{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}` is a real-analytic $0$-dimensional submanifold that is *not* a
Nash submanifold because it has infinitely many connected components and fails semialgebraicity. -/
theorem not_isNashSubmanifold_setOf_exists_int_fin_one (d : ℕ) :
    ¬ IsNashSubmanifold d {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} :=
  fun h ↦ not_isSemialgebraic_setOf_exists_int_fin_one h.isSemialgebraic

/-- Non-tautology witness on `[Nontrivial (Fin 2 → ℝ)]`: the integer lattice line
`{z : Fin 2 → ℝ | ∃ k : ℤ, z 0 = k ∧ z 1 = 0}` is a real-analytic $0$-dimensional submanifold in
$\mathbb{R}^2$ that is not a Nash submanifold in any dimension `d`. -/
theorem not_isNashSubmanifold_setOf_exists_int_fin_two (d : ℕ) :
    ¬ IsNashSubmanifold d {z : Fin 2 → ℝ | ∃ k : ℤ, z 0 = k ∧ z 1 = 0} := by
  intro h
  have himg : (fun z : Fin 2 → ℝ ↦ z ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) ''
      {z : Fin 2 → ℝ | ∃ k : ℤ, z 0 = k ∧ z 1 = 0} =
      {w : Fin 1 → ℝ | ∃ k : ℤ, w 0 = k} := by
    ext w
    simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨z, ⟨k, hk0, _⟩, hzw⟩ ↦ ⟨k, by rw [← hzw]; exact hk0⟩,
      fun ⟨k, hk⟩ ↦ ⟨Fin.cons (k : ℝ) (fun _ ↦ 0), ⟨k, rfl, rfl⟩, ?_⟩⟩
    ext i; rw [Subsingleton.elim i 0, hk]; rfl
  refine not_isSemialgebraic_setOf_exists_int_fin_one ?_
  rw [← himg]
  exact h.isSemialgebraic.image_comp (fun _ : Fin 1 ↦ (0 : Fin 2))

end NashSubmanifold

/-! ### Nash diffeomorphisms and immersion straightening -/

section NashDiffeomorphism

variable {l m n d d' d'' : ℕ}

/-- `IsNashDiffeomorphismOn d d' f S T` states that `f : (Fin m → ℝ) → (Fin n → ℝ)` restricts to a
Nash diffeomorphism from a $d$-dimensional domain $S \subseteq \mathbb{R}^m$ onto a $d'$-dimensional
target $T \subseteq \mathbb{R}^n$: `BijOn f S T`, `NashOnSubmanifold d f S`, and there exists an
inverse map `g : (Fin n → ℝ) → (Fin m → ℝ)` satisfying `NashOnSubmanifold d' g T`,
`LeftInvOn g f S`, and `RightInvOn g f T`. -/
structure IsNashDiffeomorphismOn (d d' : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (S : Set (Fin m → ℝ)) (T : Set (Fin n → ℝ)) : Prop where
  /-- Bijectivity of `f` from `S` onto `T`. -/
  bijOn : BijOn f S T
  /-- `f` is a Nash map on `S` in dimension `d`. -/
  nashOnSubmanifold : NashOnSubmanifold d f S
  /-- Existence of a two-sided inverse Nash map on `T` in dimension `d'`. -/
  exists_inv : ∃ g : (Fin n → ℝ) → (Fin m → ℝ),
    NashOnSubmanifold d' g T ∧ LeftInvOn g f S ∧ RightInvOn g f T

/-- Unfolding characterization of `TauCeti.IsNashDiffeomorphismOn`. -/
@[simp, grind =]
theorem isNashDiffeomorphismOn_iff {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)} :
    IsNashDiffeomorphismOn d d' f S T ↔
      BijOn f S T ∧ NashOnSubmanifold d f S ∧
        ∃ g : (Fin n → ℝ) → (Fin m → ℝ),
          NashOnSubmanifold d' g T ∧ LeftInvOn g f S ∧ RightInvOn g f T :=
  ⟨fun h ↦ ⟨h.bijOn, h.nashOnSubmanifold, h.exists_inv⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Two subsets $S \subseteq \mathbb{R}^m$ and $T \subseteq \mathbb{R}^n$ are *Nash diffeomorphic*
in dimensions $(d, d')$ if there exists a Nash diffeomorphism `f` from $S$ onto $T$. -/
def IsNashDiffeomorphic (d d' : ℕ) (S : Set (Fin m → ℝ)) (T : Set (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin m → ℝ) → (Fin n → ℝ), IsNashDiffeomorphismOn d d' f S T

/-- Unfolding characterization of `TauCeti.IsNashDiffeomorphic`. -/
@[simp, grind =]
theorem isNashDiffeomorphic_iff {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)} :
    IsNashDiffeomorphic d d' S T ↔
      ∃ f : (Fin m → ℝ) → (Fin n → ℝ), IsNashDiffeomorphismOn d d' f S T :=
  Iff.rfl

namespace IsNashDiffeomorphismOn

/-- Reflexivity: `id` is a Nash diffeomorphism on every Nash submanifold. -/
theorem refl {S : Set (Fin n → ℝ)} (hS : IsNashSubmanifold d S) :
    IsNashDiffeomorphismOn d d id S S :=
  ⟨bijOn_id S, nashOnSubmanifold_id hS.isAnalyticSubmanifold hS.isSemialgebraic,
    ⟨id, nashOnSubmanifold_id hS.isAnalyticSubmanifold hS.isSemialgebraic,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Symmetry: any chosen Nash inverse of a Nash diffeomorphism is again a Nash diffeomorphism. -/
theorem symm {f : (Fin m → ℝ) → (Fin n → ℝ)} {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f S T) :
    ∃ g : (Fin n → ℝ) → (Fin m → ℝ),
      IsNashDiffeomorphismOn d' d g T S ∧ LeftInvOn g f S ∧ RightInvOn g f T := by
  obtain ⟨g, hg, hleft, hright⟩ := hf.exists_inv
  have hmaps : MapsTo g T S := by
    rintro y hy
    obtain ⟨x, hxS, rfl⟩ := hf.bijOn.surjOn hy
    rwa [hleft hxS]
  have hbij : BijOn g T S :=
    ⟨hmaps, hright.injOn, fun x hxS ↦ ⟨f x, hf.bijOn.mapsTo hxS, hleft hxS⟩⟩
  exact ⟨g, ⟨hbij, hg, ⟨f, hf.nashOnSubmanifold, hright, hleft⟩⟩, hleft, hright⟩

/-- Transitivity: compositions of Nash diffeomorphisms are Nash diffeomorphisms. -/
theorem trans {f : (Fin l → ℝ) → (Fin m → ℝ)} {g : (Fin m → ℝ) → (Fin n → ℝ)}
    {R : Set (Fin l → ℝ)} {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f R S) (hg : IsNashDiffeomorphismOn d' d'' g S T) :
    IsNashDiffeomorphismOn d d'' (g ∘ f) R T := by
  obtain ⟨finv, hfinv, hfL, hfR⟩ := hf.exists_inv
  obtain ⟨ginv, hginv, hgL, hgR⟩ := hg.exists_inv
  have hgmaps : MapsTo ginv T S := by
    rintro z hz
    obtain ⟨y, hyS, rfl⟩ := hg.bijOn.surjOn hz
    rwa [hgL hyS]
  refine ⟨hg.bijOn.comp hf.bijOn, hg.nashOnSubmanifold.comp hf.nashOnSubmanifold hf.bijOn.mapsTo,
    ⟨finv ∘ ginv, hfinv.comp hginv hgmaps, fun x hx ↦ ?_, fun z hz ↦ ?_⟩⟩
  · simp only [Function.comp_apply]
    rw [hgL (hf.bijOn.mapsTo hx), hfL hx]
  · simp only [Function.comp_apply]
    rw [hfR (hgmaps hz), hgR hz]

/-- Every Nash diffeomorphism induces a homeomorphism `S ≃ₜ T` in the subspace topologies. -/
@[expose] noncomputable def homeomorph {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f S T) : S ≃ₜ T := by
  classical
  let g := Classical.choose hf.exists_inv
  have hg_spec : NashOnSubmanifold d' g T ∧ LeftInvOn g f S ∧ RightInvOn g f T :=
    Classical.choose_spec hf.exists_inv
  have hgmaps : MapsTo g T S := by
    rintro y hy
    obtain ⟨x, hxS, rfl⟩ := hf.bijOn.surjOn hy
    rwa [hg_spec.2.1 hxS]
  exact
    { toFun := hf.bijOn.mapsTo.restrict f S T
      invFun := hgmaps.restrict g T S
      left_inv := fun x ↦ Subtype.ext (hg_spec.2.1 x.property)
      right_inv := fun y ↦ Subtype.ext (hg_spec.2.2 y.property)
      continuous_toFun := hf.nashOnSubmanifold.continuousOn.mapsToRestrict hf.bijOn.mapsTo
      continuous_invFun := hg_spec.1.continuousOn.mapsToRestrict hgmaps }

@[simp]
theorem coe_homeomorph_apply {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f S T) (x : S) :
    (hf.homeomorph x : Fin n → ℝ) = f x :=
  rfl

/-- Applying `f` to `hf.homeomorph.symm y` recovers `y`. -/
theorem apply_homeomorph_symm {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f S T) (y : T) :
    f (hf.homeomorph.symm y) = y :=
  congrArg Subtype.val (hf.homeomorph.apply_symm_apply y)

/-- On an open domain $U \subseteq \mathbb{R}^d$, any Nash diffeomorphism `f` from $U$ onto $T$ is
real-analytic (`AnalyticOnNhd ℝ f U`). -/
theorem analyticOnNhd_of_isOpen {f : (Fin d → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin d → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f U T) (hU : IsOpen U) : AnalyticOnNhd ℝ f U :=
  hf.nashOnSubmanifold.analyticOnSubmanifold.analyticOnNhd_of_isOpen hU

/-- On an open domain $U \subseteq \mathbb{R}^d$, any Nash diffeomorphism `f` from $U$ onto $T$ is
smooth (`ContDiffOn ℝ k f U` for every smoothness order `k`). -/
theorem contDiffOn_of_isOpen {f : (Fin d → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin d → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f U T) (hU : IsOpen U) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k f U :=
  (hf.analyticOnNhd_of_isOpen hU).contDiffOn hU.uniqueDiffOn

/-- On an open domain $U \subseteq \mathbb{R}^d$, any Nash diffeomorphism `f` from $U$ onto $T$ is
non-singular: `fderiv ℝ f x` is injective at every $x \in U$. -/
theorem injective_fderiv_of_isOpen {f : (Fin d → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin d → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f U T) (hU : IsOpen U) {x : Fin d → ℝ} (hx : x ∈ U) :
    Function.Injective (fderiv ℝ f x) := by
  obtain ⟨g, hg, hleft, _⟩ := hf.exists_inv
  obtain ⟨V, hVo, hfxV, G, hGan, hgG⟩ :=
    hg.analyticOnSubmanifold.exists_analyticAt_eqOn (hf.bijOn.mapsTo hx)
  have hf_an : AnalyticAt ℝ f x := hf.analyticOnNhd_of_isOpen hU x hx
  have heq : G ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx, hf_an.continuousAt.preimage_mem_nhds (hVo.mem_nhds hfxV)]
      with y hyU hyV
    simp only [Function.comp_apply, id_eq]
    rw [← hgG ⟨hf.bijOn.mapsTo hyU, hyV⟩, hleft hyU]
  have hcomp : (fderiv ℝ G (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    rw [← fderiv_comp x hGan.differentiableAt hf_an.differentiableAt, heq.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective fun v ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : (Fin d → ℝ) →L[ℝ] Fin d → ℝ ↦ L v) hcomp

/-- A Nash diffeomorphism between a $d$-dimensional Nash submanifold and a $d'$-dimensional Nash
submanifold forces $d = d'$. -/
theorem dim_eq {f : (Fin m → ℝ) → (Fin n → ℝ)} {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : IsNashDiffeomorphismOn d d' f S T) (hS : IsNashSubmanifold d S)
    (hT : IsNashSubmanifold d' T) : d = d' := by
  have he := hf.homeomorph
  have hle₁ : semialgebraicDim S ≤ semialgebraicDim T :=
    semialgebraicDim_le_of_isEmbedding (IsEmbedding.subtypeVal.comp he.isEmbedding)
      (by rintro _ ⟨x, rfl⟩; exact (he x).property)
  have hle₂ : semialgebraicDim T ≤ semialgebraicDim S :=
    semialgebraicDim_le_of_isEmbedding (IsEmbedding.subtypeVal.comp he.symm.isEmbedding)
      (by rintro _ ⟨y, rfl⟩; exact (he.symm y).property)
  have hdim : (d : WithBot ℕ∞) = (d' : WithBot ℕ∞) := by
    rw [← hS.semialgebraicDim_eq, ← hT.semialgebraicDim_eq]
    exact le_antisymm hle₁ hle₂
  exact_mod_cast hdim

end IsNashDiffeomorphismOn

namespace IsNashDiffeomorphic

/-- Reflexivity of `IsNashDiffeomorphic` on Nash submanifolds. -/
theorem refl {S : Set (Fin n → ℝ)} (hS : IsNashSubmanifold d S) : IsNashDiffeomorphic d d S S :=
  ⟨id, IsNashDiffeomorphismOn.refl hS⟩

/-- Symmetry of `IsNashDiffeomorphic`. -/
theorem symm {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)} (h : IsNashDiffeomorphic d d' S T) :
    IsNashDiffeomorphic d' d T S :=
  let ⟨_, hf⟩ := h
  let ⟨g, hg, _, _⟩ := hf.symm
  ⟨g, hg⟩

/-- Transitivity of `IsNashDiffeomorphic`. -/
theorem trans {R : Set (Fin l → ℝ)} {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (h₁ : IsNashDiffeomorphic d d' R S) (h₂ : IsNashDiffeomorphic d' d'' S T) :
    IsNashDiffeomorphic d d'' R T :=
  let ⟨f, hf⟩ := h₁
  let ⟨g, hg⟩ := h₂
  ⟨g ∘ f, hf.trans hg⟩

end IsNashDiffeomorphic

/-- Non-tautology witness for `IsNashDiffeomorphic`: `openCube d` and `openCube d'` are never Nash
diffeomorphic when $d \ne d'$. -/
theorem not_isNashDiffeomorphic_openCube_of_ne {d d' : ℕ} (hne : d ≠ d') :
    ¬ IsNashDiffeomorphic d d' (openCube d) (openCube d') :=
  fun ⟨_, hf⟩ ↦ hne (hf.dim_eq (isNashSubmanifold_openCube d) (isNashSubmanifold_openCube d'))

/-- **Nash immersion straightening.** If `p : (Fin d → ℝ) → (Fin n → ℝ)` has Nash coordinate germs
and injective Fréchet derivative at `u₀`, maps a neighborhood of `u₀` into `T`, and is relatively
open onto `T` at `u₀`, then `T` admits a centered Nash chart `e` at `p u₀` (`e (p u₀) = 0`). -/
theorem exists_isNashChart_of_injective_fderiv {T : Set (Fin n → ℝ)}
    {p : (Fin d → ℝ) → Fin n → ℝ} {u₀ : Fin d → ℝ}
    (hp : ∀ i, IsNashAt (fun u ↦ p u i) u₀)
    (hinj : Function.Injective (fderiv ℝ p u₀)) (hT : ∀ᶠ u in 𝓝 u₀, p u ∈ T)
    (himage : ∀ V ∈ 𝓝 u₀, p '' V ∈ 𝓝[T] (p u₀)) :
    d ≤ n ∧ ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      p u₀ ∈ e.source ∧ e (p u₀) = 0 ∧ IsNashChart d T e := by
  have hpan : AnalyticAt ℝ p u₀ := .pi fun i ↦ (hp i).analyticAt
  have hd : d ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ p u₀).toLinearMap) hinj
  set P := fderiv ℝ p u₀
  set ι := firstCoords ℝ d n
  set π := firstCoords ℝ n d
  have hπι (u : Fin d → ℝ) : π (ι u) = u := firstCoords_firstCoords_of_le hd u
  have hιinj : Function.Injective ι := fun u v huv ↦ by simpa [hπι] using congrArg π huv
  let ιP := (LinearEquiv.ofInjective ι.toLinearMap hιinj).symm.trans
    (LinearEquiv.ofInjective P.toLinearMap hinj)
  obtain ⟨L₀, hL₀⟩ := Submodule.exists_linearEquiv_restrict_eq ιP
  let L := L₀.toContinuousLinearEquiv
  have hLι (u : Fin d → ℝ) : L (ι u) = P u := by
    have hu : (LinearEquiv.ofInjective ι.toLinearMap hιinj).symm ⟨ι u, mem_range_self u⟩ = u :=
      (LinearEquiv.ofInjective ι.toLinearMap hιinj).symm_apply_eq.2 rfl
    simpa [ιP, hu, L] using (hL₀ ⟨ι u, mem_range_self u⟩).symm
  let G : (Fin n → ℝ) → Fin n → ℝ := fun y ↦ p (π y + u₀) + (L y - P (π y))
  have hGι (u : Fin d → ℝ) : G (ι u) = p (u + u₀) := by simp [G, hπι, hLι]
  have hG0 : G 0 = p u₀ := by simpa using hGι 0
  have hlin_nash (M : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (z : Fin n → ℝ) (i : Fin n) :
      IsNashAt (fun y : Fin n → ℝ ↦ M y i) z := by
    have heq : (fun y : Fin n → ℝ ↦ M y i) =
        fun y ↦ ∑ j : Fin n, M (Pi.single j 1) i * y j := by
      funext y
      conv_lhs => rw [← Finset.univ_sum_single y, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsingle : Pi.single j (y j) = y j • (Pi.single j 1 : Fin n → ℝ) := by
        ext k; by_cases hjk : k = j <;> simp [hjk]
      rw [hsingle, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact Finset.fun_isNashAt_sum _ fun j _ ↦ (isNashAt_const _).fun_mul (isNashAt_apply j)
  have hGnash (i : Fin n) : IsNashAt (fun y ↦ G y i) 0 := by
    have hπnash : ∀ j : Fin d, IsNashAt (fun y : Fin n → ℝ ↦ (π y + u₀) j) 0 := fun j ↦ by
      have hj : j.val < n := j.isLt.trans_le hd
      have hpeq : (fun y : Fin n → ℝ ↦ (π y + u₀) j) = fun y ↦ y ⟨j.val, hj⟩ + u₀ j := by
        funext y
        simp [π, firstCoords_apply, hj]
      rw [hpeq]
      exact (isNashAt_apply (⟨j.val, hj⟩ : Fin n)).fun_add (isNashAt_const (u₀ j))
    have h1 : IsNashAt (fun y : Fin n → ℝ ↦ p (π y + u₀) i) 0 := by
      have hp0 : (π (0 : Fin n → ℝ) + u₀) = u₀ := by simp
      exact IsNashAt.comp (f := fun u ↦ p u i) (g := fun y : Fin n → ℝ ↦ π y + u₀)
        (hp0.symm ▸ hp i) hπnash
    exact h1.fun_add ((hlin_nash (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) 0 i).fun_sub
      (hlin_nash (P.comp π) 0 i))
  have hGd : fderiv ℝ G 0 = (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) := by
    have h₀ : HasFDerivAt p P (π (0 : Fin n → ℝ) + u₀) := by
      simp only [map_zero, zero_add]
      exact hpan.differentiableAt.hasFDerivAt
    have hπd : HasFDerivAt (fun y : Fin n → ℝ ↦ π y + u₀) π 0 :=
      π.hasFDerivAt.add_const u₀
    have h₂ : HasFDerivAt G (P.comp π + ((L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) - P.comp π)) 0 :=
      (h₀.comp 0 hπd).add
        ((L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).hasFDerivAt.sub (P.comp π).hasFDerivAt)
    rw [h₂.fderiv]
    ext y; simp
  obtain ⟨V₀, hV₀T, hV₀, hu₀V₀⟩ := eventually_nhds_iff.1 hT
  have hs : (fun y : Fin n → ℝ ↦ π y + u₀) ⁻¹' V₀ ∈ 𝓝 (0 : Fin n → ℝ) :=
    (π.continuous.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hV₀.mem_nhds hu₀V₀)
  obtain ⟨Θ, hΘ, h0src, hΘs, hΘsemi, hΘinvsemi, hΘnash, hΘinvnash⟩ :=
    exists_openPartialHomeomorph_of_forall_isNashAt hGnash hGd hs
  have hV : (fun u : Fin d → ℝ ↦ ι (u - u₀)) ⁻¹' Θ.source ∈ 𝓝 u₀ :=
    (ι.continuous.comp (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using Θ.open_source.mem_nhds h0src)
  obtain ⟨W₀, hW₀o, hpW₀, hW₀T⟩ := mem_nhdsWithin.1 (himage _ hV)
  obtain ⟨ε, hε, hballW₀⟩ := Metric.isOpen_iff.1 hW₀o (p u₀) hpW₀
  let W := Metric.ball (p u₀) ε
  have hWo : IsOpen W := Metric.isOpen_ball
  have hWs : IsSemialgebraic W := isSemialgebraic_ball (p u₀) ε
  have hpW : p u₀ ∈ W := Metric.mem_ball_self hε
  have hWT : W ∩ T ⊆ p '' ((fun u : Fin d → ℝ ↦ ι (u - u₀)) ⁻¹' Θ.source) :=
    (inter_subset_inter_left T hballW₀).trans hW₀T
  let e := Θ.symm.restrOpen W hWo
  have hsource : e.source = Θ.target ∩ W := by
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source]
  have htarget : e.target ⊆ Θ.source := by
    simp only [e, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.symm_target]
    exact inter_subset_left
  have hΘ0 : Θ 0 = p u₀ := by rw [hΘ, hG0]
  have hpe_src : p u₀ ∈ e.source := hsource ▸ ⟨hΘ0 ▸ Θ.map_source h0src, hpW⟩
  have he_p : e (p u₀) = 0 := by
    change Θ.symm (p u₀) = 0
    rw [← hΘ0]
    exact Θ.left_inv h0src
  have he_semi : IsSemialgebraicOn e e.source := by
    rw [Θ.symm.coe_restrOpen hWo, hsource]
    exact hΘinvsemi.mono (hΘinvsemi.isSemialgebraic.inter hWs) inter_subset_left
  refine ⟨hd, e, hpe_src, he_p, ⟨⟨?_, ?_, ?_⟩, he_semi,
    e.toPartialEquiv.isSemialgebraicOn_symm he_semi⟩⟩
  · rw [hsource, OpenPartialHomeomorph.coe_restrOpen]
    intro y hy
    exact .pi fun i ↦ (hΘinvnash y hy.1 i).analyticAt
  · rw [OpenPartialHomeomorph.coe_restrOpen_symm, OpenPartialHomeomorph.symm_symm, hΘ]
    intro z hz
    exact .pi fun i ↦ (hΘnash z (htarget hz) i).analyticAt
  · intro y hy
    rw [hsource] at hy
    obtain ⟨hyt, hyW⟩ := hy
    have hz : Θ.symm y ∈ Θ.source := Θ.map_target hyt
    rw [OpenPartialHomeomorph.coe_restrOpen, mem_ofPred_eq]
    constructor
    · intro hslice
      have hzι : ι (π (Θ.symm y)) = Θ.symm y := firstCoords_firstCoords_eq_self_iff.2 hslice
      have hy_eq : p (π (Θ.symm y) + u₀) = y := by
        calc p (π (Θ.symm y) + u₀) = G (ι (π (Θ.symm y))) := (hGι _).symm
          _ = Θ (Θ.symm y) := by rw [hzι, hΘ]
          _ = y := Θ.right_inv hyt
      exact hy_eq ▸ hV₀T _ (hΘs hz)
    · intro hyT
      obtain ⟨u, hu, rfl⟩ := hWT ⟨hyW, hyT⟩
      have hΘu : Θ (ι (u - u₀)) = p u := by rw [hΘ, hGι, sub_add_cancel]
      rw [show Θ.symm (p u) = ι (u - u₀) by rw [← hΘu, Θ.left_inv hu]]
      exact fun i hi ↦ firstCoords_apply_of_le (u - u₀) hi

/-- **Nash image theorem.** Let $U \subseteq \mathbb{R}^d$ be a nonempty open semialgebraic set,
`f : (Fin d → ℝ) → (Fin n → ℝ)` be a Nash map on $U$, and `g : (Fin n → ℝ) → (Fin d → ℝ)` be
analytic on a $d'$-dimensional submanifold $T \supseteq f(U)$ with `LeftInvOn g f U`. Then $f(U)$
is a $d$-dimensional Nash submanifold of $\mathbb{R}^n$ and `f` is a Nash diffeomorphism from $U$
onto $f(U)$. -/
theorem isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
    {U : Set (Fin d → ℝ)} {T : Set (Fin n → ℝ)}
    {f : (Fin d → ℝ) → Fin n → ℝ} {g : (Fin n → ℝ) → Fin d → ℝ}
    (hU : IsOpen U) (hU_ne : U.Nonempty) (hf : NashOnSubmanifold d f U)
    (hg : AnalyticOnSubmanifold d' g T) (hfT : MapsTo f U T) (hgf : LeftInvOn g f U) :
    IsNashSubmanifold d (f '' U) ∧ IsNashDiffeomorphismOn d d f U (f '' U) := by
  have hU_sub : IsAnalyticSubmanifold d U := hU.isAnalyticSubmanifold hU_ne
  have hg_nash : NashOnSubmanifold d g (f '' U) := hf.of_leftInvOn hU_sub hg hfT hgf
  have hbij : BijOn f U (f '' U) := ⟨mapsTo_image f U, hgf.injOn, surjOn_image f U⟩
  have hright : RightInvOn g f (f '' U) := by
    rintro _ ⟨u, hu, rfl⟩; rw [hgf hu]
  have hdiffeo : IsNashDiffeomorphismOn d d f U (f '' U) :=
    ⟨hbij, hf, ⟨g, hg_nash, hgf, hright⟩⟩
  obtain ⟨hUs, hfnash⟩ := hU.nashOnSubmanifold_iff.1 hf
  have hlocal : ∀ u₀ ∈ U, d ≤ n ∧ ∃ e, f u₀ ∈ e.source ∧ e (f u₀) = 0 ∧
      IsNashChart d (f '' U) e := by
    intro u₀ hu₀
    have hinj := hdiffeo.injective_fderiv_of_isOpen hU hu₀
    have hmem : ∀ᶠ u in 𝓝 u₀, f u ∈ f '' U :=
      Filter.mem_of_superset (hU.mem_nhds hu₀) fun u hu ↦ mem_image_of_mem f hu
    have himg : ∀ V ∈ 𝓝 u₀, f '' V ∈ 𝓝[f '' U] (f u₀) := by
      intro V hV
      have hg_cont : ContinuousWithinAt g (f '' U) (f u₀) :=
        hg_nash.continuousOn (f u₀) (mem_image_of_mem f hu₀)
      filter_upwards [self_mem_nhdsWithin,
        hg_cont.preimage_mem_nhdsWithin (by rwa [hgf hu₀])] with y hy hyV
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨g (f z), hyV, by rw [hgf hz]⟩
    exact exists_isNashChart_of_injective_fderiv (hfnash u₀ hu₀) hinj hmem himg
  obtain ⟨u₁, hu₁⟩ := hU_ne
  refine ⟨⟨⟨f u₁, mem_image_of_mem f hu₁⟩, (hlocal u₁ hu₁).1,
    hf.isSemialgebraicOn.isSemialgebraic_image, ?_⟩, hdiffeo⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hlocal u hu).2

end NashDiffeomorphism

/-! ### Lazard CAD cells and Bochnak–Coste–Roy open-cube Nash cell decomposition -/

section CellDecomposition

/-- Coordinate permutation preserves Nash diffeomorphisms from `openCube d`. -/
private lemma isNashSubmanifold_and_diffeo_preimage_perm {n d : ℕ} {C : Set (Fin n → ℝ)}
    {φ : (Fin d → ℝ) → Fin n → ℝ} (hC : IsNashSubmanifold d C)
    (hφ : IsNashDiffeomorphismOn d d φ (openCube d) C) (σ : Equiv.Perm (Fin n)) :
    let S := (fun x : Fin n → ℝ ↦ x ∘ σ) ⁻¹' C
    IsNashSubmanifold d S ∧
      ∃ φS : (Fin d → ℝ) → Fin n → ℝ, IsNashDiffeomorphismOn d d φS (openCube d) S := by
  intro S
  let pFwd : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ X (σ.symm i)
  let pInv : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ X (σ i)
  let Fwd : (Fin n → ℝ) → Fin n → ℝ := fun x i ↦ eval x (pFwd i)
  let Inv : (Fin n → ℝ) → Fin n → ℝ := fun x i ↦ eval x (pInv i)
  have hFwd_eq (x : Fin n → ℝ) : Fwd x = x ∘ σ.symm := by ext i; simp [Fwd, pFwd]
  have hInv_eq (x : Fin n → ℝ) : Inv x = x ∘ σ := by ext i; simp [Inv, pInv]
  have hFwdC : MapsTo Fwd C S := by
    intro x hx; change (Fwd x) ∘ σ ∈ C
    rw [hFwd_eq]; convert hx using 1; ext i; simp
  have hS_an : IsAnalyticSubmanifold d S :=
    hC.isAnalyticSubmanifold.preimage_comp_equiv σ
  have hS_semi : IsSemialgebraic S := hC.isSemialgebraic.preimage_comp σ
  have hFwd_nash : NashOnSubmanifold d Fwd C :=
    nashOnSubmanifold_eval pFwd hC.isAnalyticSubmanifold hC.isSemialgebraic
  have hInv_nash : NashOnSubmanifold d Inv S := nashOnSubmanifold_eval pInv hS_an hS_semi
  have hleft : LeftInvOn Inv Fwd C := fun x _ ↦ by
    rw [hInv_eq, hFwd_eq]; ext i; simp
  obtain ⟨ψ, hψ, hψL, _⟩ := hφ.exists_inv
  have hφS_nash : NashOnSubmanifold d (Fwd ∘ φ) (openCube d) :=
    hFwd_nash.comp hφ.nashOnSubmanifold hφ.bijOn.mapsTo
  have hψS_nash : NashOnSubmanifold d (ψ ∘ Inv) S :=
    hψ.comp hInv_nash fun y hy ↦ by rw [hInv_eq]; exact hy
  have hφS_img : (Fwd ∘ φ) '' openCube d = S := by
    ext y
    simp only [mem_image, Function.comp_apply]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hFwdC (hφ.bijOn.mapsTo hu)
    · obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn (hy : y ∘ σ ∈ C)
      refine ⟨u, hu, ?_⟩
      rw [hφu, hFwd_eq]; ext i; simp
  have hL : LeftInvOn (ψ ∘ Inv) (Fwd ∘ φ) (openCube d) := fun u hu ↦ by
    simp only [Function.comp_apply]
    rw [hleft (hφ.bijOn.mapsTo hu), hψL hu]
  have hmain := isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
    (isOpen_openCube d) (openCube_nonempty d) hφS_nash hψS_nash.analyticOnSubmanifold
    (by rw [← hφS_img]; exact mapsTo_image _ _) hL
  rw [hφS_img] at hmain
  exact ⟨hmain.1, Fwd ∘ φ, hmain.2⟩

/-- Every root function of a Lazard delineation over a Nash submanifold $S$ is Nash on $S$. -/
private lemma nashOnSubmanifold_lazard_root {ι : Type*} {n d : ℕ}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) (hS : IsNashSubmanifold d S) (i : Fin D.count) :
    ∃ r : (Fin n → ℝ) → ℝ, (∀ x : S, r x = D.root i x) ∧
      NashOnSubmanifold d (fun x (_ : Fin 1) ↦ r x) S := by
  let r : (Fin n → ℝ) → ℝ := Function.extend Subtype.val (D.root i) (fun _ ↦ 0)
  have hr (x : S) : r x = D.root i x := Subtype.val_injective.extend_apply _ _ x
  have han : AnalyticOnSubmanifold d r S :=
    D.analyticOnSubmanifold_root hS.isAnalyticSubmanifold i hr
  have han_pi : AnalyticOnSubmanifold d (fun x (_ : Fin 1) ↦ r x) S := by
    have hproj : AnalyticOnNhd ℝ (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) univ :=
      fun _ _ ↦ analyticAt_pi_iff.2 fun _ ↦ analyticAt_id
    exact hproj.comp_analyticOnSubmanifold han (mapsTo_univ _ _)
  have hsec_semi : IsSemialgebraic (cylinder S '' sectionSet D.root i) :=
    (D.isSemialgebraicStack hS.isSemialgebraic).isSemialgebraic_sectionSet i
  have hsemi : IsSemialgebraicOn (fun x (_ : Fin 1) ↦ r x) S := by
    rw [isSemialgebraicOn_def]
    refine ⟨hS.isSemialgebraic, ?_⟩
    let emb : Fin (n + 1) → Fin n ⊕ Fin 1 :=
      Fin.cases (Sum.inr 0) (fun j ↦ Sum.inl j)
    convert hsec_semi.preimage_comp emb using 1
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_graphOn, mem_preimage, mem_image_cylinder]
    simp only [mem_sectionSet]
    have htail : Fin.tail (z ∘ emb) = z ∘ Sum.inl := by ext j; rfl
    have hzero : (z ∘ emb) 0 = z (Sum.inr 0) := rfl
    simp only [htail, hzero]
    refine ⟨fun ⟨hzS, hfz⟩ ↦ ⟨hzS, ?_⟩, fun ⟨hzS, hrz⟩ ↦ ⟨hzS, ?_⟩⟩
    · have h0 : r (z ∘ Sum.inl) = z (Sum.inr 0) := congrFun hfz 0
      rwa [hr ⟨z ∘ Sum.inl, hzS⟩] at h0
    · ext k
      rw [Subsingleton.elim k 0]
      change r (z ∘ Sum.inl) = z (Sum.inr 0)
      rwa [hr ⟨z ∘ Sum.inl, hzS⟩]
  exact ⟨r, hr, ⟨han_pi, hsemi⟩⟩

/-- Every ambient section or sector of a Lazard delineation over a Nash cell Nash-diffeomorphic to
`openCube d` is again a Nash submanifold Nash-diffeomorphic to `openCube e` (`e = d` or `d + 1`). -/
private lemma exists_nash_openCube_of_mem_lazard_stackCells {ι : Type*} {n d : ℕ}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) (hS : IsNashSubmanifold d S)
    {φ : (Fin d → ℝ) → Fin n → ℝ} (hφ : IsNashDiffeomorphismOn d d φ (openCube d) S)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells S D.root) :
    ∃ e, e ≤ n + 1 ∧ IsNashSubmanifold e E ∧
      ∃ Φ : (Fin e → ℝ) → Fin (n + 1) → ℝ, IsNashDiffeomorphismOn e e Φ (openCube e) E := by
  obtain ⟨ψ, hψ, hψL, _⟩ := hφ.exists_inv
  have hcons_eq {e : ℕ} (h : (Fin e → ℝ) → ℝ) (b : (Fin e → ℝ) → Fin n → ℝ)
      (hnash_h : NashOnSubmanifold e (fun u (_ : Fin 1) ↦ h u) (openCube e))
      (hnash_b : NashOnSubmanifold e b (openCube e)) :
      NashOnSubmanifold e (fun u ↦ Fin.cons (h u) (b u)) (openCube e) := by
    let p : Fin (n + 1) → MvPolynomial (Fin 1 ⊕ Fin n) ℝ :=
      Fin.cons (X (Sum.inl 0)) (fun j ↦ X (Sum.inr j))
    refine ((hnash_h.sumElim hnash_b).eval_comp p).congr fun u _ ↦ ?_
    ext k; cases k using Fin.cases <;> simp [p]
  rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · -- Case 1: Section `i` (dimension `d`).
    obtain ⟨r, hr, hr_nash⟩ := nashOnSubmanifold_lazard_root D hS i
    let Φ : (Fin d → ℝ) → Fin (n + 1) → ℝ := fun u ↦ Fin.cons (r (φ u)) (φ u)
    let Ψ : (Fin (n + 1) → ℝ) → Fin d → ℝ := fun y ↦ ψ (Fin.tail y)
    have hΦ_nash : NashOnSubmanifold d Φ (openCube d) :=
      hcons_eq (fun u ↦ r (φ u)) φ
        (hr_nash.comp hφ.nashOnSubmanifold hφ.bijOn.mapsTo) hφ.nashOnSubmanifold
    have hsec_an : IsAnalyticSubmanifold d (cylinder S '' sectionSet D.root i) :=
      D.isAnalyticSubmanifold_sectionSet hS.isAnalyticSubmanifold i
    have htail_an : AnalyticOnSubmanifold d Fin.tail (cylinder S '' sectionSet D.root i) :=
      (nashOnSubmanifold_eval (fun k : Fin n ↦ X k.succ) hsec_an
        ((D.isSemialgebraicStack hS.isSemialgebraic).isSemialgebraic_sectionSet
          i)).analyticOnSubmanifold.congr fun y _ ↦ by ext k; simp [Fin.tail]
    have hΨ_an : AnalyticOnSubmanifold d Ψ (cylinder S '' sectionSet D.root i) :=
      hψ.analyticOnSubmanifold.comp htail_an fun y hy ↦ (mem_image_cylinder.1 hy).1
    have hΦ_img : Φ '' openCube d = cylinder S '' sectionSet D.root i := by
      ext y
      rw [mem_image, mem_image_cylinder]
      simp only [mem_sectionSet]
      refine ⟨?_, fun ⟨hyS, hy0⟩ ↦ ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hφ.bijOn.mapsTo hu, (hr ⟨φ u, hφ.bijOn.mapsTo hu⟩).symm⟩
      · obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn hyS
        refine ⟨u, hu, ?_⟩
        rw [← Fin.cons_self_tail y]
        refine congrArg₂ Fin.cons ?_ hφu
        rw [← hy0, ← hr ⟨Fin.tail y, hyS⟩]
        exact congrArg r hφu
    have hL : LeftInvOn Ψ Φ (openCube d) := fun u hu ↦ by
      simp only [Ψ, Φ, Fin.tail_cons]
      exact hψL hu
    have hmain := isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
      (isOpen_openCube d) (openCube_nonempty d) hΦ_nash hΨ_an
      (by rw [← hΦ_img]; exact mapsTo_image _ _) hL
    rw [hΦ_img] at hmain
    exact ⟨d, Nat.le_succ_of_le hS.le, hmain.1, Φ, hmain.2⟩
  · -- Case 2: Sector `j` (dimension `d + 1`).
    have hsec_an : IsAnalyticSubmanifold (d + 1) (cylinder S '' sectorSet D.root j) :=
      isAnalyticSubmanifold_image_cylinder_sectorSet hS.isAnalyticSubmanifold
        D.continuous_root D.strictMono_root j
    have hsec_semi : IsSemialgebraic (cylinder S '' sectorSet D.root j) :=
      (D.isSemialgebraicStack hS.isSemialgebraic).isSemialgebraic_sectorSet j
    have htail_nash : NashOnSubmanifold (d + 1) (fun w : Fin (d + 1) → ℝ ↦ φ (Fin.tail w))
        (openCube (d + 1)) := by
      have hproj : NashOnSubmanifold (d + 1) Fin.tail (openCube (d + 1)) :=
        (nashOnSubmanifold_eval (fun k : Fin d ↦ X k.succ)
          (isAnalyticSubmanifold_openCube (d + 1)) (isSemialgebraic_openCube (d + 1))).congr
          fun w _ ↦ by ext k; simp [Fin.tail]
      exact hφ.nashOnSubmanifold.comp hproj fun w hw ↦ (mem_openCube_succ_iff.1 hw).2
    have hy_tail_an : AnalyticOnSubmanifold (d + 1) (fun y : Fin (n + 1) → ℝ ↦ ψ (Fin.tail y))
        (cylinder S '' sectorSet D.root j) :=
      hψ.analyticOnSubmanifold.comp
        ((nashOnSubmanifold_eval (fun k : Fin n ↦ X k.succ) hsec_an
          hsec_semi).analyticOnSubmanifold.congr fun y _ ↦ by ext k; simp [Fin.tail])
        fun y hy ↦ (mem_image_cylinder.1 hy).1
    have hy0_an : AnalyticOnSubmanifold (d + 1) (fun y : Fin (n + 1) → ℝ ↦ y 0)
        (cylinder S '' sectorSet D.root j) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1))).analyticOnNhd
        (cylinder S '' sectorSet D.root j)).analyticOnSubmanifold hsec_an
    -- Helper assembling sector Nash diffeomorphism from a fiber bijection `h` and inverse `g`.
    have sector_build (h : (Fin (d + 1) → ℝ) → ℝ) (g : (Fin (n + 1) → ℝ) → ℝ)
        (hh_nash : ∀ w ∈ openCube (d + 1), IsNashAt h w)
        (hg_an : AnalyticOnSubmanifold (d + 1) g (cylinder S '' sectorSet D.root j))
        (hbij_y0 : ∀ (u : Fin d → ℝ) (hu : u ∈ openCube d), ∀ t ∈ Ioo (-1 : ℝ) 1,
          (⟨φ u, hφ.bijOn.mapsTo hu⟩, h (Fin.cons t u)) ∈ sectorSet D.root j ∧
            g (Fin.cons (h (Fin.cons t u)) (φ u)) = t)
        (hsurj_y0 : ∀ y ∈ cylinder S '' sectorSet D.root j,
          g y ∈ Ioo (-1 : ℝ) 1 ∧
            h (Fin.cons (g y) (ψ (Fin.tail y))) = y 0) :
        IsNashSubmanifold (d + 1) (cylinder S '' sectorSet D.root j) ∧
          ∃ Φ : (Fin (d + 1) → ℝ) → Fin (n + 1) → ℝ,
            IsNashDiffeomorphismOn (d + 1) (d + 1) Φ (openCube (d + 1))
              (cylinder S '' sectorSet D.root j) := by
      let Φ : (Fin (d + 1) → ℝ) → Fin (n + 1) → ℝ := fun w ↦ Fin.cons (h w) (φ (Fin.tail w))
      let Ψ : (Fin (n + 1) → ℝ) → Fin (d + 1) → ℝ := fun y ↦ Fin.cons (g y) (ψ (Fin.tail y))
      have hh_sub : NashOnSubmanifold (d + 1) (fun w (_ : Fin 1) ↦ h w) (openCube (d + 1)) :=
        (isOpen_openCube (d + 1)).nashOnSubmanifold_iff.2
          ⟨isSemialgebraic_openCube (d + 1), fun w hw _ ↦ hh_nash w hw⟩
      have hΦ_nash : NashOnSubmanifold (d + 1) Φ (openCube (d + 1)) :=
        hcons_eq h (fun w ↦ φ (Fin.tail w)) hh_sub htail_nash
      have hΨ_an : AnalyticOnSubmanifold (d + 1) Ψ (cylinder S '' sectorSet D.root j) := by
        have hpair := hg_an.prod hy_tail_an
        have hcons_an : AnalyticOnNhd ℝ
            (fun p : ℝ × (Fin d → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) univ :=
          fun p _ ↦ analyticAt_pi_iff.2 fun k ↦ by
            cases k using Fin.cases with
            | zero => exact analyticAt_fst
            | succ l =>
              exact ((ContinuousLinearMap.proj (R := ℝ) l).analyticAt p.2).comp analyticAt_snd
        exact hcons_an.comp_analyticOnSubmanifold hpair (mapsTo_univ _ _)
      have hΦ_img : Φ '' openCube (d + 1) = cylinder S '' sectorSet D.root j := by
        ext y
        rw [mem_image]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨hw0, hwt⟩ := mem_openCube_succ_iff.1 hw
          rw [← Fin.cons_self_tail w]
          exact mem_image_cylinder.2 ⟨hφ.bijOn.mapsTo hwt, (hbij_y0 _ hwt _ hw0).1⟩
        · obtain ⟨hyS, _⟩ := mem_image_cylinder.1 hy
          obtain ⟨hgy, hhy⟩ := hsurj_y0 y hy
          have hψy : ψ (Fin.tail y) ∈ openCube d := by
            obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn hyS
            rwa [← hφu, hψL hu]
          refine ⟨Fin.cons (g y) (ψ (Fin.tail y)), mem_openCube_succ_iff.2 ⟨hgy, hψy⟩, ?_⟩
          simp only [Φ, Fin.tail_cons, hhy]
          have hφψ : φ (ψ (Fin.tail y)) = Fin.tail y := by
            obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn hyS
            rw [← hφu, hψL hu]
          rw [hφψ, Fin.cons_self_tail]
      have hL : LeftInvOn Ψ Φ (openCube (d + 1)) := fun w hw ↦ by
        obtain ⟨hw0, hwt⟩ := mem_openCube_succ_iff.1 hw
        have hgw : g (Fin.cons (h w) (φ (Fin.tail w))) = w 0 := by
          simpa only [Fin.cons_self_tail] using (hbij_y0 _ hwt _ hw0).2
        simp only [Ψ, Φ, Fin.tail_cons, hψL hwt, hgw, Fin.cons_self_tail]
      have hmain := isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
        (isOpen_openCube (d + 1)) (openCube_nonempty (d + 1)) hΦ_nash hΨ_an
        (by rw [← hΦ_img]; exact mapsTo_image _ _) hL
      rw [hΦ_img] at hmain
      exact ⟨hmain.1, Φ, hmain.2⟩
    -- Dispatch on whether `D.count = 0` or `D.count = k + 1`.
    rcases Nat.eq_zero_or_pos D.count with hcount | hpos
    · -- Unbounded full cylinder `S × ℝ`: `h w = w 0 / (1 - w 0 ^ 2)` and
      -- `g y = 2 * y 0 / (1 + √(1 + 4 * y 0 ^ 2))`.
      let h : (Fin (d + 1) → ℝ) → ℝ := fun w ↦ w 0 / (1 - w 0 ^ 2)
      let g : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ 2 * y 0 / (1 + Real.sqrt (1 + 4 * y 0 ^ 2))
      have hh_nash : ∀ w ∈ openCube (d + 1), IsNashAt h w := fun w hw ↦ by
        obtain ⟨hw0, _⟩ := mem_openCube_succ_iff.1 hw
        have hden : 1 - w 0 ^ 2 ≠ 0 := by nlinarith [hw0.1, hw0.2]
        exact (isNashAt_apply 0).fun_div
          ((isNashAt_const 1).fun_sub ((isNashAt_apply 0).fun_pow 2)) hden
      have hg_an : AnalyticOnSubmanifold (d + 1) g (cylinder S '' sectorSet D.root j) := by
        have h1d : AnalyticOnNhd ℝ (fun s : ℝ ↦ 2 * s / (1 + Real.sqrt (1 + 4 * s ^ 2))) univ := by
          intro s _
          have hpos : 0 < 1 + 4 * s ^ 2 := by positivity
          have hsqrt : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt (1 + 4 * t ^ 2)) s := by
            have hg : AnalyticAt ℝ (fun t : ℝ ↦ 1 + 4 * t ^ 2) s :=
              analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
            exact ((analyticAt_const (v := (1 / 2 : ℝ))).fun_mul (hg.log hpos)).rexp'.congr <| by
              filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
          have hden : 1 + Real.sqrt (1 + 4 * s ^ 2) ≠ 0 := by positivity
          exact (analyticAt_const.mul analyticAt_id).div (analyticAt_const.add hsqrt) hden
        exact h1d.comp_analyticOnSubmanifold hy0_an (mapsTo_univ _ _)
      have hsec_univ (x : S) (s : ℝ) : (x, s) ∈ sectorSet D.root j := by
        rw [mem_sectorSet]
        exact ⟨fun i _ ↦ Fin.elim0 (hcount ▸ i), fun i _ ↦ Fin.elim0 (hcount ▸ i)⟩
      have hres := sector_build h g hh_nash hg_an
        (fun u _ t ht ↦ ⟨hsec_univ _ _, by
          simp only [g, h, Fin.cons_zero]
          have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hsq : 1 + 4 * (t / (1 - t ^ 2)) ^ 2 = ((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 := by
            field_simp; ring
          rw [hsq, Real.sqrt_sq (by positivity)]
          field_simp; ring⟩)
        (fun y _ ↦ by
          simp only [g, h, Fin.cons_zero]
          set s := y 0
          set q := Real.sqrt (1 + 4 * s ^ 2)
          have hq_pos : 0 < q := Real.sqrt_pos.2 (by positivity)
          have hq_sq : q ^ 2 = 1 + 4 * s ^ 2 := Real.sq_sqrt (by positivity)
          have hden_pos : 0 < 1 + q := by linarith
          have habs : (2 * s) ^ 2 < (1 + q) ^ 2 := by nlinarith [hq_sq, hq_pos]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [lt_div_iff₀ hden_pos]; nlinarith [habs, hden_pos]
          · rw [div_lt_iff₀ hden_pos]; nlinarith [habs, hden_pos]
          · have hsub : 1 - (2 * s / (1 + q)) ^ 2 = 2 / (1 + q) := by
              field_simp
              linarith [hq_sq]
            rw [hsub]
            field_simp)
      exact ⟨d + 1, Nat.succ_le_succ hS.le, hres.1, hres.2⟩
    · obtain ⟨k, hcount⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hm : ∀ x : S, Monotone fun i : Fin D.count ↦ D.root i x :=
        fun x ↦ (D.strictMono_root x).monotone
      -- Helper extracting Nash root on `openCube (d + 1)` and analytic root on the sector.
      have root_lifts (idx : Fin D.count) :
          ∃ r : (Fin n → ℝ) → ℝ, (∀ x : S, r x = D.root idx x) ∧
            (∀ w ∈ openCube (d + 1), IsNashAt (fun z ↦ r (φ (Fin.tail z))) w) ∧
            AnalyticOnSubmanifold (d + 1) (fun y : Fin (n + 1) → ℝ ↦ r (Fin.tail y))
              (cylinder S '' sectorSet D.root j) := by
        obtain ⟨r, hr, hr_nash⟩ := nashOnSubmanifold_lazard_root D hS idx
        have h1 : NashOnSubmanifold (d + 1) (fun z (_ : Fin 1) ↦ r (φ (Fin.tail z)))
            (openCube (d + 1)) :=
          hr_nash.comp htail_nash fun w hw ↦ hφ.bijOn.mapsTo (mem_openCube_succ_iff.1 hw).2
        have h1_at := ((isOpen_openCube (d + 1)).nashOnSubmanifold_iff.1 h1).2
        have h2 : AnalyticOnSubmanifold (d + 1) (fun y : Fin (n + 1) → ℝ ↦ r (Fin.tail y))
            (cylinder S '' sectorSet D.root j) := by
          have hr_sc : AnalyticOnSubmanifold d r S :=
            (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticOnNhd
              univ).comp_analyticOnSubmanifold
              hr_nash.analyticOnSubmanifold (mapsTo_univ _ _)).congr fun x _ ↦ rfl
          exact hr_sc.comp
            ((nashOnSubmanifold_eval (fun l : Fin n ↦ X l.succ) hsec_an
              hsec_semi).analyticOnSubmanifold.congr fun y _ ↦ by ext l; simp [Fin.tail])
            fun y hy ↦ (mem_image_cylinder.1 hy).1
        exact ⟨r, hr, fun w hw ↦ h1_at w hw 0, h2⟩
      have hsub_an : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.1 - p.2) univ :=
        fun _ _ ↦ analyticAt_fst.fun_sub analyticAt_snd
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · -- Lowest sector `y 0 < r₀ (Fin.tail y)`: `h w = r₀ - (1 - w 0) / (1 + w 0)`.
        let i0 : Fin D.count := ⟨0, hpos⟩
        obtain ⟨r0, hr0, hr0_nash, hr0_an⟩ := root_lifts i0
        let h : (Fin (d + 1) → ℝ) → ℝ := fun w ↦ r0 (φ (Fin.tail w)) - (1 - w 0) / (1 + w 0)
        let g : (Fin (n + 1) → ℝ) → ℝ := fun y ↦
          (1 - (r0 (Fin.tail y) - y 0)) / (1 + (r0 (Fin.tail y) - y 0))
        have hh_nash : ∀ w ∈ openCube (d + 1), IsNashAt h w := fun w hw ↦ by
          obtain ⟨hw0, _⟩ := mem_openCube_succ_iff.1 hw
          exact (hr0_nash w hw).fun_sub (((isNashAt_const 1).fun_sub (isNashAt_apply 0)).fun_div
            ((isNashAt_const 1).fun_add (isNashAt_apply 0)) (by linarith [hw0.1]))
        have hmem_low (y : Fin (n + 1) → ℝ) (hy : y ∈ cylinder S '' sectorSet D.root j) :
            y 0 < r0 (Fin.tail y) := by
          obtain ⟨hyS, hsec⟩ := mem_image_cylinder.1 hy
          rw [hr0 ⟨Fin.tail y, hyS⟩]
          exact (mem_sectorSet.1 hsec).2 i0 (Fin.le_iff_val_le_val.2 (by simp [i0, hj0]))
        have hg_an : AnalyticOnSubmanifold (d + 1) g (cylinder S '' sectorSet D.root j) := by
          have hdiff : AnalyticOnSubmanifold (d + 1)
              (fun y : Fin (n + 1) → ℝ ↦ r0 (Fin.tail y) - y 0)
              (cylinder S '' sectorSet D.root j) :=
            hsub_an.comp_analyticOnSubmanifold (hr0_an.prod hy0_an) (mapsTo_univ _ _)
          have hrat : AnalyticOnNhd ℝ (fun s : ℝ ↦ (1 - s) / (1 + s)) {s : ℝ | 0 < s} :=
            fun s hs ↦ (analyticAt_const.fun_sub analyticAt_id).div
              (analyticAt_const.fun_add analyticAt_id) (by have hs' : 0 < s := hs; linarith)
          exact hrat.comp_analyticOnSubmanifold hdiff fun y hy ↦ sub_pos.2 (hmem_low y hy)
        have hres := sector_build h g hh_nash hg_an
          (fun u hu t ht ↦ by
            have ht1 : 0 < 1 + t := by linarith [ht.1]
            have ht2 : 0 < 1 - t := by linarith [ht.2]
            have hlt0 : h (Fin.cons t u) < D.root i0 ⟨φ u, hφ.bijOn.mapsTo hu⟩ := by
              simp only [h, Fin.cons_zero, Fin.tail_cons, hr0 ⟨φ u, hφ.bijOn.mapsTo hu⟩]
              linarith [div_pos ht2 ht1]
            refine ⟨?_, ?_⟩
            · rw [mem_sectorSet]
              refine ⟨fun i hi ↦ ?_, fun i _ ↦ hlt0.trans_le (hm _ ?_)⟩
              · exact absurd (Fin.lt_def.1 hi) (by simp [hj0])
              · exact Fin.le_iff_val_le_val.2 (by simp [i0])
            · simp only [g, h, Fin.cons_zero, Fin.tail_cons]; field_simp; ring)
          (fun y hy ↦ by
            have hpos' : 0 < r0 (Fin.tail y) - y 0 := sub_pos.2 (hmem_low y hy)
            obtain ⟨hyS, _⟩ := mem_image_cylinder.1 hy
            have hφψ : φ (ψ (Fin.tail y)) = Fin.tail y := by
              obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn hyS
              rw [← hφu, hψL hu]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [g]; rw [lt_div_iff₀ (by linarith)]; linarith
            · simp only [g]; rw [div_lt_iff₀ (by linarith)]; linarith
            · simp only [h, g, Fin.cons_zero, Fin.tail_cons, hφψ]; field_simp; ring)
        exact ⟨d + 1, Nat.succ_le_succ hS.le, hres.1, hres.2⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hjlast | hjmid
        · -- Highest sector `r_last (Fin.tail y) < y 0`: `h w = r_last + (1 + w 0) / (1 - w 0)`.
          let il : Fin D.count := ⟨k, by omega⟩
          obtain ⟨rl, hrl, hrl_nash, hrl_an⟩ := root_lifts il
          let h : (Fin (d + 1) → ℝ) → ℝ := fun w ↦ rl (φ (Fin.tail w)) + (1 + w 0) / (1 - w 0)
          let g : (Fin (n + 1) → ℝ) → ℝ := fun y ↦
            ((y 0 - rl (Fin.tail y)) - 1) / ((y 0 - rl (Fin.tail y)) + 1)
          have hh_nash : ∀ w ∈ openCube (d + 1), IsNashAt h w := fun w hw ↦ by
            obtain ⟨hw0, _⟩ := mem_openCube_succ_iff.1 hw
            exact (hrl_nash w hw).fun_add (((isNashAt_const 1).fun_add (isNashAt_apply 0)).fun_div
              ((isNashAt_const 1).fun_sub (isNashAt_apply 0)) (by linarith [hw0.2]))
          have hmem_high (y : Fin (n + 1) → ℝ) (hy : y ∈ cylinder S '' sectorSet D.root j) :
              rl (Fin.tail y) < y 0 := by
            obtain ⟨hyS, hsec⟩ := mem_image_cylinder.1 hy
            rw [hrl ⟨Fin.tail y, hyS⟩]
            exact (mem_sectorSet.1 hsec).1 il (Fin.lt_def.2 (by simp [il]; omega))
          have hg_an : AnalyticOnSubmanifold (d + 1) g (cylinder S '' sectorSet D.root j) := by
            have hdiff : AnalyticOnSubmanifold (d + 1)
                (fun y : Fin (n + 1) → ℝ ↦ y 0 - rl (Fin.tail y))
                (cylinder S '' sectorSet D.root j) :=
              hsub_an.comp_analyticOnSubmanifold (hy0_an.prod hrl_an) (mapsTo_univ _ _)
            have hrat : AnalyticOnNhd ℝ (fun s : ℝ ↦ (s - 1) / (s + 1)) {s : ℝ | 0 < s} :=
              fun s hs ↦ (analyticAt_id.fun_sub analyticAt_const).div
                (analyticAt_id.fun_add analyticAt_const) (by have hs' : 0 < s := hs; linarith)
            exact hrat.comp_analyticOnSubmanifold hdiff fun y hy ↦ sub_pos.2 (hmem_high y hy)
          have hres := sector_build h g hh_nash hg_an
            (fun u hu t ht ↦ by
              have ht1 : 0 < 1 + t := by linarith [ht.1]
              have ht2 : 0 < 1 - t := by linarith [ht.2]
              have hgt : D.root il ⟨φ u, hφ.bijOn.mapsTo hu⟩ < h (Fin.cons t u) := by
                simp only [h, Fin.cons_zero, Fin.tail_cons, hrl ⟨φ u, hφ.bijOn.mapsTo hu⟩]
                linarith [div_pos ht1 ht2]
              refine ⟨?_, ?_⟩
              · rw [mem_sectorSet]
                refine ⟨fun i _ ↦ (hm _ ?_).trans_lt hgt, fun i hi ↦ ?_⟩
                · exact Fin.le_iff_val_le_val.2 (by simp [il]; omega)
                · have hival := i.isLt
                  have hle := Fin.le_iff_val_le_val.1 hi
                  simp only [Fin.val_castSucc, hjlast] at hle
                  omega
              · simp only [g, h, Fin.cons_zero, Fin.tail_cons]; field_simp; ring)
            (fun y hy ↦ by
              have hpos' : 0 < y 0 - rl (Fin.tail y) := sub_pos.2 (hmem_high y hy)
              obtain ⟨hyS, _⟩ := mem_image_cylinder.1 hy
              have hφψ : φ (ψ (Fin.tail y)) = Fin.tail y := by
                obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn hyS
                rw [← hφu, hψL hu]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · simp only [g]; rw [lt_div_iff₀ (by linarith)]; linarith
              · simp only [g]; rw [div_lt_iff₀ (by linarith)]; linarith
              · simp only [h, g, Fin.cons_zero, Fin.tail_cons, hφψ]; field_simp; ring)
          exact ⟨d + 1, Nat.succ_le_succ hS.le, hres.1, hres.2⟩
        · -- Bounded sector `r_a < y 0 < r_b`: affine interpolation in `t ∈ (-1, 1)`.
          let ia : Fin D.count := ⟨j.val - 1, by omega⟩
          let ib : Fin D.count := ⟨j.val, hjmid⟩
          obtain ⟨ra, hra, hra_nash, hra_an⟩ := root_lifts ia
          obtain ⟨rb, hrb, hrb_nash, hrb_an⟩ := root_lifts ib
          let h : (Fin (d + 1) → ℝ) → ℝ := fun w ↦
            ((1 - w 0) / 2) * ra (φ (Fin.tail w)) + ((1 + w 0) / 2) * rb (φ (Fin.tail w))
          let g : (Fin (n + 1) → ℝ) → ℝ := fun y ↦
            (2 * y 0 - (ra (Fin.tail y) + rb (Fin.tail y))) /
              (rb (Fin.tail y) - ra (Fin.tail y))
          have hh_nash : ∀ w ∈ openCube (d + 1), IsNashAt h w := fun w hw ↦
            (((isNashAt_const (1 / 2)).fun_mul
              ((isNashAt_const 1).fun_sub (isNashAt_apply 0))).fun_mul (hra_nash w hw)).fun_add
            (((isNashAt_const (1 / 2)).fun_mul
              ((isNashAt_const 1).fun_add (isNashAt_apply 0))).fun_mul (hrb_nash w hw))
              |>.congr (Eventually.of_forall fun z ↦ by dsimp [h]; ring)
          have hmem_mid (y : Fin (n + 1) → ℝ) (hy : y ∈ cylinder S '' sectorSet D.root j) :
              ra (Fin.tail y) < y 0 ∧ y 0 < rb (Fin.tail y) := by
            obtain ⟨hyS, hsec⟩ := mem_image_cylinder.1 hy
            rw [hra ⟨Fin.tail y, hyS⟩, hrb ⟨Fin.tail y, hyS⟩]
            exact ⟨(mem_sectorSet.1 hsec).1 ia
                (Fin.lt_def.2 (by simp only [Fin.val_castSucc, ia]; omega)),
              (mem_sectorSet.1 hsec).2 ib (Fin.le_iff_val_le_val.2 (by simp [ib]))⟩
          have hg_an : AnalyticOnSubmanifold (d + 1) g (cylinder S '' sectorSet D.root j) := by
            have htriple := hy0_an.prod (hra_an.prod hrb_an)
            have hrat : AnalyticOnNhd ℝ
                (fun p : ℝ × ℝ × ℝ ↦ (2 * p.1 - (p.2.1 + p.2.2)) / (p.2.2 - p.2.1))
                {p : ℝ × ℝ × ℝ | p.2.1 < p.2.2} := fun p hp ↦
              ((analyticAt_const.fun_mul analyticAt_fst).fun_sub
                ((analyticAt_fst.comp analyticAt_snd).fun_add
                  (analyticAt_snd.comp analyticAt_snd))).div
                ((analyticAt_snd.comp analyticAt_snd).fun_sub
                  (analyticAt_fst.comp analyticAt_snd))
                (sub_ne_zero.2 (hp : p.2.1 < p.2.2).ne')
            exact hrat.comp_analyticOnSubmanifold htriple fun y hy ↦
              (hmem_mid y hy).1.trans (hmem_mid y hy).2
          have hres := sector_build h g hh_nash hg_an
            (fun u hu t ht ↦ by
              have hab : ra (φ u) < rb (φ u) := by
                rw [hra ⟨φ u, hφ.bijOn.mapsTo hu⟩, hrb ⟨φ u, hφ.bijOn.mapsTo hu⟩]
                exact D.strictMono_root _ (Fin.lt_def.2 (by dsimp only [ia, ib]; omega))
              have hlo : D.root ia ⟨φ u, hφ.bijOn.mapsTo hu⟩ < h (Fin.cons t u) := by
                rw [← hra ⟨φ u, hφ.bijOn.mapsTo hu⟩]
                simp only [h, Fin.cons_zero, Fin.tail_cons]
                nlinarith [ht.1, ht.2, hab]
              have hhi : h (Fin.cons t u) < D.root ib ⟨φ u, hφ.bijOn.mapsTo hu⟩ := by
                rw [← hrb ⟨φ u, hφ.bijOn.mapsTo hu⟩]
                simp only [h, Fin.cons_zero, Fin.tail_cons]
                nlinarith [ht.1, ht.2, hab]
              refine ⟨?_, ?_⟩
              · rw [mem_sectorSet_iff_of_monotone hm]
                refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
                · have hia : i = ia := by
                    have hival : i.val + 1 = j.val := congrArg Fin.val hi
                    exact Fin.ext (by simp [ia]; omega)
                  rwa [hia]
                · have hib : i = ib := by
                    have hival : i.val = j.val := by
                      simpa only [Fin.val_castSucc] using congrArg Fin.val hi
                    exact Fin.ext (by simp [ib]; omega)
                  rwa [hib]
              · simp only [g, h, Fin.cons_zero, Fin.tail_cons]
                have hne : rb (φ u) - ra (φ u) ≠ 0 := sub_ne_zero.2 hab.ne'
                field_simp; ring)
            (fun y hy ↦ by
              obtain ⟨h1, h2⟩ := hmem_mid y hy
              have hden : 0 < rb (Fin.tail y) - ra (Fin.tail y) := sub_pos.2 (h1.trans h2)
              obtain ⟨hyS, _⟩ := mem_image_cylinder.1 hy
              have hφψ : φ (ψ (Fin.tail y)) = Fin.tail y := by
                obtain ⟨u, hu, hφu⟩ := hφ.bijOn.surjOn hyS
                rw [← hφu, hψL hu]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · simp only [g]; rw [lt_div_iff₀ hden]; linarith
              · simp only [g]; rw [div_lt_iff₀ hden]; linarith
              · simp only [h, g, Fin.cons_zero, Fin.tail_cons, hφψ]; field_simp; ring)
          exact ⟨d + 1, Nat.succ_le_succ hS.le, hres.1, hres.2⟩

/-- **Sign-invariant CAD into open-cube Nash cells.** Every finite family
`F : Finset (MvPolynomial (Fin n) ℝ)` admits a cylindrical algebraic decomposition `𝓒` of
$\mathbb{R}^n$ on whose cells every $f \in F$ is sign-invariant (and Lazard valuation-invariant in
reverse coordinate order), and every cell $E \in 𝓒$ is a Nash submanifold Nash-diffeomorphic to
`openCube d` for some $d \le n$. -/
theorem exists_isCAD_nash_openCube {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝓒, IsCAD n 𝓒 ∧
      (∀ E ∈ 𝓒, ∃ d, d ≤ n ∧ IsNashSubmanifold d E ∧
        ∃ φ : (Fin d → ℝ) → Fin n → ℝ, IsNashDiffeomorphismOn d d φ (openCube d) E) ∧
      ∀ f ∈ F, ∀ E ∈ 𝓒, SignInvariant (fun x ↦ eval x f) E := by
  suffices h : ∃ 𝓒, IsCAD n 𝓒 ∧
      (∀ E ∈ 𝓒, ∃ d, d ≤ n ∧ IsNashSubmanifold d E ∧
        ∃ φ : (Fin d → ℝ) → Fin n → ℝ, IsNashDiffeomorphismOn d d φ (openCube d) E) ∧
      ∀ f ∈ F, ∀ E ∈ 𝓒, ∀ x ∈ E, ∀ y ∈ E,
        f.lazardValuationReindex Fin.revPerm x = f.lazardValuationReindex Fin.revPerm y by
    obtain ⟨𝓒, h𝓒, hnash, hv⟩ := h
    exact ⟨𝓒, h𝓒, hnash, fun f hf E hE ↦
      (h𝓒.isConnected hE).isPreconnected.signInvariant_eval_of_lazardValuationReindex_eq
        (hv f hf E hE)⟩
  induction n with
  | zero =>
    refine ⟨{univ}, .zero, fun E hE ↦ ⟨0, le_rfl, ?_, id, ?_⟩,
      fun _ _ _ _ x _ y _ ↦ by rw [Subsingleton.elim x y]⟩
    · rw [mem_singleton_iff.1 hE, ← openCube_zero]
      exact isNashSubmanifold_openCube 0
    · rw [mem_singleton_iff.1 hE, ← openCube_zero]
      exact IsNashDiffeomorphismOn.refl (isNashSubmanifold_openCube 0)
  | succ n ih =>
    classical
    let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := Classical.arbitrary _
    let Φalg : MvPolynomial (Fin (n + 1)) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin n) ℝ) :=
      ((renameEquiv ℝ Fin.revPerm).trans (renameEquiv ℝ finSuccEquivLast)).trans
        (optionEquivLeft ℝ (Fin n))
    let A := F.image Φalg
    obtain ⟨B, hB⟩ := A.exists_isIrreducibleBasis
    obtain ⟨𝓓, h𝓓, hnash, hv⟩ := ih ((A.lazardProjection B).image (rename Fin.revPerm.symm))
    have hproj (q) (hq : q ∈ A.lazardProjection B) (C) (hC : C ∈ 𝓓)
        (x) (hx : x ∘ Fin.revPerm ∈ C) (y) (hy : y ∘ Fin.revPerm ∈ C) :
        q.lazardValuation x = q.lazardValuation y := by
      simpa only [lazardValuationReindex_rename_symm, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id] using hv _ (Finset.mem_image_of_mem _ hq) C hC _ hx _ hy
    let Gfam : A → MvPolynomial (Fin (n + 1)) ℝ :=
      fun f ↦ rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm f.val)
    have hD (C) (hC : C ∈ 𝓓) :
        Nonempty (LazardDelineation Gfam ((fun x ↦ x ∘ Fin.revPerm.symm.symm) ⁻¹' C)) := by
      obtain ⟨d, _, hCd, _⟩ := hnash C hC
      exact nonempty_lazardDelineation_of_lazardProjection hB.isSquarefreeBasis
        (hCd.isAnalyticSubmanifold.preimage_comp_equiv _)
        ((Homeomorph.piCongrLeft _).symm.isPreconnected_preimage.2
          (h𝓓.isConnected hC).isPreconnected) fun q hq ↦ hproj q hq C hC
    obtain ⟨𝓒, h𝓒, -, hP⟩ := h𝓓.exists_succ_of_forall_exists_stack
      (fun E ↦ (∃ d, d ≤ n + 1 ∧ IsNashSubmanifold d E ∧
          ∃ φ : (Fin d → ℝ) → Fin (n + 1) → ℝ, IsNashDiffeomorphismOn d d φ (openCube d) E) ∧
        ∀ f : A, ∀ x ∈ E, ∀ y ∈ E,
          (Gfam f).lazardValuation (Fin.snoc (Fin.tail x ∘ Fin.revPerm.symm) (x 0)) =
            (Gfam f).lazardValuation (Fin.snoc (Fin.tail y ∘ Fin.revPerm.symm) (y 0)))
      fun C hC ↦ by
        obtain ⟨D⟩ := hD C hC
        obtain ⟨d, _, hCd, φC, hφC⟩ := hnash C hC
        obtain ⟨hSd, φS, hφS⟩ :=
          isNashSubmanifold_and_diffeo_preimage_perm hCd hφC Fin.revPerm.symm.symm
        generalize hS : (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm.symm) ⁻¹' C = S at D hSd hφS
        have hCS : C = (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' S := by
          ext x
          rw [← hS, mem_preimage, mem_preimage]
          have hcomp : (x ∘ Fin.revPerm.symm) ∘ Fin.revPerm.symm.symm = x := by
            ext j; simp
          rw [hcomp]
        subst hCS
        obtain ⟨hθ, -⟩ := (D.isSemialgebraicStack hSd.isSemialgebraic).reindex Fin.revPerm.symm
          fun E₀ hE₀ ↦ (D.exists_isAnalyticSubmanifold_of_mem_stackCells
            hSd.isAnalyticSubmanifold hE₀).imp fun _ h ↦ h.2
        refine ⟨D.count, fun i x ↦ D.root i ⟨x.val ∘ Fin.revPerm.symm, x.property⟩, hθ,
          fun E hE ↦ ?_⟩
        rw [stackCells_comp] at hE
        obtain ⟨E₀, hE₀, rfl⟩ := hE
        obtain ⟨e, he, hE₀_nash, Φ₀, hΦ₀⟩ :=
          exists_nash_openCube_of_mem_lazard_stackCells D hSd hφS hE₀
        let σcyl : Equiv.Perm (Fin (n + 1)) :=
          (_root_.finSuccEquiv n).trans (Equiv.optionCongr Fin.revPerm.symm) |>.trans
            (_root_.finSuccEquiv n).symm
        have hcyl_eq : (fun y : Fin (n + 1) → ℝ ↦ Fin.cons (y 0) (Fin.tail y ∘ Fin.revPerm.symm)) =
            fun y ↦ y ∘ σcyl := by
          funext y k
          cases k using Fin.cases <;> simp [σcyl, Fin.tail]
        rw [hcyl_eq]
        obtain ⟨hE_nash, Φ, hΦ⟩ :=
          isNashSubmanifold_and_diffeo_preimage_perm hE₀_nash hΦ₀ σcyl
        refine ⟨⟨e, he, hE_nash, Φ, hΦ⟩, fun f x hx y hy ↦ ?_⟩
        rw [← hcyl_eq] at hx hy
        simpa only [Fin.tail_cons, Fin.cons_zero] using
          D.lazardValuation_snoc_eq_of_mem_stackCells f hE₀ hx hy
    have hsnoc (x : Fin (n + 1) → ℝ) :
        Fin.snoc (Fin.tail x ∘ Fin.revPerm.symm) (x 0) = x ∘ Fin.revPerm.symm :=
      Fin.snoc_tail_comp_rev x
    refine ⟨𝓒, h𝓒, fun E hE ↦ (hP E hE).1, fun f hf E hE x hx y hy ↦ ?_⟩
    have h := (hP E hE).2 ⟨Φalg f, Finset.mem_image_of_mem _ hf⟩ x hx y hy
    have hEq : Gfam ⟨Φalg f, Finset.mem_image_of_mem _ hf⟩ = rename Fin.revPerm f := by
      simp only [Gfam, Φalg, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, renameEquiv_apply]
      rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
    rw [hEq, hsnoc, hsnoc] at h
    rwa [lazardValuationReindex_def, lazardValuationReindex_def]

/-- **Open-cube Nash cell decomposition of semialgebraic sets**
(Bochnak–Coste–Roy, Proposition 2.9.10). Every semialgebraic subset $A \subseteq \mathbb{R}^n$ is a
finite pairwise-disjoint union $A = \bigsqcup_{i \in \mathrm{Fin}\,k} M_i$ of Nash submanifolds
$M_i \subseteq \mathbb{R}^n$ of dimensions $d_i \le n$, each Nash-diffeomorphic via an explicit map
$\phi_i \colon (-1, 1)^{d_i} \to M_i$ to the open hypercube $(-1, 1)^{d_i}$ (with
$\dim(M_i) = d_i$). -/
theorem _root_.TauCeti.IsSemialgebraic.exists_nash_openCube_partition {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsSemialgebraic A) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (M : Fin k → Set (Fin n → ℝ))
      (φ : ∀ i : Fin k, (Fin (d i) → ℝ) → Fin n → ℝ),
      A = (⋃ i : Fin k, M i) ∧
      Pairwise (Disjoint on M) ∧
      (∀ i : Fin k, d i ≤ n) ∧
      (∀ i : Fin k, IsNashSubmanifold (d i) (M i)) ∧
      (∀ i : Fin k, semialgebraicDim (M i) = d i) ∧
      ∀ i : Fin k, IsNashDiffeomorphismOn (d i) (d i) (φ i) (openCube (d i)) (M i) := by
  classical
  obtain ⟨m, p, Ψ, rfl⟩ := hA.exists_eq_setOf_sign_eval
  obtain ⟨𝓒, h𝓒, hnash, hp⟩ := exists_isCAD_nash_openCube (Finset.univ.image p)
  let S := {x : Fin n → ℝ | Ψ fun i ↦ SignType.sign (eval x (p i))}
  have hadapt : ∀ E ∈ 𝓒, E ⊆ S ∨ Disjoint E S := fun E hE ↦
    subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i))
      (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE) Ψ
  let Acells := {E ∈ 𝓒 | E ⊆ S}
  have hfin : Acells.Finite := h𝓒.finite.subset (sep_subset _ _)
  let Fset : Finset (Set (Fin n → ℝ)) := hfin.toFinset
  let e : Fin Fset.card ≃ Fset := Fset.equivFin.symm
  have hmem (i : Fin Fset.card) : (e i).val ∈ 𝓒 ∧ (e i).val ⊆ S :=
    hfin.mem_toFinset.1 (e i).property
  choose d hd_le hM_nash φ hφ using fun i : Fin Fset.card ↦ hnash (e i).val (hmem i).1
  refine ⟨Fset.card, d, fun i ↦ (e i).val, φ, ?_, ?_, hd_le, hM_nash,
    fun i ↦ (hM_nash i).semialgebraicDim_eq, hφ⟩
  · change S = ⋃ i : Fin Fset.card, (e i).val
    rw [← h𝓒.sUnion_sep_subset hadapt]
    ext x
    simp only [mem_sUnion, mem_iUnion]
    refine ⟨fun ⟨E, hEA, hxE⟩ ↦ ?_, fun ⟨i, hxi⟩ ↦ ⟨(e i).val, hmem i, hxi⟩⟩
    have hEF : E ∈ Fset := hfin.mem_toFinset.2 hEA
    exact ⟨e.symm ⟨E, hEF⟩, by simpa using hxE⟩
  · intro i j hij
    refine h𝓒.isPartition.pairwiseDisjoint (hmem i).1 (hmem j).1 ?_
    intro heq
    exact hij (e.injective (Subtype.ext heq))

end CellDecomposition

end RealAlgebraic
