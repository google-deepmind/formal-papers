module

public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.Equivariance
public import PaperLib.Combinatorics.RibbonGraph.Symmetry

/-!
# Metric Ribbon Graph Isomorphisms, Mirror Reversal, Bipartiteness, and Regular Maps

Foundations (under standard Lean axioms) on `PaperLib.RibbonGraph` and
  `TauCeti.BipartiteRibbonGraph`
for metric isomorphisms, orientation reversal, bipartiteness, automorphism groups, regularity, and
generating-pair reflexibility criteria:

1. **Metric ribbon isomorphisms**: `PaperLib.RibbonGraph.Iso.IsMetricIso` and
   `PaperLib.RibbonGraph.AreMetricIso` form an equivalence relation preserving `IsMetric`,
   `facePerimeterLinearMap`, and `totalLength`.
2. **Orientation reversal (mirror image) and reflexibility**: `PaperLib.RibbonGraph.mirror` inverts
   `rot` while keeping `D` and `edgeRev`, giving `facePerm = M.rot * M.edgeRev` and preserving
   `vertexCount`, `edgeCount`, `faceCount`, `eulerChar`, `genus`, `monodromyGroup`, `IsConnected`,
   and face perimeters along `mirrorEdgeEquiv` and `mirrorFaceEquiv`. A map is `IsReflexible` when
   `Nonempty (M.Iso (mirror M))`.
3. **Bipartiteness bridge**: `PaperLib.RibbonGraph.IsBipartite`,
   `PaperLib.RibbonGraph.ofBipartite`, `PaperLib.RibbonGraph.toBipartiteOfColoring`, and
   `PaperLib.RibbonGraph.isBipartite_iff_exists_bipartiteRibbonGraph` identify `2`-colorable
   uncolored ribbon graphs with `TauCeti.BipartiteRibbonGraph`.
4. **Automorphism groups, regularity, and Tutte subdivision bridges**: `PaperLib.RibbonGraph.Aut`
   (`M.Iso M`) acts faithfully on `M.D` via `Aut.dartHom` onto the centralizer of
   `M.monodromyGroup`, freely when connected. A map is `IsRegular` when connected with transitive
   `Aut` action on darts. `toBipartite` commutes with `mirror` (`toBipartite_mirror`), induces
   `autMulEquivToBipartite : Aut M ≃* M.toBipartite.Aut`, and preserves regularity and
   reflexibility.
5. **Generating pairs and reflexibility criteria**: on a regular `BipartiteRibbonGraph` (with `e₀`),
   `faceGen`, `blackGen`, `whiteGen` satisfy `faceGen * blackGen * whiteGen = 1` and generate
   `Γ.Aut`; `Γ` is reflexible iff some `MulAut Γ.Aut` simultaneously inverts `(faceGen, blackGen)`
   (equivalently `(blackGen, whiteGen)`). On a regular `RibbonGraph` (with `d₀`), `faceGen`,
   `vertexGen`, and `edgeInv = faceGen * vertexGen` (`edgeInv ^ 2 = 1`) satisfy the analogous
   generation and reflexibility laws.

## Main definitions

* `PaperLib.RibbonGraph.Iso.IsMetricIso`, `PaperLib.RibbonGraph.AreMetricIso`: metric
  isomorphisms of weighted uncolored ribbon graphs.
* `PaperLib.RibbonGraph.mirror`, `PaperLib.RibbonGraph.mirrorEdgeEquiv`,
  `PaperLib.RibbonGraph.mirrorFaceEquiv`, `PaperLib.RibbonGraph.Iso.mirror`,
  `PaperLib.RibbonGraph.IsReflexible`: orientation reversal and reflexibility.
* `PaperLib.RibbonGraph.IsBipartite`, `PaperLib.RibbonGraph.ofBipartite`,
  `PaperLib.RibbonGraph.toBipartiteOfColoring`,
  `PaperLib.RibbonGraph.isoOfBipartiteToBipartiteOfColoring`: bipartite ribbon graph bridge.
* `PaperLib.RibbonGraph.Aut`, `PaperLib.RibbonGraph.Aut.dartHom`,
  `PaperLib.RibbonGraph.IsRegular`: automorphism group and regularity on `PaperLib.RibbonGraph`.
* `PaperLib.RibbonGraph.isoEquivToBipartite`, `PaperLib.RibbonGraph.autMulEquivToBipartite`:
  Tutte subdivision isomorphism and automorphism-group bridges.
* `PaperLib.BipartiteRibbonGraph.autEvalEquiv`, `PaperLib.BipartiteRibbonGraph.faceGen`,
  `PaperLib.BipartiteRibbonGraph.blackGen`, `PaperLib.BipartiteRibbonGraph.whiteGen`:
  hypermap evaluation bijection and canonical automorphism generators.
* `PaperLib.RibbonGraph.autEvalEquiv`, `PaperLib.RibbonGraph.faceGen`,
  `PaperLib.RibbonGraph.vertexGen`, `PaperLib.RibbonGraph.edgeInv`:
  map evaluation bijection and canonical automorphism generators.

## Main results

* `PaperLib.RibbonGraph.facePerimeterLinearMap_mirror`: orientation reversal preserves face
  perimeters along `mirrorEdgeEquiv` and `mirrorFaceEquiv`.
* `PaperLib.RibbonGraph.isBipartite_iff_exists_bipartiteRibbonGraph`: `2`-colorable ribbon graphs
  are precisely those isomorphic to `ofBipartite Γ`.
* `PaperLib.RibbonGraph.Aut.dartHom_range_eq_centralizer`,
  `PaperLib.RibbonGraph.IsConnected.aut_eq_one_of_dart_apply_eq`: automorphism representation onto
  the centralizer of `M.monodromyGroup` and freeness on connected graphs.
* `PaperLib.RibbonGraph.toBipartite_mirror`,
  `PaperLib.RibbonGraph.isRegular_iff_isRegular_toBipartite`,
  `PaperLib.RibbonGraph.isReflexible_iff_isReflexible_toBipartite`,
  `PaperLib.RibbonGraph.isRegular_iff_card_aut`,
  `PaperLib.RibbonGraph.isRegular_iff_card_monodromyGroup`,
  `PaperLib.RibbonGraph.isRegular_iff_isCancelSMul`: Tutte subdivision bridges and regularity
  characterizations.
* `PaperLib.BipartiteRibbonGraph.isReflexible_iff_exists_mulAut_inv_pair`,
  `PaperLib.BipartiteRibbonGraph.isReflexible_iff_exists_mulAut_inv_black_white`,
  `PaperLib.BipartiteRibbonGraph.IsRegular.isReflexible_of_mulEquiv`,
  `PaperLib.RibbonGraph.isReflexible_iff_exists_mulAut_inv_pair`,
  `PaperLib.RibbonGraph.IsRegular.isReflexible_of_mulEquiv`: generating-pair reflexibility criteria
  for regular hypermaps and maps.

## References

* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer, 2004.
  DOI: `10.1007/978-3-540-38361-1`.
* M. Mulase and M. Penkava, "Ribbon graphs, quadratic differentials on Riemann surfaces, and
  algebraic curves defined over Q-bar", *Asian Journal of Mathematics* **2** (1998), 875–920.
  DOI: `10.4310/ajm.1998.v2.n4.a11`.
* G. A. Jones and D. Singerman, "Theory of maps on orientable surfaces", *Proc. London Math. Soc.*
  (3) **37** (1978), 273–307. DOI: `10.1112/plms/s3-37.2.273`.
* T. R. S. Walsh, "Hypermaps versus bipartite maps", *J. Combin. Theory Ser. B* **18** (1975),
  155–163. DOI: `10.1016/0095-8956(75)90042-8`.
* M. D. E. Conder, "Regular maps and hypermaps of Euler characteristic -1 to -200",
  *J. Combin. Theory Ser. B* **99** (2009), 455–459. DOI: `10.1016/j.jctb.2008.09.003`.
* M. Kontsevich, "Intersection theory on the moduli space of curves and the matrix Airy function",
  *Comm. Math. Phys.* **147** (1992), 1–23. DOI: `10.1007/bf02099526`.
-/

public section

namespace PaperLib

universe u v

private theorem apply_zpow_eq_of_step {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (n : ℤ) (x : α) : f ((σ ^ n) x) = f x := by
  induction n generalizing x with
  | zero => rfl
  | succ _ ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
  | pred _ ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; exact (hf (σ⁻¹ x)).symm.trans (by simp)

namespace RibbonGraph

/-! ### 1. Metric ribbon graph isomorphisms -/

section MetricIso

variable {M N P : PaperLib.RibbonGraph.{u}}

/-- `φ : M.Iso N` is a metric isomorphism between `ℓ₁` and `ℓ₂` if `ℓ₂ (φ.edgeEquiv e) = ℓ₁ e`. -/
def Iso.IsMetricIso (φ : M.Iso N) (ℓ₁ : M.Edge → ℝ) (ℓ₂ : N.Edge → ℝ) : Prop :=
  ∀ e : M.Edge, ℓ₂ (φ.edgeEquiv e) = ℓ₁ e

/-- Characterization of `PaperLib.RibbonGraph.Iso.IsMetricIso`. -/
theorem Iso.isMetricIso_iff (φ : M.Iso N) (ℓ₁ : M.Edge → ℝ) (ℓ₂ : N.Edge → ℝ) :
    Iso.IsMetricIso φ ℓ₁ ℓ₂ ↔ ∀ e : M.Edge, ℓ₂ (φ.edgeEquiv e) = ℓ₁ e := Iff.rfl

/-- The edge equivalence induced by `φ.symm` is the inverse of `φ.edgeEquiv`. -/
theorem Iso.edgeEquiv_symm (φ : M.Iso N) : φ.symm.edgeEquiv = φ.edgeEquiv.symm := by
  ext e; obtain ⟨d, rfl⟩ := N.edgeOf_surjective e
  rw [φ.symm.edgeEquiv_edgeOf, φ.edgeEquiv_symm_edgeOf, φ.symm_dart_apply]

/-- The identity isomorphism is a metric isomorphism. -/
theorem Iso.IsMetricIso.refl (M : PaperLib.RibbonGraph.{u}) (ℓ : M.Edge → ℝ) :
    Iso.IsMetricIso (PaperLib.RibbonGraph.Iso.refl M) ℓ ℓ := fun _ ↦ by simp

/-- The inverse of a metric isomorphism is a metric isomorphism. -/
theorem Iso.IsMetricIso.symm {φ : M.Iso N} {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ}
    (h : Iso.IsMetricIso φ ℓ₁ ℓ₂) : Iso.IsMetricIso φ.symm ℓ₂ ℓ₁ := fun e ↦ by
  rw [Iso.edgeEquiv_symm, ← h (φ.edgeEquiv.symm e), φ.edgeEquiv.apply_symm_apply]

/-- Composition of metric isomorphisms is a metric isomorphism. -/
theorem Iso.IsMetricIso.trans {φ : M.Iso N} {ψ : N.Iso P}
    {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ} {ℓ₃ : P.Edge → ℝ}
    (h₁ : Iso.IsMetricIso φ ℓ₁ ℓ₂) (h₂ : Iso.IsMetricIso ψ ℓ₂ ℓ₃) :
    Iso.IsMetricIso (φ.trans ψ) ℓ₁ ℓ₃ :=
  fun e ↦ by rw [PaperLib.RibbonGraph.Iso.edgeEquiv_trans, Equiv.trans_apply, h₂, h₁]

/-- A metric isomorphism identifies `Iso.edgeWeightLinearEquiv φ ℓ₁` with `ℓ₂`. -/
theorem Iso.IsMetricIso.edgeWeightLinearEquiv_eq {φ : M.Iso N} {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ}
    (h : Iso.IsMetricIso φ ℓ₁ ℓ₂) : Iso.edgeWeightLinearEquiv φ ℓ₁ = ℓ₂ := by
  ext e
  rw [Iso.edgeWeightLinearEquiv_apply, ← h (φ.edgeEquiv.symm e), φ.edgeEquiv.apply_symm_apply]

/-- A metric isomorphism preserves strict positivity `IsMetric`. -/
theorem Iso.IsMetricIso.isMetric_iff {φ : M.Iso N} {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ}
    (h : Iso.IsMetricIso φ ℓ₁ ℓ₂) : M.IsMetric ℓ₁ ↔ N.IsMetric ℓ₂ := by
  rw [← h.edgeWeightLinearEquiv_eq, Iso.isMetric_edgeWeightLinearEquiv_iff φ]

/-- A metric isomorphism preserves face perimeters along `φ.faceEquiv`. -/
theorem Iso.IsMetricIso.facePerimeterLinearMap_eq {φ : M.Iso N} {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ}
    (h : Iso.IsMetricIso φ ℓ₁ ℓ₂) (f : M.Face) :
    N.facePerimeterLinearMap ℓ₂ (φ.faceEquiv f) = M.facePerimeterLinearMap ℓ₁ f := by
  rw [← h.edgeWeightLinearEquiv_eq, Iso.facePerimeterLinearMap_edgeWeightLinearEquiv φ,
    Iso.faceWeightLinearEquiv_apply φ, φ.faceEquiv.symm_apply_apply]

/-- A metric isomorphism preserves total edge length. -/
theorem Iso.IsMetricIso.totalLength_eq {φ : M.Iso N} {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ}
    (h : Iso.IsMetricIso φ ℓ₁ ℓ₂) : N.totalLength ℓ₂ = M.totalLength ℓ₁ := by
  rw [← h.edgeWeightLinearEquiv_eq, Iso.totalLength_edgeWeightLinearEquiv φ]

/-- Two weighted ribbon graphs are metric-isomorphic when connected by a metric isomorphism. -/
def AreMetricIso (M : PaperLib.RibbonGraph.{u}) (ℓ₁ : M.Edge → ℝ)
    (N : PaperLib.RibbonGraph.{u}) (ℓ₂ : N.Edge → ℝ) : Prop :=
  ∃ φ : M.Iso N, Iso.IsMetricIso φ ℓ₁ ℓ₂

/-- Characterization of `PaperLib.RibbonGraph.AreMetricIso`. -/
theorem areMetricIso_iff (M : PaperLib.RibbonGraph.{u}) (ℓ₁ : M.Edge → ℝ)
    (N : PaperLib.RibbonGraph.{u}) (ℓ₂ : N.Edge → ℝ) :
    AreMetricIso M ℓ₁ N ℓ₂ ↔ ∃ φ : M.Iso N, Iso.IsMetricIso φ ℓ₁ ℓ₂ := Iff.rfl

/-- Reflexivity of `AreMetricIso`. -/
theorem AreMetricIso.refl (M : PaperLib.RibbonGraph.{u}) (ℓ : M.Edge → ℝ) : AreMetricIso M ℓ M ℓ :=
  ⟨PaperLib.RibbonGraph.Iso.refl M, Iso.IsMetricIso.refl M ℓ⟩

/-- Symmetry of `AreMetricIso`. -/
theorem AreMetricIso.symm {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ} (h : AreMetricIso M ℓ₁ N ℓ₂) :
    AreMetricIso N ℓ₂ M ℓ₁ := let ⟨φ, hφ⟩ := h; ⟨φ.symm, hφ.symm⟩

/-- Transitivity of `AreMetricIso`. -/
theorem AreMetricIso.trans {ℓ₁ : M.Edge → ℝ} {ℓ₂ : N.Edge → ℝ} {ℓ₃ : P.Edge → ℝ}
    (h₁ : AreMetricIso M ℓ₁ N ℓ₂) (h₂ : AreMetricIso N ℓ₂ P ℓ₃) : AreMetricIso M ℓ₁ P ℓ₃ :=
  let ⟨φ, hφ⟩ := h₁; let ⟨ψ, hψ⟩ := h₂; ⟨φ.trans ψ, hφ.trans hψ⟩

end MetricIso

/-! ### 2. Orientation reversal (mirror image) and reflexibility -/

section Mirror

variable (M : PaperLib.RibbonGraph.{u})

/-- Orientation reversal (mirror image) of `M`, inverting `rot` while keeping `D` and `edgeRev`. -/
@[expose] def mirror : PaperLib.RibbonGraph.{u} where
  D := M.D; fintypeD := M.fintypeD; decidableEqD := M.decidableEqD
  rot := M.rot⁻¹; edgeRev := M.edgeRev; isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- Definitional characterization of `PaperLib.RibbonGraph.mirror`. -/
theorem mirror_def : mirror M =
    { D := M.D, fintypeD := M.fintypeD, decidableEqD := M.decidableEqD,
      rot := M.rot⁻¹, edgeRev := M.edgeRev,
      isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev } := (rfl)

/-- The vertex rotation of `mirror M` is the inverse of `M.rot`. -/
@[simp, grind =] theorem rot_mirror : (mirror M).rot = M.rot⁻¹ := (rfl)

/-- Orientation reversal leaves `edgeRev` unchanged. -/
@[simp, grind =] theorem edgeRev_mirror : (mirror M).edgeRev = M.edgeRev := (rfl)

/-- Reversing orientation twice returns `M`. -/
@[simp, grind =] theorem mirror_mirror : mirror (mirror M) = M := by
  cases M; dsimp only [mirror]; congr 1

/-- Canonical edge equivalence `(mirror M).Edge ≃ M.Edge`. -/
@[expose] def mirrorEdgeEquiv : (mirror M).Edge ≃ M.Edge := Equiv.refl _

/-- Action of `mirrorEdgeEquiv` on edge quotients of darts. -/
@[simp, grind =] theorem mirrorEdgeEquiv_edgeOf (d : M.D) :
    mirrorEdgeEquiv M ((mirror M).edgeOf d) = M.edgeOf d := (rfl)

/-- The face permutation of `mirror M` is `M.rot * M.edgeRev`. -/
@[simp] theorem facePerm_mirror : (mirror M).facePerm = M.rot * M.edgeRev := by
  rw [PaperLib.RibbonGraph.facePerm_def, rot_mirror, edgeRev_mirror]
  exact (by rw [mul_inv_rev, inv_inv, M.edgeRev_inv] : (M.edgeRev * M.rot⁻¹)⁻¹ = M.rot * M.edgeRev)

/-- The face permutation of `mirror M` conjugates `M.facePerm⁻¹` by `M.rot`. -/
theorem facePerm_mirror_eq_conj : (mirror M).facePerm = M.rot * M.facePerm⁻¹ * M.rot⁻¹ := by
  rw [facePerm_mirror, PaperLib.RibbonGraph.facePerm_def, inv_inv, mul_assoc, mul_assoc,
    mul_inv_cancel, mul_one]

/-- The face permutation of `mirror M` is the `edgeRev`-conjugate of `M.facePerm⁻¹`. -/
theorem facePerm_mirror_eq_permCongr :
    ((mirror M).facePerm : Equiv.Perm M.D) = M.edgeRev.permCongr M.facePerm⁻¹ := by
  rw [PaperLib.RibbonGraph.facePerm_def, PaperLib.RibbonGraph.facePerm_def, rot_mirror,
    edgeRev_mirror]
  exact (by rw [Equiv.permCongr_eq_mul, inv_inv, mul_inv_rev, M.edgeRev_inv, inv_inv, ← mul_assoc,
    M.edgeRev_mul_self, one_mul] :
    (M.edgeRev * M.rot⁻¹)⁻¹ = M.edgeRev.permCongr (M.edgeRev * M.rot)⁻¹⁻¹)

/-- In any ribbon graph `M`, `M.faceOf (M.edgeRev d) = M.faceOf (M.rot⁻¹ d)`. -/
theorem faceOf_edgeRev_eq_faceOf_rot_inv (d : M.D) :
    M.faceOf (M.edgeRev d) = M.faceOf (M.rot⁻¹ d) := by
  have h := M.faceOf_facePerm (M.edgeRev d)
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply] at h
  exact h.symm

/-- Canonical face equivalence `(mirror M).Face ≃ M.Face` sending `[d]` to `[M.edgeRev d]`. -/
def mirrorFaceEquiv : (mirror M).Face ≃ M.Face where
  toFun := Quotient.lift (fun d : (mirror M).D ↦ M.faceOf (M.edgeRev d)) fun x y h ↦ by
    apply Quotient.sound
    let x' : M.D := x; let y' : M.D := y
    have h1 : (M.edgeRev.permCongr M.facePerm⁻¹).SameCycle
        (M.edgeRev (M.edgeRev x')) (M.edgeRev (M.edgeRev y')) := by
      rw [M.edgeRev_apply_apply, M.edgeRev_apply_apply, ← facePerm_mirror_eq_permCongr]; exact h
    exact Equiv.Perm.sameCycle_inv.mp
      ((Equiv.Perm.sameCycle_permCongr M.facePerm⁻¹ M.edgeRev).mp h1)
  invFun := Quotient.lift (fun d : M.D ↦ (mirror M).faceOf (M.edgeRev d)) fun x y h ↦ by
    apply Quotient.sound
    have hc := (Equiv.Perm.sameCycle_permCongr M.facePerm⁻¹ M.edgeRev).mpr
      (Equiv.Perm.sameCycle_inv.mpr h)
    change ((mirror M).facePerm : Equiv.Perm M.D).SameCycle (M.edgeRev x) (M.edgeRev y)
    rwa [facePerm_mirror_eq_permCongr]
  left_inv := Quotient.ind fun d ↦ congrArg (mirror M).faceOf (M.edgeRev_apply_apply d)
  right_inv := Quotient.ind fun d ↦ congrArg M.faceOf (M.edgeRev_apply_apply d)

/-- Action of `mirrorFaceEquiv` on face quotients of darts. -/
@[simp, grind =] theorem mirrorFaceEquiv_faceOf (d : M.D) :
    mirrorFaceEquiv M ((mirror M).faceOf d) = M.faceOf (M.edgeRev d) := (rfl)

/-- Action of `mirrorFaceEquiv.symm` on face quotients of darts. -/
@[simp, grind =] theorem mirrorFaceEquiv_symm_faceOf (d : M.D) :
    (mirrorFaceEquiv M).symm (M.faceOf d) = (mirror M).faceOf (M.edgeRev d) := (rfl)

/-- `mirrorFaceEquiv` sends the mirror face of `d` to `M.faceOf (M.rot⁻¹ d)`. -/
theorem mirrorFaceEquiv_faceOf_rot_inv (d : M.D) :
    mirrorFaceEquiv M ((mirror M).faceOf d) = M.faceOf (M.rot⁻¹ d) :=
  (mirrorFaceEquiv_faceOf M d).trans (faceOf_edgeRev_eq_faceOf_rot_inv M d)

/-- `mirrorFaceEquiv.symm` sends `M.faceOf d` to `(mirror M).faceOf (M.rot d)`. -/
theorem mirrorFaceEquiv_symm_faceOf_rot (d : M.D) :
    (mirrorFaceEquiv M).symm (M.faceOf d) = (mirror M).faceOf (M.rot d) := by
  rw [mirrorFaceEquiv_symm_faceOf]
  have hp : ((mirror M).facePerm : Equiv.Perm M.D) (M.edgeRev d) = M.rot d :=
    (DFunLike.congr_fun (facePerm_mirror M) (M.edgeRev d)).trans
      ((Equiv.Perm.mul_apply M.rot M.edgeRev (M.edgeRev d)).trans
        (congrArg M.rot (M.edgeRev_apply_apply d)))
  change (mirror M).faceOf (M.edgeRev d) = (mirror M).faceOf (M.rot d)
  rw [← (mirror M).faceOf_facePerm (M.edgeRev d)]
  exact congrArg (mirror M).faceOf hp

/-- Orientation reversal preserves `vertexCount`. -/
@[simp, grind =] theorem vertexCount_mirror : (mirror M).vertexCount = M.vertexCount := by
  rw [(mirror M).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
  exact Equiv.Perm.orbitCount_inv M.rot

/-- Orientation reversal preserves `edgeCount`. -/
@[simp, grind =] theorem edgeCount_mirror : (mirror M).edgeCount = M.edgeCount := (rfl)

/-- Orientation reversal preserves `faceCount`. -/
@[simp, grind =] theorem faceCount_mirror : (mirror M).faceCount = M.faceCount :=
  Fintype.card_congr (mirrorFaceEquiv M)

/-- Orientation reversal preserves `eulerChar`. -/
@[simp, grind =] theorem eulerChar_mirror : (mirror M).eulerChar = M.eulerChar := by
  rw [(mirror M).eulerChar_def, M.eulerChar_def, vertexCount_mirror, edgeCount_mirror,
    faceCount_mirror]

/-- Orientation reversal preserves combinatorial `genus`. -/
@[simp, grind =] theorem genus_mirror : (mirror M).genus = M.genus := by
  rw [(mirror M).genus_def, M.genus_def, eulerChar_mirror]

/-- Orientation reversal preserves the monodromy group. -/
@[simp] theorem monodromyGroup_mirror :
    ((mirror M).monodromyGroup : Subgroup (Equiv.Perm M.D)) = M.monodromyGroup := by
  rw [(mirror M).monodromyGroup_def, M.monodromyGroup_def]
  exact (by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro x (rfl | rfl)
      · exact inv_mem (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp)
    · rintro x (rfl | rfl)
      · simpa only [SetLike.mem_coe, inv_inv] using
          inv_mem (Subgroup.subset_closure (Set.mem_insert M.rot⁻¹ {M.edgeRev}))
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)) :
    Subgroup.closure {M.rot⁻¹, M.edgeRev} = Subgroup.closure {M.rot, M.edgeRev})

/-- Orientation reversal preserves connectedness. -/
@[simp] theorem isConnected_mirror_iff : (mirror M).IsConnected ↔ M.IsConnected := by
  rw [(mirror M).isConnected_iff, M.isConnected_iff]
  have hG : ((mirror M).monodromyGroup : Subgroup (Equiv.Perm M.D)) = M.monodromyGroup :=
    monodromyGroup_mirror M
  exact and_congr Iff.rfl
    ⟨fun h ↦ ⟨fun x y ↦ let ⟨⟨g, hg⟩, hxy⟩ := h.exists_smul_eq x y; ⟨⟨g, hG ▸ hg⟩, hxy⟩⟩,
     fun h ↦ ⟨fun x y ↦ let ⟨⟨g, hg⟩, hxy⟩ := h.exists_smul_eq x y; ⟨⟨g, hG.symm ▸ hg⟩, hxy⟩⟩⟩

/-- Orientation reversal preserves face perimeters along `mirrorFaceEquiv`. -/
theorem facePerimeterLinearMap_mirror (w : M.Edge → ℝ) (f : (mirror M).Face) :
    (mirror M).facePerimeterLinearMap (w ∘ mirrorEdgeEquiv M) f =
      M.facePerimeterLinearMap w (mirrorFaceEquiv M f) := by
  rw [(mirror M).facePerimeterLinearMap_apply, M.facePerimeterLinearMap_apply]
  refine Finset.sum_equiv (M.edgeRev : (mirror M).D ≃ M.D) (fun d ↦ ?_) (fun d _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (mirror M).faceOf d = f ↔ M.faceOf (M.edgeRev d) = mirrorFaceEquiv M f
    rw [← mirrorFaceEquiv_faceOf M d, (mirrorFaceEquiv M).injective.eq_iff]
  · rw [(mirror M).dartWeight_def, M.dartWeight_def]
    let d' : M.D := d
    change w (M.edgeOf d') = w (M.edgeOf (M.edgeRev d')); rw [M.edgeOf_edgeRev]

end Mirror

/-- Functorial action of orientation reversal on ribbon-graph isomorphisms. -/
def Iso.mirror {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) : (mirror M).Iso (mirror N) where
  dart := f.dart
  map_rot := f.map_rot.inverses_right M.rot.right_inv N.rot.left_inv
  map_edgeRev := f.map_edgeRev

/-- The mirrored isomorphism acts on darts by `f.dart`. -/
@[simp] theorem Iso.mirror_dart_apply {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) (d : M.D) :
    (Iso.mirror f).dart d = f.dart d := (rfl)

/-- An uncolored ribbon graph is reflexible (achiral) when isomorphic to its mirror. -/
def IsReflexible (M : PaperLib.RibbonGraph.{u}) : Prop := Nonempty (M.Iso (mirror M))

/-- Characterization of `PaperLib.RibbonGraph.IsReflexible`. -/
@[grind =] theorem isReflexible_iff (M : PaperLib.RibbonGraph.{u}) :
    IsReflexible M ↔ Nonempty (M.Iso (mirror M)) := Iff.rfl

/-- Reflexibility is invariant under isomorphism of ribbon graphs. -/
theorem Iso.isReflexible_iff {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    IsReflexible M ↔ IsReflexible N := by
  rw [RibbonGraph.isReflexible_iff, RibbonGraph.isReflexible_iff]
  exact ⟨fun ⟨g⟩ ↦ ⟨f.symm.trans (g.trans (Iso.mirror f))⟩,
    fun ⟨g⟩ ↦ ⟨f.trans (g.trans (Iso.mirror f.symm))⟩⟩

/-- A ribbon graph is reflexible if and only if its mirror is reflexible. -/
@[simp] theorem isReflexible_mirror_iff (M : PaperLib.RibbonGraph.{u}) :
    IsReflexible (mirror M) ↔ IsReflexible M := by
  rw [isReflexible_iff, isReflexible_iff]
  refine ⟨fun ⟨f⟩ ↦ ⟨?_⟩, fun ⟨f⟩ ↦ ⟨Iso.mirror f⟩⟩
  have hf : (mirror (mirror M)).Iso (mirror M) := f.symm
  rwa [mirror_mirror] at hf

/-! ### 3. Bipartiteness bridge between `RibbonGraph` and `BipartiteRibbonGraph` -/

section Bipartite

variable (M : PaperLib.RibbonGraph.{u})

/-- `M` is bipartite when its vertices admit a proper `2`-coloring `c : M.Vertex → Bool`. -/
def IsBipartite : Prop :=
  ∃ c : M.Vertex → Bool, ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d)

/-- Characterization of `PaperLib.RibbonGraph.IsBipartite`. -/
theorem isBipartite_iff :
    IsBipartite M ↔
      ∃ c : M.Vertex → Bool, ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d) := Iff.rfl

/-- Bipartiteness is invariant under ribbon-graph isomorphism. -/
theorem Iso.isBipartite_iff {M N : PaperLib.RibbonGraph.{u}} (φ : M.Iso N) :
    IsBipartite M ↔ IsBipartite N := by
  rw [RibbonGraph.isBipartite_iff, RibbonGraph.isBipartite_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c (φ.vertexEquiv.symm v), fun d ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c (φ.vertexEquiv v), fun d ↦ ?_⟩⟩
  · dsimp only
    rw [φ.vertexEquiv_symm_vertexOf, φ.vertexEquiv_symm_vertexOf, ← φ.symm_dart_apply,
      ← φ.symm_dart_apply, φ.symm.map_edgeRev d]; exact hc (φ.symm.dart d)
  · dsimp only
    rw [φ.vertexEquiv_vertexOf, φ.vertexEquiv_vertexOf, φ.map_edgeRev d]; exact hc (φ.dart d)

/-- The uncolored ribbon graph underlying `Γ : BipartiteRibbonGraph` on darts `Bool × Γ.E`. -/
@[expose] def ofBipartite (Γ : TauCeti.BipartiteRibbonGraph.{u}) : PaperLib.RibbonGraph.{u} where
  D := Bool × Γ.E; fintypeD := inferInstance; decidableEqD := inferInstance
  rot := ⟨fun ⟨b, e⟩ ↦ ⟨b, if b then Γ.rotB e else Γ.rotW e⟩,
    fun ⟨b, e⟩ ↦ ⟨b, if b then Γ.rotB⁻¹ e else Γ.rotW⁻¹ e⟩,
    by rintro ⟨true | false, e⟩ <;> simp, by rintro ⟨true | false, e⟩ <;> simp⟩
  edgeRev := ⟨fun ⟨b, e⟩ ↦ ⟨!b, e⟩, fun ⟨b, e⟩ ↦ ⟨!b, e⟩,
    fun ⟨b, _⟩ ↦ by cases b <;> rfl, fun ⟨b, _⟩ ↦ by cases b <;> rfl⟩
  isPerfectMatching_edgeRev := by
    rw [TauCeti.isPerfectMatching_iff]
    exact ⟨fun ⟨b, _⟩ ↦ by cases b <;> rfl, fun ⟨b, _⟩ h ↦ by cases b <;> cases h⟩

/-- Every uncolored ribbon graph arising from a `BipartiteRibbonGraph` is bipartite. -/
theorem isBipartite_ofBipartite (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    IsBipartite (ofBipartite Γ) := by
  refine ⟨Quotient.lift (fun x : (ofBipartite Γ).D ↦ x.1) fun x y h ↦ ?_, fun ⟨b, _⟩ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := h
    exact (apply_zpow_eq_of_step (ofBipartite Γ).rot (fun z : (ofBipartite Γ).D ↦ z.1)
      (fun ⟨_, _⟩ ↦ rfl) n x).symm
  · change (!b) ≠ b; cases b <;> decide

/-- Edge count of `ofBipartite Γ` equals `Fintype.card Γ.E`. -/
@[simp] theorem edgeCount_ofBipartite (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (ofBipartite Γ).edgeCount = Fintype.card Γ.E := by
  have h2 := (ofBipartite Γ).two_mul_edgeCount
  have hcard : Fintype.card (ofBipartite Γ).D = 2 * Fintype.card Γ.E := by
    change Fintype.card (Bool × Γ.E) = _; simp
  omega

private theorem color_edgeRev_eq_not {c : M.Vertex → Bool}
    (hc : ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d)) (d : M.D) :
    c (M.vertexOf (M.edgeRev d)) = !c (M.vertexOf d) := by
  have := hc d; cases h1 : c (M.vertexOf (M.edgeRev d)) <;> cases h2 : c (M.vertexOf d) <;> simp_all

/-- Equipping a bipartite ribbon graph `M` with a proper `2`-coloring `c` yields a
`BipartiteRibbonGraph` whose edges are the `true`-endpoint darts of `M`. -/
@[expose] def toBipartiteOfColoring (c : M.Vertex → Bool)
    (hc : ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d)) :
    TauCeti.BipartiteRibbonGraph.{u} :=
  let E := {d : M.D // c (M.vertexOf d) = true}
  have hinv : ∀ d : M.D, M.vertexOf (M.rot⁻¹ d) = M.vertexOf d := fun d ↦ by
    have h := M.vertexOf_rot (M.rot⁻¹ d)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h; exact h.symm
  have hflip : ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) = !c (M.vertexOf d) := fun d ↦ by
    have := hc d; cases h1 : c (M.vertexOf (M.edgeRev d)) <;>
      cases h2 : c (M.vertexOf d) <;> simp_all
  let rB : Equiv.Perm E :=
    ⟨fun d ↦ ⟨M.rot d.val, by rw [M.vertexOf_rot]; exact d.property⟩,
     fun d ↦ ⟨M.rot⁻¹ d.val, by rw [hinv]; exact d.property⟩,
     fun d ↦ Subtype.ext (M.rot.symm_apply_apply d.val),
     fun d ↦ Subtype.ext (M.rot.apply_symm_apply d.val)⟩
  let rW : Equiv.Perm E :=
    ⟨fun d ↦ ⟨M.edgeRev (M.rot (M.edgeRev d.val)), by
        rw [hflip, M.vertexOf_rot, hflip, d.property]; rfl⟩,
     fun d ↦ ⟨M.edgeRev (M.rot⁻¹ (M.edgeRev d.val)), by
        rw [hflip, hinv, hflip, d.property]; rfl⟩,
     fun d ↦ Subtype.ext <| by simp [M.edgeRev_apply_apply],
     fun d ↦ Subtype.ext <| by simp [M.edgeRev_apply_apply]⟩
  { E := E, B := {v : M.Vertex // c v = true}, W := {v : M.Vertex // c v = false}
    fintypeE := inferInstance, fintypeB := inferInstance, fintypeW := inferInstance
    decidableEqE := inferInstance, decidableEqB := inferInstance, decidableEqW := inferInstance
    blackEnd := fun d ↦ ⟨M.vertexOf d.val, d.property⟩
    whiteEnd := fun d ↦ ⟨M.vertexOf (M.edgeRev d.val), by rw [hflip, d.property]; rfl⟩
    rotB := rB, rotW := rW
    blackEnd_surjective := fun ⟨v, hv⟩ ↦ by
      obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; exact ⟨⟨d, hv⟩, rfl⟩
    whiteEnd_surjective := fun ⟨v, hv⟩ ↦ by
      obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
      exact ⟨⟨M.edgeRev d, by rw [hflip, hv]; rfl⟩, Subtype.ext (by simp [M.edgeRev_apply_apply])⟩
    isCycleOn_rotB := fun ⟨v, _⟩ ↦ by
      have hz : ∀ (m : ℤ) (z : E), ((rB ^ m) z).val = (M.rot ^ m) z.val := fun m ↦ by
        induction m with
        | zero => intro _; rfl
        | succ _ ih => intro z; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one,
            Equiv.Perm.mul_apply, ih]; rfl
        | pred _ ih => intro z; rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one,
            Equiv.Perm.mul_apply, ih]; rfl
      refine ⟨⟨fun d hd ↦ ?_, rB.injective.injOn, fun d hd ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hd ⊢
        change M.vertexOf (M.rot d.val) = v; rw [M.vertexOf_rot, hd]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hd
        refine ⟨rB⁻¹ d, ?_, rB.apply_symm_apply d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
        change M.vertexOf (M.rot⁻¹ d.val) = v; rw [hinv, hd]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hx hy
        obtain ⟨n, hn⟩ := M.vertexOf_eq_vertexOf_iff.mp (hx.trans hy.symm)
        exact ⟨n, Subtype.ext ((hz n x).trans hn)⟩
    isCycleOn_rotW := fun ⟨v, _⟩ ↦ by
      have hz : ∀ (m : ℤ) (z : E), ((rW ^ m) z).val = M.edgeRev ((M.rot ^ m) (M.edgeRev z.val)) :=
        fun m ↦ by
        induction m with
        | zero => intro z; simp [M.edgeRev_apply_apply]
        | succ _ ih => intro z; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one,
            Equiv.Perm.mul_apply, ih]; dsimp [rW]; rw [M.edgeRev_apply_apply]
        | pred _ ih => intro z; rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one,
            Equiv.Perm.mul_apply, ih]; dsimp [rW]; rw [M.edgeRev_apply_apply]
      refine ⟨⟨fun d hd ↦ ?_, rW.injective.injOn, fun d hd ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hd ⊢
        change M.vertexOf (M.edgeRev (M.edgeRev (M.rot (M.edgeRev d.val)))) = v
        rw [M.edgeRev_apply_apply, M.vertexOf_rot, hd]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hd
        refine ⟨rW⁻¹ d, ?_, rW.apply_symm_apply d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
        change M.vertexOf (M.edgeRev (M.edgeRev (M.rot⁻¹ (M.edgeRev d.val)))) = v
        rw [M.edgeRev_apply_apply, hinv, hd]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hx hy
        obtain ⟨n, hn⟩ := M.vertexOf_eq_vertexOf_iff.mp (hx.trans hy.symm)
        exact ⟨n, Subtype.ext (by rw [hz n x, hn, M.edgeRev_apply_apply])⟩ }

/-- Canonical isomorphism `ofBipartite (toBipartiteOfColoring M c hc) ≃ M`. -/
def isoOfBipartiteToBipartiteOfColoring (c : M.Vertex → Bool)
    (hc : ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d)) :
    (ofBipartite (toBipartiteOfColoring M c hc)).Iso M where
  dart :=
    { toFun := fun ⟨b, d⟩ ↦ if b then d.val else M.edgeRev d.val
      invFun := fun d ↦
        if hd : c (M.vertexOf d) = true then ⟨true, ⟨d, hd⟩⟩
        else ⟨false, ⟨M.edgeRev d, by
          rw [color_edgeRev_eq_not M hc, Bool.eq_false_iff.mpr hd]; rfl⟩⟩
      left_inv := fun ⟨b, d⟩ ↦ by
        cases b
        · have hne : c (M.vertexOf (M.edgeRev d.val)) ≠ true := by
            rw [color_edgeRev_eq_not M hc, d.property]; decide
          simp only [Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, M.edgeRev_apply_apply]; rfl
        · simp only [↓reduceIte, d.property, ↓reduceDIte]; rfl
      right_inv := fun d ↦ by
        by_cases hd : c (M.vertexOf d) = true <;> simp [hd, M.edgeRev_apply_apply] }
  map_rot := by
    rintro ⟨false | true, d⟩
    · change M.edgeRev (M.edgeRev (M.rot (M.edgeRev d.val))) = M.rot (M.edgeRev d.val)
      rw [M.edgeRev_apply_apply]
    · rfl
  map_edgeRev := by
    rintro ⟨false | true, d⟩
    · change d.val = M.edgeRev (M.edgeRev d.val); rw [M.edgeRev_apply_apply]
    · rfl

/-- **Bipartite ribbon graph bridge**: `M` is bipartite iff isomorphic to `ofBipartite Γ`. -/
theorem isBipartite_iff_exists_bipartiteRibbonGraph :
    IsBipartite M ↔
      ∃ Γ : TauCeti.BipartiteRibbonGraph.{u}, Nonempty ((ofBipartite Γ).Iso M) :=
  ⟨fun ⟨c, hc⟩ ↦
      ⟨toBipartiteOfColoring M c hc, ⟨isoOfBipartiteToBipartiteOfColoring M c hc⟩⟩,
    fun ⟨Γ, ⟨φ⟩⟩ ↦ (Iso.isBipartite_iff φ).mp (isBipartite_ofBipartite Γ)⟩

end Bipartite

/-! ### 4. Automorphism group and regularity on `RibbonGraph` -/

/-- The automorphism group of an uncolored finite ribbon graph. -/
abbrev Aut (M : PaperLib.RibbonGraph.{u}) : Type _ := M.Iso M

/-- The automorphisms of a ribbon graph form a group under composition. -/
scoped instance instGroupAut (M : PaperLib.RibbonGraph.{u}) : Group (Aut M) where
  one := PaperLib.RibbonGraph.Iso.refl M
  mul f g := g.trans f
  inv f := f.symm
  one_mul := PaperLib.RibbonGraph.Iso.trans_refl
  mul_one := PaperLib.RibbonGraph.Iso.refl_trans
  mul_assoc _ _ _ := (PaperLib.RibbonGraph.Iso.trans_assoc _ _ _).symm
  inv_mul_cancel := PaperLib.RibbonGraph.Iso.trans_symm_self

/-- The identity automorphism acts trivially on darts. -/
@[simp] theorem Aut.one_dart (M : PaperLib.RibbonGraph.{u}) : (1 : Aut M).dart = 1 :=
  Equiv.ext fun d ↦ PaperLib.RibbonGraph.Iso.refl_dart_apply d

/-- Automorphisms multiply by composing their dart permutations. -/
@[simp] theorem Aut.mul_dart {M : PaperLib.RibbonGraph.{u}} (f g : Aut M) :
    (f * g).dart = f.dart * g.dart :=
  Equiv.ext fun d ↦ PaperLib.RibbonGraph.Iso.trans_dart_apply g f d

/-- The inverse automorphism acts on darts by the inverse permutation. -/
@[simp] theorem Aut.inv_dart {M : PaperLib.RibbonGraph.{u}} (f : Aut M) :
    f⁻¹.dart = f.dart⁻¹ :=
  Equiv.ext fun d ↦ PaperLib.RibbonGraph.Iso.symm_dart_apply f d

/-- Evaluating an automorphism on darts defines a group homomorphism into `Equiv.Perm M.D`. -/
def Aut.dartHom (M : PaperLib.RibbonGraph.{u}) : Aut M →* Equiv.Perm M.D where
  toFun f := f.dart
  map_one' := Aut.one_dart M
  map_mul' f g := Aut.mul_dart f g

/-- `Aut.dartHom` maps an automorphism `f` to `f.dart`. -/
@[simp] theorem Aut.dartHom_apply (M : PaperLib.RibbonGraph.{u}) (f : Aut M) :
    Aut.dartHom M f = f.dart := (rfl)

/-- Every automorphism of a ribbon graph is uniquely determined by its dart permutation. -/
theorem Aut.dartHom_injective (M : PaperLib.RibbonGraph.{u}) :
    Function.Injective (Aut.dartHom M) := fun _ _ ↦ PaperLib.RibbonGraph.Iso.ext

/-- A dart permutation lies in `(Aut.dartHom M).range` iff it commutes with `M.rot` and
`M.edgeRev`. -/
theorem Aut.mem_dartHom_range_iff (M : PaperLib.RibbonGraph.{u}) (τ : Equiv.Perm M.D) :
    τ ∈ (Aut.dartHom M).range ↔ τ * M.rot = M.rot * τ ∧ τ * M.edgeRev = M.edgeRev * τ := by
  rw [MonoidHom.mem_range]
  refine ⟨?_, fun ⟨hrot, hedge⟩ ↦
    ⟨{ dart := τ, map_rot := fun d ↦ DFunLike.congr_fun hrot d,
       map_edgeRev := fun d ↦ DFunLike.congr_fun hedge d }, rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact ⟨Equiv.ext fun d ↦ f.map_rot d, Equiv.ext fun d ↦ f.map_edgeRev d⟩

/-- `(Aut.dartHom M).range` is the centralizer of `M.monodromyGroup`. -/
theorem Aut.dartHom_range_eq_centralizer (M : PaperLib.RibbonGraph.{u}) :
    (Aut.dartHom M).range = Subgroup.centralizer (M.monodromyGroup : Set (Equiv.Perm M.D)) := by
  rw [M.monodromyGroup_def, Subgroup.centralizer_closure]
  ext τ
  rw [Aut.mem_dartHom_range_iff, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact and_congr eq_comm eq_comm

/-- Canonical left action of `Aut M` on the dart set `M.D`. -/
scoped instance instMulActionAutDart (M : PaperLib.RibbonGraph.{u}) : MulAction (Aut M) M.D where
  smul f d := f.dart d
  one_smul d := by change (1 : Aut M).dart d = d; simp
  mul_smul f g d := by change (f * g).dart d = f.dart (g.dart d); simp

/-- An automorphism `f : Aut M` acts on a dart `d` by `f.dart d`. -/
@[simp] theorem Aut.smul_def {M : PaperLib.RibbonGraph.{u}} (f : Aut M) (d : M.D) :
    f • d = f.dart d := (rfl)

/-- The automorphism group of a finite ribbon graph is finite. -/
scoped instance instFiniteAut (M : PaperLib.RibbonGraph.{u}) : Finite (Aut M) :=
  Finite.of_injective (Aut.dartHom M) (Aut.dartHom_injective M)

/-- Noncomputable `Fintype` structure on `Aut M`. -/
noncomputable scoped instance instFintypeAut (M : PaperLib.RibbonGraph.{u}) : Fintype (Aut M) :=
  Fintype.ofInjective (Aut.dartHom M) (Aut.dartHom_injective M)

/-- On a connected ribbon graph, an automorphism fixing a single dart is the identity. -/
theorem IsConnected.aut_eq_one_of_dart_apply_eq {M : PaperLib.RibbonGraph.{u}} (hM : M.IsConnected)
    {f : Aut M} {d : M.D} (hd : f.dart d = d) : f = 1 := by
  have hpre : MulAction.IsPretransitive M.monodromyGroup M.D := (M.isConnected_iff.mp hM).2
  let H : Subgroup (Equiv.Perm M.D) :=
    { carrier := {τ | ∀ x, f.dart x = x ↔ f.dart (τ x) = τ x}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h₁ h₂ x ↦ (h₂ x).trans (h₁ _)
      inv_mem' := fun {τ} h x ↦ by
        have hx := (h (τ⁻¹ x)).symm
        rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hx }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ x
    rcases hρ with rfl | rfl
    · rw [f.map_rot, M.rot.apply_eq_iff_eq]
    · rw [f.map_edgeRev, M.edgeRev.apply_eq_iff_eq]
  ext x
  obtain ⟨σ, hσ⟩ := hpre.exists_smul_eq d x
  have hσ' : (σ : Equiv.Perm M.D) d = x := hσ
  rw [Aut.one_dart, Equiv.Perm.one_apply]
  exact hσ' ▸ (hle σ.property d).mp hd

/-- An uncolored ribbon graph is regular when connected with transitive `Aut` action on darts. -/
def IsRegular (M : PaperLib.RibbonGraph.{u}) : Prop :=
  M.IsConnected ∧ MulAction.IsPretransitive (Aut M) M.D

/-- Characterization of `PaperLib.RibbonGraph.IsRegular`. -/
@[grind =] theorem isRegular_iff (M : PaperLib.RibbonGraph.{u}) :
    IsRegular M ↔ M.IsConnected ∧ MulAction.IsPretransitive (Aut M) M.D := Iff.rfl

/-- A regular ribbon graph is connected. -/
theorem IsRegular.isConnected {M : PaperLib.RibbonGraph.{u}} (hM : IsRegular M) : M.IsConnected :=
  hM.1

/-- The automorphism group of a regular ribbon graph acts pretransitively on darts. -/
theorem IsRegular.isPretransitive {M : PaperLib.RibbonGraph.{u}} (hM : IsRegular M) :
    MulAction.IsPretransitive (Aut M) M.D := hM.2

/-! ### 5. Exact bridges between `RibbonGraph` and `M.toBipartite` -/

private theorem bipartite_eq_of_black_setoid {E W : Type u}
    [fE : Fintype E] [fW : Fintype W] [dE : DecidableEq E] [dW : DecidableEq W]
    {s₁ s₂ : Setoid E} (hs : s₁ = s₂)
    {fB₁ : Fintype (Quotient s₁)} {fB₂ : Fintype (Quotient s₂)}
    {dB₁ : DecidableEq (Quotient s₁)} {dB₂ : DecidableEq (Quotient s₂)}
    (wEnd : E → W) (rotB : Equiv.Perm E) {rotW₁ rotW₂ : Equiv.Perm E} (hrotW : rotW₁ = rotW₂)
    (hbS₁ : Function.Surjective (Quotient.mk s₁))
    (hbS₂ : Function.Surjective (Quotient.mk s₂))
    (hwS : Function.Surjective wEnd)
    (hcB₁ : ∀ b, rotB.IsCycleOn (Quotient.mk s₁ ⁻¹' {b}))
    (hcB₂ : ∀ b, rotB.IsCycleOn (Quotient.mk s₂ ⁻¹' {b}))
    (hcW₁ : ∀ w, rotW₁.IsCycleOn (wEnd ⁻¹' {w}))
    (hcW₂ : ∀ w, rotW₂.IsCycleOn (wEnd ⁻¹' {w})) :
    ({ E := E, B := Quotient s₁, W := W, fintypeE := fE, fintypeB := fB₁, fintypeW := fW,
       decidableEqE := dE, decidableEqB := dB₁, decidableEqW := dW,
       blackEnd := Quotient.mk s₁, whiteEnd := wEnd, rotB := rotB, rotW := rotW₁,
       blackEnd_surjective := hbS₁, whiteEnd_surjective := hwS,
       isCycleOn_rotB := hcB₁, isCycleOn_rotW := hcW₁ } : TauCeti.BipartiteRibbonGraph.{u}) =
      { E := E, B := Quotient s₂, W := W, fintypeE := fE, fintypeB := fB₂, fintypeW := fW,
        decidableEqE := dE, decidableEqB := dB₂, decidableEqW := dW,
        blackEnd := Quotient.mk s₂, whiteEnd := wEnd, rotB := rotB, rotW := rotW₂,
        blackEnd_surjective := hbS₂, whiteEnd_surjective := hwS,
        isCycleOn_rotB := hcB₂, isCycleOn_rotW := hcW₂ } := by
  subst hs hrotW
  congr 1 <;> exact Subsingleton.elim _ _

/-- Tutte's edge subdivision commutes with orientation reversal:
`M.toBipartite.mirror = (mirror M).toBipartite`. -/
theorem toBipartite_mirror (M : PaperLib.RibbonGraph.{u}) :
    M.toBipartite.mirror = (mirror M).toBipartite :=
  bipartite_eq_of_black_setoid
    (Setoid.ext fun _ _ ↦ Equiv.Perm.sameCycle_inv.symm)
    M.edgeOf M.rot⁻¹ M.edgeRev_inv
    M.vertexOf_surjective (mirror M).vertexOf_surjective M.edgeOf_surjective
    M.toBipartite.mirror.isCycleOn_rotB (mirror M).toBipartite.isCycleOn_rotB
    M.toBipartite.mirror.isCycleOn_rotW (mirror M).toBipartite.isCycleOn_rotW

/-- Isomorphisms between uncolored ribbon graphs correspond bijectively to isomorphisms between
their bipartite edge subdivisions. -/
def isoEquivToBipartite (M N : PaperLib.RibbonGraph.{u}) :
    M.Iso N ≃ M.toBipartite.Iso N.toBipartite where
  toFun f :=
    { edge := f.dart, black := f.vertexEquiv, white := f.edgeEquiv,
      map_blackEnd := fun d ↦ (f.vertexEquiv_vertexOf d).symm,
      map_whiteEnd := fun d ↦ (f.edgeEquiv_edgeOf d).symm,
      map_rotB := f.map_rot, map_rotW := f.map_edgeRev }
  invFun g := { dart := g.edge, map_rot := g.map_rotB, map_edgeRev := g.map_rotW }
  left_inv _ := PaperLib.RibbonGraph.Iso.ext rfl
  right_inv _ := TauCeti.BipartiteRibbonGraph.Iso.ext rfl

/-- `isoEquivToBipartite` preserves the underlying dart equivalence as the edge equivalence. -/
@[simp] theorem isoEquivToBipartite_edge (M N : PaperLib.RibbonGraph.{u}) (f : M.Iso N) :
    (isoEquivToBipartite M N f).edge = f.dart := (rfl)

/-- `isoEquivToBipartite.symm` preserves the edge equivalence as the dart equivalence. -/
@[simp] theorem isoEquivToBipartite_symm_dart (M N : PaperLib.RibbonGraph.{u})
    (g : M.toBipartite.Iso N.toBipartite) :
    ((isoEquivToBipartite M N).symm g).dart = g.edge := (rfl)

/-- Group isomorphism `Aut M ≃* M.toBipartite.Aut`. -/
def autMulEquivToBipartite (M : PaperLib.RibbonGraph.{u}) : Aut M ≃* M.toBipartite.Aut where
  toEquiv := isoEquivToBipartite M M
  map_mul' f g := TauCeti.BipartiteRibbonGraph.Iso.ext <| by
    change (f * g).dart =
      ((isoEquivToBipartite M M f) * (isoEquivToBipartite M M g)).edge
    rw [Aut.mul_dart, TauCeti.BipartiteRibbonGraph.Aut.mul_edge]; rfl

/-- `autMulEquivToBipartite` preserves the dart permutation as the edge permutation. -/
@[simp] theorem autMulEquivToBipartite_edge (M : PaperLib.RibbonGraph.{u}) (f : Aut M) :
    (autMulEquivToBipartite M f).edge = f.dart := (rfl)

/-- `autMulEquivToBipartite.symm` preserves the edge permutation as the dart permutation. -/
@[simp] theorem autMulEquivToBipartite_symm_dart (M : PaperLib.RibbonGraph.{u})
    (g : M.toBipartite.Aut) :
    ((autMulEquivToBipartite M).symm g).dart = g.edge := (rfl)

/-- `M` is regular if and only if `M.toBipartite` is regular. -/
theorem isRegular_iff_isRegular_toBipartite (M : PaperLib.RibbonGraph.{u}) :
    IsRegular M ↔ M.toBipartite.IsRegular := by
  rw [isRegular_iff, M.toBipartite.isRegular_iff, M.isConnected_toBipartite_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := h.exists_smul_eq x y
    refine ⟨autMulEquivToBipartite M f, ?_⟩
    rw [TauCeti.BipartiteRibbonGraph.Aut.smul_def, autMulEquivToBipartite_edge]
    exact hf
  · obtain ⟨g, hg⟩ := h.exists_smul_eq x y
    refine ⟨(autMulEquivToBipartite M).symm g, ?_⟩
    rw [Aut.smul_def, autMulEquivToBipartite_symm_dart]
    exact hg

/-- Regularity of uncolored ribbon graphs is invariant under isomorphism. -/
theorem Iso.isRegular_iff {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    IsRegular M ↔ IsRegular N := by
  rw [isRegular_iff_isRegular_toBipartite, isRegular_iff_isRegular_toBipartite]
  exact (isoEquivToBipartite M N f).isRegular_iff

/-- Orientation reversal preserves regularity of uncolored ribbon graphs. -/
@[simp] theorem isRegular_mirror_iff (M : PaperLib.RibbonGraph.{u}) :
    IsRegular (mirror M) ↔ IsRegular M := by
  rw [isRegular_iff_isRegular_toBipartite, isRegular_iff_isRegular_toBipartite,
    ← toBipartite_mirror, TauCeti.BipartiteRibbonGraph.isRegular_mirror_iff]

/-- `M` is reflexible if and only if `M.toBipartite` is reflexible. -/
theorem isReflexible_iff_isReflexible_toBipartite (M : PaperLib.RibbonGraph.{u}) :
    IsReflexible M ↔ M.toBipartite.IsReflexible := by
  rw [isReflexible_iff, M.toBipartite.isReflexible_iff, toBipartite_mirror]
  exact (isoEquivToBipartite M (mirror M)).nonempty_congr

/-- An uncolored ribbon graph is regular iff connected with
`Nat.card (Aut M) = Fintype.card M.D`. -/
theorem isRegular_iff_card_aut (M : PaperLib.RibbonGraph.{u}) :
    IsRegular M ↔ M.IsConnected ∧ Nat.card (Aut M) = Fintype.card M.D := by
  rw [isRegular_iff_isRegular_toBipartite, TauCeti.BipartiteRibbonGraph.isRegular_iff_card_aut,
    M.isConnected_toBipartite_iff, M.card_E_toBipartite,
    Nat.card_congr (autMulEquivToBipartite M).toEquiv]

/-- An uncolored ribbon graph is regular iff connected with
`Nat.card M.monodromyGroup = Fintype.card M.D`. -/
theorem isRegular_iff_card_monodromyGroup (M : PaperLib.RibbonGraph.{u}) :
    IsRegular M ↔ M.IsConnected ∧ Nat.card M.monodromyGroup = Fintype.card M.D := by
  rw [isRegular_iff_isRegular_toBipartite,
    TauCeti.BipartiteRibbonGraph.isRegular_iff_card_rotationGroup,
    M.isConnected_toBipartite_iff, M.rotationGroup_toBipartite, M.card_E_toBipartite]; rfl

/-- An uncolored ribbon graph is regular iff connected with free monodromy action on darts. -/
theorem isRegular_iff_isCancelSMul (M : PaperLib.RibbonGraph.{u}) :
    IsRegular M ↔ M.IsConnected ∧ IsCancelSMul M.monodromyGroup M.D := by
  rw [isRegular_iff_isRegular_toBipartite,
    TauCeti.BipartiteRibbonGraph.isRegular_iff_isCancelSMul,
    M.isConnected_toBipartite_iff, M.rotationGroup_toBipartite]; rfl

end RibbonGraph

/-! ### 6. Generating pairs and reflexibility criterion on `BipartiteRibbonGraph` -/

namespace BipartiteRibbonGraph

section RegularGenerators

variable {Γ : TauCeti.BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular) (e₀ : Γ.E)

/-- In a regular bipartite ribbon graph, evaluating automorphisms at `e₀` gives `Γ.Aut ≃ Γ.E`. -/
noncomputable def autEvalEquiv : Γ.Aut ≃ Γ.E :=
  Equiv.ofBijective (fun f : Γ.Aut ↦ f • e₀)
    ⟨fun f g h ↦ by
      have hfix : (f⁻¹ * g).edge e₀ = e₀ := by
        have hf : f.edge e₀ = g.edge e₀ := h
        rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge,
          TauCeti.BipartiteRibbonGraph.Aut.inv_edge, Equiv.Perm.mul_apply, ← hf,
          Equiv.Perm.inv_def, f.edge.symm_apply_apply]
      exact eq_of_inv_mul_eq_one (hΓ.isConnected.aut_eq_one_of_edge_apply_eq hfix),
     fun e ↦ hΓ.isPretransitive.exists_smul_eq e₀ e⟩

/-- `autEvalEquiv` evaluates an automorphism at `e₀`. -/
@[simp] theorem autEvalEquiv_apply (f : Γ.Aut) :
    autEvalEquiv hΓ e₀ f = f.edge e₀ := (rfl)

/-- `autEvalEquiv.symm e` maps `e₀` to `e`. -/
@[simp] theorem autEvalEquiv_symm_edge_apply (e : Γ.E) :
    ((autEvalEquiv hΓ e₀).symm e).edge e₀ = e :=
  (autEvalEquiv hΓ e₀).apply_symm_apply e

/-- Canonical face automorphism sending `e₀` to `Γ.facePerm e₀`. -/
noncomputable def faceGen : Γ.Aut := (autEvalEquiv hΓ e₀).symm (Γ.facePerm e₀)

/-- Canonical black-vertex automorphism sending `e₀` to `Γ.rotB e₀`. -/
noncomputable def blackGen : Γ.Aut := (autEvalEquiv hΓ e₀).symm (Γ.rotB e₀)

/-- Canonical white-vertex automorphism sending `e₀` to `Γ.rotW e₀`. -/
noncomputable def whiteGen : Γ.Aut := (autEvalEquiv hΓ e₀).symm (Γ.rotW e₀)

/-- Evaluating `faceGen` at `e₀` gives `Γ.facePerm e₀`. -/
@[simp] theorem faceGen_edge_apply :
    (faceGen hΓ e₀).edge e₀ = Γ.facePerm e₀ :=
  autEvalEquiv_symm_edge_apply hΓ e₀ (Γ.facePerm e₀)

/-- Evaluating `blackGen` at `e₀` gives `Γ.rotB e₀`. -/
@[simp] theorem blackGen_edge_apply :
    (blackGen hΓ e₀).edge e₀ = Γ.rotB e₀ :=
  autEvalEquiv_symm_edge_apply hΓ e₀ (Γ.rotB e₀)

/-- Evaluating `whiteGen` at `e₀` gives `Γ.rotW e₀`. -/
@[simp] theorem whiteGen_edge_apply :
    (whiteGen hΓ e₀).edge e₀ = Γ.rotW e₀ :=
  autEvalEquiv_symm_edge_apply hΓ e₀ (Γ.rotW e₀)

/-- `faceGen` maps `e₀` to `Γ.facePerm e₀`. -/
theorem faceGen_smul : faceGen hΓ e₀ • e₀ = Γ.facePerm e₀ := faceGen_edge_apply hΓ e₀

/-- `blackGen` maps `e₀` to `Γ.rotB e₀`. -/
theorem blackGen_smul : blackGen hΓ e₀ • e₀ = Γ.rotB e₀ := blackGen_edge_apply hΓ e₀

/-- `whiteGen` maps `e₀` to `Γ.rotW e₀`. -/
theorem whiteGen_smul : whiteGen hΓ e₀ • e₀ = Γ.rotW e₀ := whiteGen_edge_apply hΓ e₀

private theorem inv_edge_apply_of_comm {f : Γ.Aut} {σ : Equiv.Perm Γ.E}
    (hf : f.edge e₀ = σ e₀) (hcomm : ∀ e, f.edge (σ e) = σ (f.edge e)) :
    f⁻¹.edge e₀ = σ⁻¹ e₀ := by
  apply f.edge.injective
  rw [TauCeti.BipartiteRibbonGraph.Aut.inv_edge, Equiv.Perm.inv_def, f.edge.apply_symm_apply]
  apply σ.injective
  rw [← hcomm, Equiv.Perm.inv_def, σ.apply_symm_apply, hf]

private theorem blackGen_inv_edge_apply :
    (blackGen hΓ e₀)⁻¹.edge e₀ = Γ.rotB⁻¹ e₀ :=
  inv_edge_apply_of_comm e₀ (blackGen_edge_apply hΓ e₀) fun e ↦ (blackGen hΓ e₀).map_rotB e

private theorem whiteGen_inv_edge_apply :
    (whiteGen hΓ e₀)⁻¹.edge e₀ = Γ.rotW⁻¹ e₀ :=
  inv_edge_apply_of_comm e₀ (whiteGen_edge_apply hΓ e₀) fun e ↦ (whiteGen hΓ e₀).map_rotW e

/-- Product-one identity `faceGen * blackGen * whiteGen = 1`. -/
theorem faceGen_mul_blackGen_mul_whiteGen :
    faceGen hΓ e₀ * blackGen hΓ e₀ * whiteGen hΓ e₀ = 1 := by
  apply hΓ.isConnected.aut_eq_one_of_edge_apply_eq (e := e₀)
  rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, TauCeti.BipartiteRibbonGraph.Aut.mul_edge,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, whiteGen_edge_apply, (blackGen hΓ e₀).map_rotW,
    blackGen_edge_apply, (faceGen hΓ e₀).map_rotW, (faceGen hΓ e₀).map_rotB, faceGen_edge_apply,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
    show Γ.rotW * Γ.rotB * Γ.facePerm = 1 by
      rw [TauCeti.BipartiteRibbonGraph.facePerm_def]; group]
  simp

/-- The black and white automorphism generators generate `Γ.Aut`. -/
theorem closure_blackGen_whiteGen_eq_top :
    Subgroup.closure {blackGen hΓ e₀, whiteGen hΓ e₀} = ⊤ := by
  let H : Subgroup Γ.Aut := Subgroup.closure {blackGen hΓ e₀, whiteGen hΓ e₀}
  let S : Set Γ.E := {e | ∃ h ∈ H, h.edge e₀ = e}
  let K : Subgroup (Equiv.Perm Γ.E) :=
    { carrier := {τ | ∀ e, e ∈ S ↔ τ e ∈ S}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h₁ h₂ e ↦ (h₂ e).trans (h₁ _)
      inv_mem' := fun {τ} h e ↦ by
        have hx := (h (τ⁻¹ e)).symm; rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hx }
  have hrotB : Γ.rotB ∈ K := fun e ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f * blackGen hΓ e₀,
        mul_mem hf (Subgroup.subset_closure (Set.mem_insert _ _)), by
          rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
            blackGen_edge_apply, f.map_rotB]⟩
    · rintro ⟨f, hf, hfe⟩
      refine ⟨f * (blackGen hΓ e₀)⁻¹,
        mul_mem hf (inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))), ?_⟩
      rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
        blackGen_inv_edge_apply]
      apply Γ.rotB.injective
      rw [← f.map_rotB, Equiv.Perm.inv_def, Γ.rotB.apply_symm_apply, hfe]
  have hrotW : Γ.rotW ∈ K := fun e ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f * whiteGen hΓ e₀,
        mul_mem hf (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))), by
          rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
            whiteGen_edge_apply, f.map_rotW]⟩
    · rintro ⟨f, hf, hfe⟩
      refine ⟨f * (whiteGen hΓ e₀)⁻¹,
        mul_mem hf (inv_mem (Subgroup.subset_closure
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))), ?_⟩
      rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
        whiteGen_inv_edge_apply]
      apply Γ.rotW.injective
      rw [← f.map_rotW, Equiv.Perm.inv_def, Γ.rotW.apply_symm_apply, hfe]
  have hle : Γ.rotationGroup ≤ K := by
    rw [← Γ.closure_pair_eq_rotationGroup, Subgroup.closure_le]
    rintro τ (rfl | rfl) <;> assumption
  rw [eq_top_iff]
  intro f _
  obtain ⟨g, hg⟩ :=
    ((TauCeti.BipartiteRibbonGraph.isConnected_def Γ).mp hΓ.isConnected).2.exists_smul_eq
      e₀ (f.edge e₀)
  have hg' : (g : Equiv.Perm Γ.E) e₀ = f.edge e₀ := hg
  obtain ⟨h, hhH, hh⟩ := (hle g.property e₀).mp ⟨1, one_mem H, by simp⟩
  have hfix : (h⁻¹ * f).edge e₀ = e₀ := by
    rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, TauCeti.BipartiteRibbonGraph.Aut.inv_edge,
      Equiv.Perm.mul_apply, ← hg', ← hh, Equiv.Perm.inv_def, h.edge.symm_apply_apply]
  have heq : h = f :=
    eq_of_inv_mul_eq_one (hΓ.isConnected.aut_eq_one_of_edge_apply_eq (f := h⁻¹ * f) hfix)
  exact heq ▸ hhH

/-- The face and black-vertex automorphism generators generate `Γ.Aut`. -/
theorem closure_faceGen_blackGen_eq_top :
    Subgroup.closure {faceGen hΓ e₀, blackGen hΓ e₀} = ⊤ := by
  rw [eq_top_iff, ← closure_blackGen_whiteGen_eq_top hΓ e₀, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · have hw : whiteGen hΓ e₀ = (faceGen hΓ e₀ * blackGen hΓ e₀)⁻¹ :=
      eq_inv_of_mul_eq_one_right (faceGen_mul_blackGen_mul_whiteGen hΓ e₀)
    rw [hw]
    exact inv_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- A regular bipartite ribbon graph is reflexible iff some `MulAut Γ.Aut` simultaneously inverts
`blackGen` and `whiteGen`. -/
theorem isReflexible_iff_exists_mulAut_inv_black_white :
    Γ.IsReflexible ↔
      ∃ φ : MulAut Γ.Aut,
        φ (blackGen hΓ e₀) = (blackGen hΓ e₀)⁻¹ ∧
          φ (whiteGen hΓ e₀) = (whiteGen hΓ e₀)⁻¹ := by
  rw [TauCeti.BipartiteRibbonGraph.isReflexible_iff]
  constructor
  · rintro ⟨ψ⟩
    obtain ⟨α, hα⟩ := hΓ.isPretransitive.exists_smul_eq (ψ.edge e₀) e₀
    let ψ' : Γ.Iso Γ.mirror := ψ.trans α.mirror
    have hψ'e₀ : ψ'.edge e₀ = e₀ := by
      have h1 : ψ'.edge e₀ = α.mirror.edge (ψ.edge e₀) :=
        TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply ψ α.mirror e₀
      have h2 : α.mirror.edge (ψ.edge e₀) = α.edge (ψ.edge e₀) :=
        TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply α (ψ.edge e₀)
      rw [h1, h2]
      exact hα
    let hom : Γ.Aut →* Γ.Aut :=
      { toFun := fun f ↦ (ψ'.trans f.mirror).trans ψ'.symm
        map_one' := by
          apply TauCeti.BipartiteRibbonGraph.Iso.ext; ext e
          rw [TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply,
            TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply,
            TauCeti.BipartiteRibbonGraph.Iso.symm_edge_apply]
          let y : Γ.E := ψ'.edge e
          have hm : ((1 : Γ.Aut).mirror).edge (ψ'.edge e) = (1 : Γ.Aut).edge y :=
            TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply (1 : Γ.Aut) y
          have h1 : (1 : Γ.Aut).edge y = y :=
            DFunLike.congr_fun (TauCeti.BipartiteRibbonGraph.Aut.one_edge Γ) y
          rw [hm, h1, TauCeti.BipartiteRibbonGraph.Aut.one_edge, Equiv.Perm.one_apply]
          exact ψ'.edge.symm_apply_apply e
        map_mul' := fun f g ↦ by
          apply TauCeti.BipartiteRibbonGraph.Iso.ext; ext e
          have hhom (u : Γ.Aut) (x : Γ.E) :
              ((ψ'.trans u.mirror).trans ψ'.symm).edge x =
                ψ'.edge.symm (u.mirror.edge (ψ'.edge x)) := by
            rw [TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply,
              TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply,
              TauCeti.BipartiteRibbonGraph.Iso.symm_edge_apply]
          change ((ψ'.trans (f * g).mirror).trans ψ'.symm).edge e =
            (((ψ'.trans f.mirror).trans ψ'.symm) * ((ψ'.trans g.mirror).trans ψ'.symm)).edge e
          rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply, hhom, hhom, hhom,
            ψ'.edge.apply_symm_apply]
          let y : Γ.E := ψ'.edge e
          let z : Γ.E := g.edge y
          have hfg : ((f * g).mirror).edge (ψ'.edge e) = (f * g).edge y :=
            TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply (f * g) y
          have hg : (g.mirror).edge (ψ'.edge e) = z :=
            TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply g y
          have hf : (f.mirror).edge (g.mirror.edge (ψ'.edge e)) = f.edge z := by
            rw [hg]; exact TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply f z
          rw [hfg, hf, TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply] }
    have hhom (u : Γ.Aut) (x : Γ.E) :
        (hom u).edge x = ψ'.edge.symm (u.mirror.edge (ψ'.edge x)) := by
      change ((ψ'.trans u.mirror).trans ψ'.symm).edge x = ψ'.edge.symm (u.mirror.edge (ψ'.edge x))
      rw [TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply,
        TauCeti.BipartiteRibbonGraph.Iso.trans_edge_apply,
        TauCeti.BipartiteRibbonGraph.Iso.symm_edge_apply]
    have hinj : Function.Injective hom := fun f g h ↦ by
      apply TauCeti.BipartiteRibbonGraph.Iso.ext; ext e
      let e' : Γ.mirror.E := e
      have he := DFunLike.congr_fun
        (congrArg TauCeti.BipartiteRibbonGraph.Iso.edge h) (ψ'.edge.symm e')
      rw [hhom, hhom] at he
      have hmf : (f.mirror).edge (ψ'.edge (ψ'.edge.symm e')) =
          f.edge (ψ'.edge (ψ'.edge.symm e')) :=
        TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply f (ψ'.edge (ψ'.edge.symm e'))
      have hmg : (g.mirror).edge (ψ'.edge (ψ'.edge.symm e')) =
          g.edge (ψ'.edge (ψ'.edge.symm e')) :=
        TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply g (ψ'.edge (ψ'.edge.symm e'))
      rw [hmf, hmg, Equiv.apply_symm_apply] at he
      exact ψ'.edge.symm.injective he
    refine ⟨MulEquiv.ofBijective hom (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
    · have hsymm : ψ'.edge.symm (Γ.rotB e₀) = Γ.rotB⁻¹ e₀ := by
        apply ψ'.edge.injective
        have hm := ψ'.map_rotB (Γ.rotB⁻¹ e₀)
        simp only [TauCeti.BipartiteRibbonGraph.rotB_mirror, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply] at hm
        have h1 : ψ'.edge (ψ'.edge.symm (Γ.rotB e₀)) = Γ.rotB e₀ :=
          ψ'.edge.apply_symm_apply (Γ.rotB e₀)
        have h2 : Γ.rotB (ψ'.edge e₀) = ψ'.edge (Γ.rotB⁻¹ e₀) :=
          (congrArg Γ.rotB hm).trans (Γ.rotB.apply_symm_apply _)
        exact h1.trans ((congrArg Γ.rotB hψ'e₀).symm.trans h2)
      have hLHS : (hom (blackGen hΓ e₀)).edge e₀ = Γ.rotB⁻¹ e₀ := by
        rw [hhom]
        have hm : ((blackGen hΓ e₀).mirror).edge (ψ'.edge e₀) =
            (blackGen hΓ e₀).edge (ψ'.edge e₀) :=
          TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply (blackGen hΓ e₀) (ψ'.edge e₀)
        rw [hm, hψ'e₀, blackGen_edge_apply, hsymm]
      have hmul : (blackGen hΓ e₀ * hom (blackGen hΓ e₀)).edge e₀ = e₀ := by
        rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply, hLHS]
        have hcomm : (blackGen hΓ e₀).edge (Γ.rotB⁻¹ e₀) =
            Γ.rotB⁻¹ ((blackGen hΓ e₀).edge e₀) := by
          apply Γ.rotB.injective
          rw [← (blackGen hΓ e₀).map_rotB, Equiv.Perm.inv_def, Γ.rotB.apply_symm_apply,
            Γ.rotB.apply_symm_apply]
        rw [hcomm, blackGen_edge_apply, Equiv.Perm.inv_def, Γ.rotB.symm_apply_apply]
      have heq1 : blackGen hΓ e₀ * hom (blackGen hΓ e₀) = 1 :=
        hΓ.isConnected.aut_eq_one_of_edge_apply_eq hmul
      exact eq_inv_of_mul_eq_one_right heq1
    · have hsymm : ψ'.edge.symm (Γ.rotW e₀) = Γ.rotW⁻¹ e₀ := by
        apply ψ'.edge.injective
        have hm := ψ'.map_rotW (Γ.rotW⁻¹ e₀)
        simp only [TauCeti.BipartiteRibbonGraph.rotW_mirror, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply] at hm
        have h1 : ψ'.edge (ψ'.edge.symm (Γ.rotW e₀)) = Γ.rotW e₀ :=
          ψ'.edge.apply_symm_apply (Γ.rotW e₀)
        have h2 : Γ.rotW (ψ'.edge e₀) = ψ'.edge (Γ.rotW⁻¹ e₀) :=
          (congrArg Γ.rotW hm).trans (Γ.rotW.apply_symm_apply _)
        exact h1.trans ((congrArg Γ.rotW hψ'e₀).symm.trans h2)
      have hLHS : (hom (whiteGen hΓ e₀)).edge e₀ = Γ.rotW⁻¹ e₀ := by
        rw [hhom]
        have hm : ((whiteGen hΓ e₀).mirror).edge (ψ'.edge e₀) =
            (whiteGen hΓ e₀).edge (ψ'.edge e₀) :=
          TauCeti.BipartiteRibbonGraph.Iso.mirror_edge_apply (whiteGen hΓ e₀) (ψ'.edge e₀)
        rw [hm, hψ'e₀, whiteGen_edge_apply, hsymm]
      have hmul : (whiteGen hΓ e₀ * hom (whiteGen hΓ e₀)).edge e₀ = e₀ := by
        rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply, hLHS]
        have hcomm : (whiteGen hΓ e₀).edge (Γ.rotW⁻¹ e₀) =
            Γ.rotW⁻¹ ((whiteGen hΓ e₀).edge e₀) := by
          apply Γ.rotW.injective
          rw [← (whiteGen hΓ e₀).map_rotW, Equiv.Perm.inv_def, Γ.rotW.apply_symm_apply,
            Γ.rotW.apply_symm_apply]
        rw [hcomm, whiteGen_edge_apply, Equiv.Perm.inv_def, Γ.rotW.symm_apply_apply]
      have heq1 : whiteGen hΓ e₀ * hom (whiteGen hΓ e₀) = 1 :=
        hΓ.isConnected.aut_eq_one_of_edge_apply_eq hmul
      exact eq_inv_of_mul_eq_one_right heq1
  · rintro ⟨φ, hB, hW⟩
    let τ : Equiv.Perm Γ.E :=
      (autEvalEquiv hΓ e₀).symm.trans (φ.toEquiv.trans (autEvalEquiv hΓ e₀))
    have hτ : ∀ f : Γ.Aut, τ (f.edge e₀) = (φ f).edge e₀ := fun f ↦ by
      simp only [τ, Equiv.trans_apply]
      exact congrArg (fun g : Γ.Aut ↦ (φ g).edge e₀) ((autEvalEquiv hΓ e₀).symm_apply_apply f)
    have hsemB : Function.Semiconj τ Γ.rotB Γ.mirror.rotB := fun e ↦ by
      let f : Γ.Aut := (autEvalEquiv hΓ e₀).symm e
      rw [← autEvalEquiv_symm_edge_apply hΓ e₀ e, TauCeti.BipartiteRibbonGraph.rotB_mirror]
      calc
        τ (Γ.rotB (f.edge e₀))
          = τ ((f * blackGen hΓ e₀).edge e₀) := by
              rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
                blackGen_edge_apply, f.map_rotB]
        _ = (φ (f * blackGen hΓ e₀)).edge e₀ := hτ _
        _ = (φ f * (blackGen hΓ e₀)⁻¹).edge e₀ := by rw [map_mul, hB]
        _ = Γ.rotB⁻¹ ((φ f).edge e₀) := by
              rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
                blackGen_inv_edge_apply]
              apply Γ.rotB.injective
              rw [← (φ f).map_rotB, Equiv.Perm.inv_def, Γ.rotB.apply_symm_apply,
                Γ.rotB.apply_symm_apply]
        _ = Γ.rotB⁻¹ (τ (f.edge e₀)) := by rw [hτ]
    have hsemW : Function.Semiconj τ Γ.rotW Γ.mirror.rotW := fun e ↦ by
      let f : Γ.Aut := (autEvalEquiv hΓ e₀).symm e
      rw [← autEvalEquiv_symm_edge_apply hΓ e₀ e, TauCeti.BipartiteRibbonGraph.rotW_mirror]
      calc
        τ (Γ.rotW (f.edge e₀))
          = τ ((f * whiteGen hΓ e₀).edge e₀) := by
              rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
                whiteGen_edge_apply, f.map_rotW]
        _ = (φ (f * whiteGen hΓ e₀)).edge e₀ := hτ _
        _ = (φ f * (whiteGen hΓ e₀)⁻¹).edge e₀ := by rw [map_mul, hW]
        _ = Γ.rotW⁻¹ ((φ f).edge e₀) := by
              rw [TauCeti.BipartiteRibbonGraph.Aut.mul_edge, Equiv.Perm.mul_apply,
                whiteGen_inv_edge_apply]
              apply Γ.rotW.injective
              rw [← (φ f).map_rotW, Equiv.Perm.inv_def, Γ.rotW.apply_symm_apply,
                Γ.rotW.apply_symm_apply]
        _ = Γ.rotW⁻¹ (τ (f.edge e₀)) := by rw [hτ]
    exact ⟨TauCeti.BipartiteRibbonGraph.Iso.ofEdge τ hsemB hsemW⟩

/-- **Automorphism-inversion criterion for reflexibility (hypermaps).** A regular bipartite ribbon
graph `Γ` is reflexible iff some `MulAut Γ.Aut` simultaneously inverts `faceGen` and `blackGen`. -/
theorem isReflexible_iff_exists_mulAut_inv_pair :
    Γ.IsReflexible ↔
      ∃ φ : MulAut Γ.Aut,
        φ (faceGen hΓ e₀) = (faceGen hΓ e₀)⁻¹ ∧
          φ (blackGen hΓ e₀) = (blackGen hΓ e₀)⁻¹ := by
  rw [isReflexible_iff_exists_mulAut_inv_black_white hΓ e₀]
  have hrel := faceGen_mul_blackGen_mul_whiteGen hΓ e₀
  constructor
  · rintro ⟨φ, hB, hW⟩
    refine ⟨φ.trans (MulAut.conj (blackGen hΓ e₀)), ?_, by simp [hB]⟩
    have hface : faceGen hΓ e₀ = (blackGen hΓ e₀ * whiteGen hΓ e₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hrel)
    rw [MulEquiv.trans_apply, MulAut.conj_apply]
    calc
      blackGen hΓ e₀ * φ (faceGen hΓ e₀) * (blackGen hΓ e₀)⁻¹
        = blackGen hΓ e₀ * (φ (blackGen hΓ e₀) * φ (whiteGen hΓ e₀))⁻¹ *
            (blackGen hΓ e₀)⁻¹ := by rw [hface, map_inv, map_mul]
      _ = blackGen hΓ e₀ * ((blackGen hΓ e₀)⁻¹ * (whiteGen hΓ e₀)⁻¹)⁻¹ *
            (blackGen hΓ e₀)⁻¹ := by rw [hB, hW]
      _ = blackGen hΓ e₀ * whiteGen hΓ e₀ := by group
      _ = (faceGen hΓ e₀)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hrel)
  · rintro ⟨φ, hF, hB⟩
    refine ⟨φ.trans (MulAut.conj (blackGen hΓ e₀)⁻¹), by simp [hB], ?_⟩
    have hw : whiteGen hΓ e₀ = (faceGen hΓ e₀ * blackGen hΓ e₀)⁻¹ :=
      eq_inv_of_mul_eq_one_right hrel
    rw [MulEquiv.trans_apply, MulAut.conj_apply]
    calc
      (blackGen hΓ e₀)⁻¹ * φ (whiteGen hΓ e₀) * ((blackGen hΓ e₀)⁻¹)⁻¹
        = (blackGen hΓ e₀)⁻¹ * (φ (faceGen hΓ e₀) * φ (blackGen hΓ e₀))⁻¹ *
            blackGen hΓ e₀ := by rw [hw, map_inv, map_mul, inv_inv]
      _ = (blackGen hΓ e₀)⁻¹ * ((faceGen hΓ e₀)⁻¹ * (blackGen hΓ e₀)⁻¹)⁻¹ *
            blackGen hΓ e₀ := by rw [hF, hB]
      _ = faceGen hΓ e₀ * blackGen hΓ e₀ := by group
      _ = (whiteGen hΓ e₀)⁻¹ := eq_inv_of_mul_eq_one_left hrel

/-- If `Γ.Aut ≃* G` and every generating pair of `G` admits an inverting automorphism, then `Γ` is
reflexible. -/
theorem IsRegular.isReflexible_of_mulEquiv {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    (hΓ : Γ.IsRegular) {G : Type*} [Group G] (e : Γ.Aut ≃* G)
    (h : ∀ x y : G, Subgroup.closure {x, y} = ⊤ → ∃ φ : MulAut G, φ x = x⁻¹ ∧ φ y = y⁻¹) :
    Γ.IsReflexible := by
  obtain ⟨⟨e₀⟩, -⟩ := (TauCeti.BipartiteRibbonGraph.isConnected_def Γ).mp hΓ.isConnected
  have hgen : Subgroup.closure {e (faceGen hΓ e₀), e (blackGen hΓ e₀)} = ⊤ := by
    have hm := congrArg (Subgroup.map (e : Γ.Aut →* G)) (closure_faceGen_blackGen_eq_top hΓ e₀)
    simpa [MonoidHom.map_closure, Subgroup.map_top_of_surjective (e : Γ.Aut →* G) e.surjective]
      using hm
  obtain ⟨φ, hx, hy⟩ := h (e (faceGen hΓ e₀)) (e (blackGen hΓ e₀)) hgen
  rw [isReflexible_iff_exists_mulAut_inv_pair hΓ e₀]
  exact ⟨(e.trans φ).trans e.symm, by simp [hx], by simp [hy]⟩

end RegularGenerators

end BipartiteRibbonGraph

/-! ### 7. Generating pairs and reflexibility criterion on `RibbonGraph` -/

namespace RibbonGraph

section RegularGenerators

variable {M : PaperLib.RibbonGraph.{u}} (hM : IsRegular M) (d₀ : M.D)

/-- In a regular uncolored ribbon graph, evaluating automorphisms at `d₀` gives `Aut M ≃ M.D`. -/
noncomputable def autEvalEquiv : Aut M ≃ M.D :=
  (autMulEquivToBipartite M).toEquiv.trans
    (BipartiteRibbonGraph.autEvalEquiv ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀)

/-- `autEvalEquiv` evaluates an automorphism at `d₀`. -/
@[simp] theorem autEvalEquiv_apply (f : Aut M) :
    autEvalEquiv hM d₀ f = f.dart d₀ := (rfl)

/-- `autEvalEquiv.symm d` maps `d₀` to `d`. -/
@[simp] theorem autEvalEquiv_symm_dart_apply (d : M.D) :
    ((autEvalEquiv hM d₀).symm d).dart d₀ = d := by
  have h := (autEvalEquiv hM d₀).apply_symm_apply d
  rwa [autEvalEquiv_apply] at h

/-- Canonical face automorphism sending `d₀` to `M.facePerm d₀`. -/
noncomputable def faceGen : Aut M := (autEvalEquiv hM d₀).symm (M.facePerm d₀)

/-- Canonical vertex automorphism sending `d₀` to `M.rot d₀`. -/
noncomputable def vertexGen : Aut M := (autEvalEquiv hM d₀).symm (M.rot d₀)

/-- Canonical edge-reversing involution automorphism sending `d₀` to `M.edgeRev d₀`. -/
noncomputable def edgeInv : Aut M := (autEvalEquiv hM d₀).symm (M.edgeRev d₀)

/-- Evaluating `faceGen` at `d₀` gives `M.facePerm d₀`. -/
@[simp] theorem faceGen_dart_apply : (faceGen hM d₀).dart d₀ = M.facePerm d₀ :=
  autEvalEquiv_symm_dart_apply hM d₀ (M.facePerm d₀)

/-- Evaluating `vertexGen` at `d₀` gives `M.rot d₀`. -/
@[simp] theorem vertexGen_dart_apply : (vertexGen hM d₀).dart d₀ = M.rot d₀ :=
  autEvalEquiv_symm_dart_apply hM d₀ (M.rot d₀)

/-- Evaluating `edgeInv` at `d₀` gives `M.edgeRev d₀`. -/
@[simp] theorem edgeInv_dart_apply : (edgeInv hM d₀).dart d₀ = M.edgeRev d₀ :=
  autEvalEquiv_symm_dart_apply hM d₀ (M.edgeRev d₀)

include hM in
private theorem autMulEquivToBipartite_eq_of_edge_apply (f : Aut M) (g : M.toBipartite.Aut)
    (hf : f.dart d₀ = g.edge (d₀ : M.toBipartite.E)) :
    autMulEquivToBipartite M f = g := by
  let d₀' : M.toBipartite.E := d₀
  apply (BipartiteRibbonGraph.autEvalEquiv
    ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀').injective
  have hL : BipartiteRibbonGraph.autEvalEquiv
      ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀'
      (autMulEquivToBipartite M f) = f.dart d₀ := rfl
  exact hL.trans hf

private theorem autMulEquivToBipartite_faceGen :
    autMulEquivToBipartite M (faceGen hM d₀) =
      BipartiteRibbonGraph.faceGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀ :=
  autMulEquivToBipartite_eq_of_edge_apply hM d₀ _ _ <|
    (faceGen_dart_apply hM d₀).trans
      (BipartiteRibbonGraph.faceGen_edge_apply
        ((isRegular_iff_isRegular_toBipartite M).mp hM) (d₀ : M.toBipartite.E)).symm

private theorem autMulEquivToBipartite_vertexGen :
    autMulEquivToBipartite M (vertexGen hM d₀) =
      BipartiteRibbonGraph.blackGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀ :=
  autMulEquivToBipartite_eq_of_edge_apply hM d₀ _ _ <|
    (vertexGen_dart_apply hM d₀).trans
      (BipartiteRibbonGraph.blackGen_edge_apply
        ((isRegular_iff_isRegular_toBipartite M).mp hM) (d₀ : M.toBipartite.E)).symm

private theorem autMulEquivToBipartite_edgeInv :
    autMulEquivToBipartite M (edgeInv hM d₀) =
      BipartiteRibbonGraph.whiteGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀ :=
  autMulEquivToBipartite_eq_of_edge_apply hM d₀ _ _ <|
    (edgeInv_dart_apply hM d₀).trans
      (BipartiteRibbonGraph.whiteGen_edge_apply
        ((isRegular_iff_isRegular_toBipartite M).mp hM) (d₀ : M.toBipartite.E)).symm

/-- Product-one identity `faceGen * vertexGen * edgeInv = 1`. -/
theorem faceGen_mul_vertexGen_mul_edgeInv :
    faceGen hM d₀ * vertexGen hM d₀ * edgeInv hM d₀ = 1 := by
  apply (autMulEquivToBipartite M).injective
  rw [map_mul, map_mul, map_one, autMulEquivToBipartite_faceGen, autMulEquivToBipartite_vertexGen,
    autMulEquivToBipartite_edgeInv]
  exact BipartiteRibbonGraph.faceGen_mul_blackGen_mul_whiteGen
    ((isRegular_iff_isRegular_toBipartite M).mp hM) (d₀ : M.toBipartite.E)

/-- The edge-reversing involution satisfies `edgeInv ^ 2 = 1`. -/
@[simp] theorem edgeInv_sq : edgeInv hM d₀ ^ 2 = 1 := by
  apply IsConnected.aut_eq_one_of_dart_apply_eq hM.isConnected (d := d₀)
  rw [sq, Aut.mul_dart, Equiv.Perm.mul_apply, edgeInv_dart_apply,
    (edgeInv hM d₀).map_edgeRev, edgeInv_dart_apply, M.edgeRev_apply_apply]

/-- `edgeInv` is a nontrivial involution (`edgeInv ≠ 1`). -/
theorem edgeInv_ne_one : edgeInv hM d₀ ≠ 1 := fun h ↦ by
  have h1 : (edgeInv hM d₀).dart d₀ = (1 : Aut M).dart d₀ := by rw [h]
  rw [edgeInv_dart_apply, Aut.one_dart, Equiv.Perm.one_apply] at h1
  exact M.edgeRev_ne d₀ h1

/-- `edgeInv` equals `faceGen * vertexGen`. -/
theorem edgeInv_eq_faceGen_mul_vertexGen :
    edgeInv hM d₀ = faceGen hM d₀ * vertexGen hM d₀ := by
  have hsq : edgeInv hM d₀ * edgeInv hM d₀ = 1 := by rw [← sq, edgeInv_sq]
  have h1 := faceGen_mul_vertexGen_mul_edgeInv hM d₀
  calc
    edgeInv hM d₀ = 1 * edgeInv hM d₀ := (one_mul _).symm
    _ = (faceGen hM d₀ * vertexGen hM d₀ * edgeInv hM d₀) * edgeInv hM d₀ := by rw [h1]
    _ = faceGen hM d₀ * vertexGen hM d₀ := by rw [mul_assoc, hsq, mul_one]

/-- `edgeInv` preserves the unoriented edge containing `d₀`. -/
theorem edgeOf_edgeInv_dart :
    M.edgeOf ((edgeInv hM d₀).dart d₀) = M.edgeOf d₀ := by
  rw [edgeInv_dart_apply, M.edgeOf_edgeRev]

/-- The face and vertex generators generate `Aut M`. -/
theorem closure_faceGen_vertexGen_eq_top :
    Subgroup.closure {faceGen hM d₀, vertexGen hM d₀} = ⊤ := by
  let d₀' : M.toBipartite.E := d₀
  have hm := BipartiteRibbonGraph.closure_faceGen_blackGen_eq_top
    ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀'
  have hm' := congrArg (Subgroup.map (autMulEquivToBipartite M).symm.toMonoidHom) hm
  rw [MonoidHom.map_closure, Set.image_pair,
    Subgroup.map_top_of_surjective _ (autMulEquivToBipartite M).symm.surjective] at hm'
  have h1 : (autMulEquivToBipartite M).symm
      (BipartiteRibbonGraph.faceGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀') =
      faceGen hM d₀ :=
    (autMulEquivToBipartite M).symm_apply_eq.mpr (autMulEquivToBipartite_faceGen hM d₀).symm
  have h2 : (autMulEquivToBipartite M).symm
      (BipartiteRibbonGraph.blackGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀') =
      vertexGen hM d₀ :=
    (autMulEquivToBipartite M).symm_apply_eq.mpr (autMulEquivToBipartite_vertexGen hM d₀).symm
  dsimp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hm'
  rwa [h1, h2] at hm'

/-- The vertex generator and edge-reversing involution generate `Aut M`. -/
theorem closure_vertexGen_edgeInv_eq_top :
    Subgroup.closure {vertexGen hM d₀, edgeInv hM d₀} = ⊤ := by
  let d₀' : M.toBipartite.E := d₀
  have hm := BipartiteRibbonGraph.closure_blackGen_whiteGen_eq_top
    ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀'
  have hm' := congrArg (Subgroup.map (autMulEquivToBipartite M).symm.toMonoidHom) hm
  rw [MonoidHom.map_closure, Set.image_pair,
    Subgroup.map_top_of_surjective _ (autMulEquivToBipartite M).symm.surjective] at hm'
  have h1 : (autMulEquivToBipartite M).symm
      (BipartiteRibbonGraph.blackGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀') =
      vertexGen hM d₀ :=
    (autMulEquivToBipartite M).symm_apply_eq.mpr (autMulEquivToBipartite_vertexGen hM d₀).symm
  have h2 : (autMulEquivToBipartite M).symm
      (BipartiteRibbonGraph.whiteGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀') =
      edgeInv hM d₀ :=
    (autMulEquivToBipartite M).symm_apply_eq.mpr (autMulEquivToBipartite_edgeInv hM d₀).symm
  dsimp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hm'
  rwa [h1, h2] at hm'

/-- **Automorphism-inversion criterion for reflexibility (uncolored maps).** A regular uncolored
ribbon graph `M` is reflexible iff some `MulAut (Aut M)` simultaneously inverts `faceGen` and
`vertexGen`. -/
theorem isReflexible_iff_exists_mulAut_inv_pair :
    IsReflexible M ↔
      ∃ φ : MulAut (Aut M),
        φ (faceGen hM d₀) = (faceGen hM d₀)⁻¹ ∧
          φ (vertexGen hM d₀) = (vertexGen hM d₀)⁻¹ := by
  let d₀' : M.toBipartite.E := d₀
  rw [isReflexible_iff_isReflexible_toBipartite,
    BipartiteRibbonGraph.isReflexible_iff_exists_mulAut_inv_pair
      ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀']
  constructor
  · rintro ⟨φ, hF, hB⟩
    refine ⟨((autMulEquivToBipartite M).trans φ).trans (autMulEquivToBipartite M).symm, ?_, ?_⟩
    · have h1 : autMulEquivToBipartite M (faceGen hM d₀) =
          BipartiteRibbonGraph.faceGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀' :=
        autMulEquivToBipartite_faceGen hM d₀
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1, hF, map_inv]
      exact congrArg Inv.inv ((autMulEquivToBipartite M).symm_apply_eq.mpr h1.symm)
    · have h2 : autMulEquivToBipartite M (vertexGen hM d₀) =
          BipartiteRibbonGraph.blackGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀' :=
        autMulEquivToBipartite_vertexGen hM d₀
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h2, hB, map_inv]
      exact congrArg Inv.inv ((autMulEquivToBipartite M).symm_apply_eq.mpr h2.symm)
  · rintro ⟨φ, hF, hV⟩
    refine ⟨((autMulEquivToBipartite M).symm.trans φ).trans (autMulEquivToBipartite M), ?_, ?_⟩
    · have h1 : (autMulEquivToBipartite M).symm
          (BipartiteRibbonGraph.faceGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀') =
          faceGen hM d₀ :=
        (autMulEquivToBipartite M).symm_apply_eq.mpr (autMulEquivToBipartite_faceGen hM d₀).symm
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1, hF, map_inv]
      congr 1
      exact autMulEquivToBipartite_faceGen hM d₀
    · have h2 : (autMulEquivToBipartite M).symm
          (BipartiteRibbonGraph.blackGen ((isRegular_iff_isRegular_toBipartite M).mp hM) d₀') =
          vertexGen hM d₀ :=
        (autMulEquivToBipartite M).symm_apply_eq.mpr (autMulEquivToBipartite_vertexGen hM d₀).symm
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h2, hV, map_inv]
      congr 1
      exact autMulEquivToBipartite_vertexGen hM d₀

/-- If `Aut M ≃* G` and every generating pair of `G` admits an inverting automorphism, then `M` is
reflexible. -/
theorem IsRegular.isReflexible_of_mulEquiv {M : PaperLib.RibbonGraph.{u}} (hM : IsRegular M)
    {G : Type*} [Group G] (e : Aut M ≃* G)
    (h : ∀ x y : G, Subgroup.closure {x, y} = ⊤ → ∃ φ : MulAut G, φ x = x⁻¹ ∧ φ y = y⁻¹) :
    IsReflexible M :=
  (isReflexible_iff_isReflexible_toBipartite M).mpr <|
    BipartiteRibbonGraph.IsRegular.isReflexible_of_mulEquiv
      ((isRegular_iff_isRegular_toBipartite M).mp hM)
      ((autMulEquivToBipartite M).symm.trans e) h

end RegularGenerators

end RibbonGraph

end PaperLib
