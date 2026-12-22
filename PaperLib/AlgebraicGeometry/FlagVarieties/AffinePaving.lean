/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.AlgebraicGeometry.FlagVarieties.Hessenberg
public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertVariety
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import TauCeti.LinearAlgebra.Matrix.LDU.Coordinates

import PaperLib.RingTheory.Groebner.TriangularElimination
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Opposite-Borel Patch Charts, Flag Zariski Topology, and Affine Pavings

Opposite-Borel patch matrices $M_w(x) = P_w L_w(x) \in \mathrm{GL}_n(R)$, universal `LDU`
transitions over `Localization.Away` at $\Delta_{v, w}$, `flagZariskiTopology` on
$\mathrm{Fl}_n(K^n)$, chart and Bruhat cell homeomorphisms, Zariski closedness of Hessenberg and
Schubert varieties, $X_{w_0 w}(F^{\mathrm{std}}_\bullet) = \bigsqcup_{u \le w} C_u$, and Bruhat
affine pavings.

## Main declarations

- `PaperLib.AlgebraicGeometry.affineZariskiHomeomorphOfEquiv`,
  `PaperLib.AlgebraicGeometry.IsAffinePaving`, `IsAffinePaving.isClosed_biUnion_lt`,
  `IsAffinePaving.isLocallyClosed`, `IsAffinePaving.subtype`, `IsAffinePaving.inter_of_isClosed`.
- `PaperLib.Module.CompleteFlag.PatchIdx`, `patchLowerGL`, `patchGL`, `patchTransitionDelta`,
  `patchTransitionCoord`, `patchTransitionBorel`, `patchTransitionAlgEquiv`.
- `PaperLib.Module.CompleteFlag.oppBorelChart`, `patchChartEquiv`,
  `smul_stdCompleteFlag_mem_oppBorelChart_iff`, `flagZariskiTopology`,
  `patchChartZariskiHomeomorph`, `bruhatCellZariskiHomeomorph`, `bruhatCellZariskiHomeomorphFin`,
  `isClosed_flagZariski_hessenbergVariety`, `isClosed_flagZariski_stdSchubertVariety`,
  `stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell`, `isAffinePaving_bruhatCell`,
  `exists_isAffinePaving_bruhatCell`.
## References
* Mike Cummings, Sergio Da Silva, Megumi Harada, Jenna Rajchgot, *Gröbner geometry for regular
  nilpotent Hessenberg Schubert cells*, arXiv:2305.19335 (2023) (CC BY 4.0). -/

public section

open Matrix OrderDual

/-! ### 1. Affine Zariski reindexing and affine pavings -/

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry (affineZariskiTopology)

section AffinePaving

variable {K : Type*} [Field K]

variable (K) in
/-- Reindexing coordinates along `e : σ ≃ τ` induces an `affineZariskiTopology` homeomorphism. -/
def affineZariskiHomeomorphOfEquiv {σ τ : Type*} (e : σ ≃ τ) :
    @Homeomorph (σ → K) (τ → K) (affineZariskiTopology K σ) (affineZariskiTopology K τ) :=
  @Homeomorph.mk _ _ (affineZariskiTopology K σ) (affineZariskiTopology K τ)
    (Equiv.arrowCongr e (Equiv.refl K))
    (MvPolynomial.continuous_affineZariski_comp e.symm)
    (MvPolynomial.continuous_affineZariski_comp e)

@[simp]
theorem affineZariskiHomeomorphOfEquiv_apply {σ τ : Type*} (e : σ ≃ τ) (x : σ → K) (t : τ) :
    affineZariskiHomeomorphOfEquiv K e x t = x (e.symm t) := by rfl

@[simp]
theorem affineZariskiHomeomorphOfEquiv_toEquiv {σ τ : Type*} (e : σ ≃ τ) :
    @Homeomorph.toEquiv _ _ (affineZariskiTopology K σ) (affineZariskiTopology K τ)
      (affineZariskiHomeomorphOfEquiv K e) = Equiv.arrowCongr e (Equiv.refl K) := by rfl

variable (K) in
/-- A **topological Zariski affine paving** over $K$ of a space $X$ indexed by a finite linearly
ordered type $I$ is a finite pairwise disjoint cover $(C_i)_{i \in I}$ such that each $C_i$ is
homeomorphic (in the subspace topology) to `Fin d → K` with `affineZariskiTopology K (Fin d)` and
every initial union $\bigcup_{i \le r} C_i$ is closed. Requiring `Homeomorph` with
`affineZariskiTopology` defines a topological Zariski paving, which is weaker than an algebraic
variety isomorphism (especially in dimension $1$, where the affine Zariski topology is cofinite). -/
structure IsAffinePaving {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    (C : I → Set X) : Prop where
  /-- The linearly ordered index set of an affine paving is finite. -/
  finite_index : Finite I
  /-- The cells of an affine paving are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint C)
  /-- The cells of an affine paving cover the ambient space. -/
  iUnion_eq_univ : (⋃ i : I, C i) = Set.univ
  /-- Every cell of an affine paving over $K$ is Zariski-homeomorphic to $K^d$. -/
  exists_homeomorph : ∀ i : I, ∃ d : ℕ, Nonempty (@Homeomorph (C i) (Fin d → K)
    instTopologicalSpaceSubtype (affineZariskiTopology K (Fin d)))
  /-- Every initial union $\bigcup_{i \le r} C_i$ in an affine paving is closed. -/
  isClosed_biUnion_le : ∀ r : I, IsClosed (⋃ (i : I) (_ : i ≤ r), C i)

/-- Every strict initial union $\bigcup_{i < r} C_i$ in an affine paving is closed. -/
theorem IsAffinePaving.isClosed_biUnion_lt {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    {C : I → Set X} (h : IsAffinePaving K C) (r : I) :
    IsClosed (⋃ (i : I) (_ : i < r), C i) := by
  have : Finite I := h.finite_index
  rcases ({i : I | i < r} : Set I).eq_empty_or_nonempty with hemp | hne
  · have : (⋃ (i : I) (_ : i < r), C i) = ∅ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i hi; exact absurd hi ((by simpa [Set.ext_iff] using hemp : ∀ j, ¬ j < r) i)
    rw [this]; exact isClosed_empty
  · obtain ⟨m, hmS, hmax⟩ := (Set.toFinite {i : I | i < r}).exists_maximal hne
    have hle : ∀ i : I, i < r ↔ i ≤ m := fun i ↦
      ⟨fun hi ↦ le_of_not_gt fun hmi ↦ hmi.not_ge (hmax hi hmi.le),
        fun him ↦ lt_of_le_of_lt him hmS⟩
    simpa only [hle] using h.isClosed_biUnion_le m

/-- Every cell $C_r$ of an affine paving is locally closed. -/
theorem IsAffinePaving.isLocallyClosed {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    {C : I → Set X} (h : IsAffinePaving K C) (r : I) : IsLocallyClosed (C r) := by
  have heq : C r = (⋃ (i : I) (_ : i ≤ r), C i) ∩ (⋃ (i : I) (_ : i < r), C i)ᶜ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff, not_exists]
    refine ⟨fun hx ↦ ⟨⟨r, le_rfl, hx⟩, fun i hir hxi ↦
      Set.disjoint_left.mp (h.pairwise_disjoint hir.ne) hxi hx⟩, fun ⟨⟨i, hir, hxi⟩, hlt⟩ ↦ ?_⟩
    rcases lt_or_eq_of_le hir with hi | rfl; exacts [absurd hxi (hlt i hi), hxi]
  rw [heq]
  exact (h.isClosed_biUnion_le r).isLocallyClosed.inter
    (h.isClosed_biUnion_lt r).isOpen_compl.isLocallyClosed

private def subtypePreimageHomeomorphInter {X : Type*} [TopologicalSpace X] (Y S : Set X) :
    ↥(((↑) : Y → X) ⁻¹' S) ≃ₜ ↥(Y ∩ S) where
  toFun p := ⟨p.val.val, p.val.property, p.property⟩
  invFun q := ⟨⟨q.val, q.property.1⟩, q.property.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- **Subspace paving inheritance** onto any subset $Y \subseteq X$. -/
theorem IsAffinePaving.subtype {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    {C : I → Set X} (hC : IsAffinePaving K C) (Y : Set X)
    (hinter : ∀ i : {i : I // (Y ∩ C i).Nonempty}, ∃ d : ℕ,
      Nonempty (@Homeomorph ↥(Y ∩ C i.val) (Fin d → K)
        instTopologicalSpaceSubtype (affineZariskiTopology K (Fin d)))) :
    IsAffinePaving K (X := Y)
      (fun i : {i : I // (Y ∩ C i).Nonempty} ↦ ((↑) : Y → X) ⁻¹' C i.val) := by
  have : Finite I := hC.finite_index
  refine ⟨Subtype.finite,
    fun i j hij ↦ (hC.pairwise_disjoint (Subtype.coe_ne_coe.mpr hij)).preimage _,
    Set.eq_univ_of_forall fun y ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC.iUnion_eq_univ ▸ Set.mem_univ (y : X))
    exact Set.mem_iUnion.mpr ⟨⟨i, ⟨y.val, y.property, hi⟩⟩, hi⟩
  · obtain ⟨d, ⟨e⟩⟩ := hinter i
    let _ : TopologicalSpace (Fin d → K) := affineZariskiTopology K (Fin d)
    exact ⟨d, ⟨(subtypePreimageHomeomorphInter Y (C i.val)).trans e⟩⟩
  · have hpre :
        (⋃ (j : {i : I // (Y ∩ C i).Nonempty}) (_ : j ≤ r), ((↑) : Y → X) ⁻¹' C j.val) =
        ((↑) : Y → X) ⁻¹' (⋃ (i : I) (_ : i ≤ r.val), C i) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_preimage]
      exact ⟨fun ⟨j, hjr, hy⟩ ↦ ⟨j.val, hjr, hy⟩,
        fun ⟨i, hir, hy⟩ ↦ ⟨⟨i, ⟨y.val, y.property, hy⟩⟩, hir, hy⟩⟩
    rw [hpre]; exact (hC.isClosed_biUnion_le r.val).preimage continuous_subtypeVal

/-- For closed $Y \subseteq X$, every initial union $\bigcup_{j \le r} (Y \cap C_j)$ is closed. -/
theorem IsAffinePaving.isClosed_biUnion_inter_of_isClosed {X I : Type*} [TopologicalSpace X]
    [LinearOrder I] {C : I → Set X} (hC : IsAffinePaving K C) {Y : Set X} (hY : IsClosed Y)
    (r : {i : I // (Y ∩ C i).Nonempty}) :
    IsClosed (⋃ (j : {i : I // (Y ∩ C i).Nonempty}) (_ : j ≤ r), Y ∩ C j.val) := by
  have heq : (⋃ (j : {i : I // (Y ∩ C i).Nonempty}) (_ : j ≤ r), Y ∩ C j.val) =
      Y ∩ ⋃ (i : I) (_ : i ≤ r.val), C i := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨j, hjr, hxY, hxC⟩ ↦ ⟨hxY, j.val, hjr, hxC⟩,
      fun ⟨hxY, i, hir, hxC⟩ ↦ ⟨⟨i, ⟨x, hxY, hxC⟩⟩, hir, hxY, hxC⟩⟩
  rw [heq]; exact hY.inter (hC.isClosed_biUnion_le r.val)

/-- **Closed-subvariety affine paving inheritance** with ambient closed initial unions. -/
theorem IsAffinePaving.inter_of_isClosed {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    {C : I → Set X} (hC : IsAffinePaving K C) {Y : Set X} (hY : IsClosed Y)
    (hinter : ∀ i : {i : I // (Y ∩ C i).Nonempty}, ∃ d : ℕ,
      Nonempty (@Homeomorph ↥(Y ∩ C i.val) (Fin d → K)
        instTopologicalSpaceSubtype (affineZariskiTopology K (Fin d)))) :
    IsAffinePaving K (X := Y)
        (fun i : {i : I // (Y ∩ C i).Nonempty} ↦ ((↑) : Y → X) ⁻¹' C i.val) ∧
      ∀ r : {i : I // (Y ∩ C i).Nonempty},
        IsClosed (⋃ (j : {i : I // (Y ∩ C i).Nonempty}) (_ : j ≤ r), Y ∩ C j.val) :=
  ⟨hC.subtype Y hinter, hC.isClosed_biUnion_inter_of_isClosed hY⟩

end AffinePaving

end PaperLib.AlgebraicGeometry

/-! ### 2. Opposite-Borel patch coordinates and matrices over commutative rings -/

namespace PaperLib.Module.CompleteFlag

open _root_.Module _root_.Module.CompleteFlag

section PatchMatrices

/-- The **patch coordinate index set**
$\mathcal{P}_w \coloneqq \{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n : j < w^{-1}(i)\}$. -/
@[ext]
structure PatchIdx {n : ℕ} (w : Equiv.Perm (Fin n)) : Type where
  /-- The row index $i \in \mathrm{Fin}\,n$. -/
  row : Fin n
  /-- The column index $j \in \mathrm{Fin}\,n$. -/
  col : Fin n
  /-- The strict inequality $j < w^{-1}(i)$. -/
  col_lt : col < w.symm row
  deriving DecidableEq

instance {n : ℕ} (w : Equiv.Perm (Fin n)) : Fintype (PatchIdx w) :=
  Fintype.ofEquiv {q : Fin n × Fin n // q.1 < q.2}
    { toFun := fun q ↦ ⟨w q.val.2, q.val.1, by simpa using q.property⟩
      invFun := fun p ↦ ⟨(p.col, w.symm p.row), p.col_lt⟩
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }

/-- For every $w \in \mathfrak{S}_n$, `PatchIdx w` has cardinality $\binom{n}{2}$. -/
theorem card_patchIdx {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Fintype.card (PatchIdx w) = n.choose 2 := by
  let e : PatchIdx w ≃ {q : Fin n × Fin n // q.1 < q.2} :=
    { toFun := fun p ↦ ⟨(p.col, w.symm p.row), p.col_lt⟩
      invFun := fun q ↦ ⟨w q.val.2, q.val.1, by simpa using q.property⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  rw [Fintype.card_congr e, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

private lemma coe_gl_map (f : R →+* S) (g : GL (Fin n) R) :
    (GeneralLinearGroup.map f g : Matrix (Fin n) (Fin n) S) =
      (g : Matrix (Fin n) (Fin n) R).map f := by
  ext i j; exact GeneralLinearGroup.map_apply f i j g

private lemma map_mem_upperTriangularGroup (f : R →+* S) {g : GL (Fin n) R}
    (hg : g ∈ TauCeti.upperTriangularGroup (Fin n) R) :
    GeneralLinearGroup.map f g ∈ TauCeti.upperTriangularGroup (Fin n) S := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, coe_gl_map]
  exact (TauCeti.UpperTriangularGroup.mem_iff.mp hg).map f

private def patchLowerMatrix (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a j ↦
    if a = j then 1 else if hj : j < a then x ⟨w a, j, by simpa using hj⟩ else 0

private lemma blockUnitriangular_patchLowerMatrix (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    (patchLowerMatrix w x).BlockUnitriangular (toDual ∘ (id : Fin n → Fin n)) := by
  refine Matrix.blockUnitriangular_iff.mpr ⟨fun a j hja ↦ ?_, fun a j haj ↦ ?_⟩
  · have haj : a < j := toDual_lt_toDual.mp hja
    simp [patchLowerMatrix, haj.ne, not_lt.mpr haj.le]
  · obtain rfl : a = j := toDual.injective haj; simp [patchLowerMatrix]

/-- The lower-unitriangular matrix $L_w(x) \in U_n^-(R) \le \mathrm{GL}_n(R)$. -/
noncomputable def patchLowerGL (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) : GL (Fin n) R :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr
    (blockUnitriangular_patchLowerMatrix w x).isUnit_det).unit

private lemma coe_patchLowerGL (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    (patchLowerGL w x : Matrix (Fin n) (Fin n) R) = patchLowerMatrix w x := IsUnit.unit_spec _

/-- `patchLowerGL w x` is block lower unitriangular for the standard index order. -/
theorem blockUnitriangular_patchLowerGL (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    (patchLowerGL w x : Matrix (Fin n) (Fin n) R).BlockUnitriangular (toDual ∘ id) := by
  rw [coe_patchLowerGL]; exact blockUnitriangular_patchLowerMatrix w x

/-- Every `patchLowerGL w x` lies in `TauCeti.upperUnitriangularGroup (Fin n)ᵒᵈ R`. -/
theorem patchLowerGL_mem_lowerUnitriangular (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    patchLowerGL w x ∈ TauCeti.upperUnitriangularGroup (Fin n)ᵒᵈ R := by
  have h := blockUnitriangular_patchLowerGL w x
  exact TauCeti.UpperUnitriangularGroup.mem_iff.mpr
    ((Matrix.isUpperUnitriangular_def (m := (Fin n)ᵒᵈ) _).mpr
      ⟨h.blockTriangular, fun a ↦ (h.apply_of_eq rfl).trans (Matrix.one_apply_eq _)⟩)

@[simp]
theorem coe_patchLowerGL_apply_self (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) (a : Fin n) :
    (patchLowerGL w x : Matrix (Fin n) (Fin n) R) a a = 1 := by
  simp [coe_patchLowerGL, patchLowerMatrix]

@[simp]
theorem coe_patchLowerGL_apply_of_lt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {a j : Fin n} (haj : a < j) :
    (patchLowerGL w x : Matrix (Fin n) (Fin n) R) a j = 0 := by
  simp [coe_patchLowerGL, patchLowerMatrix, haj.ne, not_lt.mpr haj.le]

@[simp]
theorem coe_patchLowerGL_apply_of_gt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {a j : Fin n} (hja : j < a) :
    (patchLowerGL w x : Matrix (Fin n) (Fin n) R) a j = x ⟨w a, j, by simpa using hja⟩ := by
  simp [coe_patchLowerGL, patchLowerMatrix, hja.ne', hja]

/-- Every block lower-unitriangular matrix $L$ equals `patchLowerGL w x` with
$x_{i, j} = L_{w^{-1}(i), j}$. -/
theorem coe_patchLowerGL_of_blockUnitriangular (w : Equiv.Perm (Fin n))
    {L : Matrix (Fin n) (Fin n) R} (hL : L.BlockUnitriangular (toDual ∘ id)) :
    (patchLowerGL w (fun p ↦ L (w.symm p.row) p.col) : Matrix (Fin n) (Fin n) R) = L := by
  ext a j; rcases lt_trichotomy a j with haj | rfl | hja
  · rw [coe_patchLowerGL_apply_of_lt w _ haj, hL.blockTriangular (toDual_lt_toDual.mpr haj)]
  · rw [coe_patchLowerGL_apply_self, hL.apply_of_eq rfl, Matrix.one_apply_eq]
  · rw [coe_patchLowerGL_apply_of_gt w _ hja]; simp

/-- `patchLowerGL w` is injective over any commutative ring. -/
theorem patchLowerGL_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (patchLowerGL w : (PatchIdx w → R) → GL (Fin n) R) :=
  fun _ _ hxy ↦ funext fun p ↦ by
    simpa [coe_patchLowerGL_apply_of_gt w _ p.col_lt] using
      congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) (w.symm p.row) p.col) hxy

/-- Base change of `patchLowerGL` along a ring homomorphism. -/
@[simp]
theorem map_patchLowerGL (f : R →+* S) (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    GeneralLinearGroup.map f (patchLowerGL w x) = patchLowerGL w (f ∘ x) := by
  ext a j; rw [GeneralLinearGroup.map_apply]
  rcases lt_trichotomy a j with haj | rfl | hja <;> simp [*]

/-- The **patch matrix** $M_w(x) \coloneqq P_w L_w(x) \in \mathrm{GL}_n(R)$. -/
noncomputable def patchGL (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) : GL (Fin n) R :=
  TauCeti.permutationGL (k := R) w * patchLowerGL w x

theorem patchGL_def (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    patchGL w x = TauCeti.permutationGL (k := R) w * patchLowerGL w x := by rfl

private lemma coe_permutationGL_mul_apply (w : Equiv.Perm (Fin n)) (g : GL (Fin n) R)
    (i j : Fin n) :
    ((TauCeti.permutationGL (k := R) w * g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      (g : Matrix (Fin n) (Fin n) R) (w.symm i) j := by
  rw [Units.val_mul, TauCeti.permutationGL_coe, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, submatrix_apply]; rfl

@[simp]
theorem coe_patchGL_apply_eq (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) (j : Fin n) :
    (patchGL w x : Matrix (Fin n) (Fin n) R) (w j) j = 1 := by
  rw [patchGL_def, coe_permutationGL_mul_apply, w.symm_apply_apply, coe_patchLowerGL_apply_self]

@[simp]
theorem coe_patchGL_apply_of_gt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {i j : Fin n} (hj : w.symm i < j) :
    (patchGL w x : Matrix (Fin n) (Fin n) R) i j = 0 := by
  rw [patchGL_def, coe_permutationGL_mul_apply, coe_patchLowerGL_apply_of_lt w x hj]

@[simp]
theorem coe_patchGL_apply_of_lt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {i j : Fin n} (hj : j < w.symm i) :
    (patchGL w x : Matrix (Fin n) (Fin n) R) i j = x ⟨i, j, hj⟩ := by
  rw [patchGL_def, coe_permutationGL_mul_apply, coe_patchLowerGL_apply_of_gt w x hj]; simp

/-- `patchGL w` is injective over any commutative ring. -/
theorem patchGL_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (patchGL w : (PatchIdx w → R) → GL (Fin n) R) :=
  fun _ _ hxy ↦ patchLowerGL_injective w (mul_left_cancel hxy)

/-- Base change of `patchGL` along a ring homomorphism. -/
@[simp]
theorem map_patchGL (f : R →+* S) (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    GeneralLinearGroup.map f (patchGL w x) = patchGL w (f ∘ x) := by
  rw [patchGL_def, map_mul, TauCeti.map_permutationGL, map_patchLowerGL, patchGL_def]

private lemma coe_patchGL_X_map_eval (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    ((patchGL w (MvPolynomial.X : PatchIdx w → MvPolynomial (PatchIdx w) R) :
      GL (Fin n) (MvPolynomial (PatchIdx w) R)) : Matrix (Fin n) (Fin n) _).map
        (MvPolynomial.eval x) = (patchGL w x : Matrix (Fin n) (Fin n) R) := by
  rw [← coe_gl_map, map_patchGL, show ((MvPolynomial.eval x :
    MvPolynomial (PatchIdx w) R →+* R) ∘ MvPolynomial.X) = x by ext p; simp]

/-- Uniqueness of patch-Borel factorization $M_w(x) b = M_w(x') b'$ over any commutative ring. -/
theorem eq_and_eq_of_patchGL_mul_eq {w : Equiv.Perm (Fin n)} {x x' : PatchIdx w → R}
    {b b' : GL (Fin n) R} (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) R)
    (hb' : b' ∈ TauCeti.upperTriangularGroup (Fin n) R)
    (h : patchGL w x * b = patchGL w x' * b') : x = x' ∧ b = b' := by
  have hlow_eq : patchLowerGL w x * b = patchLowerGL w x' * b' :=
    mul_left_cancel (a := TauCeti.permutationGL (k := R) w)
      (by simpa only [patchGL_def, mul_assoc] using h)
  have hu_eq : (patchLowerGL w x')⁻¹ * patchLowerGL w x = b' * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hlow_eq, inv_mul_cancel_left]
  have hZ : (((patchLowerGL w x')⁻¹ * patchLowerGL w x : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R).BlockUnitriangular (toDual ∘ id) := by
    rw [Units.val_mul, Matrix.coe_units_inv]
    exact (blockUnitriangular_patchLowerGL w x').inv.mul (blockUnitriangular_patchLowerGL w x)
  have hZ_up : (((patchLowerGL w x')⁻¹ * patchLowerGL w x : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R).IsUpperTriangular := by
    rw [hu_eq]
    exact TauCeti.UpperTriangularGroup.mem_iff.mp ((TauCeti.upperTriangularGroup (Fin n) R).mul_mem
      hb' ((TauCeti.upperTriangularGroup (Fin n) R).inv_mem hb))
  have hZ_one : (((patchLowerGL w x')⁻¹ * patchLowerGL w x : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = 1 := by
    simpa only [Matrix.mul_one] using mul_eq_of_blockUnitriangular_toDual hZ blockTriangular_one
      blockTriangular_one (by simpa only [Matrix.mul_one] using hZ_up)
  obtain rfl : x' = x := patchLowerGL_injective w (inv_mul_eq_one.mp (Units.ext hZ_one))
  exact ⟨rfl, mul_left_cancel h⟩

end PatchMatrices

/-! ### 3. Universal algebraic patch transitions over `Localization.Away` -/

section UniversalTransition

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The universal leading-principal-minor product polynomial
$\Delta_{v, w} \in R[X_p : p \in \mathcal{P}_v]$ cutting out $D(\Delta_{v, w}) =
\mathcal{N}_v \cap \mathcal{N}_w$. -/
noncomputable def patchTransitionDelta (v w : Equiv.Perm (Fin n)) :
    MvPolynomial (PatchIdx v) R :=
  leadingBlockMinorProduct id
    (((TauCeti.permutationGL (k := MvPolynomial (PatchIdx v) R) w)⁻¹ *
      patchGL v (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R) :
        GL (Fin n) (MvPolynomial (PatchIdx v) R)) :
      Matrix (Fin n) (Fin n) (MvPolynomial (PatchIdx v) R))

theorem patchTransitionDelta_def (v w : Equiv.Perm (Fin n)) :
    patchTransitionDelta R v w = leadingBlockMinorProduct id
      (((TauCeti.permutationGL (k := MvPolynomial (PatchIdx v) R) w)⁻¹ *
        patchGL v (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R) :
          GL (Fin n) (MvPolynomial (PatchIdx v) R)) :
        Matrix (Fin n) (Fin n) (MvPolynomial (PatchIdx v) R)) := by rfl

variable {R}

/-- Evaluating `patchTransitionDelta R v w` computes the leading-minor product of
$P_w^{-1} M_v(y)$. -/
@[simp]
theorem aeval_patchTransitionDelta {S : Type*} [CommRing S] [Algebra R S]
    (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → S) :
    MvPolynomial.aeval y (patchTransitionDelta R v w) = leadingBlockMinorProduct id
      (((TauCeti.permutationGL (k := S) w)⁻¹ * patchGL v y : GL (Fin n) S) :
        Matrix (Fin n) (Fin n) S) := by
  rw [patchTransitionDelta_def]; change (MvPolynomial.aeval y).toRingHom _ = _
  rw [← leadingBlockMinorProduct_map, ← coe_gl_map, map_mul, map_inv, TauCeti.map_permutationGL,
    map_patchGL]
  have hx : ((MvPolynomial.aeval y).toRingHom ∘
      (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R)) = y := by ext p; simp
  rw [hx]

/-- `MvPolynomial.eval` specialization of `patchTransitionDelta`. -/
@[simp]
theorem eval_patchTransitionDelta (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → R) :
    MvPolynomial.eval y (patchTransitionDelta R v w) = leadingBlockMinorProduct id
      (((TauCeti.permutationGL (k := R) w)⁻¹ * patchGL v y : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) := by
  rw [← MvPolynomial.aeval_eq_eval]; exact aeval_patchTransitionDelta (R := R) (S := R) v w y

variable (R)

private abbrev PatchLoc (v w : Equiv.Perm (Fin n)) :=
  Localization.Away (patchTransitionDelta R v w)

private noncomputable def patchTransitionUniversalLDU (v w : Equiv.Perm (Fin n)) :
    BlockLDU (id : Fin n → Fin n)
      (((TauCeti.permutationGL (k := PatchLoc R v w) w)⁻¹ *
        GeneralLinearGroup.map (algebraMap (MvPolynomial (PatchIdx v) R) (PatchLoc R v w))
          (patchGL v (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R)) :
          GL (Fin n) (PatchLoc R v w)) : Matrix (Fin n) (Fin n) (PatchLoc R v w)) := by
  refine BlockLDU.ofIsUnitLeadingBlockMinors ?_
  rw [← isUnit_leadingBlockMinorProduct_iff, map_patchGL]
  let φ : MvPolynomial (PatchIdx v) R →ₐ[R] PatchLoc R v w :=
    IsScalarTower.toAlgHom R (MvPolynomial (PatchIdx v) R) (PatchLoc R v w)
  have hφ : (algebraMap (MvPolynomial (PatchIdx v) R) (PatchLoc R v w) ∘
      (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R)) =
      fun p ↦ φ (MvPolynomial.X p) := rfl
  rw [hφ, ← aeval_patchTransitionDelta (R := R) v w (fun p ↦ φ (MvPolynomial.X p)),
    show MvPolynomial.aeval (fun p ↦ φ (MvPolynomial.X p)) = φ by ext p; simp]
  exact IsLocalization.Away.algebraMap_isUnit (patchTransitionDelta R v w)

/-- The universal localized transition coordinates
$\tau_{v, w} : \mathcal{P}_w \to R[X_p : p \in \mathcal{P}_v][\Delta_{v, w}^{-1}]$. -/
noncomputable def patchTransitionCoord (v w : Equiv.Perm (Fin n)) :
    PatchIdx w → Localization.Away (patchTransitionDelta R v w) :=
  fun p ↦ (patchTransitionUniversalLDU R v w).lower (w.symm p.row) p.col

private lemma isUnit_patchTransitionMiddleMulUpper (v w : Equiv.Perm (Fin n)) :
    IsUnit ((patchTransitionUniversalLDU R v w).middle *
      (patchTransitionUniversalLDU R v w).upper) :=
  (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_mul]; exact (patchTransitionUniversalLDU R v w).isUnit_det_middle.mul
      (patchTransitionUniversalLDU R v w).upper_unitriangular.isUnit_det

/-- The universal upper-triangular Borel transition factor in
$\mathrm{GL}_n(R[X_p : p \in \mathcal{P}_v][\Delta_{v, w}^{-1}])$. -/
noncomputable def patchTransitionBorel (v w : Equiv.Perm (Fin n)) :
    GL (Fin n) (Localization.Away (patchTransitionDelta R v w)) :=
  (isUnit_patchTransitionMiddleMulUpper R v w).unit

private lemma coe_patchTransitionBorel (v w : Equiv.Perm (Fin n)) :
    (patchTransitionBorel R v w : Matrix (Fin n) (Fin n) (PatchLoc R v w)) =
      (patchTransitionUniversalLDU R v w).middle * (patchTransitionUniversalLDU R v w).upper :=
  IsUnit.unit_spec _

/-- `patchTransitionBorel R v w` lies in `TauCeti.upperTriangularGroup`. -/
theorem patchTransitionBorel_mem_upperTriangular (v w : Equiv.Perm (Fin n)) :
    patchTransitionBorel R v w ∈
      TauCeti.upperTriangularGroup (Fin n) (Localization.Away (patchTransitionDelta R v w)) := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, coe_patchTransitionBorel]
  exact (patchTransitionUniversalLDU R v w).middle_triangular.mul
    (patchTransitionUniversalLDU R v w).upper_unitriangular.blockTriangular

/-- **Universal patch transition matrix identity** over
`Localization.Away (patchTransitionDelta R v w)`. -/
theorem patchGL_patchTransitionCoord_mul_borel (v w : Equiv.Perm (Fin n)) :
    patchGL w (patchTransitionCoord R v w) * patchTransitionBorel R v w =
      GeneralLinearGroup.map
        (algebraMap (MvPolynomial (PatchIdx v) R)
          (Localization.Away (patchTransitionDelta R v w)))
        (patchGL v (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R)) := by
  have hprod : patchLowerGL w (patchTransitionCoord R v w) * patchTransitionBorel R v w =
      (TauCeti.permutationGL w)⁻¹ *
        GeneralLinearGroup.map (algebraMap (MvPolynomial (PatchIdx v) R) (PatchLoc R v w))
          (patchGL v (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R)) :=
    Units.ext <| by
      rw [Units.val_mul, show patchTransitionCoord R v w =
          fun p ↦ (patchTransitionUniversalLDU R v w).lower (w.symm p.row) p.col from rfl,
        coe_patchLowerGL_of_blockUnitriangular w
          (patchTransitionUniversalLDU R v w).lower_unitriangular,
        coe_patchTransitionBorel, ← Matrix.mul_assoc]
      exact (patchTransitionUniversalLDU R v w).mul_eq
  rw [patchGL_def, mul_assoc, hprod, mul_inv_cancel_left]

/-- **Polynomial numerator and minor-power denominator representation** for every coordinate of
`patchTransitionCoord R v w`. -/
theorem exists_polynomial_patchTransitionCoord (v w : Equiv.Perm (Fin n)) (p : PatchIdx w) :
    ∃ (m : ℕ) (P : MvPolynomial (PatchIdx v) R),
      patchTransitionCoord R v w p *
          algebraMap (MvPolynomial (PatchIdx v) R)
            (Localization.Away (patchTransitionDelta R v w)) (patchTransitionDelta R v w) ^ m =
        algebraMap (MvPolynomial (PatchIdx v) R)
          (Localization.Away (patchTransitionDelta R v w)) P :=
  IsLocalization.Away.surj (patchTransitionDelta R v w) (patchTransitionCoord R v w p)

private lemma isUnit_aeval_patchTransitionCoord_delta (v w : Equiv.Perm (Fin n)) :
    IsUnit (MvPolynomial.aeval (patchTransitionCoord R v w) (patchTransitionDelta R w v)) := by
  let A := PatchLoc R v w
  rw [aeval_patchTransitionDelta, isUnit_leadingBlockMinorProduct_iff]
  have hfac := patchGL_patchTransitionCoord_mul_borel R v w; rw [map_patchGL] at hfac
  let x : PatchIdx v → A := algebraMap (MvPolynomial (PatchIdx v) R) A ∘ MvPolynomial.X
  have hrew : (TauCeti.permutationGL (k := A) v)⁻¹ * patchGL w (patchTransitionCoord R v w) =
      patchLowerGL v x * (patchTransitionBorel R v w)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hfac, patchGL_def, inv_mul_cancel_left]
  have hmat : (((TauCeti.permutationGL (k := A) v)⁻¹ * patchGL w (patchTransitionCoord R v w) :
      GL (Fin n) A) : Matrix (Fin n) (Fin n) A) =
      (patchLowerGL v x : Matrix (Fin n) (Fin n) A) * (1 : Matrix (Fin n) (Fin n) A) *
        (((patchTransitionBorel R v w)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
    rw [hrew, Matrix.mul_one, Units.val_mul]
  have hBinv := (TauCeti.upperTriangularGroup (Fin n) A).inv_mem
    (patchTransitionBorel_mem_upperTriangular R v w)
  rw [hmat, forall_isUnit_det_toSquareBlockProp_le_mul_mul_iff
    (blockUnitriangular_patchLowerGL v x).blockTriangular
    (TauCeti.UpperTriangularGroup.mem_iff.mp hBinv)
    (blockUnitriangular_patchLowerGL v x).isUnit_det
    ((isUnit_iff_isUnit_det _).mp ((patchTransitionBorel R v w)⁻¹).isUnit)]
  exact fun i ↦ ((blockUnitriangular_one (b := (id : Fin n → Fin n))).toSquareBlockProp
    (fun j ↦ j ≤ i)).isUnit_det

private noncomputable def patchTransitionLiftAlgHom (v w : Equiv.Perm (Fin n)) :
    PatchLoc R w v →ₐ[R] PatchLoc R v w :=
  { IsLocalization.Away.lift (patchTransitionDelta R w v)
      (g := (MvPolynomial.aeval (patchTransitionCoord R v w)).toRingHom)
      (isUnit_aeval_patchTransitionCoord_delta R v w) with
    commutes' := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R (MvPolynomial (PatchIdx w) R) (PatchLoc R w v),
        RingHom.toFun_eq_coe, IsLocalization.Away.lift_eq]
      exact (MvPolynomial.aeval (patchTransitionCoord R v w)).commutes r }

private lemma patchTransitionLiftAlgHom_comp (v w : Equiv.Perm (Fin n)) :
    (patchTransitionLiftAlgHom R v w).comp (patchTransitionLiftAlgHom R w v) =
      AlgHom.id R (PatchLoc R v w) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (patchTransitionDelta R v w))
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (MvPolynomial (PatchIdx v) R) (PatchLoc R v w),
      AlgHom.commutes]
  · intro p
    let ψ := patchTransitionLiftAlgHom R v w
    let φ_vw := algebraMap (MvPolynomial (PatchIdx v) R) (PatchLoc R v w)
    let φ_wv := algebraMap (MvPolynomial (PatchIdx w) R) (PatchLoc R w v)
    have h1 : patchTransitionLiftAlgHom R w v (φ_vw (MvPolynomial.X p)) =
        patchTransitionCoord R w v p :=
      (IsLocalization.Away.lift_eq _ (isUnit_aeval_patchTransitionCoord_delta R w v) _).trans
        (MvPolynomial.aeval_X _ p)
    have h2 : ∀ q : PatchIdx w, ψ (φ_wv (MvPolynomial.X q)) = patchTransitionCoord R v w q :=
      fun q ↦ (IsLocalization.Away.lift_eq _
        (isUnit_aeval_patchTransitionCoord_delta R v w) _).trans (MvPolynomial.aeval_X _ q)
    have hmap_wv := congrArg (GeneralLinearGroup.map ψ.toRingHom)
      (patchGL_patchTransitionCoord_mul_borel R w v)
    rw [map_mul, map_patchGL, map_patchGL, map_patchGL,
      show (ψ.toRingHom ∘ φ_wv ∘ MvPolynomial.X) = patchTransitionCoord R v w from funext h2]
      at hmap_wv
    have hcomb : patchGL v (ψ.toRingHom ∘ patchTransitionCoord R w v) *
        (GeneralLinearGroup.map ψ.toRingHom (patchTransitionBorel R w v) *
          patchTransitionBorel R v w) = patchGL v (φ_vw ∘ MvPolynomial.X) * 1 := by
      rw [← mul_assoc, hmap_wv, patchGL_patchTransitionCoord_mul_borel, map_patchGL, mul_one]
    have hB1 := (TauCeti.upperTriangularGroup (Fin n) _).mul_mem
      (map_mem_upperTriangularGroup ψ.toRingHom (patchTransitionBorel_mem_upperTriangular R w v))
      (patchTransitionBorel_mem_upperTriangular R v w)
    change ψ (patchTransitionLiftAlgHom R w v (φ_vw (MvPolynomial.X p))) = φ_vw (MvPolynomial.X p)
    rw [h1]; exact congrFun (eq_and_eq_of_patchGL_mul_eq hB1 (one_mem _) hcomb).1 p

/-- **Universal overlap coordinate-ring isomorphism** on $\mathcal{N}_v \cap \mathcal{N}_w$. -/
noncomputable def patchTransitionAlgEquiv (v w : Equiv.Perm (Fin n)) :
    Localization.Away (patchTransitionDelta R w v) ≃ₐ[R]
      Localization.Away (patchTransitionDelta R v w) :=
  AlgEquiv.ofAlgHom (patchTransitionLiftAlgHom R v w) (patchTransitionLiftAlgHom R w v)
    (patchTransitionLiftAlgHom_comp R v w) (patchTransitionLiftAlgHom_comp R w v)

@[simp]
theorem patchTransitionAlgEquiv_algebraMap_X (v w : Equiv.Perm (Fin n)) (p : PatchIdx w) :
    patchTransitionAlgEquiv R v w
        (algebraMap (MvPolynomial (PatchIdx w) R)
          (Localization.Away (patchTransitionDelta R w v)) (MvPolynomial.X p)) =
      patchTransitionCoord R v w p :=
  (IsLocalization.Away.lift_eq (patchTransitionDelta R w v)
    (isUnit_aeval_patchTransitionCoord_delta R v w) (MvPolynomial.X p)).trans
    (MvPolynomial.aeval_X _ p)

@[simp]
theorem patchTransitionAlgEquiv_symm (v w : Equiv.Perm (Fin n)) :
    (patchTransitionAlgEquiv R v w).symm = patchTransitionAlgEquiv R w v := by rfl

end UniversalTransition

/-! ### 4. Opposite-Borel open charts, minor criterion, and Bruhat cell equations -/

section Charts

variable {K : Type*} [Field K] {n : ℕ}

variable (K) in
/-- The **opposite-Borel patch chart**
$\mathcal{N}_w(K) \coloneqq \{M_w(x) \cdot F^{\mathrm{std}}_\bullet : x \in K^{\mathcal{P}_w}\}
\subseteq \mathrm{Fl}_n(K^n)$. -/
noncomputable def oppBorelChart (w : Equiv.Perm (Fin n)) :
    Set (CompleteFlag K n (Fin n → K)) :=
  Set.range fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n

variable (K) in
theorem oppBorelChart_def (w : Equiv.Perm (Fin n)) :
    oppBorelChart K w = Set.range fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n := by
  rfl

@[grind =]
theorem mem_oppBorelChart_iff {w : Equiv.Perm (Fin n)} {F : CompleteFlag K n (Fin n → K)} :
    F ∈ oppBorelChart K w ↔ ∃ x : PatchIdx w → K, patchGL w x • stdCompleteFlag K n = F := by rfl

/-- The chart parametrization `x ↦ patchGL w x • stdCompleteFlag K n` is injective. -/
theorem patchGL_smul_stdCompleteFlag_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n) := by
  intro x y hxy; dsimp only at hxy
  have hstab : ((patchGL w x)⁻¹ * patchGL w y) • stdCompleteFlag K n = stdCompleteFlag K n := by
    rw [mul_smul, ← hxy, inv_smul_smul]
  have hb : (patchGL w x)⁻¹ * patchGL w y ∈ TauCeti.upperTriangularGroup (Fin n) K :=
    TauCeti.UpperTriangularGroup.mem_iff.mpr ((smul_stdCompleteFlag_eq_iff _).mp hstab)
  exact (eq_and_eq_of_patchGL_mul_eq hb (one_mem _) (by group :
    patchGL w x * ((patchGL w x)⁻¹ * patchGL w y) = patchGL w y * 1)).1

variable (K) in
/-- The bijection $K^{\mathcal{P}_w} \xrightarrow{\sim} \mathcal{N}_w(K)$ sending $x$ to
$M_w(x) \cdot F^{\mathrm{std}}_\bullet$. -/
noncomputable def patchChartEquiv (w : Equiv.Perm (Fin n)) : (PatchIdx w → K) ≃ oppBorelChart K w :=
  Equiv.ofInjective _ (patchGL_smul_stdCompleteFlag_injective w)

@[simp]
theorem coe_patchChartEquiv_apply (w : Equiv.Perm (Fin n)) (x : PatchIdx w → K) :
    (patchChartEquiv K w x : CompleteFlag K n (Fin n → K)) =
      patchGL w x • stdCompleteFlag K n := by rfl

@[simp]
theorem patchChartEquiv_symm_patchGL_smul (w : Equiv.Perm (Fin n)) (x : PatchIdx w → K)
    (hf : patchGL w x • stdCompleteFlag K n ∈ oppBorelChart K w) :
    (patchChartEquiv K w).symm ⟨patchGL w x • stdCompleteFlag K n, hf⟩ = x :=
  (patchChartEquiv K w).symm_apply_apply x

/-- **Leading-principal-minor product criterion** for membership in `oppBorelChart K w`. -/
theorem smul_stdCompleteFlag_mem_oppBorelChart_iff (w : Equiv.Perm (Fin n)) (g : GL (Fin n) K) :
    g • stdCompleteFlag K n ∈ oppBorelChart K w ↔
      leadingBlockMinorProduct id
        (((TauCeti.permutationGL (k := K) w)⁻¹ * g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, isUnit_leadingBlockMinorProduct_iff, exists_blockLDU_iff]
  constructor
  · rintro ⟨x, hx⟩; dsimp only at hx
    let b : GL (Fin n) K := (patchGL w x)⁻¹ * g
    have hb : (b : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
      (smul_stdCompleteFlag_eq_iff b).mp (by dsimp only [b]; rw [mul_smul, ← hx, inv_smul_smul])
    have hpg : (TauCeti.permutationGL (k := K) w)⁻¹ * g = patchLowerGL w x * b := by
      dsimp only [b]; rw [patchGL_def]; group
    have hmat : (((TauCeti.permutationGL (k := K) w)⁻¹ * g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) =
        (patchLowerGL w x : Matrix (Fin n) (Fin n) K) * (1 : Matrix (Fin n) (Fin n) K) *
          (b : Matrix (Fin n) (Fin n) K) := by rw [hpg, Matrix.mul_one, Units.val_mul]
    rw [← exists_blockLDU_iff, hmat,
      forall_isUnit_det_toSquareBlockProp_le_mul_mul_iff
        (blockUnitriangular_patchLowerGL w x).blockTriangular hb
        (blockUnitriangular_patchLowerGL w x).isUnit_det ((isUnit_iff_isUnit_det _).mp b.isUnit)]
    exact fun i ↦ ((blockUnitriangular_one (b := (id : Fin n → Fin n))).toSquareBlockProp
      (fun j ↦ j ≤ i)).isUnit_det
  · rintro ⟨L, D, U, hL, hD, _, hU, hDdet, hfac⟩
    let x : PatchIdx w → K := fun p ↦ L (w.symm p.row) p.col
    have hDU_unit : IsUnit (D * U) :=
      (isUnit_iff_isUnit_det _).mpr (by rw [det_mul]; exact hDdet.mul hU.isUnit_det)
    let b : GL (Fin n) K := hDU_unit.unit
    have hb_coe : (b : Matrix (Fin n) (Fin n) K) = D * U := IsUnit.unit_spec _
    have hpg : (TauCeti.permutationGL (k := K) w)⁻¹ * g = patchLowerGL w x * b :=
      Units.ext (by
        rw [hfac, Matrix.mul_assoc, ← coe_patchLowerGL_of_blockUnitriangular w hL, ← hb_coe,
          Units.val_mul])
    have hg_eq : g = patchGL w x * b := by
      rw [patchGL_def, mul_assoc, ← hpg, mul_inv_cancel_left]
    exact ⟨x, by
      dsimp only; rw [hg_eq, mul_smul, (smul_stdCompleteFlag_eq_iff b).mpr
        (by rw [hb_coe]; exact hD.mul hU.blockTriangular)]⟩

/-- Individual leading-principal-minor criterion for membership in `oppBorelChart K w`. -/
theorem smul_stdCompleteFlag_mem_oppBorelChart_iff_forall_det_ne_zero (w : Equiv.Perm (Fin n))
    (g : GL (Fin n) K) :
    g • stdCompleteFlag K n ∈ oppBorelChart K w ↔
      ∀ k : Fin n,
        ((((TauCeti.permutationGL (k := K) w)⁻¹ * g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).toBlock (fun j ↦ j ≤ k) (fun j ↦ j ≤ k)).det ≠ 0 := by
  rw [smul_stdCompleteFlag_mem_oppBorelChart_iff, ← isUnit_iff_ne_zero,
    isUnit_leadingBlockMinorProduct_iff]
  exact forall_congr' fun _ ↦ isUnit_iff_ne_zero

private def bruhatToPatchCoord {R : Type*} [Zero R] (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → R) : PatchIdx w → R := fun p ↦
  if h : (p.row, w p.col) ∈ Finset.univ.inversions ⇑w.symm then c ⟨(p.row, w p.col), h⟩ else 0

private def patchToBruhatCoord {R : Type*} (w : Equiv.Perm (Fin n))
    (x : PatchIdx w → R) : Finset.univ.inversions ⇑w.symm → R := fun q ↦
  x ⟨q.val.1, w.symm q.val.2, by simpa using (Finset.mem_inversions.mp q.property).2.2.2⟩

private lemma patchToBruhatCoord_bruhatToPatchCoord {R : Type*} [Zero R] (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → R) :
    patchToBruhatCoord w (bruhatToPatchCoord w c) = c := by
  funext q; simp [patchToBruhatCoord, bruhatToPatchCoord, q.property]

private lemma bruhatToPatchCoord_eq_zero_of_gt {R : Type*} [Zero R] (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → R) {p : PatchIdx w} (hp : w p.col < p.row) :
    bruhatToPatchCoord w c p = 0 := by
  simp [bruhatToPatchCoord, show (p.row, w p.col) ∉ Finset.univ.inversions ⇑w.symm from fun h ↦
    lt_asymm hp (Finset.mem_inversions.mp h).2.2.1]

private lemma bruhatToPatchCoord_patchToBruhatCoord {R : Type*} [Zero R] (w : Equiv.Perm (Fin n))
    {x : PatchIdx w → R} (hx : ∀ p : PatchIdx w, w p.col < p.row → x p = 0) :
    bruhatToPatchCoord w (patchToBruhatCoord w x) = x := by
  funext p; by_cases hlt : p.row < w p.col
  · have hmem : (p.row, w p.col) ∈ Finset.univ.inversions ⇑w.symm :=
      Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hlt, by simpa using p.col_lt⟩
    simp [bruhatToPatchCoord, patchToBruhatCoord, hmem]
  · have hgt : w p.col < p.row :=
      lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ p.col_lt.ne (by simp [heq.symm])
    simp [bruhatToPatchCoord, show (p.row, w p.col) ∉ Finset.univ.inversions ⇑w.symm from fun h ↦
      lt_asymm hgt (Finset.mem_inversions.mp h).2.2.1, hx p hgt]

private lemma patchGL_bruhatToPatchCoord {R : Type*} [CommRing R] (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → R) :
    patchGL w (bruhatToPatchCoord w c) =
      ((TauCeti.unitriangularInversionGroupEquivFun R w).symm c : GL (Fin n) R) *
        TauCeti.permutationGL (k := R) w := by
  ext i j; rw [TauCeti.coe_mul_permutationGL_apply]
  rcases lt_trichotomy j (w.symm i) with hj | rfl | hj
  · rw [coe_patchGL_apply_of_lt w _ hj]
    have hne : i ≠ w j := fun heq ↦ hj.ne (by simp [heq])
    by_cases hmem : (i, w j) ∈ Finset.univ.inversions ⇑w.symm <;>
      simp [bruhatToPatchCoord, hmem, hne]
  · have h1 := coe_patchGL_apply_eq w (bruhatToPatchCoord w c) (w.symm i)
    rw [w.apply_symm_apply] at h1
    rw [h1, w.apply_symm_apply, TauCeti.unitriangularInversionGroupEquivFun_symm_apply_self]
  · rw [coe_patchGL_apply_of_gt w _ hj]
    have hne : i ≠ w j := fun heq ↦ hj.ne' (by simp [heq])
    have hnot : (i, w j) ∉ Finset.univ.inversions ⇑w.symm := fun h ↦ by
      have hw := (Finset.mem_inversions.mp h).2.2.2; rw [w.symm_apply_apply] at hw
      exact lt_asymm hj hw
    rw [TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_notMem_inversions w c hne hnot]

/-- Every Bruhat cell $C_w$ is contained in the opposite-Borel open chart $\mathcal{N}_w(K)$. -/
theorem bruhatCell_subset_oppBorelChart (w : Equiv.Perm (Fin n)) :
    bruhatCell K w ⊆ oppBorelChart K w := fun F hF ↦
  ⟨bruhatToPatchCoord w (bruhatCellEquivFun K w ⟨F, hF⟩), by
    dsimp only; rw [patchGL_bruhatToPatchCoord, ← coe_bruhatCellEquivFun_symm_apply]
    exact congrArg Subtype.val ((bruhatCellEquivFun K w).symm_apply_apply ⟨F, hF⟩)⟩

/-- **Linear coordinate equations for the Bruhat cell $C_w$ inside $\mathcal{N}_w(K)$.** -/
theorem mem_bruhatCell_patchGL_iff (w : Equiv.Perm (Fin n)) (x : PatchIdx w → K) :
    patchGL w x • stdCompleteFlag K n ∈ bruhatCell K w ↔
      ∀ p : PatchIdx w, w p.col < p.row → x p = 0 := by
  refine ⟨fun hmem ↦ ?_, fun hx ↦ ?_⟩
  · let c := bruhatCellEquivFun K w ⟨patchGL w x • stdCompleteFlag K n, hmem⟩
    have hF : patchGL w (bruhatToPatchCoord w c) • stdCompleteFlag K n =
        patchGL w x • stdCompleteFlag K n := by
      rw [patchGL_bruhatToPatchCoord, ← coe_bruhatCellEquivFun_symm_apply]
      exact congrArg Subtype.val ((bruhatCellEquivFun K w).symm_apply_apply ⟨_, hmem⟩)
    rw [(patchGL_smul_stdCompleteFlag_injective w hF).symm]
    exact fun _ hp ↦ bruhatToPatchCoord_eq_zero_of_gt w c hp
  · rw [← bruhatToPatchCoord_patchToBruhatCoord w hx, patchGL_bruhatToPatchCoord,
      ← coe_bruhatCellEquivFun_symm_apply]
    exact ((bruhatCellEquivFun K w).symm (patchToBruhatCoord w x)).property

variable (K n) in
/-- The opposite-Borel open charts $\{\mathcal{N}_w(K)\}_{w \in \mathfrak{S}_n}$ cover
$\mathrm{Fl}_n(K^n)$. -/
theorem iUnion_oppBorelChart_eq_univ :
    (⋃ w : Equiv.Perm (Fin n), oppBorelChart K w) = Set.univ :=
  Set.eq_univ_of_univ_subset <|
    iUnion_bruhatCell_eq_univ K n ▸ Set.iUnion_mono bruhatCell_subset_oppBorelChart

end Charts

/-! ### 5. Flag Zariski topology, chart homeomorphisms, and Hessenberg closedness -/

section FlagZariski

variable {K : Type*} [Field K] {n : ℕ}

variable (K) in
/-- Auxiliary definition `zar`. -/
abbrev zar (σ : Type*) : TopologicalSpace (σ → K) :=
  _root_.AlgebraicGeometry.affineZariskiTopology K σ

variable (K n) in
/-- The **flag Zariski topology** on $\mathrm{Fl}_n(K^n)$, glued from `affineZariskiTopology` on
all opposite-Borel patch coordinate spaces $K^{\mathcal{P}_w}$. -/
@[instance_reducible]
def flagZariskiTopology : TopologicalSpace (CompleteFlag K n (Fin n → K)) where
  IsOpen U := ∀ w : Equiv.Perm (Fin n),
    @IsOpen (PatchIdx w → K) (_root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w))
      {x : PatchIdx w → K | patchGL w x • stdCompleteFlag K n ∈ U}
  isOpen_univ w := @isOpen_univ _ (zar K (PatchIdx w))
  isOpen_inter _ _ hU hV w := @IsOpen.inter _ (zar K (PatchIdx w)) _ _ (hU w) (hV w)
  isOpen_sUnion S hS w := by
    let _ : TopologicalSpace (PatchIdx w → K) := zar K (PatchIdx w)
    have hpre : {x : PatchIdx w → K | patchGL w x • stdCompleteFlag K n ∈ ⋃₀ S} =
        ⋃ U ∈ S, {x : PatchIdx w → K | patchGL w x • stdCompleteFlag K n ∈ U} := by ext x; simp
    rw [hpre]; exact isOpen_biUnion fun U hU ↦ hS U hU w

/-- Open-set characterization of `PaperLib.Module.CompleteFlag.flagZariskiTopology`. -/
@[grind =]
theorem isOpen_flagZariski_iff {U : Set (CompleteFlag K n (Fin n → K))} :
    @IsOpen (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n) U ↔
      ∀ w : Equiv.Perm (Fin n),
        @IsOpen (PatchIdx w → K) (_root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w))
          {x : PatchIdx w → K | patchGL w x • stdCompleteFlag K n ∈ U} := by rfl

/-- Closed-set characterization of `PaperLib.Module.CompleteFlag.flagZariskiTopology`. -/
@[grind =]
theorem isClosed_flagZariski_iff {Z : Set (CompleteFlag K n (Fin n → K))} :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n) Z ↔
      ∀ w : Equiv.Perm (Fin n),
        @IsClosed (PatchIdx w → K) (_root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w))
          {x : PatchIdx w → K | patchGL w x • stdCompleteFlag K n ∈ Z} := by
  let _ : TopologicalSpace (CompleteFlag K n (Fin n → K)) := flagZariskiTopology K n
  rw [← isOpen_compl_iff, isOpen_flagZariski_iff]
  exact forall_congr' fun w ↦
    @isOpen_compl_iff (PatchIdx w → K) {x : PatchIdx w → K | patchGL w x • stdCompleteFlag K n ∈ Z}
      (zar K (PatchIdx w))

/-- Every patch parametrization `x ↦ patchGL w x • stdCompleteFlag K n` is continuous. -/
theorem continuous_flagZariski_patchGL_smul (w : Equiv.Perm (Fin n)) :
    @Continuous (PatchIdx w → K) (CompleteFlag K n (Fin n → K))
      (_root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w)) (flagZariskiTopology K n)
      (fun x ↦ patchGL w x • stdCompleteFlag K n) := by
  let _ := zar K (PatchIdx w); let _ := flagZariskiTopology K n
  exact continuous_def.mpr fun _ hU ↦ hU w

private lemma isOpen_affineZariski_eval_ne_zero {σ : Type*} (f : MvPolynomial σ K) :
    @IsOpen (σ → K) (zar K σ) {y : σ → K | MvPolynomial.eval y f ≠ 0} := by
  rw [_root_.AlgebraicGeometry.isOpen_affineZariski_iff]
  exact ⟨Ideal.span {f}, by ext y; simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval]⟩

/-- Every opposite-Borel patch chart `oppBorelChart K w` is open in `flagZariskiTopology K n`. -/
theorem isOpen_flagZariski_oppBorelChart (w : Equiv.Perm (Fin n)) :
    @IsOpen (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n) (oppBorelChart K w) := by
  rw [isOpen_flagZariski_iff]; intro v
  convert isOpen_affineZariski_eval_ne_zero (patchTransitionDelta K v w) using 1
  ext y; simp only [Set.mem_ofPred_eq]
  rw [smul_stdCompleteFlag_mem_oppBorelChart_iff, eval_patchTransitionDelta]

private noncomputable def evalPatchTransitionAlgHom (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → K)
    (hy : MvPolynomial.eval y (patchTransitionDelta K v w) ≠ 0) :
    Localization.Away (patchTransitionDelta K v w) →ₐ[K] K :=
  { IsLocalization.Away.lift (patchTransitionDelta K v w)
      (g := MvPolynomial.eval y) (isUnit_iff_ne_zero.mpr hy) with
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (PatchIdx v) K)
        (Localization.Away (patchTransitionDelta K v w)), RingHom.toFun_eq_coe,
        IsLocalization.Away.lift_eq]; exact MvPolynomial.eval_C c }

private noncomputable def evalPatchTransitionCoord (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → K)
    (hy : MvPolynomial.eval y (patchTransitionDelta K v w) ≠ 0) : PatchIdx w → K :=
  fun p ↦ evalPatchTransitionAlgHom v w y hy (patchTransitionCoord K v w p)

private lemma evalPatchTransitionAlgHom_algebraMap (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → K)
    (hy : MvPolynomial.eval y (patchTransitionDelta K v w) ≠ 0)
    (P : MvPolynomial (PatchIdx v) K) :
    evalPatchTransitionAlgHom v w y hy
        (algebraMap (MvPolynomial (PatchIdx v) K)
          (Localization.Away (patchTransitionDelta K v w)) P) = MvPolynomial.eval y P :=
  IsLocalization.Away.lift_eq (patchTransitionDelta K v w) (isUnit_iff_ne_zero.mpr hy) P

private lemma patchGL_evalPatchTransitionCoord_smul (v w : Equiv.Perm (Fin n))
    (y : PatchIdx v → K) (hy : MvPolynomial.eval y (patchTransitionDelta K v w) ≠ 0) :
    patchGL w (evalPatchTransitionCoord v w y hy) • stdCompleteFlag K n =
      patchGL v y • stdCompleteFlag K n := by
  let ev := (evalPatchTransitionAlgHom v w y hy).toRingHom
  have hmap := congrArg (GeneralLinearGroup.map ev) (patchGL_patchTransitionCoord_mul_borel K v w)
  have hcomp : (ev ∘ algebraMap (MvPolynomial (PatchIdx v) K)
      (Localization.Away (patchTransitionDelta K v w)) ∘ MvPolynomial.X) = y :=
    funext fun p ↦ (evalPatchTransitionAlgHom_algebraMap v w y hy (MvPolynomial.X p)).trans
      (MvPolynomial.eval_X p)
  rw [map_mul, map_patchGL, map_patchGL, map_patchGL, hcomp] at hmap
  have hb := map_mem_upperTriangularGroup ev (patchTransitionBorel_mem_upperTriangular K v w)
  change patchGL w (ev ∘ patchTransitionCoord K v w) • stdCompleteFlag K n = _
  rw [← hmap, mul_smul, (smul_stdCompleteFlag_eq_iff _).mpr
    (TauCeti.UpperTriangularGroup.mem_iff.mp hb)]

private lemma isOpen_flagZariski_image_patchGL_smul (w : Equiv.Perm (Fin n))
    {U : Set (PatchIdx w → K)} (hU : @IsOpen (PatchIdx w → K) (zar K (PatchIdx w)) U) :
    @IsOpen (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n)
      ((fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n) '' U) := by
  obtain ⟨I, hI⟩ := _root_.AlgebraicGeometry.isOpen_affineZariski_iff.mp hU
  have hmemU : ∀ x : PatchIdx w → K, x ∈ U ↔ ∃ f ∈ I, MvPolynomial.eval x f ≠ 0 := fun x ↦ by
    rw [← not_not (a := x ∈ U), ← Set.mem_compl_iff, ← hI, MvPolynomial.mem_zeroLocus_iff]
    simp [MvPolynomial.aeval_eq_eval]
  rw [isOpen_flagZariski_iff]; intro v
  let _ : TopologicalSpace (PatchIdx v → K) := zar K (PatchIdx v)
  have hpoly : ∀ f : MvPolynomial (PatchIdx w) K, ∃ (m : ℕ) (P : MvPolynomial (PatchIdx v) K),
      ∀ (y : PatchIdx v → K) (hy : MvPolynomial.eval y (patchTransitionDelta K v w) ≠ 0),
        MvPolynomial.eval (evalPatchTransitionCoord v w y hy) f *
          MvPolynomial.eval y (patchTransitionDelta K v w) ^ m = MvPolynomial.eval y P := fun f ↦ by
    obtain ⟨m, P, hP⟩ := IsLocalization.Away.surj (patchTransitionDelta K v w)
      (MvPolynomial.aeval (patchTransitionCoord K v w) f)
    refine ⟨m, P, fun y hy ↦ ?_⟩
    let ev := evalPatchTransitionAlgHom v w y hy
    have hevF : ev (MvPolynomial.aeval (patchTransitionCoord K v w) f) =
        MvPolynomial.eval (evalPatchTransitionCoord v w y hy) f := by
      have hcomp := AlgHom.congr_fun
        (MvPolynomial.comp_aeval (R := K) (patchTransitionCoord K v w) ev) f
      rwa [MvPolynomial.aeval_eq_eval] at hcomp
    have happ := congrArg ev hP
    rwa [map_mul, map_pow, hevF, evalPatchTransitionAlgHom_algebraMap,
      evalPatchTransitionAlgHom_algebraMap] at happ
  choose m P hP using hpoly
  have hpre : {y : PatchIdx v → K | patchGL v y • stdCompleteFlag K n ∈
        (fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n) '' U} =
      ⋃ f ∈ (I : Set (MvPolynomial (PatchIdx w) K)),
        {y : PatchIdx v → K | MvPolynomial.eval y (patchTransitionDelta K v w * P f) ≠ 0} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hxU, hxy⟩
      have hmem : patchGL v y • stdCompleteFlag K n ∈ oppBorelChart K w := ⟨x, hxy⟩
      have hy : MvPolynomial.eval y (patchTransitionDelta K v w) ≠ 0 := by
        rwa [smul_stdCompleteFlag_mem_oppBorelChart_iff, ← eval_patchTransitionDelta] at hmem
      have hx_eq : evalPatchTransitionCoord v w y hy = x :=
        patchGL_smul_stdCompleteFlag_injective w
          ((patchGL_evalPatchTransitionCoord_smul v w y hy).trans hxy.symm)
      obtain ⟨f, hfI, hfx⟩ := (hmemU x).mp hxU
      refine ⟨f, hfI, ?_⟩
      rw [map_mul]; refine mul_ne_zero hy fun hPy ↦ ?_
      have hmul := hP f y hy; rw [hx_eq, hPy] at hmul
      exact mul_ne_zero hfx (pow_ne_zero (m f) hy) hmul
    · rintro ⟨f, hfI, hnez⟩
      rw [map_mul] at hnez
      have hy := left_ne_zero_of_mul hnez; have hPy := right_ne_zero_of_mul hnez
      refine ⟨evalPatchTransitionCoord v w y hy, (hmemU _).mpr ⟨f, hfI, fun hzero ↦ hPy ?_⟩,
        patchGL_evalPatchTransitionCoord_smul v w y hy⟩
      have hmul := hP f y hy; rw [hzero, zero_mul] at hmul; exact hmul.symm
  rw [hpre]; exact isOpen_biUnion fun f _ ↦ isOpen_affineZariski_eval_ne_zero _

variable (K) in
/-- **Opposite-Borel chart Zariski homeomorphism**
$K^{\mathcal{P}_w} \xrightarrow{\sim} \mathcal{N}_w(K)$. -/
noncomputable def patchChartZariskiHomeomorph (w : Equiv.Perm (Fin n)) :
    @Homeomorph (PatchIdx w → K) (oppBorelChart K w)
      (_root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w))
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n)) :=
  @Homeomorph.mk _ _ (zar K (PatchIdx w))
    (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n)) (patchChartEquiv K w)
    (by
      let _ := zar K (PatchIdx w); let _ := flagZariskiTopology K n
      exact (continuous_flagZariski_patchGL_smul w).subtype_mk fun x ↦ ⟨x, rfl⟩)
    (by
      let _ := zar K (PatchIdx w); let _ := flagZariskiTopology K n
      refine continuous_def.mpr fun U hU ↦ ?_
      have himg : (patchChartEquiv K w).symm ⁻¹' U =
          ((↑) : oppBorelChart K w → CompleteFlag K n (Fin n → K)) ⁻¹'
            ((fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n) '' U) := by
        ext q; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hq ↦ ⟨(patchChartEquiv K w).symm q, hq,
            congrArg Subtype.val ((patchChartEquiv K w).apply_symm_apply q)⟩,
          fun ⟨x, hxU, hxq⟩ ↦ by simpa [show q = patchChartEquiv K w x from Subtype.ext hxq.symm]⟩
      change IsOpen ((patchChartEquiv K w).symm ⁻¹' U)
      rw [himg]; exact (isOpen_flagZariski_image_patchGL_smul w hU).preimage continuous_subtypeVal)

@[simp]
theorem patchChartZariskiHomeomorph_toEquiv (w : Equiv.Perm (Fin n)) :
    @Homeomorph.toEquiv _ _ (_root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w))
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (patchChartZariskiHomeomorph K w) = patchChartEquiv K w := by rfl

@[simp]
theorem coe_patchChartZariskiHomeomorph_apply (w : Equiv.Perm (Fin n)) (x : PatchIdx w → K) :
    (patchChartZariskiHomeomorph K w x : CompleteFlag K n (Fin n → K)) =
      patchGL w x • stdCompleteFlag K n := by rfl

private lemma continuous_affineZariski_bruhatToPatchCoord (w : Equiv.Perm (Fin n)) :
    @Continuous (Finset.univ.inversions ⇑w.symm → K) (PatchIdx w → K)
      (zar K (Finset.univ.inversions ⇑w.symm)) (zar K (PatchIdx w)) (bruhatToPatchCoord w) := by
  let P : PatchIdx w → MvPolynomial (Finset.univ.inversions ⇑w.symm) K := fun p ↦
    if h : (p.row, w p.col) ∈ Finset.univ.inversions ⇑w.symm then
      MvPolynomial.X ⟨(p.row, w p.col), h⟩ else 0
  have heq : (bruhatToPatchCoord w : (Finset.univ.inversions ⇑w.symm → K) → (PatchIdx w → K)) =
      fun c p ↦ MvPolynomial.eval c (P p) := by
    ext c p; dsimp only [bruhatToPatchCoord, P]; split_ifs <;> simp
  rw [heq]; exact MvPolynomial.continuous_affineZariski_eval P

private lemma continuous_affineZariski_patchToBruhatCoord (w : Equiv.Perm (Fin n)) :
    @Continuous (PatchIdx w → K) (Finset.univ.inversions ⇑w.symm → K)
      (zar K (PatchIdx w)) (zar K (Finset.univ.inversions ⇑w.symm)) (patchToBruhatCoord w) :=
  MvPolynomial.continuous_affineZariski_comp fun q : Finset.univ.inversions ⇑w.symm ↦
    (⟨q.val.1, w.symm q.val.2,
      by simpa using (Finset.mem_inversions.mp q.property).2.2.2⟩ : PatchIdx w)

variable (K) in
/-- **Bruhat cell Zariski homeomorphism** $C_w \xrightarrow{\sim} K^{\mathrm{Inv}(w^{-1})}$. -/
noncomputable def bruhatCellZariskiHomeomorph (w : Equiv.Perm (Fin n)) :
    @Homeomorph (bruhatCell K w) (Finset.univ.inversions ⇑w.symm → K)
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (_root_.AlgebraicGeometry.affineZariskiTopology K (Finset.univ.inversions ⇑w.symm)) :=
  @Homeomorph.mk _ _ (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
    (zar K (Finset.univ.inversions ⇑w.symm)) (bruhatCellEquivFun K w)
    (by
      let _ := flagZariskiTopology K n; let _ := zar K (PatchIdx w)
      let _ := zar K (Finset.univ.inversions ⇑w.symm)
      let incl : bruhatCell K w → oppBorelChart K w :=
        fun F ↦ ⟨F.val, bruhatCell_subset_oppBorelChart w F.property⟩
      have hto_eq : (bruhatCellEquivFun K w :
          bruhatCell K w → (Finset.univ.inversions ⇑w.symm → K)) =
          patchToBruhatCoord w ∘ (patchChartZariskiHomeomorph K w).symm ∘ incl := by
        funext F; let c := bruhatCellEquivFun K w F
        have hF : (F : CompleteFlag K n (Fin n → K)) =
            patchGL w (bruhatToPatchCoord w c) • stdCompleteFlag K n := by
          rw [patchGL_bruhatToPatchCoord, ← coe_bruhatCellEquivFun_symm_apply]
          exact (congrArg Subtype.val ((bruhatCellEquivFun K w).symm_apply_apply F)).symm
        simp only [Function.comp_apply, show incl F =
            patchChartZariskiHomeomorph K w (bruhatToPatchCoord w c) from Subtype.ext hF,
          Homeomorph.symm_apply_apply, patchToBruhatCoord_bruhatToPatchCoord, c]
      change Continuous (bruhatCellEquivFun K w); rw [hto_eq]
      exact (continuous_affineZariski_patchToBruhatCoord w).comp
        ((patchChartZariskiHomeomorph K w).continuous_symm.comp
          (continuous_subtypeVal.subtype_mk _)))
    (by
      let _ := flagZariskiTopology K n; let _ := zar K (PatchIdx w)
      let _ := zar K (Finset.univ.inversions ⇑w.symm)
      have hinv_eq : ((bruhatCellEquivFun K w).symm :
          (Finset.univ.inversions ⇑w.symm → K) → bruhatCell K w) =
          fun c ↦ ⟨(patchChartZariskiHomeomorph K w (bruhatToPatchCoord w c)).val,
            (mem_bruhatCell_patchGL_iff w _).mpr fun _ hp ↦
              bruhatToPatchCoord_eq_zero_of_gt w c hp⟩ := by
        funext c; apply Subtype.ext
        rw [coe_bruhatCellEquivFun_symm_apply, ← patchGL_bruhatToPatchCoord]; rfl
      change Continuous (bruhatCellEquivFun K w).symm; rw [hinv_eq]
      exact (continuous_subtypeVal.comp
        ((patchChartZariskiHomeomorph K w).continuous.comp
          (continuous_affineZariski_bruhatToPatchCoord w))).subtype_mk _)

@[simp]
theorem bruhatCellZariskiHomeomorph_toEquiv (w : Equiv.Perm (Fin n)) :
    @Homeomorph.toEquiv _ _ (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (_root_.AlgebraicGeometry.affineZariskiTopology K (Finset.univ.inversions ⇑w.symm))
      (bruhatCellZariskiHomeomorph K w) = bruhatCellEquivFun K w := by rfl

@[simp]
theorem bruhatCellZariskiHomeomorph_apply (w : Equiv.Perm (Fin n)) (F : bruhatCell K w) :
    bruhatCellZariskiHomeomorph K w F = bruhatCellEquivFun K w F := by rfl

variable (K) in
/-- Every Bruhat cell $C_w \subseteq \mathrm{Fl}_n(K^n)$ is Zariski-homeomorphic to
`Fin ((TauCeti.permCoxeterSystem n).length w) → K`. -/
@[expose] noncomputable def bruhatCellZariskiHomeomorphFin (w : Equiv.Perm (Fin n)) :
    @Homeomorph (bruhatCell K w) (Fin ((TauCeti.permCoxeterSystem n).length w) → K)
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (_root_.AlgebraicGeometry.affineZariskiTopology K
        (Fin ((TauCeti.permCoxeterSystem n).length w))) := by
  let _ := flagZariskiTopology K n; let _ := zar K (Finset.univ.inversions ⇑w.symm)
  let _ := zar K (Fin ((TauCeti.permCoxeterSystem n).length w))
  have hcard : Fintype.card (Finset.univ.inversions ⇑w.symm) =
      (TauCeti.permCoxeterSystem n).length w := by
    rw [Fintype.card_coe, ← (TauCeti.permCoxeterSystem n).length_inv,
      TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ,
      Equiv.Perm.coe_inv]
  exact (bruhatCellZariskiHomeomorph K w).trans
    (PaperLib.AlgebraicGeometry.affineZariskiHomeomorphOfEquiv K
      ((Fintype.equivFin (Finset.univ.inversions ⇑w.symm)).trans (finCongr hcard)))

/-- **Zariski closedness of Hessenberg varieties.** -/
theorem isClosed_flagZariski_hessenbergVariety {h : Fin n → Fin n} (hh : Monotone h)
    (A : Matrix (Fin n) (Fin n) K) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n)
      (PaperLib.Module.hessenbergVariety h A.mulVecLin) := by
  rw [isClosed_flagZariski_iff]; intro w
  let P := MvPolynomial (PatchIdx w) K; let G : GL (Fin n) P := patchGL w MvPolynomial.X
  let Hpoly : Matrix (Fin n) (Fin n) P :=
    ((G⁻¹ : GL (Fin n) P) : Matrix (Fin n) (Fin n) P) * A.map MvPolynomial.C *
      (G : Matrix (Fin n) (Fin n) P)
  have heval : ∀ (x : PatchIdx w → K) (j i : Fin n),
      MvPolynomial.eval x (Hpoly j i) =
        ((((patchGL w x)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
          (patchGL w x : Matrix (Fin n) (Fin n) K)) j i := fun x j i ↦ by
    have hGinv : (((G⁻¹ : GL (Fin n) P) : Matrix (Fin n) (Fin n) P).map (MvPolynomial.eval x)) =
        (((patchGL w x)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      rw [← coe_gl_map, map_inv, map_patchGL,
        show ((MvPolynomial.eval x : P →+* K) ∘ MvPolynomial.X) = x by ext p; simp]
    have hmul : Hpoly.map (MvPolynomial.eval x) =
        (((patchGL w x)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
          (patchGL w x : Matrix (Fin n) (Fin n) K) := by
      dsimp only [Hpoly]
      rw [Matrix.map_mul, Matrix.map_mul, hGinv, show (A.map MvPolynomial.C).map
        (MvPolynomial.eval x) = A by ext r s; simp, coe_patchGL_X_map_eval]
    simpa only [Matrix.map_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M j i) hmul
  refine _root_.AlgebraicGeometry.isClosed_affineZariski_iff.mpr
    ⟨Ideal.span {p | ∃ i j : Fin n, h i < j ∧ p = Hpoly j i}, ?_⟩
  ext x; rw [MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval]
  rw [PaperLib.Module.smul_stdCompleteFlag_mem_hessenbergVariety_iff hh,
    Matrix.isHessenbergMatrix_def]
  exact ⟨fun hall i j hij ↦ by rw [← heval x j i]; exact hall (Hpoly j i) ⟨i, j, hij, rfl⟩,
    fun hhess p ⟨i, j, hij, hp⟩ ↦ by rw [hp, heval x j i]; exact hhess i j hij⟩

end FlagZariski

/-! ### 6. Bruhat closure identity, Schubert Zariski closedness, and Bruhat affine pavings -/

section BruhatClosureAndPaving

variable {K : Type*} [Field K] {n : ℕ}

/-- Acting on `stdCompleteFlag K n` by `TauCeti.permutationGL u` gives
`coordFlag K (Fin.revPerm * u)`. -/
theorem permutationGL_smul_stdCompleteFlag (u : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := K) u • stdCompleteFlag K n =
      coordFlag K ((Fin.revPerm : Equiv.Perm (Fin n)) * u) := by
  ext i v; rw [smul_subspace, Submodule.mem_map, mem_coordFlag_subspace_iff]
  have hinv_apply : ∀ (x : Fin n → K) (k : Fin n),
      (((TauCeti.permutationGL (k := K) u)⁻¹ : GL (Fin n) K) *ᵥ x) k = x (u k) := fun x k ↦ by
    rw [← map_inv, TauCeti.permutationGL_coe, inv_inv, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mulVec]; rfl
  have hrev : ∀ k : Fin n, Fin.rev (((Fin.revPerm : Equiv.Perm (Fin n)) * u) k) = u k :=
    fun k ↦ by simp
  refine ⟨?_, fun hv ↦ ⟨((TauCeti.permutationGL (k := K) u)⁻¹ : GL (Fin n) K) *ᵥ v,
    mem_stdCompleteFlag_subspace_iff.mpr fun k hk ↦ by
      rw [hinv_apply, ← hrev k]; exact hv k (Fin.le_def.mp hk), ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ k hki; rw [hrev k]
    have h1 := hinv_apply ((TauCeti.permutationGL (k := K) u : Matrix (Fin n) (Fin n) K) *ᵥ y) k
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec] at h1
    exact h1.symm.trans (mem_stdCompleteFlag_subspace_iff.mp hy k (Fin.le_def.mpr hki))
  · change (TauCeti.permutationGL (k := K) u : Matrix (Fin n) (Fin n) K) *ᵥ _ = v
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- Every `stdSchubertVariety K v` is invariant under `TauCeti.upperTriangularGroup (Fin n) K`. -/
theorem upperTriangular_smul_mem_stdSchubertVariety_iff
    {b : GL (Fin n) K} (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) (v : Equiv.Perm (Fin n)) :
    b • F ∈ stdSchubertVariety K v ↔ F ∈ stdSchubertVariety K v := by
  have hb_fix := (smul_stdCompleteFlag_eq_iff b).mpr (TauCeti.UpperTriangularGroup.mem_iff.mp hb)
  rw [mem_stdSchubertVariety_iff, mem_stdSchubertVariety_iff]; conv_lhs => rw [← hb_fix]
  exact mapEquiv_mem_schubertVariety_iff (GeneralLinearGroup.toLin b).toLinearEquiv
    (stdCompleteFlag K n) F v

/-- **Bruhat cell membership in standard Schubert varieties**: for $F_\bullet \in C_u$,
$F_\bullet \in X_{w_0 w}(F^{\mathrm{std}}_\bullet)$ iff $u \le w$ in strong Bruhat order. -/
theorem bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff {u w : Equiv.Perm (Fin n)}
    {F : CompleteFlag K n (Fin n → K)} (hF : F ∈ bruhatCell K u) :
    F ∈ stdSchubertVariety K ((Fin.revPerm : Equiv.Perm (Fin n)) * w) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE u w := by
  rw [mem_bruhatCell_iff, TauCeti.mem_bruhatCell_iff] at hF; obtain ⟨j, hj, hq⟩ := hF
  have hF_eq : F = (j * TauCeti.permutationGL (k := K) u) • stdCompleteFlag K n := by
    simpa using congrArg equivQuotientUpperTriangular hq.symm
  have hjB := TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
    (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup u hj)
  rw [hF_eq, mul_smul, permutationGL_smul_stdCompleteFlag,
    upperTriangular_smul_mem_stdSchubertVariety_iff hjB, coordFlag_mem_stdSchubertVariety_iff,
    (Equiv.Perm.isLongest_revPerm n).bruhatLE_mul_left_iff]

variable (K) in
/-- **Bruhat decomposition of Schubert varieties**:
$X_{w_0 w}(F^{\mathrm{std}}_\bullet) = \bigsqcup_{u \le w} C_u$. -/
theorem stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell (w : Equiv.Perm (Fin n)) :
    stdSchubertVariety K ((Fin.revPerm : Equiv.Perm (Fin n)) * w) =
      ⋃ (u : Equiv.Perm (Fin n)) (_ : (TauCeti.permCoxeterSystem n).BruhatLE u w),
        bruhatCell K u := by
  ext F; obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (iUnion_bruhatCell_eq_univ K n ▸ Set.mem_univ F)
  simp only [Set.mem_iUnion]
  refine ⟨fun hF ↦ ⟨u, (bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hu).mp hF, hu⟩, ?_⟩
  rintro ⟨u', hu'w, hu'⟩
  obtain rfl : u' = u := by
    by_contra hne; exact Set.disjoint_left.mp (disjoint_bruhatCell_iff.mpr hne) hu' hu
  exact (bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hu).mpr hu'w

variable (K) in
/-- Dual Bruhat decomposition $X_v(F^{\mathrm{std}}_\bullet) = \bigsqcup_{u \le w_0 v} C_u$. -/
theorem stdSchubertVariety_eq_biUnion_bruhatCell (v : Equiv.Perm (Fin n)) :
    stdSchubertVariety K v =
      ⋃ (u : Equiv.Perm (Fin n))
        (_ : (TauCeti.permCoxeterSystem n).BruhatLE u ((Fin.revPerm : Equiv.Perm (Fin n)) * v)),
        bruhatCell K u := by
  conv_lhs => rw [← (Equiv.Perm.isLongest_revPerm n).mul_mul_cancel_left v]
  exact stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell K _

private lemma rank_submatrix_add_finrank_inf_stdCompleteFlag
    (g : GL (Fin n) K) (i m : Fin (n + 1)) :
    (((g : Matrix (Fin n) (Fin n) K).submatrix
      (Subtype.val : {a : Fin n // m ≤ a.castSucc} → Fin n)
      (Subtype.val : {c : Fin n // c.castSucc < i} → Fin n)).rank) +
      Module.finrank K ↥((g • stdCompleteFlag K n).subspace i ⊓
        (stdCompleteFlag K n).subspace m) = i.val := by
  let G : Matrix (Fin n) (Fin n) K := g
  let Rm := {a : Fin n // m ≤ a.castSucc}; let Ci := {c : Fin n // c.castSucc < i}
  let Wi := (g • stdCompleteFlag K n).subspace i
  let ψ : Wi →ₗ[K] (Rm → K) := (LinearMap.funLeft K K Subtype.val).comp Wi.subtype
  have hker_eq : Module.finrank K (LinearMap.ker ψ) =
      Module.finrank K ↥(Wi ⊓ (stdCompleteFlag K n).subspace m) :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.val.val, x.val.property,
          mem_stdCompleteFlag_subspace_iff.mpr fun j hj ↦ congrFun x.property ⟨j, hj⟩⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, funext fun a ↦
          mem_stdCompleteFlag_subspace_iff.mp y.property.2 a.val a.property⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange_eq : LinearMap.range ψ = LinearMap.range
      (G.submatrix (Subtype.val : Rm → Fin n) (Subtype.val : Ci → Fin n)).mulVecLin := by
    ext w; simp only [LinearMap.mem_range, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨fun c ↦ v c.val, funext fun a ↦
        Fintype.sum_of_injective (Subtype.val : Ci → Fin n) Subtype.val_injective
          (fun c : Ci ↦ G a.val c.val * v c.val) (fun c : Fin n ↦ G a.val c * v c)
          (fun c hc ↦ by
            rw [mem_stdCompleteFlag_subspace_iff.mp hv c (not_lt.mp fun hlt ↦ hc ⟨⟨c, hlt⟩, rfl⟩),
              mul_zero]) (fun _ ↦ rfl)⟩
    · rintro ⟨u, rfl⟩
      let v : Fin n → K := fun c ↦ if h : c.castSucc < i then u ⟨c, h⟩ else 0
      refine ⟨G *ᵥ v, ⟨v, mem_stdCompleteFlag_subspace_iff.mpr fun c hc ↦
        by simp [v, not_lt.mpr hc], rfl⟩, funext fun a ↦ ?_⟩
      exact (Fintype.sum_of_injective (Subtype.val : Ci → Fin n) Subtype.val_injective
        (fun c : Ci ↦ G a.val c.val * u c) (fun c : Fin n ↦ G a.val c * v c)
        (fun c hc ↦ by simp [v, show ¬ c.castSucc < i from fun hlt ↦ hc ⟨⟨c, hlt⟩, rfl⟩])
        (fun c ↦ by simp [v, c.property])).symm
  have hnull := LinearMap.finrank_range_add_finrank_ker ψ
  rwa [hrange_eq, Matrix.finrank_range_mulVecLin, hker_eq,
    (g • stdCompleteFlag K n).finrank_subspace i] at hnull

private lemma isClosed_flagZariski_finrank_inf_ge (i m : Fin (n + 1)) (r : ℕ) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n)
      {F | r ≤ Module.finrank K ↥(F.subspace i ⊓ (stdCompleteFlag K n).subspace m)} := by
  rw [isClosed_flagZariski_iff]; intro w
  let _ := _root_.AlgebraicGeometry.affineZariskiTopology K (PatchIdx w)
  by_cases hr : r ≤ i.val
  · let Rm := {a : Fin n // m ≤ a.castSucc}; let Ci := {c : Fin n // c.castSucc < i}
    let P := MvPolynomial (PatchIdx w) K
    let Gpoly : Matrix (Fin n) (Fin n) P := (patchGL w MvPolynomial.X : GL (Fin n) P)
    let p := i.val - r
    refine _root_.AlgebraicGeometry.isClosed_affineZariski_iff.mpr
      ⟨Ideal.span {q : P | ∃ (rEmb : Fin (p + 1) ↪ Rm) (cEmb : Fin (p + 1) ↪ Ci),
        q = (Gpoly.submatrix (Subtype.val ∘ rEmb) (Subtype.val ∘ cEmb)).det}, ?_⟩
    ext x; rw [MvPolynomial.zeroLocus_span]
    simp only [Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval]
    have hdim := rank_submatrix_add_finrank_inf_stdCompleteFlag (patchGL w x) i m
    have hrank_iff :
        r ≤ Module.finrank K ↥((patchGL w x • stdCompleteFlag K n).subspace i ⊓
            (stdCompleteFlag K n).subspace m) ↔
          ((patchGL w x : Matrix (Fin n) (Fin n) K).submatrix
            (Subtype.val : Rm → Fin n) (Subtype.val : Ci → Fin n)).rank ≤ p := by omega
    rw [hrank_iff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    have hGmap := coe_patchGL_X_map_eval w x
    exact ⟨fun hall rEmb cEmb ↦ by
        rw [submatrix_submatrix, ← hGmap, ← RingHom.map_det_submatrix]
        exact hall _ ⟨rEmb, cEmb, rfl⟩,
      fun hminors q ⟨rEmb, cEmb, hq⟩ ↦ by
        rw [hq, RingHom.map_det_submatrix, hGmap, ← submatrix_submatrix]
        exact hminors rEmb cEmb⟩
  · convert isClosed_empty using 1
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := rank_submatrix_add_finrank_inf_stdCompleteFlag (patchGL w x) i m; omega

/-- **Zariski closedness of standard Schubert varieties.** -/
theorem isClosed_flagZariski_stdSchubertVariety (v : Equiv.Perm (Fin n)) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n)
      (stdSchubertVariety K v) := by
  let _ := flagZariskiTopology K n
  have hInter : stdSchubertVariety K v =
      ⋂ (i : Fin (n + 1)) (j : Fin n),
        {F | (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ v k).card ≤
          Module.finrank K ↥(F.subspace i ⊓ (stdCompleteFlag K n).subspace j.rev.succ)} := by
    ext F; simp [mem_stdSchubertVariety_iff, mem_schubertVariety_iff]
  rw [hInter]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_flagZariski_finrank_inf_ge i j.rev.succ _

/-- **Zariski closedness of strong-Bruhat lower-set cell unions.** -/
theorem isClosed_flagZariski_biUnion_bruhatCell_of_isLowerSet {L : Set (Equiv.Perm (Fin n))}
    (hL : ∀ ⦃u w : Equiv.Perm (Fin n)⦄,
      (TauCeti.permCoxeterSystem n).BruhatLE u w → w ∈ L → u ∈ L) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n)
      (⋃ u ∈ L, bruhatCell K u) := by
  let _ := flagZariskiTopology K n
  have heq : (⋃ u ∈ L, bruhatCell K u) =
      ⋃ w ∈ L, stdSchubertVariety K ((Fin.revPerm : Equiv.Perm (Fin n)) * w) := by
    ext F; simp only [Set.mem_iUnion, stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell]
    exact ⟨fun ⟨u, huL, hF⟩ ↦ ⟨u, huL, u, (TauCeti.permCoxeterSystem n).bruhatLE_refl u, hF⟩,
      fun ⟨w, hwL, u, huw, hF⟩ ↦ ⟨u, hL huw hwL, hF⟩⟩
  rw [heq]
  exact (Set.toFinite L).isClosed_biUnion fun w _ ↦
    isClosed_flagZariski_stdSchubertVariety ((Fin.revPerm : Equiv.Perm (Fin n)) * w)

variable (K) in
/-- **Bruhat affine paving of $\mathrm{Fl}_n(K^n)$** along any bijection
`e : I ≃ Equiv.Perm (Fin n)` from a linearly ordered type `I` extending strong Bruhat order. -/
theorem isAffinePaving_bruhatCell_of_equiv {I : Type*} [LinearOrder I]
    (e : I ≃ Equiv.Perm (Fin n))
    (he : ∀ ⦃i j : I⦄, (TauCeti.permCoxeterSystem n).BruhatLE (e i) (e j) → i ≤ j) :
    @PaperLib.AlgebraicGeometry.IsAffinePaving K _ (CompleteFlag K n (Fin n → K)) I
      (flagZariskiTopology K n) _ (fun i ↦ bruhatCell K (e i)) := by
  let _ := flagZariskiTopology K n
  refine ⟨Finite.of_equiv (Equiv.Perm (Fin n)) e.symm,
    fun i j hij ↦ disjoint_bruhatCell_iff.mpr (e.injective.ne hij), ?_,
    fun i ↦ ⟨(TauCeti.permCoxeterSystem n).length (e i),
      ⟨bruhatCellZariskiHomeomorphFin K (e i)⟩⟩, fun r ↦ ?_⟩
  · ext F; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (iUnion_bruhatCell_eq_univ K n ▸ Set.mem_univ F)
    exact ⟨e.symm w, by simpa using hw⟩
  · let L : Set (Equiv.Perm (Fin n)) := {w | e.symm w ≤ r}
    have hL : ∀ ⦃u w : Equiv.Perm (Fin n)⦄,
        (TauCeti.permCoxeterSystem n).BruhatLE u w → w ∈ L → u ∈ L := fun u _ huw hw ↦
      (he (by simpa using huw)).trans hw
    have hunion : (⋃ (i : I) (_ : i ≤ r), bruhatCell K (e i)) = ⋃ u ∈ L, bruhatCell K u := by
      ext F; simp only [Set.mem_iUnion, L, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hir, hF⟩ ↦ ⟨e i, by simpa using hir, hF⟩,
        fun ⟨u, hur, hF⟩ ↦ ⟨e.symm u, hur, by simpa using hF⟩⟩
    rw [hunion]; exact isClosed_flagZariski_biUnion_bruhatCell_of_isLowerSet hL

variable (K) in
/-- **Bruhat affine paving of $\mathrm{Fl}_n(K^n)$** for any `LinearOrder (Equiv.Perm (Fin n))`
extending strong Bruhat order. -/
theorem isAffinePaving_bruhatCell [LinearOrder (Equiv.Perm (Fin n))]
    (hext : ∀ ⦃u w : Equiv.Perm (Fin n)⦄,
      (TauCeti.permCoxeterSystem n).BruhatLE u w → u ≤ w) :
    @PaperLib.AlgebraicGeometry.IsAffinePaving K _ (CompleteFlag K n (Fin n → K))
      (Equiv.Perm (Fin n)) (flagZariskiTopology K n) _ (bruhatCell K) :=
  isAffinePaving_bruhatCell_of_equiv K (Equiv.refl _) hext

/-- Explicit existence of a `LinearOrder` on `Equiv.Perm (Fin n)` extending strong Bruhat order. -/
theorem exists_linearExtension_bruhatLE (n : ℕ) :
    ∃ lo : LinearOrder (Equiv.Perm (Fin n)),
      ∀ ⦃u w : Equiv.Perm (Fin n)⦄,
        (TauCeti.permCoxeterSystem n).BruhatLE u w → @LE.le _ lo.toLE u w := by
  classical
  let f : Equiv.Perm (Fin n) → ℕ ×ₗ Fin (Fintype.card (Equiv.Perm (Fin n))) :=
    fun w ↦ toLex ((TauCeti.permCoxeterSystem n).length w, Fintype.equivFin _ w)
  refine ⟨LinearOrder.lift' f fun u w h ↦
    (Fintype.equivFin _).injective (Prod.ext_iff.mp (ofLex.injective h)).2, fun u w huw ↦ ?_⟩
  change f u ≤ f w
  have hstep : ∀ {a b : Equiv.Perm (Fin n)},
      Relation.ReflTransGen (TauCeti.permCoxeterSystem n).BruhatStep a b →
        a = b ∨ (TauCeti.permCoxeterSystem n).length a <
          (TauCeti.permCoxeterSystem n).length b := fun hab ↦ by
    induction hab with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      obtain ⟨_, _, _, hlt⟩ := (TauCeti.permCoxeterSystem n).bruhatStep_iff.mp hs
      exact ih.elim (fun h ↦ Or.inr (h ▸ hlt)) (fun hprev ↦ Or.inr (hprev.trans hlt))
  exact (hstep ((TauCeti.permCoxeterSystem n).bruhatLE_iff_reflTransGen.mp huw)).elim
    (fun h ↦ h ▸ le_rfl) (fun hlt ↦ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)).le)

variable (K n) in
/-- Unconditional existence of a Bruhat affine paving of $\mathrm{Fl}_n(K^n)$. -/
theorem exists_isAffinePaving_bruhatCell :
    ∃ lo : LinearOrder (Equiv.Perm (Fin n)),
      (∀ ⦃u w : Equiv.Perm (Fin n)⦄,
        (TauCeti.permCoxeterSystem n).BruhatLE u w → @LE.le _ lo.toLE u w) ∧
      @PaperLib.AlgebraicGeometry.IsAffinePaving K _ (CompleteFlag K n (Fin n → K))
        (Equiv.Perm (Fin n)) (flagZariskiTopology K n) lo (bruhatCell K) :=
  let ⟨lo, hlo⟩ := exists_linearExtension_bruhatLE n
  ⟨lo, hlo, @isAffinePaving_bruhatCell K _ n lo hlo⟩

end BruhatClosureAndPaving

/-! ### 7. Concrete non-vacuity and sharpness witnesses on $\mathrm{Fl}_3(\mathbb{Q}^3)$ -/

section Witnesses

/-- On $\mathrm{Fl}_3(\mathbb{Q}^3)$, `stdCompleteFlag ℚ 3` lies in $\mathcal{N}_1(\mathbb{Q})$
but not in $\mathcal{N}_{w_0}(\mathbb{Q})$. -/
theorem stdCompleteFlag_mem_oppBorelChart_one_and_notMem_revPerm_three :
    stdCompleteFlag ℚ 3 ∈ oppBorelChart ℚ (1 : Equiv.Perm (Fin 3)) ∧
      stdCompleteFlag ℚ 3 ∉ oppBorelChart ℚ (Fin.revPerm : Equiv.Perm (Fin 3)) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · have h1 : patchGL (1 : Equiv.Perm (Fin 3)) (0 : PatchIdx 1 → ℚ) = 1 := by
      ext i j; rcases lt_trichotomy j i with hij | rfl | hij
      · simpa [Matrix.one_apply_ne hij.ne'] using
          coe_patchGL_apply_of_lt (1 : Equiv.Perm (Fin 3)) (0 : PatchIdx 1 → ℚ) hij
      · simpa using coe_patchGL_apply_eq (1 : Equiv.Perm (Fin 3)) (0 : PatchIdx 1 → ℚ) j
      · simpa [Matrix.one_apply_ne hij.ne] using
          coe_patchGL_apply_of_gt (1 : Equiv.Perm (Fin 3)) (0 : PatchIdx 1 → ℚ) hij
    dsimp only; rw [h1, one_smul]
  · rw [show stdCompleteFlag ℚ 3 = (1 : GL (Fin 3) ℚ) • stdCompleteFlag ℚ 3 from
      (one_smul _ _).symm, smul_stdCompleteFlag_mem_oppBorelChart_iff_forall_det_ne_zero]
    intro hall; apply hall 0
    let _ : Unique {j : Fin 3 // j ≤ (0 : Fin 3)} :=
      ⟨⟨⟨0, le_rfl⟩⟩, fun j ↦ Subtype.ext (Fin.le_zero_iff.mp j.property)⟩
    rw [Matrix.det_unique]
    change (((TauCeti.permutationGL (k := ℚ) (Fin.revPerm : Equiv.Perm (Fin 3)))⁻¹ * 1 :
      GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) 0 0 = 0
    simp [← map_inv, TauCeti.permutationGL_coe, Equiv.Perm.permMatrix]

/-- Concrete Bruhat-closure sharpness witness on $\mathrm{Fl}_3(\mathbb{Q}^3)$:
$C_1 \subseteq X_{w_0 s_0}(F^{\mathrm{std}}_\bullet)$ while
$C_{s_1} \cap X_{w_0 s_0}(F^{\mathrm{std}}_\bullet) = \emptyset$. -/
theorem bruhatCell_schubert_sharpness_three_rat :
    bruhatCell ℚ (1 : Equiv.Perm (Fin 3)) ⊆
        stdSchubertVariety ℚ ((Fin.revPerm : Equiv.Perm (Fin 3)) * Equiv.swap (0 : Fin 3) 1) ∧
      Disjoint (bruhatCell ℚ (Equiv.swap (1 : Fin 3) 2))
        (stdSchubertVariety ℚ ((Fin.revPerm : Equiv.Perm (Fin 3)) * Equiv.swap (0 : Fin 3) 1)) := by
  refine ⟨fun F hF ↦ (bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hF).mpr
    ((TauCeti.permCoxeterSystem 3).one_bruhatLE _), Set.disjoint_left.mpr fun F hF hmem ↦ ?_⟩
  exact (by rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le]; decide :
    ¬ (TauCeti.permCoxeterSystem 3).BruhatLE (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1))
    ((bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hF).mp hmem)

/-- Joint intended-domain witness on $\mathrm{Fl}_3(\mathbb{Q}^3)$: the proper closed Schubert
subvariety $Y = X_{w_0 s_0}(F^{\mathrm{std}}_\bullet) = C_1 \sqcup C_{s_0} \subsetneq
\mathrm{Fl}_3(\mathbb{Q}^3)$ inherits a $2$-cell affine paving over $\mathbb{Q}$. -/
theorem exists_schubert_subvariety_affinePaving_three_rat :
    ∃ (lo : LinearOrder (Equiv.Perm (Fin 3))),
      let _ : TopologicalSpace (CompleteFlag ℚ 3 (Fin 3 → ℚ)) := flagZariskiTopology ℚ 3
      let Y : Set (CompleteFlag ℚ 3 (Fin 3 → ℚ)) :=
        stdSchubertVariety ℚ ((Fin.revPerm : Equiv.Perm (Fin 3)) * Equiv.swap (0 : Fin 3) 1)
      IsClosed Y ∧ Y ≠ Set.univ ∧
        Nat.card {w : Equiv.Perm (Fin 3) // (Y ∩ bruhatCell ℚ w).Nonempty} = 2 ∧
        @PaperLib.AlgebraicGeometry.IsAffinePaving ℚ _ Y
          {w : Equiv.Perm (Fin 3) // (Y ∩ bruhatCell ℚ w).Nonempty}
          instTopologicalSpaceSubtype (@Subtype.instLinearOrder _ lo _)
          (fun w ↦ ((↑) : Y → CompleteFlag ℚ 3 (Fin 3 → ℚ)) ⁻¹' bruhatCell ℚ w.val) := by
  obtain ⟨lo, _, hpav⟩ := exists_isAffinePaving_bruhatCell ℚ 3
  let _ := lo; let _ := flagZariskiTopology ℚ 3; let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let Y := stdSchubertVariety ℚ ((Fin.revPerm : Equiv.Perm (Fin 3)) * s₀)
  have hY_closed : IsClosed Y := isClosed_flagZariski_stdSchubertVariety _
  have hY_ne_univ : Y ≠ Set.univ := fun huniv ↦ by
    obtain ⟨F, hF⟩ := bruhatCell_nonempty ℚ (Equiv.swap (1 : Fin 3) 2)
    have hFY : F ∈ Y := by rw [huniv]; exact Set.mem_univ F
    exact Set.disjoint_left.mp bruhatCell_schubert_sharpness_three_rat.2 hF hFY
  have hnonempty_iff : ∀ w : Equiv.Perm (Fin 3),
      (Y ∩ bruhatCell ℚ w).Nonempty ↔ (TauCeti.permCoxeterSystem 3).BruhatLE w s₀ := fun w ↦
    ⟨fun ⟨F, hFY, hFw⟩ ↦ (bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hFw).mp hFY,
      fun hle ↦ let ⟨F, hFw⟩ := bruhatCell_nonempty ℚ w
        ⟨F, (bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hFw).mpr hle, hFw⟩⟩
  have hcard : Nat.card {w : Equiv.Perm (Fin 3) // (Y ∩ bruhatCell ℚ w).Nonempty} = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_congr fun w _ ↦ hnonempty_iff w]
    have hdec : (Finset.univ.filter fun w : Equiv.Perm (Fin 3) ↦
        (TauCeti.permCoxeterSystem 3).BruhatLE w s₀) = {1, s₀} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le, Finset.mem_insert,
        Finset.mem_singleton, s₀]; revert w; decide
    rw [hdec, Finset.card_pair (by decide : (1 : Equiv.Perm (Fin 3)) ≠ s₀)]
  refine ⟨lo, hY_closed, hY_ne_univ, hcard, (hpav.inter_of_isClosed hY_closed fun w ↦ ?_).1⟩
  have heq : Y ∩ bruhatCell ℚ w.val = bruhatCell ℚ w.val := Set.inter_eq_right.mpr fun _ hFw ↦
    (bruhatCell_mem_stdSchubertVariety_revPerm_mul_iff hFw).mpr ((hnonempty_iff _).mp w.property)
  let _ := _root_.AlgebraicGeometry.affineZariskiTopology ℚ
    (Fin ((TauCeti.permCoxeterSystem 3).length w.val))
  exact ⟨_, ⟨(Homeomorph.setCongr heq).trans (bruhatCellZariskiHomeomorphFin ℚ w.val)⟩⟩

end Witnesses

end PaperLib.Module.CompleteFlag
