module

public import PaperLib.Combinatorics.Quiver.Coalgebra.Pointed
public import PaperLib.Algebra.Coalgebra.Basic

import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Path-Coalgebra Concatenation and Weight-Space Decompositions for Pointed Coalgebras

This module provides reusable paper-independent building blocks for constructing coalgebra
homomorphisms from a pointed coalgebra `C` into a quiver path coalgebra `Quiver.PathCoalgebra K V`:

1. **Bilinear path concatenation and left starting-vertex coaction (`pathConcat`, `leftStart`)**:
   the bilinear map `pathConcat` concatenating composable paths in `PathCoalgebra K V` (respecting
   path-length grading) and the left starting-vertex coaction `leftStart` satisfying the
   arrow-prefix deconcatenation identity `comul_pathConcat_ofArrow`.
2. **Retraction-induced weight decompositions (`PointedDecomposition`)**:
   given a coalgebra retraction `δ : C →ₗc[K] (GroupLike K C →₀ K)` on a pointed coalgebra `C`,
   packages the idempotent projection `p₀`, augmentation projection `pI`, reduced comultiplication
   `Δbar`, mutually commuting orthogonal left/right weight projectors `L a` and `R b`, finite
   support maps `lam₀` and `ρ₀`, weight subspaces `Iab a b`, degree-`1` weight subspaces `I1ab a b`,
   the Gabriel quiver `gabrielQuiver`, and the linear degree-`1` arrow map `f₁` together with its
   grading, weight, and comultiplication identities.

## Main declarations

- `Quiver.PathCoalgebra.pathConcat`, `Quiver.PathCoalgebra.pathConcat_ofPath`,
  `Quiver.PathCoalgebra.pathConcat_ofArrow_ofVertex`, `Quiver.PathCoalgebra.pathConcat_mem_grade`.
- `Quiver.PathCoalgebra.leftStart`, `Quiver.PathCoalgebra.leftStart_ofPath`,
  `Quiver.PathCoalgebra.leftStart_pathConcat_ofArrow`,
  `Quiver.PathCoalgebra.comul_pathConcat_ofArrow`.
- `Quiver.PathCoalgebra.PointedDecomposition` and its API (`p₀`, `pI`, `I`, `eFn`, `L`, `R`, `lam₀`,
  `ρ₀`, `Δbar`, `Iab`, `I1ab`, `gabrielQuiver`, `arrowBasis`, `arrowProj`, `f₁`, and their
  algebraic and coalgebraic laws).

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

universe v u

namespace Quiver.PathCoalgebra

/-! ### 1. Path concatenation and arrow-prefix deconcatenation -/

section PathConcat

variable {K : Type u} [Field K]

/-- Bilinear path concatenation `PathCoalgebra K V →ₗ[K] PathCoalgebra K V →ₗ[K] PathCoalgebra K V`
sending composable path basis elements `[x], [y]` (`x.2.1 = y.1`) to `[x · y]` and non-composable
pairs to `0`. -/
noncomputable def pathConcat {V : Type v} [Quiver.{v} V] [DecidableEq V] :
    PathCoalgebra K V →ₗ[K] PathCoalgebra K V →ₗ[K] PathCoalgebra K V :=
  (basis K V).constr K fun x ↦
    (basis K V).constr K fun y ↦
      if h : x.2.1 = y.1 then
        ofPath K ⟨x.1, y.2.1, x.2.2.comp (cast (by rw [h]) y.2.2)⟩
      else 0

/-- Evaluation of `pathConcat` on two path basis elements. -/
theorem pathConcat_ofPath {V : Type v} [Quiver.{v} V] [DecidableEq V]
    (x y : TauCeti.Quiver.TotalPath V) :
    pathConcat (K := K) (ofPath K x) (ofPath K y) =
      if h : x.2.1 = y.1 then
        ofPath K ⟨x.1, y.2.1, x.2.2.comp (cast (by rw [h]) y.2.2)⟩
      else 0 := by
  have h1 : pathConcat (K := K) (ofPath K x) =
      (basis K V).constr K fun y ↦
        if h : x.2.1 = y.1 then
          ofPath K ⟨x.1, y.2.1, x.2.2.comp (cast (by rw [h]) y.2.2)⟩
        else 0 := by
    simpa only [pathConcat, basis_apply] using (basis K V).constr_basis K _ x
  rw [h1]
  simpa only [basis_apply] using (basis K V).constr_basis K _ y

/-- Right-concatenation of an arrow basis element with a vertex basis element. -/
theorem pathConcat_ofArrow_ofVertex {V : Type v} [Quiver.{v} V] [DecidableEq V]
    {a b : V} (e : a ⟶ b) (c : V) :
    pathConcat (K := K) (ofArrow K e) (ofVertex K c) = if b = c then ofArrow K e else 0 := by
  rw [ofArrow_def, ofVertex_def, pathConcat_ofPath]
  by_cases h : b = c
  · subst h; simp
  · simp [h]

/-- `pathConcat` adds path-length degrees. -/
theorem pathConcat_mem_grade {V : Type v} [Quiver.{v} V] [DecidableEq V]
    {m n : ℕ} {x y : PathCoalgebra K V} (hx : x ∈ grade K V m) (hy : y ∈ grade K V n) :
    pathConcat (K := K) x y ∈ grade K V (m + n) := by
  rw [grade_def] at hx hy
  have h1 : Submodule.span K
        ((basis K V) '' {p : TauCeti.Quiver.TotalPath V | p.2.2.length = m}) ≤
      (grade K V (m + n)).comap ((pathConcat (K := K)).flip y) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p.2.2.length = m := hp
    change pathConcat (K := K) (ofPath K p) y ∈ grade K V (m + n)
    have h2 : Submodule.span K
          ((basis K V) '' {q : TauCeti.Quiver.TotalPath V | q.2.2.length = n}) ≤
        (grade K V (m + n)).comap (pathConcat (K := K) (ofPath K p)) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      have hq' : q.2.2.length = n := hq
      change pathConcat (K := K) (ofPath K p) (ofPath K q) ∈ grade K V (m + n)
      rw [pathConcat_ofPath]
      split_ifs with h
      · refine ofPath_mem_grade_of_length ?_
        obtain ⟨a, b, pp⟩ := p
        obtain ⟨c, d, qq⟩ := q
        dsimp only at h hp' hq'
        subst h
        simp [hp', hq']
      · exact zero_mem _
    exact h2 hy
  exact h1 hx

/-- Left starting-vertex coaction on `PathCoalgebra K V`: `[p] ↦ [e_{start(p)}] ⊗ [p]`. -/
noncomputable def leftStart {V : Type v} [Quiver.{v} V] :
    PathCoalgebra K V →ₗ[K] PathCoalgebra K V ⊗[K] PathCoalgebra K V :=
  (basis K V).constr K fun x ↦ ofVertex K x.1 ⊗ₜ[K] ofPath K x

/-- Evaluation of `leftStart` on a path basis element. -/
theorem leftStart_ofPath {V : Type v} [Quiver.{v} V] (x : TauCeti.Quiver.TotalPath V) :
    leftStart (K := K) (ofPath K x) = ofVertex K x.1 ⊗ₜ[K] ofPath K x := by
  simpa only [leftStart, basis_apply] using (basis K V).constr_basis K _ x

/-- Evaluation of `leftStart` on an arrow-prefixed element `e · z`. -/
theorem leftStart_pathConcat_ofArrow {V : Type v} [Quiver.{v} V] [DecidableEq V]
    {a c : V} (e : a ⟶ c) (z : PathCoalgebra K V) :
    leftStart (K := K) (pathConcat (K := K) (ofArrow K e) z) =
      ofVertex K a ⊗ₜ[K] pathConcat (K := K) (ofArrow K e) z := by
  induction z using induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, TensorProduct.tmul_add, hf, hg]
  | single q r =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, TensorProduct.tmul_smul]
    congr 1
    rw [ofArrow_def, pathConcat_ofPath]
    split_ifs with h
    · rw [leftStart_ofPath]
    · simp

/-- Fundamental arrow-prefix deconcatenation identity: for any arrow `e : a ⟶ c` and any element
`z : PathCoalgebra K V`,
`Δ(e · z) = [e_a] ⊗ (e · z) + ((e · -) ⊗ id)(Δ(z))`. -/
theorem comul_pathConcat_ofArrow {V : Type v} [Quiver.{v} V] [DecidableEq V]
    {a c : V} (e : a ⟶ c) (z : PathCoalgebra K V) :
    Coalgebra.comul (R := K) (pathConcat (K := K) (ofArrow K e) z) =
      leftStart (K := K) (pathConcat (K := K) (ofArrow K e) z) +
        (pathConcat (K := K) (ofArrow K e)).rTensor (PathCoalgebra K V)
          (Coalgebra.comul (R := K) z) := by
  induction z using induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]; abel
  | single q r =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    obtain ⟨s, t, p⟩ := q
    rw [ofArrow_def, pathConcat_ofPath]
    by_cases hcs : c = s
    · subst hcs
      simp only [↓reduceDIte, cast_eq]
      rw [leftStart_ofPath, comul_ofPath, comul_ofPath, map_sum]
      let q₀ : TauCeti.Quiver.TotalPath V := ⟨c, t, p⟩
      let q' : TauCeti.Quiver.TotalPath V := ⟨a, t, e.toPath.comp p⟩
      have hq₀_len : q₀.2.2.length = p.length := rfl
      have hq₀_len' : (⟨c, t, p⟩ : TauCeti.Quiver.TotalPath V).2.2.length = p.length := rfl
      have hlen : q'.2.2.length = p.length + 1 := by simp [q', add_comm]
      let f0 : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal q'.2.2.length} :=
        ⟨(0, q'.2.2.length), Finset.mem_antidiagonal.mpr (zero_add _)⟩
      have hf0_1 : f0.val.1 = 0 := rfl
      have hf0_2 : f0.val.2 = q'.2.2.length := rfl
      have hsplit : (∑ ij ∈ (Finset.antidiagonal q'.2.2.length).attach,
            ofPath K (q'.deconcatLeft ij.val.1 ij.val.2
                (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[K]
              ofPath K (q'.deconcatRight ij.val.1 ij.val.2
                (Finset.mem_antidiagonal.mp ij.property))) =
          ofVertex K a ⊗ₜ[K] ofPath K q' +
            ∑ ij ∈ ((Finset.antidiagonal q'.2.2.length).attach).erase f0,
              ofPath K (q'.deconcatLeft ij.val.1 ij.val.2
                  (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[K]
                ofPath K (q'.deconcatRight ij.val.1 ij.val.2
                  (Finset.mem_antidiagonal.mp ij.property)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ f0)]
        congr 1
        rw [TauCeti.Quiver.TotalPath.deconcatLeft_zero_left,
          TauCeti.Quiver.TotalPath.deconcatRight_zero_left, ofVertex_def]
      rw [hsplit]
      congr 1
      refine Finset.sum_bij
        (fun ij hij ↦ ⟨(ij.val.1 - 1, ij.val.2), Finset.mem_antidiagonal.mpr (by
          have hsum := Finset.mem_antidiagonal.mp ij.property
          have hne : ij ≠ f0 := Finset.ne_of_mem_erase hij
          have hi_ne : ij.val.1 ≠ 0 := fun hi0 ↦
            hne (Subtype.ext (Prod.ext (hi0.trans hf0_1.symm) (by omega)))
          omega)⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun ij₁ hij₁ ij₂ hij₂ h ↦ by
          have h1 := Finset.mem_antidiagonal.mp ij₁.property
          have h2 := Finset.mem_antidiagonal.mp ij₂.property
          have hi1 : ij₁.val.1 ≠ 0 := fun hi0 ↦
            Finset.ne_of_mem_erase hij₁
              (Subtype.ext (Prod.ext (hi0.trans hf0_1.symm) (by omega)))
          have hi2 : ij₂.val.1 ≠ 0 := fun hi0 ↦
            Finset.ne_of_mem_erase hij₂
              (Subtype.ext (Prod.ext (hi0.trans hf0_1.symm) (by omega)))
          have hp := Prod.ext_iff.mp (Subtype.mk.inj h)
          exact Subtype.ext (Prod.ext (by omega) hp.2))
        (fun kl _ ↦ by
          have hkl := Finset.mem_antidiagonal.mp kl.property
          let ij : {p : ℕ × ℕ // p ∈ Finset.antidiagonal q'.2.2.length} :=
            ⟨(kl.val.1 + 1, kl.val.2), Finset.mem_antidiagonal.mpr (by omega)⟩
          refine ⟨ij, Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg (fun u ↦ u.val.1) h; simp [ij, f0] at this,
            Finset.mem_attach _ _⟩, Subtype.ext (Prod.ext (by simp [ij]) rfl)⟩)
        fun ij hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp ij.property
      have hi_ne : ij.val.1 ≠ 0 := fun hi0 ↦
        Finset.ne_of_mem_erase hij (Subtype.ext (Prod.ext (hi0.trans hf0_1.symm) (by omega)))
      let i := ij.val.1 - 1
      let j := ij.val.2
      have hij_eq : i + j = q₀.2.2.length := by omega
      have hj_le : j ≤ p.length := by omega
      rcases hsp : p.splitRight j hj_le with ⟨d, q₁, q₂⟩
      have hcomp : q₁.comp q₂ = p := by
        have h := p.comp_splitRight j hj_le
        rwa [hsp] at h
      have hq₁_len : q₁.length = i := by
        have h := p.length_splitRight_fst j hj_le
        rw [hsp] at h
        dsimp only at h
        omega
      have hq₂_len : q₂.length = j := by
        have h := p.length_splitRight_snd j hj_le
        rwa [hsp] at h
      have hdeq : q'.deconcat ij.val.1 ij.val.2 hsum =
          (⟨a, d, e.toPath.comp q₁⟩, ⟨d, t, q₂⟩) := by
        have hcomp' : (e.toPath.comp q₁).comp q₂ = e.toPath.comp p := by
          rw [Path.comp_assoc, hcomp]
        have h1 : ij.val.1 = (e.toPath.comp q₁).length := by simp [hq₁_len, i]; omega
        have h2 : ij.val.2 = q₂.length := hq₂_len.symm
        have hq'_eq : q' = ⟨a, t, (e.toPath.comp q₁).comp q₂⟩ := by simp [q', hcomp']
        have hdeq_aux : ∀ (x : TauCeti.Quiver.TotalPath V) (n₁ n₂ : ℕ)
            (hs : n₁ + n₂ = x.2.2.length),
            x = ⟨a, t, (e.toPath.comp q₁).comp q₂⟩ → n₁ = (e.toPath.comp q₁).length →
              n₂ = q₂.length →
              x.deconcat n₁ n₂ hs = (⟨a, d, e.toPath.comp q₁⟩, ⟨d, t, q₂⟩) := by
          rintro _ _ _ hs rfl rfl rfl
          exact TauCeti.Quiver.TotalPath.deconcat_mk_comp (V := V) (e.toPath.comp q₁) q₂ hs
        exact hdeq_aux q' ij.val.1 ij.val.2 hsum hq'_eq h1 h2
      have hdeqL : q'.deconcatLeft ij.val.1 ij.val.2 hsum = ⟨a, d, e.toPath.comp q₁⟩ := by
        rw [← TauCeti.Quiver.TotalPath.deconcat_fst, hdeq]
      have hdeqR : q'.deconcatRight ij.val.1 ij.val.2 hsum = ⟨d, t, q₂⟩ := by
        rw [← TauCeti.Quiver.TotalPath.deconcat_snd, hdeq]
      have hp_deqL : TauCeti.Quiver.TotalPath.deconcatLeft q₀ i j hij_eq = ⟨c, d, q₁⟩ := by
        rw [TauCeti.Quiver.TotalPath.deconcatLeft_def]
        dsimp only [q₀]
        rw [hsp]
      have hp_deqR : TauCeti.Quiver.TotalPath.deconcatRight q₀ i j hij_eq = ⟨d, t, q₂⟩ := by
        rw [TauCeti.Quiver.TotalPath.deconcatRight_def]
        dsimp only [q₀]
        rw [hsp]
      dsimp only
      rw [LinearMap.rTensor_tmul, ← ofArrow_def, hdeqL, hdeqR]
      change ofPath K ⟨a, d, e.toPath.comp q₁⟩ ⊗ₜ[K] ofPath K ⟨d, t, q₂⟩ =
        pathConcat (K := K) (ofArrow K e)
          (ofPath K (TauCeti.Quiver.TotalPath.deconcatLeft q₀ i j hij_eq)) ⊗ₜ[K]
          ofPath K (TauCeti.Quiver.TotalPath.deconcatRight q₀ i j hij_eq)
      rw [hp_deqL, hp_deqR, ofArrow_def, pathConcat_ofPath]
      simp only [↓reduceDIte, cast_eq]
    · simp only [hcs, ↓reduceDIte, map_zero, zero_add]
      rw [comul_ofPath, map_sum]
      symm
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      rw [LinearMap.rTensor_tmul, pathConcat_ofPath]
      simp [hcs]

end PathConcat

/-! ### 2. Retraction-induced weight decomposition and Gabriel quiver -/

section WeightDecomposition

/-- Retraction data on a pointed `K`-coalgebra `C`: a coalgebra retraction `δ` onto the group-like
coalgebra `GroupLike K C →₀ K`, fixing every group-like element. -/
structure PointedDecomposition (K : Type u) (C : Type v) [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] where
  /-- Proof that `C` is pointed. -/
  isPointed : Coalgebra.IsPointed K C
  /-- Coalgebra retraction onto `GroupLike K C →₀ K`. -/
  retract : C →ₗc[K] (GroupLike K C →₀ K)
  /-- Retraction identity `retract ∘ evalGroupLikeCoalgHom = id`. -/
  retract_comp : retract.comp (Coalgebra.evalGroupLikeCoalgHom K C) =
    CoalgHom.id K (GroupLike K C →₀ K)

namespace PointedDecomposition

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
variable (D : PointedDecomposition K C)

/-- Canonical inclusion `(GroupLike K C →₀ K) →ₗc[K] C`. -/
noncomputable abbrev ι₀ (_D : PointedDecomposition K C) : (GroupLike K C →₀ K) →ₗc[K] C :=
  Coalgebra.evalGroupLikeCoalgHom K C

@[simp] theorem retract_ι₀ (f : GroupLike K C →₀ K) : D.retract (D.ι₀ f) = f := by
  simpa [ι₀] using CoalgHom.congr_fun D.retract_comp f

/-- Idempotent projection `p₀ = ι₀ ∘ δ : C →ₗ[K] C` onto the coradical. -/
noncomputable def p₀ : C →ₗ[K] C := (D.ι₀.comp D.retract).toLinearMap

/-- Complementary augmentation projection `pI = id - p₀ : C →ₗ[K] C`. -/
noncomputable def pI : C →ₗ[K] C := LinearMap.id - D.p₀

/-- Defining equation for `PointedDecomposition.pI`. -/
theorem pI_def : D.pI = LinearMap.id - D.p₀ := by rfl

/-- Augmentation kernel `I = ker δ ⊆ C`. -/
noncomputable def I : Submodule K C := LinearMap.ker D.retract.toLinearMap

/-- Defining equation for `PointedDecomposition.I`. -/
theorem I_def : D.I = LinearMap.ker D.retract.toLinearMap := by rfl

/-- Membership characterization for `PointedDecomposition.I`. -/
@[simp] theorem mem_I_iff {x : C} : x ∈ D.I ↔ D.retract x = 0 := Iff.rfl

@[simp] theorem retract_groupLike (g : GroupLike K C) :
    D.retract (g : C) = Finsupp.single g 1 := by
  simpa [Coalgebra.evalGroupLikeCoalgHom_single] using
    CoalgHom.congr_fun D.retract_comp (Finsupp.single g 1)

@[simp] theorem p₀_comp_p₀ : D.p₀ ∘ₗ D.p₀ = D.p₀ := LinearMap.ext fun x ↦ by
  change D.ι₀ (D.retract (D.ι₀ (D.retract x))) = D.ι₀ (D.retract x)
  rw [D.retract_ι₀]

@[simp] theorem p₀_comp_pI : D.p₀ ∘ₗ D.pI = 0 := LinearMap.ext fun x ↦ by
  simp only [pI, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    LinearMap.zero_apply]
  have h1 := LinearMap.congr_fun D.p₀_comp_p₀ x
  simp only [LinearMap.comp_apply] at h1
  rw [h1, sub_self]

@[simp] theorem pI_comp_p₀ : D.pI ∘ₗ D.p₀ = 0 := LinearMap.ext fun x ↦ by
  simp only [pI, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.zero_apply]
  have h1 := LinearMap.congr_fun D.p₀_comp_p₀ x
  simp only [LinearMap.comp_apply] at h1
  rw [h1, sub_self]

@[simp] theorem pI_comp_pI : D.pI ∘ₗ D.pI = D.pI := LinearMap.ext fun x ↦ by
  simp only [pI, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have h1 := LinearMap.congr_fun D.p₀_comp_p₀ x
  simp only [LinearMap.comp_apply] at h1
  rw [h1]; abel

theorem ker_pI : LinearMap.ker D.pI = (Coalgebra.coradical K C).toSubmodule := by
  ext x
  rw [LinearMap.mem_ker, Coalgebra.coradical_eq_groupLikeSetSpan_of_isPointed D.isPointed,
    TauCeti.Subcoalgebra.groupLikeSetSpan_toSubmodule, Set.image_univ,
    ← Coalgebra.range_evalGroupLikeCoalgHom]
  constructor
  · intro hx
    have h1 : x = D.p₀ x := sub_eq_zero.mp hx
    exact ⟨D.retract x, h1.symm⟩
  · rintro ⟨f, rfl⟩
    change D.ι₀ f - D.ι₀ (D.retract (D.ι₀ f)) = 0
    rw [D.retract_ι₀, sub_self]

theorem pI_mem_I (x : C) : D.pI x ∈ D.I := by
  rw [mem_I_iff]
  change D.retract (x - D.ι₀ (D.retract x)) = 0
  rw [map_sub, D.retract_ι₀, sub_self]

theorem pI_of_mem_I {x : C} (hx : x ∈ D.I) : D.pI x = x := by
  change x - D.ι₀ (D.retract x) = x
  rw [D.mem_I_iff.mp hx, map_zero, sub_zero]

/-- Convolution dual idempotent `e_a = eval_a ∘ δ` attached to a group-like element `a`. -/
noncomputable def eFn (a : GroupLike K C) : TauCeti.ConvolutionDual K C :=
  WithConv.toConv (FunLike.evalLinearMap K (GroupLike K C →₀ K) a ∘ₗ D.retract.toLinearMap)

/-- Left weight projector `L a` induced by `eFn a`. -/
noncomputable def L (a : GroupLike K C) : C →ₗ[K] C :=
  (Coalgebra.rightComodEndOfDual (D.eFn a)).toLinearMap

/-- Right weight projector `R b` induced by `eFn b`. -/
noncomputable def R (b : GroupLike K C) : C →ₗ[K] C :=
  (Coalgebra.leftComodEndOfDual (D.eFn b)).toLinearMap

theorem L_apply (a : GroupLike K C) (x : C) :
    D.L a x = TensorProduct.lid K C ((D.eFn a).ofConv.rTensor C (Coalgebra.comul (R := K) x)) :=
  Coalgebra.rightComodEndOfDual_apply (D.eFn a) x

theorem R_apply (b : GroupLike K C) (x : C) :
    D.R b x = TensorProduct.rid K C ((D.eFn b).ofConv.lTensor C (Coalgebra.comul (R := K) x)) := by
  change Coalgebra.leftComodEndOfDual (D.eFn b) x = _
  rw [Coalgebra.leftComodEndOfDual_apply, LinearMap.tensorComponent_def]; rfl

/-- Finitely supported left weight map `lam₀ : C →ₗ[K] (GroupLike K C →₀ C)`. -/
noncomputable def lam₀ : C →ₗ[K] (GroupLike K C →₀ C) :=
  let _ := Classical.decEq (GroupLike K C)
  (Finsupp.mapRange.linearMap (TensorProduct.lid K C).toLinearMap) ∘ₗ
    (TensorProduct.finsuppLeft K K K C (GroupLike K C)).toLinearMap ∘ₗ
      D.retract.toLinearMap.rTensor C ∘ₗ Coalgebra.comul (R := K)

/-- Finitely supported right weight map `ρ₀ : C →ₗ[K] (GroupLike K C →₀ C)`. -/
noncomputable def ρ₀ : C →ₗ[K] (GroupLike K C →₀ C) :=
  let _ := Classical.decEq (GroupLike K C)
  (Finsupp.mapRange.linearMap (TensorProduct.rid K C).toLinearMap) ∘ₗ
    (TensorProduct.finsuppRight K K C K (GroupLike K C)).toLinearMap ∘ₗ
      D.retract.toLinearMap.lTensor C ∘ₗ Coalgebra.comul (R := K)

@[simp] theorem lam₀_apply (x : C) (a : GroupLike K C) : D.lam₀ x a = D.L a x := by
  let _ := Classical.decEq (GroupLike K C)
  simp only [lam₀, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.finsuppLeft_apply, D.L_apply, eFn]
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]

@[simp] theorem ρ₀_apply (x : C) (b : GroupLike K C) : D.ρ₀ x b = D.R b x := by
  let _ := Classical.decEq (GroupLike K C)
  simp only [ρ₀, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.finsuppRight_apply, D.R_apply, eFn]
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]

theorem sum_L (x : C) : ∑ a ∈ (D.lam₀ x).support, D.L a x = x := by
  let _ := Classical.decEq (GroupLike K C)
  have hsum_finsupp : ∀ t : (GroupLike K C →₀ K) ⊗[K] C,
      ((Finsupp.mapRange.linearMap (TensorProduct.lid K C).toLinearMap)
        (TensorProduct.finsuppLeft K K K C (GroupLike K C) t)).sum (fun _ y ↦ y) =
        (TensorProduct.lid K C) ((Coalgebra.counit (R := K)).rTensor C t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul f y =>
      refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
        rw [TensorProduct.add_tmul, map_add, map_add,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hf₁, hf₂, map_add, map_add])
        fun a r ↦ by
          have hc : Coalgebra.counit (R := K) (Finsupp.single a r) = r := by
            rw [show Finsupp.single a r = r • Finsupp.single a (1 : K) by simp, map_smul,
              (Finsupp.isGroupLikeElem_single_one K a).counit_eq_one, smul_eq_mul, mul_one]
          simp [TensorProduct.finsuppLeft_apply_tmul, hc]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ht₁, ht₂,
        map_add, map_add]
  have h1 := hsum_finsupp (D.retract.toLinearMap.rTensor C (Coalgebra.comul (R := K) x))
  have h2 : (Coalgebra.counit (R := K)).rTensor C
      (D.retract.toLinearMap.rTensor C (Coalgebra.comul (R := K) x)) =
      (Coalgebra.counit (R := K)).rTensor C (Coalgebra.comul (R := K) x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, D.retract.counit_comp]
  rw [h2, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h1
  change (D.lam₀ x).sum (fun _ y ↦ y) = x at h1
  simpa [Finsupp.sum, D.lam₀_apply] using h1

theorem sum_R (x : C) : ∑ b ∈ (D.ρ₀ x).support, D.R b x = x := by
  let _ := Classical.decEq (GroupLike K C)
  have hsum_finsupp : ∀ t : C ⊗[K] (GroupLike K C →₀ K),
      ((Finsupp.mapRange.linearMap (TensorProduct.rid K C).toLinearMap)
        (TensorProduct.finsuppRight K K C K (GroupLike K C) t)).sum (fun _ y ↦ y) =
        (TensorProduct.rid K C) ((Coalgebra.counit (R := K)).lTensor C t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul y f =>
      refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
        rw [TensorProduct.tmul_add, map_add, map_add,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hf₁, hf₂, map_add, map_add])
        fun b r ↦ by
          have hc : Coalgebra.counit (R := K) (Finsupp.single b r) = r := by
            rw [show Finsupp.single b r = r • Finsupp.single b (1 : K) by simp, map_smul,
              (Finsupp.isGroupLikeElem_single_one K b).counit_eq_one, smul_eq_mul, mul_one]
          simp [TensorProduct.finsuppRight_apply_tmul, hc]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ht₁, ht₂,
        map_add, map_add]
  have h1 := hsum_finsupp (D.retract.toLinearMap.lTensor C (Coalgebra.comul (R := K) x))
  have h2 : (Coalgebra.counit (R := K)).lTensor C
      (D.retract.toLinearMap.lTensor C (Coalgebra.comul (R := K) x)) =
      (Coalgebra.counit (R := K)).lTensor C (Coalgebra.comul (R := K) x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, D.retract.counit_comp]
  rw [h2, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h1
  change (D.ρ₀ x).sum (fun _ y ↦ y) = x at h1
  simpa [Finsupp.sum, D.ρ₀_apply] using h1

theorem eFn_mul [DecidableEq (GroupLike K C)] (a b : GroupLike K C) :
    D.eFn a * D.eFn b = if a = b then D.eFn a else 0 := by
  apply WithConv.ext; ext x
  change LinearMap.mul' K K (TensorProduct.map
    (FunLike.evalLinearMap K (GroupLike K C →₀ K) a ∘ₗ D.retract.toLinearMap)
    (FunLike.evalLinearMap K (GroupLike K C →₀ K) b ∘ₗ D.retract.toLinearMap)
    (Coalgebra.comul (R := K) x)) = _
  rw [TensorProduct.map_comp, LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHomClass.map_comp_comul_apply D.retract x]
  have hfs : ∀ f : GroupLike K C →₀ K,
      LinearMap.mul' K K (TensorProduct.map
        (FunLike.evalLinearMap K (GroupLike K C →₀ K) a)
        (FunLike.evalLinearMap K (GroupLike K C →₀ K) b)
        (Coalgebra.comul (R := K) f)) = if a = b then f a else 0 := fun f ↦ by
    refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂, add_apply]; split_ifs <;> simp) fun v r ↦ by
      rw [show Finsupp.single v r = r • Finsupp.single v (1 : K) by simp,
        map_smul, map_smul, map_smul,
        (Finsupp.isGroupLikeElem_single_one K v).comul_eq_tmul_self,
        TensorProduct.map_tmul, LinearMap.mul'_apply]
      simp only [FunLike.evalLinearMap_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hva : a = v <;> by_cases hvb : b = v <;> by_cases hab : a = b <;> simp_all
  rw [hfs (D.retract x)]
  by_cases hab : a = b <;> simp [hab, eFn]

theorem L_comp_L [DecidableEq (GroupLike K C)] (a a' : GroupLike K C) :
    D.L a ∘ₗ D.L a' = if a = a' then D.L a else 0 := by
  have hcomp : D.L a ∘ₗ D.L a' =
      (Coalgebra.rightComodEndOfDual (D.eFn a' * D.eFn a)).toLinearMap := by
    rw [Coalgebra.rightComodEndOfDual_mul]; rfl
  rw [hcomp, D.eFn_mul]
  by_cases h : a = a'
  · subst h; simp [L]
  · simp only [Ne.symm h, h, ↓reduceIte]
    ext x
    change Coalgebra.rightComodEndOfDual 0 x = 0
    simp [Coalgebra.rightComodEndOfDual_apply]

theorem R_comp_R [DecidableEq (GroupLike K C)] (b b' : GroupLike K C) :
    D.R b ∘ₗ D.R b' = if b = b' then D.R b else 0 := by
  have hcomp : D.R b ∘ₗ D.R b' =
      (Coalgebra.leftComodEndOfDual (D.eFn b * D.eFn b')).toLinearMap := by
    rw [Coalgebra.leftComodEndOfDual_mul]; rfl
  rw [hcomp, D.eFn_mul]
  by_cases h : b = b'
  · subst h; simp [R]
  · simp only [h, ↓reduceIte]
    ext x
    change Coalgebra.leftComodEndOfDual 0 x = 0
    simp [Coalgebra.leftComodEndOfDual_apply]

theorem L_comp_R_comm (a b : GroupLike K C) : D.L a ∘ₗ D.R b = D.R b ∘ₗ D.L a :=
  LinearMap.ext fun c ↦ by
    simp only [LinearMap.comp_apply, L, R]
    change (Coalgebra.rightComodEndOfDual (D.eFn a))
        ((Coalgebra.leftComodEndOfDual (D.eFn b)).toLinearMap c) =
      (Coalgebra.leftComodEndOfDual (D.eFn b)).toLinearMap
        ((Coalgebra.rightComodEndOfDual (D.eFn a)) c)
    rw [Coalgebra.leftComodEndOfDual_def]
    exact TauCeti.Comodule.Hom.map_convolutionAction
      (Coalgebra.rightComodEndOfDual (D.eFn a)) (D.eFn b) c

theorem L_comp_p₀ (a : GroupLike K C) : D.L a ∘ₗ D.p₀ = D.p₀ ∘ₗ D.L a := LinearMap.ext fun x ↦ by
  classical
  have hδL : D.retract (D.L a x) = Finsupp.single a (D.retract x a) := by
    have h1 : D.retract.toLinearMap ∘ₗ D.L a =
        (TensorProduct.lid K (GroupLike K C →₀ K)).toLinearMap ∘ₗ
          (FunLike.evalLinearMap K (GroupLike K C →₀ K) a).rTensor (GroupLike K C →₀ K) ∘ₗ
            Coalgebra.comul (R := K) ∘ₗ D.retract.toLinearMap := LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, D.L_apply, eFn, WithConv.ofConv_toConv]
      have hnat : D.retract.toLinearMap ∘ₗ (TensorProduct.lid K C).toLinearMap =
          (TensorProduct.lid K (GroupLike K C →₀ K)).toLinearMap ∘ₗ
            D.retract.toLinearMap.lTensor K := by
        refine TensorProduct.ext' fun r z ↦ ?_; simp
      have hfac : D.retract.toLinearMap.lTensor K ∘ₗ
            (FunLike.evalLinearMap K (GroupLike K C →₀ K) a ∘ₗ D.retract.toLinearMap).rTensor C =
          (FunLike.evalLinearMap K (GroupLike K C →₀ K) a).rTensor (GroupLike K C →₀ K) ∘ₗ
            TensorProduct.map D.retract.toLinearMap D.retract.toLinearMap := by
        simp only [LinearMap.lTensor_def, LinearMap.rTensor_def, ← TensorProduct.map_comp,
          LinearMap.id_comp, LinearMap.comp_id]
      change (D.retract.toLinearMap ∘ₗ (TensorProduct.lid K C).toLinearMap) _ = _
      rw [hnat, LinearMap.comp_apply]
      congr 1
      have hfy := LinearMap.congr_fun hfac (Coalgebra.comul (R := K) y)
      simp only [LinearMap.comp_apply] at hfy
      rw [hfy, CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply D.retract y]
      rfl
    have h2 := LinearMap.congr_fun h1 x
    simp only [LinearMap.comp_apply] at h2
    change D.retract.toLinearMap (D.L a x) = _
    rw [h2]
    refine Finsupp.induction_linear (D.retract x) (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
      simp [map_add, hf₁, hf₂, Finsupp.single_add]) fun v r ↦ by
      rw [show Finsupp.single v r = r • Finsupp.single v (1 : K) by simp,
        map_smul, map_smul, map_smul,
        (Finsupp.isGroupLikeElem_single_one K v).comul_eq_tmul_self,
        LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
      simp only [FunLike.evalLinearMap_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hva : a = v <;> simp [hva, Finsupp.smul_single]
  have hLι : ∀ f : GroupLike K C →₀ K, D.L a (D.ι₀ f) = D.ι₀ (Finsupp.single a (f a)) := fun f ↦ by
    refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
      simp [map_add, hf₁, hf₂, Finsupp.single_add]) fun v r ↦ by
      rw [show D.ι₀ (Finsupp.single v r) = r • (v : C) from
        Coalgebra.evalGroupLikeCoalgHom_single K C v r, map_smul]
      have hLv : D.L a (v : C) = (if a = v then (1 : K) else 0) • (v : C) := by
        simp only [D.L_apply, eFn, WithConv.ofConv_toConv,
          v.isGroupLikeElem_val.comul_eq_tmul_self, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, D.retract_groupLike,
          FunLike.evalLinearMap_apply, Finsupp.single_apply, TensorProduct.lid_tmul]
      rw [hLv, smul_smul]
      by_cases hva : a = v
      · subst hva; simp [Coalgebra.evalGroupLikeCoalgHom_single]
      · simp [hva]
  simp only [LinearMap.comp_apply, p₀, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, CoalgHom.comp_apply]
  rw [hδL, hLι]

theorem R_comp_p₀ (b : GroupLike K C) : D.R b ∘ₗ D.p₀ = D.p₀ ∘ₗ D.R b := LinearMap.ext fun x ↦ by
  classical
  have hδR : D.retract (D.R b x) = Finsupp.single b (D.retract x b) := by
    have h1 : D.retract.toLinearMap ∘ₗ D.R b =
        (TensorProduct.rid K (GroupLike K C →₀ K)).toLinearMap ∘ₗ
          (FunLike.evalLinearMap K (GroupLike K C →₀ K) b).lTensor (GroupLike K C →₀ K) ∘ₗ
            Coalgebra.comul (R := K) ∘ₗ D.retract.toLinearMap := LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, D.R_apply, eFn, WithConv.ofConv_toConv]
      have hnat : D.retract.toLinearMap ∘ₗ (TensorProduct.rid K C).toLinearMap =
          (TensorProduct.rid K (GroupLike K C →₀ K)).toLinearMap ∘ₗ
            D.retract.toLinearMap.rTensor K := by
        refine TensorProduct.ext' fun z r ↦ ?_; simp
      have hfac : D.retract.toLinearMap.rTensor K ∘ₗ
            (FunLike.evalLinearMap K (GroupLike K C →₀ K) b ∘ₗ D.retract.toLinearMap).lTensor C =
          (FunLike.evalLinearMap K (GroupLike K C →₀ K) b).lTensor (GroupLike K C →₀ K) ∘ₗ
            TensorProduct.map D.retract.toLinearMap D.retract.toLinearMap := by
        simp only [LinearMap.rTensor_def, LinearMap.lTensor_def, ← TensorProduct.map_comp,
          LinearMap.id_comp, LinearMap.comp_id]
      change (D.retract.toLinearMap ∘ₗ (TensorProduct.rid K C).toLinearMap) _ = _
      rw [hnat, LinearMap.comp_apply]
      congr 1
      have hfy := LinearMap.congr_fun hfac (Coalgebra.comul (R := K) y)
      simp only [LinearMap.comp_apply] at hfy
      rw [hfy, CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply D.retract y]
      rfl
    have h2 := LinearMap.congr_fun h1 x
    simp only [LinearMap.comp_apply] at h2
    change D.retract.toLinearMap (D.R b x) = _
    rw [h2]
    refine Finsupp.induction_linear (D.retract x) (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
      simp [map_add, hf₁, hf₂, Finsupp.single_add]) fun v r ↦ by
      rw [show Finsupp.single v r = r • Finsupp.single v (1 : K) by simp,
        map_smul, map_smul, map_smul,
        (Finsupp.isGroupLikeElem_single_one K v).comul_eq_tmul_self,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
      simp only [FunLike.evalLinearMap_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hvb : b = v <;> simp [hvb, Finsupp.smul_single]
  have hRι : ∀ f : GroupLike K C →₀ K, D.R b (D.ι₀ f) = D.ι₀ (Finsupp.single b (f b)) := fun f ↦ by
    refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
      simp [map_add, hf₁, hf₂, Finsupp.single_add]) fun v r ↦ by
      rw [show D.ι₀ (Finsupp.single v r) = r • (v : C) from
        Coalgebra.evalGroupLikeCoalgHom_single K C v r, map_smul]
      have hRv : D.R b (v : C) = (if b = v then (1 : K) else 0) • (v : C) := by
        simp only [D.R_apply, eFn, WithConv.ofConv_toConv,
          v.isGroupLikeElem_val.comul_eq_tmul_self, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, D.retract_groupLike,
          FunLike.evalLinearMap_apply, Finsupp.single_apply, TensorProduct.rid_tmul]
      rw [hRv, smul_smul]
      by_cases hvb : b = v
      · subst hvb; simp [Coalgebra.evalGroupLikeCoalgHom_single]
      · simp [hvb]
  simp only [LinearMap.comp_apply, p₀, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, CoalgHom.comp_apply]
  rw [hδR, hRι]

theorem L_comp_pI (a : GroupLike K C) : D.L a ∘ₗ D.pI = D.pI ∘ₗ D.L a := by
  simp only [pI, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp,
    D.L_comp_p₀]

theorem R_comp_pI (b : GroupLike K C) : D.R b ∘ₗ D.pI = D.pI ∘ₗ D.R b := by
  simp only [pI, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp,
    D.R_comp_p₀]

/-- Reduced comultiplication `Δbar = (pI ⊗ pI) ∘ Δ`. -/
noncomputable def Δbar : C →ₗ[K] C ⊗[K] C :=
  TensorProduct.map D.pI D.pI ∘ₗ Coalgebra.comul (R := K)

/-- Defining equation for `PointedDecomposition.Δbar`. -/
theorem Δbar_def : D.Δbar = TensorProduct.map D.pI D.pI ∘ₗ Coalgebra.comul (R := K) := by rfl

@[simp] theorem Δbar_comp_p₀ : D.Δbar ∘ₗ D.p₀ = 0 := LinearMap.ext fun x ↦ by
  simp only [Δbar, p₀, LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, LinearMap.zero_apply]
  rw [← CoalgHomClass.map_comp_comul_apply (D.ι₀.comp D.retract) x,
    ← CoalgHom.toLinearMap_eq_ofClass, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  change TensorProduct.map (D.pI ∘ₗ D.p₀) (D.pI ∘ₗ D.p₀) (Coalgebra.comul (R := K) x) = 0
  rw [D.pI_comp_p₀, TensorProduct.map_zero_left, LinearMap.zero_apply]

@[simp] theorem Δbar_comp_pI : D.Δbar ∘ₗ D.pI = D.Δbar := by
  rw [pI, LinearMap.comp_sub, LinearMap.comp_id, D.Δbar_comp_p₀, sub_zero]

theorem Δbar_coassoc :
    (TensorProduct.assoc K C C C).toLinearMap ∘ₗ D.Δbar.rTensor C ∘ₗ D.Δbar =
      D.Δbar.lTensor C ∘ₗ D.Δbar := by
  have hL1 : D.Δbar.rTensor C ∘ₗ D.Δbar =
      TensorProduct.map (TensorProduct.map D.pI D.pI) D.pI ∘ₗ
        (Coalgebra.comul (R := K)).rTensor C ∘ₗ Coalgebra.comul (R := K) := by
    have h1 : TensorProduct.map D.Δbar LinearMap.id ∘ₗ TensorProduct.map D.pI D.pI =
        TensorProduct.map (TensorProduct.map D.pI D.pI ∘ₗ Coalgebra.comul (R := K)) D.pI := by
      rw [← TensorProduct.map_comp, D.Δbar_comp_pI, LinearMap.id_comp]; rfl
    calc D.Δbar.rTensor C ∘ₗ D.Δbar
        = (TensorProduct.map D.Δbar LinearMap.id ∘ₗ TensorProduct.map D.pI D.pI) ∘ₗ
            Coalgebra.comul (R := K) := by rw [LinearMap.rTensor_def, Δbar, ← LinearMap.comp_assoc]
      _ = TensorProduct.map (TensorProduct.map D.pI D.pI) D.pI ∘ₗ
            (Coalgebra.comul (R := K)).rTensor C ∘ₗ Coalgebra.comul (R := K) := by
          rw [h1, ← LinearMap.comp_assoc, LinearMap.rTensor_def, ← TensorProduct.map_comp,
            LinearMap.comp_id]
  have hR1 : D.Δbar.lTensor C ∘ₗ D.Δbar =
      TensorProduct.map D.pI (TensorProduct.map D.pI D.pI) ∘ₗ
        (Coalgebra.comul (R := K)).lTensor C ∘ₗ Coalgebra.comul (R := K) := by
    have h1 : TensorProduct.map LinearMap.id D.Δbar ∘ₗ TensorProduct.map D.pI D.pI =
        TensorProduct.map D.pI (TensorProduct.map D.pI D.pI ∘ₗ Coalgebra.comul (R := K)) := by
      rw [← TensorProduct.map_comp, D.Δbar_comp_pI, LinearMap.id_comp]; rfl
    calc D.Δbar.lTensor C ∘ₗ D.Δbar
        = (TensorProduct.map LinearMap.id D.Δbar ∘ₗ TensorProduct.map D.pI D.pI) ∘ₗ
            Coalgebra.comul (R := K) := by rw [LinearMap.lTensor_def, Δbar, ← LinearMap.comp_assoc]
      _ = TensorProduct.map D.pI (TensorProduct.map D.pI D.pI) ∘ₗ
            (Coalgebra.comul (R := K)).lTensor C ∘ₗ Coalgebra.comul (R := K) := by
          rw [h1, ← LinearMap.comp_assoc, LinearMap.lTensor_def, ← TensorProduct.map_comp,
            LinearMap.comp_id]
  rw [hL1, hR1, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  have hnat : (TensorProduct.assoc K C C C).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map D.pI D.pI) D.pI =
      TensorProduct.map D.pI (TensorProduct.map D.pI D.pI) ∘ₗ
        (TensorProduct.assoc K C C C).toLinearMap := by
    refine TensorProduct.ext' fun t z ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add t₁ t₂ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
  rw [hnat, LinearMap.comp_assoc, LinearMap.comp_assoc, Coalgebra.coassoc]

theorem L_rTensor_comul (a : GroupLike K C) :
    (D.L a).rTensor C ∘ₗ Coalgebra.comul (R := K) = Coalgebra.comul (R := K) ∘ₗ D.L a := by
  have h := (Coalgebra.rightComodEndOfDual (D.eFn a)).map_coact
  rw [LinearMap.rTensor_def]
  simpa only [L, TauCeti.Comodule.instSelf_coact] using h

theorem R_lTensor_comul (b : GroupLike K C) :
    (D.R b).lTensor C ∘ₗ Coalgebra.comul (R := K) = Coalgebra.comul (R := K) ∘ₗ D.R b := by
  have h := (Coalgebra.leftComodEndOfDual (D.eFn b)).map_lcoact'
  simpa only [R, Coalgebra.LeftComodule.lcoact_self] using h

theorem R_rTensor_comul_eq_L_lTensor_comul (c : GroupLike K C) :
    (D.R c).rTensor C ∘ₗ Coalgebra.comul (R := K) =
      (D.L c).lTensor C ∘ₗ Coalgebra.comul (R := K) := by
  have hR_eq : D.R c = (TensorProduct.rid K C).toLinearMap ∘ₗ
      (D.eFn c).ofConv.lTensor C ∘ₗ Coalgebra.comul (R := K) := LinearMap.ext fun x ↦ by
    simp only [D.R_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hL_eq : D.L c = (TensorProduct.lid K C).toLinearMap ∘ₗ
      (D.eFn c).ofConv.rTensor C ∘ₗ Coalgebra.comul (R := K) := LinearMap.ext fun x ↦ by
    simp only [D.L_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h1 : (D.R c).rTensor C ∘ₗ Coalgebra.comul (R := K) =
      ((TensorProduct.rid K C).toLinearMap.rTensor C ∘ₗ
        ((D.eFn c).ofConv.lTensor C).rTensor C) ∘ₗ
          (Coalgebra.comul (R := K)).rTensor C ∘ₗ Coalgebra.comul (R := K) := by
    rw [hR_eq, LinearMap.rTensor_comp, LinearMap.rTensor_comp]
    simp only [LinearMap.comp_assoc]
  have h2 : (D.L c).lTensor C ∘ₗ Coalgebra.comul (R := K) =
      ((TensorProduct.lid K C).toLinearMap.lTensor C ∘ₗ
        ((D.eFn c).ofConv.rTensor C).lTensor C) ∘ₗ
          (Coalgebra.comul (R := K)).lTensor C ∘ₗ Coalgebra.comul (R := K) := by
    rw [hL_eq, LinearMap.lTensor_comp, LinearMap.lTensor_comp]
    simp only [LinearMap.comp_assoc]
  have hmid : (TensorProduct.rid K C).toLinearMap.rTensor C ∘ₗ
        ((D.eFn c).ofConv.lTensor C).rTensor C =
      ((TensorProduct.lid K C).toLinearMap.lTensor C ∘ₗ
        ((D.eFn c).ofConv.rTensor C).lTensor C) ∘ₗ
          (TensorProduct.assoc K C C C).toLinearMap := by
    refine TensorProduct.ext' fun t z ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [TensorProduct.smul_tmul]
    | add t₁ t₂ ht₁ ht₂ => simp [TensorProduct.add_tmul, map_add, ht₁, ht₂]
  rw [h1, h2, hmid, LinearMap.comp_assoc, Coalgebra.coassoc]

theorem L_rTensor_Δbar (a : GroupLike K C) : (D.L a).rTensor C ∘ₗ D.Δbar = D.Δbar ∘ₗ D.L a := by
  simp only [Δbar, ← LinearMap.comp_assoc]
  have h1 : (D.L a).rTensor C ∘ₗ TensorProduct.map D.pI D.pI =
      TensorProduct.map D.pI D.pI ∘ₗ (D.L a).rTensor C := by
    rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, D.L_comp_pI]
  rw [h1, LinearMap.comp_assoc, D.L_rTensor_comul, ← LinearMap.comp_assoc]

theorem R_lTensor_Δbar (b : GroupLike K C) : (D.R b).lTensor C ∘ₗ D.Δbar = D.Δbar ∘ₗ D.R b := by
  simp only [Δbar, ← LinearMap.comp_assoc]
  have h1 : (D.R b).lTensor C ∘ₗ TensorProduct.map D.pI D.pI =
      TensorProduct.map D.pI D.pI ∘ₗ (D.R b).lTensor C := by
    rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, D.R_comp_pI]
  rw [h1, LinearMap.comp_assoc, D.R_lTensor_comul, ← LinearMap.comp_assoc]

theorem R_rTensor_Δbar_eq_L_lTensor_Δbar (c : GroupLike K C) :
    (D.R c).rTensor C ∘ₗ D.Δbar = (D.L c).lTensor C ∘ₗ D.Δbar := by
  simp only [Δbar, ← LinearMap.comp_assoc]
  have h1 : (D.R c).rTensor C ∘ₗ TensorProduct.map D.pI D.pI =
      TensorProduct.map D.pI D.pI ∘ₗ (D.R c).rTensor C := by
    rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, D.R_comp_pI]
  have h2 : (D.L c).lTensor C ∘ₗ TensorProduct.map D.pI D.pI =
      TensorProduct.map D.pI D.pI ∘ₗ (D.L c).lTensor C := by
    rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, D.L_comp_pI]
  rw [h1, h2, LinearMap.comp_assoc, LinearMap.comp_assoc, D.R_rTensor_comul_eq_L_lTensor_comul]

/-- `(a, b)`-weight subspace `I_{a, b} = {x ∈ I | L a x = x ∧ R b x = x}`. -/
noncomputable def Iab (a b : GroupLike K C) : Submodule K C where
  carrier := {x : C | x ∈ D.I ∧ D.L a x = x ∧ D.R b x = x}
  add_mem' hx hy := ⟨D.I.add_mem hx.1 hy.1, by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  zero_mem' := ⟨zero_mem D.I, map_zero _, map_zero _⟩
  smul_mem' r _ hx := ⟨D.I.smul_mem r hx.1, by simp [hx.2.1], by simp [hx.2.2]⟩

/-- Membership characterization for `PointedDecomposition.Iab`. -/
@[simp] theorem mem_Iab_iff {a b : GroupLike K C} {x : C} :
    x ∈ D.Iab a b ↔ x ∈ D.I ∧ D.L a x = x ∧ D.R b x = x := Iff.rfl

/-- Degree-`1` weight subspace `I1_{a, b} = I_{a, b} ⊓ C_1`. -/
noncomputable def I1ab (a b : GroupLike K C) : Submodule K C :=
  D.Iab a b ⊓ (Coalgebra.coradicalFiltration K C 1).toSubmodule

/-- Membership characterization for `PointedDecomposition.I1ab`. -/
@[simp] theorem mem_I1ab_iff {a b : GroupLike K C} {x : C} :
    x ∈ D.I1ab a b ↔ x ∈ D.Iab a b ∧ x ∈ (Coalgebra.coradicalFiltration K C 1).toSubmodule :=
  Submodule.mem_inf

/-- Gabriel quiver of the pointed coalgebra `C` on vertex type `GroupLike K C`: arrows from `a` to
`b` index a chosen `K`-basis of `I1_{a, b}`. -/
@[instance_reducible]
noncomputable def gabrielQuiver : Quiver.{v} (GroupLike K C) :=
  ⟨fun a b ↦ Module.Basis.ofVectorSpaceIndex K (D.I1ab a b)⟩

/-- Chosen `K`-basis of `I1_{a, b}` indexed by arrows `a ⟶ b` in `D.gabrielQuiver`. -/
noncomputable def arrowBasis (a b : GroupLike K C) :
    Module.Basis (@Quiver.Hom _ D.gabrielQuiver a b) K (D.I1ab a b) :=
  Module.Basis.ofVectorSpace K (D.I1ab a b)

/-- Linear projection `I_{a, b} →ₗ[K] I1_{a, b}` fixing `I1_{a, b}`. -/
noncomputable def arrowProj (a b : GroupLike K C) : D.Iab a b →ₗ[K] D.I1ab a b := by
  let S : Submodule K (D.Iab a b) := (D.I1ab a b).comap (D.Iab a b).subtype
  have hT := Submodule.exists_isCompl S
  let pS : D.Iab a b →ₗ[K] S := Submodule.projectionOnto S hT.choose hT.choose_spec
  let eS : S →ₗ[K] D.I1ab a b :=
    { toFun := fun u ↦ ⟨u.val.val, u.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact eS.comp pS

theorem arrowProj_apply_of_mem (a b : GroupLike K C) (x : D.I1ab a b) :
    D.arrowProj a b ⟨x.val, (D.mem_I1ab_iff.mp x.property).1⟩ = x := by
  classical
  apply Subtype.ext
  dsimp only [arrowProj, LinearMap.comp_apply]
  let S : Submodule K (D.Iab a b) := (D.I1ab a b).comap (D.Iab a b).subtype
  have hT := Submodule.exists_isCompl S
  have hxS : (⟨x.val, (D.mem_I1ab_iff.mp x.property).1⟩ : D.Iab a b) ∈ S := x.property
  change (Submodule.projectionOnto S hT.choose hT.choose_spec
    ⟨x.val, (D.mem_I1ab_iff.mp x.property).1⟩ : D.Iab a b).val = x.val
  have hfix := Submodule.projectionOnto_apply_left hT.choose_spec
    ⟨⟨x.val, (D.mem_I1ab_iff.mp x.property).1⟩, hxS⟩
  exact congrArg (fun u : S ↦ u.val.val) hfix

/-- Component arrow map `I_{a, b} →ₗ[K] PathCoalgebra K (GroupLike K C)` on `D.gabrielQuiver`. -/
noncomputable def fab (a b : GroupLike K C) :
    D.Iab a b →ₗ[K] @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver :=
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  (Finsupp.linearCombination K (fun e : a ⟶ b ↦ ofArrow K e)) ∘ₗ
    (D.arrowBasis a b).repr.toLinearMap ∘ₗ D.arrowProj a b

/-- Evaluation formula for `PointedDecomposition.fab`. -/
theorem fab_apply (a b : GroupLike K C) (u : D.Iab a b) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    D.fab a b u = Finsupp.linearCombination K (fun e : a ⟶ b ↦ ofArrow K e)
      ((D.arrowBasis a b).repr (D.arrowProj a b u)) := by rfl

/-- Weight projector `Pab a b : C →ₗ[K] Iab a b` sending `x ↦ L a (R b (pI x))`. -/
noncomputable def Pab (a b : GroupLike K C) : C →ₗ[K] D.Iab a b where
  toFun x := ⟨D.L a (D.R b (D.pI x)), by
    classical
    refine ⟨?_, ?_, ?_⟩
    · have h1 : D.L a (D.R b (D.pI x)) = D.pI (D.L a (D.R b x)) := by
        have hL := LinearMap.congr_fun (D.L_comp_pI a) (D.R b x)
        have hR := LinearMap.congr_fun (D.R_comp_pI b) x
        simp only [LinearMap.comp_apply] at hL hR
        rw [hR, hL]
      rw [h1]; exact D.pI_mem_I _
    · have h := LinearMap.congr_fun (D.L_comp_L a a) (D.R b (D.pI x))
      simpa using h
    · have hcomm := LinearMap.congr_fun (D.L_comp_R_comm a b) (D.R b (D.pI x))
      have hRRb := LinearMap.congr_fun (D.R_comp_R b b) (D.pI x)
      simp only [LinearMap.comp_apply, ↓reduceIte] at hcomm hRRb
      rw [← hcomm, hRRb]⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- Underlying value of `PointedDecomposition.Pab`. -/
@[simp] theorem Pab_val (a b : GroupLike K C) (x : C) :
    (D.Pab a b x : C) = D.L a (D.R b (D.pI x)) := by rfl

/-- Underlying function of the degree-`1` arrow map `f₁`. -/
private noncomputable def f₁Fun (x : C) :
    @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver :=
  ∑ p ∈ (D.lam₀ (D.pI x)).support ×ˢ (D.ρ₀ (D.pI x)).support, D.fab p.1 p.2 (D.Pab p.1 p.2 x)

private lemma f₁Fun_eq_sum (x : C) (SA SB : Finset (GroupLike K C))
    (hSA : (D.lam₀ (D.pI x)).support ⊆ SA) (hSB : (D.ρ₀ (D.pI x)).support ⊆ SB) :
    D.f₁Fun x = ∑ a ∈ SA, ∑ b ∈ SB, D.fab a b (D.Pab a b x) := by
  dsimp only [f₁Fun]
  rw [← Finset.sum_product']
  refine Finset.sum_subset (Finset.product_subset_product hSA hSB) fun ⟨a, b⟩ _ hnot ↦ ?_
  have hzero : D.Pab a b x = 0 := by
    rw [Finset.mem_product, not_and_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff,
      D.lam₀_apply, D.ρ₀_apply] at hnot
    apply Subtype.ext
    rcases hnot with ha | hb
    · change D.L a (D.R b (D.pI x)) = 0
      have hcomm := LinearMap.congr_fun (D.L_comp_R_comm a b) (D.pI x)
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, ha, map_zero]
    · change D.L a (D.R b (D.pI x)) = 0; rw [hb, map_zero]
  rw [hzero, map_zero]

/-- Degree-`1` arrow map `f₁ : C →ₗ[K] PathCoalgebra K (GroupLike K C)` on `D.gabrielQuiver`. -/
noncomputable def f₁ : C →ₗ[K] @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver where
  toFun := D.f₁Fun
  map_add' x y := by
    classical
    let SA := (D.lam₀ (D.pI x)).support ∪ (D.lam₀ (D.pI y)).support ∪
      (D.lam₀ (D.pI (x + y))).support
    let SB := (D.ρ₀ (D.pI x)).support ∪ (D.ρ₀ (D.pI y)).support ∪ (D.ρ₀ (D.pI (x + y))).support
    rw [D.f₁Fun_eq_sum (x + y) SA SB Finset.subset_union_right Finset.subset_union_right,
      D.f₁Fun_eq_sum x SA SB (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_left.trans Finset.subset_union_left),
      D.f₁Fun_eq_sum y SA SB (Finset.subset_union_right.trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_left)]
    simp_rw [map_add, Finset.sum_add_distrib]
  map_smul' r x := by
    classical
    let SA := (D.lam₀ (D.pI x)).support ∪ (D.lam₀ (D.pI (r • x))).support
    let SB := (D.ρ₀ (D.pI x)).support ∪ (D.ρ₀ (D.pI (r • x))).support
    rw [D.f₁Fun_eq_sum (r • x) SA SB Finset.subset_union_right Finset.subset_union_right,
      D.f₁Fun_eq_sum x SA SB Finset.subset_union_left Finset.subset_union_left]
    simp_rw [map_smul, Finset.smul_sum, RingHom.id_apply]

theorem f₁_eq_sum (x : C) (SA SB : Finset (GroupLike K C))
    (hSA : (D.lam₀ (D.pI x)).support ⊆ SA) (hSB : (D.ρ₀ (D.pI x)).support ⊆ SB) :
    D.f₁ x = ∑ a ∈ SA, ∑ b ∈ SB, D.fab a b (D.Pab a b x) :=
  D.f₁Fun_eq_sum x SA SB hSA hSB

theorem f₁_comp_p₀ : D.f₁ ∘ₗ D.p₀ = 0 := LinearMap.ext fun x ↦ by
  change D.f₁Fun (D.p₀ x) = 0
  have h0 : D.pI (D.p₀ x) = 0 := LinearMap.congr_fun D.pI_comp_p₀ x
  simp [f₁Fun, h0]

theorem f₁_comp_pI : D.f₁ ∘ₗ D.pI = D.f₁ := LinearMap.ext fun x ↦ by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  have h0 : D.f₁ (D.p₀ x) = 0 := LinearMap.congr_fun D.f₁_comp_p₀ x
  simp only [LinearMap.comp_apply, pI, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h0,
    sub_zero]

theorem f₁_mem_grade_one (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    D.f₁ x ∈ grade K (GroupLike K C) 1 := by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  change Finsupp.linearCombination K (fun e : p.1 ⟶ p.2 ↦ ofArrow K e) _ ∈
    grade K (GroupLike K C) 1
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (ofArrow_mem_grade_one e)

theorem f₁_L (a : GroupLike K C) (x : C) :
    D.f₁ (D.L a x) = ∑ b ∈ (D.ρ₀ (D.pI x)).support, D.fab a b (D.Pab a b x) := by
  classical
  let SA := insert a (D.lam₀ (D.pI (D.L a x))).support
  let SB := (D.ρ₀ (D.pI (D.L a x))).support ∪ (D.ρ₀ (D.pI x)).support
  rw [D.f₁_eq_sum (D.L a x) SA SB (Finset.subset_insert _ _) Finset.subset_union_left]
  rw [Finset.sum_eq_single a]
  · have hPa : ∀ b : GroupLike K C, D.Pab a b (D.L a x) = D.Pab a b x := fun b ↦ Subtype.ext (by
      change D.L a (D.R b (D.pI (D.L a x))) = D.L a (D.R b (D.pI x))
      have h1 := LinearMap.congr_fun (D.L_comp_pI a) x
      have h2 := LinearMap.congr_fun (D.L_comp_R_comm a b) (D.pI x)
      have h2' := LinearMap.congr_fun (D.L_comp_R_comm a b) (D.L a (D.pI x))
      have h3 := LinearMap.congr_fun (D.L_comp_L a a) (D.pI x)
      simp only [LinearMap.comp_apply, ↓reduceIte] at h1 h2 h2' h3
      rw [← h1, h2', h3, ← h2])
    simp_rw [hPa]
    symm
    refine Finset.sum_subset Finset.subset_union_right fun b _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff, D.ρ₀_apply] at hnot
    have hz : D.Pab a b x = 0 := Subtype.ext (by
      change D.L a (D.R b (D.pI x)) = 0; rw [hnot, map_zero])
    rw [hz, map_zero]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hz : D.Pab a' b (D.L a x) = 0 := Subtype.ext (by
      change D.L a' (D.R b (D.pI (D.L a x))) = 0
      have h1 := LinearMap.congr_fun (D.L_comp_pI a) x
      have h3 := LinearMap.congr_fun (D.L_comp_R_comm a' b) (D.L a (D.pI x))
      have h4 := LinearMap.congr_fun (D.L_comp_L a' a) (D.pI x)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ha', ↓reduceIte] at h1 h3 h4
      rw [← h1, h3, h4, map_zero])
    rw [hz, map_zero]
  · intro ha; exact absurd (Finset.mem_insert_self _ _) ha

theorem f₁_R (b : GroupLike K C) (x : C) :
    D.f₁ (D.R b x) = ∑ a ∈ (D.lam₀ (D.pI x)).support, D.fab a b (D.Pab a b x) := by
  classical
  let SA := (D.lam₀ (D.pI (D.R b x))).support ∪ (D.lam₀ (D.pI x)).support
  let SB := insert b (D.ρ₀ (D.pI (D.R b x))).support
  rw [D.f₁_eq_sum (D.R b x) SA SB Finset.subset_union_left (Finset.subset_insert _ _)]
  have hPb : ∀ a : GroupLike K C, D.Pab a b (D.R b x) = D.Pab a b x := fun a ↦ Subtype.ext (by
    change D.L a (D.R b (D.pI (D.R b x))) = D.L a (D.R b (D.pI x))
    have h1 := LinearMap.congr_fun (D.R_comp_pI b) x
    have h2 := LinearMap.congr_fun (D.R_comp_R b b) (D.pI x)
    simp only [LinearMap.comp_apply, ↓reduceIte] at h1 h2
    rw [← h1, h2])
  trans ∑ a ∈ SA, D.fab a b (D.Pab a b x)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · rw [hPb]
    · intro b' _ hb'
      have hz : D.Pab a b' (D.R b x) = 0 := Subtype.ext (by
        change D.L a (D.R b' (D.pI (D.R b x))) = 0
        have h1 := LinearMap.congr_fun (D.R_comp_pI b) x
        have h2 := LinearMap.congr_fun (D.R_comp_R b' b) (D.pI x)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, hb', ↓reduceIte] at h1 h2
        rw [← h1, h2, map_zero])
      rw [hz, map_zero]
    · intro hb; exact absurd (Finset.mem_insert_self _ _) hb
  · symm
    refine Finset.sum_subset Finset.subset_union_right fun a _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff, D.lam₀_apply] at hnot
    have hz : D.Pab a b x = 0 := Subtype.ext (by
      change D.L a (D.R b (D.pI x)) = 0
      have hcomm := LinearMap.congr_fun (D.L_comp_R_comm a b) (D.pI x)
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, hnot, map_zero])
    rw [hz, map_zero]

theorem pathConcat_f₁_ofVertex [DecidableEq (GroupLike K C)] (x : C) (c : GroupLike K C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    pathConcat (K := K) (D.f₁ x) (ofVertex K c) = D.f₁ (D.R c x) := by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  rw [D.f₁_eq_sum x (D.lam₀ (D.pI x)).support (D.ρ₀ (D.pI x)).support le_rfl le_rfl, D.f₁_R c x]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfab_concat : ∀ (b : GroupLike K C) (u : D.Iab a b),
      pathConcat (K := K) (D.fab a b u) (ofVertex K c) =
        if b = c then D.fab a b u else 0 := fun b u ↦ by
    change pathConcat (K := K) (Finsupp.linearCombination K (fun e : a ⟶ b ↦ ofArrow K e)
      ((D.arrowBasis a b).repr (D.arrowProj a b u))) (ofVertex K c) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
    by_cases hbc : b = c
    · subst hbc; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [map_smul, pathConcat_ofArrow_ofVertex]
    · simp only [hbc, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp [map_smul, pathConcat_ofArrow_ofVertex, hbc]
  simp_rw [hfab_concat]
  by_cases hc : c ∈ (D.ρ₀ (D.pI x)).support
  · simp [Finset.sum_ite_eq', hc]
  · simp only [Finset.sum_ite_eq', hc, ↓reduceIte]
    rw [Finsupp.notMem_support_iff, D.ρ₀_apply] at hc
    have hz : D.Pab a c x = 0 := Subtype.ext (by
      change D.L a (D.R c (D.pI x)) = 0; rw [hc, map_zero])
    rw [hz, map_zero]

/-- Degree-`0` vertex component `F0 = vertexIncl ∘ δ : C →ₗ[K] PathCoalgebra K (GroupLike K C)`. -/
noncomputable def F0 : C →ₗ[K] @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver :=
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  (vertexIncl K (GroupLike K C)).toLinearMap ∘ₗ D.retract.toLinearMap

/-- Defining equation for `PointedDecomposition.F0`. -/
theorem F0_def :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    D.F0 = ((vertexIncl K (GroupLike K C)).comp D.retract).toLinearMap := by rfl

/-- Evaluation formula for `PointedDecomposition.F0`. -/
theorem F0_apply (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    D.F0 x = vertexIncl K (GroupLike K C) (D.retract x) := by rfl

theorem F0_tensor_comul (G : C →ₗ[K] @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    TensorProduct.map D.F0 G (Coalgebra.comul (R := K) x) =
      ∑ a ∈ (D.lam₀ x).support, ofVertex K a ⊗ₜ[K] G (D.L a x) := by
  let _ := Classical.decEq (GroupLike K C)
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  have hfs : ∀ t : (GroupLike K C →₀ K) ⊗[K] C,
      TensorProduct.map (vertexIncl K (GroupLike K C)).toLinearMap G t =
        ((Finsupp.mapRange.linearMap (TensorProduct.lid K C).toLinearMap)
          (TensorProduct.finsuppLeft K K K C (GroupLike K C) t)).sum fun a y ↦
            ofVertex K a ⊗ₜ[K] G y := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul f y =>
      refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
        rw [TensorProduct.add_tmul, map_add, map_add, map_add,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [TensorProduct.tmul_add]),
          hf₁, hf₂]) fun a r ↦ by
        simp [TensorProduct.finsuppLeft_apply_tmul, vertexIncl_single, TensorProduct.smul_tmul]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add, map_add,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [TensorProduct.tmul_add]),
        ht₁, ht₂]
  have h1 := hfs (D.retract.toLinearMap.rTensor C (Coalgebra.comul (R := K) x))
  have hL : TensorProduct.map (vertexIncl K (GroupLike K C)).toLinearMap G
      (D.retract.toLinearMap.rTensor C (Coalgebra.comul (R := K) x)) =
      TensorProduct.map D.F0 G (Coalgebra.comul (R := K) x) := by
    rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    rfl
  rw [hL] at h1
  change TensorProduct.map D.F0 G (Coalgebra.comul (R := K) x) =
    (D.lam₀ x).sum (fun a y ↦ ofVertex K a ⊗ₜ[K] G y) at h1
  simpa [Finsupp.sum, D.lam₀_apply] using h1

theorem tensor_F0_comul (G : C →ₗ[K] @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    TensorProduct.map G D.F0 (Coalgebra.comul (R := K) x) =
      ∑ b ∈ (D.ρ₀ x).support, G (D.R b x) ⊗ₜ[K] ofVertex K b := by
  let _ := Classical.decEq (GroupLike K C)
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  have hfs : ∀ t : C ⊗[K] (GroupLike K C →₀ K),
      TensorProduct.map G (vertexIncl K (GroupLike K C)).toLinearMap t =
        ((Finsupp.mapRange.linearMap (TensorProduct.rid K C).toLinearMap)
          (TensorProduct.finsuppRight K K C K (GroupLike K C) t)).sum fun b y ↦
            G y ⊗ₜ[K] ofVertex K b := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul y f =>
      refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ hf₁ hf₂ ↦ by
        rw [TensorProduct.tmul_add, map_add, map_add, map_add,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [TensorProduct.add_tmul]),
          hf₁, hf₂]) fun b r ↦ by
        simp [TensorProduct.finsuppRight_apply_tmul, vertexIncl_single, TensorProduct.smul_tmul]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add, map_add,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [TensorProduct.add_tmul]),
        ht₁, ht₂]
  have h1 := hfs (D.retract.toLinearMap.lTensor C (Coalgebra.comul (R := K) x))
  have hL : TensorProduct.map G (vertexIncl K (GroupLike K C)).toLinearMap
      (D.retract.toLinearMap.lTensor C (Coalgebra.comul (R := K) x)) =
      TensorProduct.map G D.F0 (Coalgebra.comul (R := K) x) := by
    rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    rfl
  rw [hL] at h1
  change TensorProduct.map G D.F0 (Coalgebra.comul (R := K) x) =
    (D.ρ₀ x).sum (fun b y ↦ G y ⊗ₜ[K] ofVertex K b) at h1
  simpa [Finsupp.sum, D.ρ₀_apply] using h1

/-- Deconcatenation law for `f₁`. -/
theorem comul_f₁ (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    Coalgebra.comul (R := K) (D.f₁ x) =
      TensorProduct.map D.F0 D.f₁ (Coalgebra.comul (R := K) x) +
        TensorProduct.map D.f₁ D.F0 (Coalgebra.comul (R := K) x) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  have hsum_eq : Coalgebra.comul (R := K) (D.f₁ x) =
      ∑ a ∈ (D.lam₀ (D.pI x)).support, ofVertex K a ⊗ₜ[K] D.f₁ (D.L a x) +
        ∑ b ∈ (D.ρ₀ (D.pI x)).support, D.f₁ (D.R b x) ⊗ₜ[K] ofVertex K b := by
    rw [D.f₁_eq_sum x (D.lam₀ (D.pI x)).support (D.ρ₀ (D.pI x)).support le_rfl le_rfl, map_sum]
    have hterm : ∀ (a b : GroupLike K C) (u : D.Iab a b),
        Coalgebra.comul (R := K) (D.fab a b u) =
          ofVertex K a ⊗ₜ[K] D.fab a b u + D.fab a b u ⊗ₜ[K] ofVertex K b := fun a b u ↦ by
      simp only [fab, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.linearCombination_apply, Finsupp.sum]
      rw [map_sum, TensorProduct.tmul_sum, TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [map_smul, comul_ofArrow, smul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp_rw [map_sum, hterm, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [D.f₁_L a x, TensorProduct.tmul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [D.f₁_R b x, TensorProduct.sum_tmul]
  rw [hsum_eq, D.F0_tensor_comul, D.tensor_F0_comul]
  have h1 : ∑ a ∈ (D.lam₀ (D.pI x)).support, ofVertex K a ⊗ₜ[K] D.f₁ (D.L a x) =
      ∑ a ∈ (D.lam₀ x).support, ofVertex K a ⊗ₜ[K] D.f₁ (D.L a x) := by
    let S := (D.lam₀ (D.pI x)).support ∪ (D.lam₀ x).support
    have hL0 : ∀ a, a ∉ (D.lam₀ (D.pI x)).support → D.f₁ (D.L a x) = 0 := fun a ha ↦ by
      rw [Finsupp.notMem_support_iff, D.lam₀_apply] at ha
      have hcomp := LinearMap.congr_fun (D.L_comp_pI a) x
      simp only [LinearMap.comp_apply] at hcomp
      have hf := LinearMap.congr_fun D.f₁_comp_pI (D.L a x)
      simp only [LinearMap.comp_apply] at hf
      rw [← hf, ← hcomp, ha, map_zero]
    have hL0' : ∀ a, a ∉ (D.lam₀ x).support → D.f₁ (D.L a x) = 0 := fun a ha ↦ by
      rw [Finsupp.notMem_support_iff, D.lam₀_apply] at ha
      rw [ha, map_zero]
    trans ∑ a ∈ S, ofVertex K a ⊗ₜ[K] D.f₁ (D.L a x)
    · exact Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ by
        rw [hL0 a ha, TensorProduct.tmul_zero]
    · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ by
        rw [hL0' a ha, TensorProduct.tmul_zero]).symm
  have h2 : ∑ b ∈ (D.ρ₀ (D.pI x)).support, D.f₁ (D.R b x) ⊗ₜ[K] ofVertex K b =
      ∑ b ∈ (D.ρ₀ x).support, D.f₁ (D.R b x) ⊗ₜ[K] ofVertex K b := by
    let S := (D.ρ₀ (D.pI x)).support ∪ (D.ρ₀ x).support
    have hR0 : ∀ b, b ∉ (D.ρ₀ (D.pI x)).support → D.f₁ (D.R b x) = 0 := fun b hb ↦ by
      rw [Finsupp.notMem_support_iff, D.ρ₀_apply] at hb
      have hcomp := LinearMap.congr_fun (D.R_comp_pI b) x
      simp only [LinearMap.comp_apply] at hcomp
      have hf := LinearMap.congr_fun D.f₁_comp_pI (D.R b x)
      simp only [LinearMap.comp_apply] at hf
      rw [← hf, ← hcomp, hb, map_zero]
    have hR0' : ∀ b, b ∉ (D.ρ₀ x).support → D.f₁ (D.R b x) = 0 := fun b hb ↦ by
      rw [Finsupp.notMem_support_iff, D.ρ₀_apply] at hb
      rw [hb, map_zero]
    trans ∑ b ∈ S, D.f₁ (D.R b x) ⊗ₜ[K] ofVertex K b
    · exact Finset.sum_subset Finset.subset_union_left fun b _ hb ↦ by
        rw [hR0 b hb, TensorProduct.zero_tmul]
    · exact (Finset.sum_subset Finset.subset_union_right fun b _ hb ↦ by
        rw [hR0' b hb, TensorProduct.zero_tmul]).symm
  rw [h1, h2]

/-- Arrow-prefix deconcatenation identity lifted to `f₁ u · z`. -/
theorem comul_pathConcat_f₁ [DecidableEq (GroupLike K C)] (u : C)
    (z : @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    Coalgebra.comul (R := K) (pathConcat (K := K) (D.f₁ u) z) =
      leftStart (K := K) (pathConcat (K := K) (D.f₁ u) z) +
        (pathConcat (K := K) (D.f₁ u)).rTensor (PathCoalgebra K (GroupLike K C))
          (Coalgebra.comul (R := K) z) := by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  have hgen : ∀ w ∈ grade K (GroupLike K C) 1,
      Coalgebra.comul (R := K) (pathConcat (K := K) w z) =
        leftStart (K := K) (pathConcat (K := K) w z) +
          (pathConcat (K := K) w).rTensor (PathCoalgebra K (GroupLike K C))
            (Coalgebra.comul (R := K) z) := fun w hw ↦ by
    rw [grade_def] at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨a, b, p⟩, hp, rfl⟩
      have hp' : p.length = 1 := hp
      rw [basis_apply]
      cases p with
      | nil => simp at hp'
      | cons p' e =>
        cases p' with
        | nil => exact comul_pathConcat_ofArrow e z
        | cons _ _ => simp at hp'
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ => simp [map_add, LinearMap.rTensor_add, h₁, h₂]; abel
    | smul r w₁ _ h₁ => simp [map_smul, LinearMap.rTensor_smul, h₁, smul_add]
  exact hgen (D.f₁ u) (D.f₁_mem_grade_one u)

end PointedDecomposition

end WeightDecomposition

end Quiver.PathCoalgebra
