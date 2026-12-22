module

public import Mathlib.Topology.UniformSpace.Path
public import TauCeti.Topology.Homotopy.Path
public import TauCeti.Topology.Path.Map
public import TauCeti.Topology.PathSpace.Loop

/-!
# Relative Functoriality, Subpath–Truncation Reparametrization, and Path Spaces

This module develops three foundational aspects of continuous paths in topological and uniform
spaces:

1. **Relative functoriality and finite concatenation traces**: `Path.map'` (transporting a path
   along a map continuous only on its trace, extending `TauCeti.Topology.Path.Map`) commutes with
   real extensions, constant paths, reversals, binary and finite concatenations (`Path.concat`),
   endpoint-fixing reparametrizations, affine subpaths (`Path.subpath`), and real truncations
   (`Path.truncate`, `Path.truncateOfLE`); affine subpaths also commute with binary products,
   indexed products, and reparametrization composition.
2. **Asymmetric reparametrization equivalence of subpaths and truncations**: the clipped affine
   map `unitInterval.truncateReparam` exhibits every ordered truncation `γ.truncateOfLE h`
   (`0 ≤ t₀ ≤ t₁ ≤ 1`) as an explicit monotone endpoint-fixing reparametrization of
   `γ.subpath t₀ t₁`, yielding range equality `Set.range (γ.truncateOfLE h) = γ '' Set.Icc t₀ t₁`
   and an explicit relative path homotopy, while for injective `γ` and `t₀ < t₁` a reverse
   endpoint-fixing reparametrization exists if and only if `t₀ = 0 ∧ t₁ = 1`.
3. **Functorial pushforwards and structural homeomorphisms on path spaces**: bundled continuous
   pushforwards `ContinuousMap.pathMap` (compatible with `ContinuousMap.loopMap` and uniformly
   continuous when the underlying map is uniformly continuous), `Homeomorph.pathCongr`,
   `Path.symmHomeomorph`, `Path.symmUniformEquiv`, `Path.castHomeomorph`, `Path.prodHomeomorph`,
   and `Path.piHomeomorph`.

## Main declarations

- `Path.range_map'`, `Path.range_map`, `Path.extend_map'`, `Path.map'_refl`,
  `Path.map'_symm`, `Path.map'_trans`, `Path.map'_reparam`, `Path.map'_subpath`,
  `Path.map'_truncate`, `Path.map'_truncateOfLE`, `Path.map'_id`, `Path.map'_map'`,
  `Path.map_subpath`, `Path.map_truncate`, `Path.map_truncateOfLE`: relative and global
  functoriality of path operations.
- `Path.concat_range`, `Path.concat_range_of_neZero`, `Path.subset_concat_range`,
  `Path.map_concat`, `Path.map'_concat`,
  `Path.prod_subpath`, `Path.pi_subpath`, `Path.reparam_reparam`, `Path.symm_reparam`: finite
  concatenation traces and subpath/reparametrization identities.
- `unitInterval.truncateReparam`, `Path.subpath_reparam_truncateReparam`,
  `Path.subpath_apply_truncateReparam`,
  `Path.range_truncateOfLE_coe`, `Path.subpathHomotopyTruncateOfLE`,
  `Path.homotopic_subpath_truncateOfLE`, `Path.exists_reparam_truncateOfLE_eq_subpath_iff`:
  clipped affine truncation reparametrization and sharp converse obstruction.
- `ContinuousMap.pathMap`, `Path.uniformContinuous_map`, `Homeomorph.pathCongr`,
  `Path.symmHomeomorph`, `Path.symmUniformEquiv`, `Path.castHomeomorph`, `Path.prodHomeomorph`,
  `Path.piHomeomorph`: path-space functorial maps and structural homeomorphisms.
-/

@[expose] public section

open Function Set
open scoped Topology Uniformity unitInterval

namespace Path

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x y z : X}

/-- The trace of `γ.map' h` equals the image of the trace of `γ` under `f`. -/
theorem range_map' (γ : Path x y) {f : X → Y} (h : ContinuousOn f (range γ)) :
    range (γ.map' h) = f '' range γ := by
  rw [map'_coe, range_comp]

/-- The trace of `γ.map hf` equals the image of the trace of `γ` under `f`. -/
theorem range_map (γ : Path x y) {f : X → Y} (hf : Continuous f) :
    range (γ.map hf) = f '' range γ := by
  rw [map_coe, range_comp]

/-- Pointwise evaluation of `(γ.map' h).extend` at `t : ℝ` equals `f (γ.extend t)`. -/
@[simp, grind =]
theorem extend_map'_apply (γ : Path x y) {f : X → Y} (h : ContinuousOn f (range γ)) (t : ℝ) :
    (γ.map' h).extend t = f (γ.extend t) :=
  rfl

/-- Extending `γ.map' h` to `ℝ` coincides with post-composing `γ.extend` by `f`. -/
theorem extend_map' (γ : Path x y) {f : X → Y} (h : ContinuousOn f (range γ)) :
    ⇑(γ.map' h).extend = f ∘ γ.extend :=
  rfl

/-- Relative mapping sends a constant path to the constant path at the image point. -/
@[simp]
theorem map'_refl (x : X) {f : X → Y} (h : ContinuousOn f (range (Path.refl x))) :
    (Path.refl x).map' h = Path.refl (f x) :=
  rfl

/-- Relative mapping commutes with path reversal. -/
@[simp]
theorem map'_symm (γ : Path x y) {f : X → Y} (h : ContinuousOn f (range γ)) :
    (γ.map' h).symm = γ.symm.map' (by rwa [symm_range]) :=
  rfl

/-- Relative mapping commutes with binary path concatenation whenever `f` is continuous on the
combined trace. -/
@[simp]
theorem map'_trans (γ : Path x y) (δ : Path y z) {f : X → Y}
    (h : ContinuousOn f (range (γ.trans δ))) :
    (γ.trans δ).map' h =
      (γ.map' (h.mono (trans_range γ δ ▸ subset_union_left))).trans
        (δ.map' (h.mono (trans_range γ δ ▸ subset_union_right))) := by
  ext t
  simp only [map'_coe, comp_apply, trans_apply]
  split_ifs <;> rfl

/-- Relative mapping commutes with endpoint-fixing reparametrizations. -/
@[simp]
theorem map'_reparam (γ : Path x y) {φ : I → I} (hφ : Continuous φ) (hφ₀ : φ 0 = 0)
    (hφ₁ : φ 1 = 1) {f : X → Y} (h : ContinuousOn f (range γ)) :
    (γ.reparam φ hφ hφ₀ hφ₁).map' (by rwa [range_reparam]) =
      (γ.map' h).reparam φ hφ hφ₀ hφ₁ :=
  rfl

/-- Global continuous mapping commutes with endpoint-fixing reparametrizations. -/
@[simp]
theorem map_reparam (γ : Path x y) {φ : I → I} (hφ : Continuous φ) (hφ₀ : φ 0 = 0)
    (hφ₁ : φ 1 = 1) {f : X → Y} (hf : Continuous f) :
    (γ.reparam φ hφ hφ₀ hφ₁).map hf = (γ.map hf).reparam φ hφ hφ₀ hφ₁ :=
  rfl

/-- Relative mapping commutes with affine subpaths. -/
theorem map'_subpath (γ : Path x y) (t₀ t₁ : I) {f : X → Y} (h : ContinuousOn f (range γ)) :
    (γ.map' h).subpath t₀ t₁ =
      (γ.subpath t₀ t₁).map'
        (h.mono ((range_subpath γ t₀ t₁).trans_subset (image_subset_range _ _))) :=
  rfl

/-- Global continuous mapping commutes with affine subpaths. -/
@[simp]
theorem map_subpath (γ : Path x y) (t₀ t₁ : I) {f : X → Y} (hf : Continuous f) :
    (γ.subpath t₀ t₁).map hf = (γ.map hf).subpath t₀ t₁ :=
  rfl

/-- Relative mapping commutes with real path truncations. -/
theorem map'_truncate (γ : Path x y) (t₀ t₁ : ℝ) {f : X → Y} (h : ContinuousOn f (range γ)) :
    (γ.map' h).truncate t₀ t₁ = (γ.truncate t₀ t₁).map' (h.mono γ.truncate_range) :=
  rfl

/-- Global continuous mapping commutes with real path truncations. -/
@[simp]
theorem map_truncate (γ : Path x y) (t₀ t₁ : ℝ) {f : X → Y} (hf : Continuous f) :
    (γ.truncate t₀ t₁).map hf = (γ.map hf).truncate t₀ t₁ :=
  rfl

/-- Relative mapping commutes with ordered real path truncations `Path.truncateOfLE`. -/
theorem map'_truncateOfLE (γ : Path x y) {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) {f : X → Y}
    (h : ContinuousOn f (range γ)) :
    (γ.map' h).truncateOfLE hle =
      (γ.truncateOfLE hle).map' (h.mono (by simpa [truncateOfLE] using γ.truncate_range)) :=
  rfl

/-- Global continuous mapping commutes with ordered real path truncations `Path.truncateOfLE`. -/
@[simp]
theorem map_truncateOfLE (γ : Path x y) {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) {f : X → Y}
    (hf : Continuous f) :
    (γ.truncateOfLE hle).map hf = (γ.map hf).truncateOfLE hle :=
  rfl

/-- Relative mapping by the identity map acts as the identity on paths. -/
@[simp]
theorem map'_id (γ : Path x y) : γ.map' continuousOn_id = γ := by
  ext
  rfl

/-- Relative mapping is functorial under composition of maps continuous on the respective path
traces. -/
@[simp]
theorem map'_map' (γ : Path x y) {f : X → Y} (hf : ContinuousOn f (range γ)) {g : Y → Z}
    (hg : ContinuousOn g (range (γ.map' hf))) :
    (γ.map' hf).map' hg =
      γ.map' ((range_map' γ hf ▸ hg).comp hf (mapsTo_image f (range γ))) := by
  ext
  rfl

private lemma coe_concat_succ {n : ℕ} (p : Fin (n + 2) → X)
    (F : (k : Fin (n + 1)) → Path (p k.castSucc) (p k.succ)) :
    ⇑(concat p F) =
      ⇑((concat (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc)).trans (F (Fin.last n))) := by
  ext t
  exact DFunLike.congr_fun (concat_succ p F) t

/-- The trace of an `n`-fold path concatenation equals `{p 0} ∪ ⋃ k, range (F k)`. -/
theorem concat_range {n : ℕ} (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) :
    range (concat p F) = insert (p 0) (⋃ k, range (F k)) := by
  induction n with
  | zero =>
    simp [concat_zero]
  | succ n ih =>
    rw [coe_concat_succ, trans_range, ih]
    ext w
    simp only [mem_union, mem_insert_iff, comp_apply, Fin.castSucc_zero, mem_iUnion]
    constructor
    · rintro ((rfl | ⟨k, hk⟩) | hk)
      · exact Or.inl rfl
      · exact Or.inr ⟨k.castSucc, hk⟩
      · exact Or.inr ⟨Fin.last n, hk⟩
    · rintro (rfl | ⟨k, hk⟩)
      · exact Or.inl (Or.inl rfl)
      · induction k using Fin.lastCases with
        | last => exact Or.inr hk
        | cast j => exact Or.inl (Or.inr ⟨j, hk⟩)

/-- For `n ≥ 1` (`[NeZero n]`), the trace of an `n`-fold concatenation is `⋃ k, range (F k)`. -/
theorem concat_range_of_neZero {n : ℕ} [NeZero n] (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) :
    range (concat p F) = ⋃ k, range (F k) := by
  rw [concat_range, insert_eq_of_mem]
  let k₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hk₀ : p 0 ∈ range (F k₀) := by
    simpa [k₀] using (F k₀).source_mem_range
  exact mem_iUnion.mpr ⟨k₀, hk₀⟩

private lemma coe_concat_comp {n : ℕ} (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) (f : X → Y)
    (G : (k : Fin n) → Path (f (p k.castSucc)) (f (p k.succ)))
    (hFG : ∀ k, ⇑(G k) = f ∘ ⇑(F k)) :
    ⇑(concat (f ∘ p) G) = f ∘ ⇑(concat p F) := by
  induction n with
  | zero =>
    ext t
    simp [concat_zero]
  | succ n ih =>
    rw [coe_concat_succ, coe_concat_succ]
    ext t
    simp only [comp_apply, trans_apply]
    split_ifs with ht
    · exact congrFun (ih (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc)
        (fun k ↦ G k.castSucc) fun k ↦ hFG k.castSucc) _
    · exact congrFun (hFG (Fin.last n)) _

/-- Global continuous mapping commutes with `n`-fold path concatenation. -/
@[simp]
theorem map_concat {n : ℕ} (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) {f : X → Y} (hf : Continuous f) :
    (concat p F).map hf = concat (f ∘ p) (fun k ↦ (F k).map hf) := by
  apply DFunLike.coe_injective
  rw [map_coe]
  exact (coe_concat_comp p F f _ fun _ ↦ map_coe _ _).symm

/-- Every component path trace `range (F k)` is contained in `range (concat p F)`. -/
theorem subset_concat_range {n : ℕ} (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) (k : Fin n) :
    range (F k) ⊆ range (concat p F) := by
  rw [concat_range]
  exact (subset_iUnion (fun i ↦ range (F i)) k).trans (subset_insert _ _)

/-- Relative mapping commutes with `n`-fold path concatenation whenever `f` is continuous on the
concatenated trace. -/
theorem map'_concat {n : ℕ} (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) {f : X → Y}
    (h : ContinuousOn f (range (concat p F))) :
    (concat p F).map' h =
      concat (f ∘ p) (fun k ↦ (F k).map' (h.mono (subset_concat_range p F k))) := by
  apply DFunLike.coe_injective
  rw [map'_coe]
  exact (coe_concat_comp p F f _ fun _ ↦ map'_coe _ _).symm

/-- Affine subpaths commute with binary Cartesian products of paths. -/
@[simp]
theorem prod_subpath {a₁ a₂ : X} {b₁ b₂ : Y} (γ₁ : Path a₁ a₂) (γ₂ : Path b₁ b₂) (t₀ t₁ : I) :
    (γ₁.prod γ₂).subpath t₀ t₁ = (γ₁.subpath t₀ t₁).prod (γ₂.subpath t₀ t₁) := by
  ext s <;> rfl

/-- Affine subpaths commute with indexed Cartesian products of paths. -/
@[simp]
theorem pi_subpath {ι : Type*} {χ : ι → Type*} [∀ i, TopologicalSpace (χ i)]
    {as bs : ∀ i, χ i} (γ : ∀ i, Path (as i) (bs i)) (t₀ t₁ : I) :
    (Path.pi γ).subpath t₀ t₁ = Path.pi fun i ↦ (γ i).subpath t₀ t₁ := by
  ext s i
  rfl

/-- Reparametrizing a reparametrized path equals reparametrizing by the composite parameter map. -/
@[simp]
theorem reparam_reparam (γ : Path x y) {φ ψ : I → I} (hφ : Continuous φ) (hφ₀ : φ 0 = 0)
    (hφ₁ : φ 1 = 1) (hψ : Continuous ψ) (hψ₀ : ψ 0 = 0) (hψ₁ : ψ 1 = 1) :
    (γ.reparam φ hφ hφ₀ hφ₁).reparam ψ hψ hψ₀ hψ₁ =
      γ.reparam (φ ∘ ψ) (hφ.comp hψ) (by simp [hψ₀, hφ₀]) (by simp [hψ₁, hφ₁]) := by
  ext s
  rfl

/-- Reversing a reparametrized path conjugates the parameter map by `σ : t ↦ 1 - t`. -/
theorem symm_reparam (γ : Path x y) {φ : I → I} (hφ : Continuous φ) (hφ₀ : φ 0 = 0)
    (hφ₁ : φ 1 = 1) :
    (γ.reparam φ hφ hφ₀ hφ₁).symm =
      γ.symm.reparam (σ ∘ φ ∘ σ) (by fun_prop) (by simp [hφ₁]) (by simp [hφ₀]) := by
  ext s
  simp

end Functoriality

end Path

namespace unitInterval

/-- The clipped affine truncation reparametrization `ρ_{t₀, t₁} : I → I` sending `s` to
`projIcc 0 1 zero_le_one ((s - t₀) / (t₁ - t₀))` when `t₀ < t₁`, and to `s` when `t₁ ≤ t₀`. -/
noncomputable def truncateReparam (t₀ t₁ : I) : I → I :=
  if (t₀ : ℝ) < t₁ then
    fun s ↦ projIcc 0 1 zero_le_one (((s : ℝ) - t₀) / (t₁ - t₀))
  else
    id

/-- Explicit unfolding of `unitInterval.truncateReparam`. -/
theorem truncateReparam_def (t₀ t₁ : I) :
    truncateReparam t₀ t₁ =
      if (t₀ : ℝ) < t₁ then
        fun s : I ↦ projIcc 0 1 zero_le_one (((s : ℝ) - t₀) / (t₁ - t₀))
      else
        id :=
  rfl

/-- For `t₀ < t₁`, `truncateReparam t₀ t₁ s` projects `(s - t₀) / (t₁ - t₀)` onto `I`. -/
theorem truncateReparam_of_lt {t₀ t₁ : I} (h : (t₀ : ℝ) < t₁) (s : I) :
    truncateReparam t₀ t₁ s = projIcc 0 1 zero_le_one (((s : ℝ) - t₀) / (t₁ - t₀)) := by
  rw [truncateReparam_def]
  simp [h]

/-- When `t₁ ≤ t₀`, `unitInterval.truncateReparam t₀ t₁` equals the identity map on `I`. -/
@[simp, grind =]
theorem truncateReparam_of_ge {t₀ t₁ : I} (h : t₁ ≤ t₀) :
    truncateReparam t₀ t₁ = id := by
  have h' : ¬ (t₀ : ℝ) < t₁ := not_lt.mpr h
  rw [truncateReparam_def]
  simp [h']

/-- At equal parameters `t₀ = t₁ = t`, `truncateReparam t t` is the identity map on `I`. -/
@[grind =]
theorem truncateReparam_self (t : I) : truncateReparam t t = id :=
  truncateReparam_of_ge le_rfl

/-- `unitInterval.truncateReparam t₀ t₁` is continuous on `I` for all `t₀, t₁ : I`. -/
@[continuity, fun_prop]
theorem continuous_truncateReparam (t₀ t₁ : I) : Continuous (truncateReparam t₀ t₁) := by
  rw [truncateReparam_def]
  split_ifs
  · fun_prop
  · exact continuous_id

/-- `unitInterval.truncateReparam t₀ t₁` is monotone on `I` for all `t₀, t₁ : I`. -/
theorem monotone_truncateReparam (t₀ t₁ : I) : Monotone (truncateReparam t₀ t₁) := by
  rw [truncateReparam_def]
  split_ifs with h
  · have hpos : 0 < (t₁ : ℝ) - t₀ := sub_pos.mpr h
    exact (monotone_projIcc zero_le_one).comp fun a b hab ↦
      div_le_div_of_nonneg_right (sub_le_sub_right (show (a : ℝ) ≤ b from hab) _) hpos.le
  · exact monotone_id

/-- `unitInterval.truncateReparam t₀ t₁` fixes `0` for all `t₀, t₁ : I`. -/
@[simp, grind =]
theorem truncateReparam_zero (t₀ t₁ : I) : truncateReparam t₀ t₁ 0 = 0 := by
  rw [truncateReparam_def]
  split_ifs with h
  · have hle : (((0 : I) : ℝ) - t₀) / (t₁ - t₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simpa using t₀.property.1) (sub_pos.mpr h).le
    exact projIcc_of_le_left zero_le_one hle
  · rfl

/-- `unitInterval.truncateReparam t₀ t₁` fixes `1` for all `t₀, t₁ : I`. -/
@[simp, grind =]
theorem truncateReparam_one (t₀ t₁ : I) : truncateReparam t₀ t₁ 1 = 1 := by
  rw [truncateReparam_def]
  split_ifs with h
  · have hpos : 0 < (t₁ : ℝ) - t₀ := sub_pos.mpr h
    have hge : 1 ≤ (((1 : I) : ℝ) - t₀) / (t₁ - t₀) :=
      (le_div_iff₀ hpos).mpr (by simp; linarith [t₁.property.2])
    exact projIcc_of_right_le zero_le_one hge
  · rfl

/-- For `t₀ < t₁` and `s ≤ t₀`, `truncateReparam t₀ t₁ s = 0`. -/
theorem truncateReparam_of_le_left {t₀ t₁ s : I} (h : (t₀ : ℝ) < t₁) (hs : s ≤ t₀) :
    truncateReparam t₀ t₁ s = 0 := by
  rw [truncateReparam_of_lt h]
  exact projIcc_of_le_left zero_le_one
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr h).le)

/-- For `t₀ < t₁` and `t₁ ≤ s`, `truncateReparam t₀ t₁ s = 1`. -/
theorem truncateReparam_of_right_le {t₀ t₁ s : I} (h : (t₀ : ℝ) < t₁) (hs : t₁ ≤ s) :
    truncateReparam t₀ t₁ s = 1 := by
  rw [truncateReparam_of_lt h]
  exact projIcc_of_right_le zero_le_one
    ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith [show (t₁ : ℝ) ≤ s from hs]))

end unitInterval

namespace Path

section SubpathTruncate

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Every ordered clamped truncation `γ.truncateOfLE h` (`t₀ ≤ t₁` in `I`) is the reparametrization
of the affine subpath `γ.subpath t₀ t₁` by `unitInterval.truncateReparam t₀ t₁`. -/
theorem subpath_reparam_truncateReparam (γ : Path x y) {t₀ t₁ : I} (h : (t₀ : ℝ) ≤ t₁) :
    (γ.subpath t₀ t₁).reparam (unitInterval.truncateReparam t₀ t₁)
      (unitInterval.continuous_truncateReparam t₀ t₁)
      (unitInterval.truncateReparam_zero t₀ t₁)
      (unitInterval.truncateReparam_one t₀ t₁) =
    (γ.truncateOfLE h).cast (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm := by
  ext s
  rcases eq_or_lt_of_le (show t₀ ≤ t₁ from h) with rfl | hlt
  · simp [truncateOfLE, truncate, γ.extend_extends' t₀]
  · have hlt' : (t₀ : ℝ) < t₁ := hlt
    have hpos : (t₁ : ℝ) - t₀ ≠ 0 := (sub_pos.mpr hlt').ne'
    rcases le_or_gt s t₀ with hst₀ | ht₀s
    · have hs' : (s : ℝ) ≤ t₀ := hst₀
      simp only [coe_reparam, comp_apply, unitInterval.truncateReparam_of_le_left hlt' hst₀,
        (γ.subpath t₀ t₁).source, truncateOfLE, cast_coe, truncate, coe_mk_mk]
      rw [max_eq_right hs', min_eq_left h, γ.extend_extends' t₀]
    · rcases le_or_gt t₁ s with ht₁s | hst₁
      · have hs' : (t₁ : ℝ) ≤ s := ht₁s
        simp only [coe_reparam, comp_apply, unitInterval.truncateReparam_of_right_le hlt' ht₁s,
          (γ.subpath t₀ t₁).target, truncateOfLE, cast_coe, truncate, coe_mk_mk]
        rw [max_eq_left (h.trans hs'), min_eq_right hs', γ.extend_extends' t₁]
      · have ht₀s' : (t₀ : ℝ) ≤ s := ht₀s.le
        have hst₁' : (s : ℝ) ≤ t₁ := hst₁.le
        have hmem : (((s : ℝ) - t₀) / (t₁ - t₀)) ∈ I :=
          ⟨div_nonneg (sub_nonneg.mpr ht₀s') (sub_pos.mpr hlt').le,
            div_le_one_of_le₀ (sub_le_sub_right hst₁' _) (sub_pos.mpr hlt').le⟩
        simp only [coe_reparam, comp_apply, unitInterval.truncateReparam_of_lt hlt', coe_subpath,
          projIcc_of_mem zero_le_one hmem, truncateOfLE, cast_coe, truncate, coe_mk_mk]
        rw [max_eq_left ht₀s', min_eq_left hst₁', γ.extend_extends' s]
        refine congrArg γ (Subtype.ext ?_)
        simp only [Icc.coe_convexComb]
        field_simp [hpos]
        ring

/-- Pointwise reparametrization identity between `γ.subpath t₀ t₁` and `γ.truncateOfLE h`. -/
@[simp]
theorem subpath_apply_truncateReparam (γ : Path x y) {t₀ t₁ : I} (h : (t₀ : ℝ) ≤ t₁) (s : I) :
    γ.subpath t₀ t₁ (unitInterval.truncateReparam t₀ t₁ s) = γ.truncateOfLE h s :=
  DFunLike.congr_fun (γ.subpath_reparam_truncateReparam h) s

/-- For `t₀ ≤ t₁` in `I`, the trace of `γ.truncateOfLE h` equals `γ '' Set.Icc t₀ t₁`. -/
theorem range_truncateOfLE_coe (γ : Path x y) {t₀ t₁ : I} (h : (t₀ : ℝ) ≤ t₁) :
    range (γ.truncateOfLE h) = γ '' Icc t₀ t₁ := by
  have hcast :
      range ((γ.truncateOfLE h).cast (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm) =
        range (γ.truncateOfLE h) := rfl
  rw [← hcast, ← γ.subpath_reparam_truncateReparam h, range_reparam, range_subpath_of_le _ _ _ h]

/-- Explicit endpoint-fixing path homotopy from `γ.subpath t₀ t₁` to the cast ordered truncation
`(γ.truncateOfLE h).cast (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm`. -/
noncomputable def subpathHomotopyTruncateOfLE (γ : Path x y) {t₀ t₁ : I} (h : (t₀ : ℝ) ≤ t₁) :
    (γ.subpath t₀ t₁).Homotopy
      ((γ.truncateOfLE h).cast (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm) :=
  (Homotopy.reparam (γ.subpath t₀ t₁) (unitInterval.truncateReparam t₀ t₁)
    (unitInterval.continuous_truncateReparam t₀ t₁)
    (unitInterval.truncateReparam_zero t₀ t₁)
    (unitInterval.truncateReparam_one t₀ t₁)).cast rfl (γ.subpath_reparam_truncateReparam h)

/-- Explicit unfolding of `Path.subpathHomotopyTruncateOfLE`. -/
theorem subpathHomotopyTruncateOfLE_def (γ : Path x y) {t₀ t₁ : I} (h : (t₀ : ℝ) ≤ t₁) :
    γ.subpathHomotopyTruncateOfLE h =
      (Homotopy.reparam (γ.subpath t₀ t₁) (unitInterval.truncateReparam t₀ t₁)
        (unitInterval.continuous_truncateReparam t₀ t₁)
        (unitInterval.truncateReparam_zero t₀ t₁)
        (unitInterval.truncateReparam_one t₀ t₁)).cast rfl
        (γ.subpath_reparam_truncateReparam h) :=
  rfl

/-- For `t₀ ≤ t₁` in `I`, `γ.subpath t₀ t₁` is homotopic relative to `{0, 1}` to the cast ordered
truncation `γ.truncateOfLE h`. -/
theorem homotopic_subpath_truncateOfLE (γ : Path x y) {t₀ t₁ : I} (h : (t₀ : ℝ) ≤ t₁) :
    (γ.subpath t₀ t₁).Homotopic
      ((γ.truncateOfLE h).cast (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm) :=
  ⟨γ.subpathHomotopyTruncateOfLE h⟩

private lemma injective_subpath_of_lt {γ : Path x y} (hγ : Injective γ) {t₀ t₁ : I}
    (hlt : (t₀ : ℝ) < t₁) : Injective (γ.subpath t₀ t₁) := by
  intro s₁ s₂ hs
  have hcc : Icc.convexComb t₀ t₁ s₁ = Icc.convexComb t₀ t₁ s₂ := hγ hs
  have hval : (1 - (s₁ : ℝ)) * t₀ + s₁ * t₁ = (1 - (s₂ : ℝ)) * t₀ + s₂ * t₁ :=
    congrArg Subtype.val hcc
  have hsub : ((s₁ : ℝ) - s₂) * (t₁ - t₀) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with hs_eq | ht_eq
  · exact Subtype.ext (sub_eq_zero.mp hs_eq)
  · exact absurd (sub_eq_zero.mp ht_eq) hlt.ne'

/-- For an injective path `γ` and `t₀ < t₁` in `I`, the affine subpath `γ.subpath t₀ t₁` can be
written as an endpoint-fixing continuous reparametrization of `γ.truncateOfLE h` if and only if
`t₀ = 0` and `t₁ = 1`. -/
theorem exists_reparam_truncateOfLE_eq_subpath_iff {γ : Path x y} (hγ : Injective γ)
    {t₀ t₁ : I} (hlt : (t₀ : ℝ) < t₁) :
    (∃ (ψ : I → I) (hψ : Continuous ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1),
      γ.subpath t₀ t₁ =
        ((γ.truncateOfLE hlt.le).cast
          (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm).reparam ψ hψ h0 h1) ↔
      t₀ = 0 ∧ t₁ = 1 := by
  constructor
  · rintro ⟨ψ, hψ, h0, h1, heq⟩
    have hinj : Injective (γ.subpath t₀ t₁) := injective_subpath_of_lt hγ hlt
    constructor
    · by_contra ht₀
      have ht₀_pos : (0 : I) < t₀ := unitInterval.pos_iff_ne_zero.mpr ht₀
      have hnhds : ψ ⁻¹' Iio t₀ ∈ 𝓝 (0 : I) :=
        (isOpen_Iio.preimage hψ).mem_nhds (by simpa [h0] using ht₀_pos)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let s : I := ⟨min (ε / 2) (1 / 2), by positivity, min_le_of_right_le (by norm_num)⟩
      have hs_pos : (0 : ℝ) < s := lt_min (half_pos hε) (by norm_num)
      have hs_ne : s ≠ 0 := Subtype.coe_ne_coe.mp hs_pos.ne'
      have hs_mem : s ∈ Metric.ball (0 : I) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
          abs_of_pos hs_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hψs : (ψ s : ℝ) ≤ t₀ := le_of_lt (hball hs_mem)
      have hval : γ.subpath t₀ t₁ s = γ.subpath t₀ t₁ 0 := by
        rw [heq]
        simp only [coe_reparam, comp_apply, cast_coe, truncateOfLE, truncate, coe_mk_mk, h0,
          Icc.coe_zero]
        rw [max_eq_right hψs, max_eq_right t₀.property.1]
      exact hs_ne (hinj hval)
    · by_contra ht₁
      have ht₁_lt : t₁ < (1 : I) := unitInterval.lt_one_iff_ne_one.mpr ht₁
      have hnhds : ψ ⁻¹' Ioi t₁ ∈ 𝓝 (1 : I) :=
        (isOpen_Ioi.preimage hψ).mem_nhds (by simpa [h1] using ht₁_lt)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let s : I := ⟨max (1 - ε / 2) (1 / 2), le_max_of_le_right (by norm_num),
        max_le (by linarith) (by norm_num)⟩
      have hs_lt : (s : ℝ) < 1 := max_lt (by linarith) (by norm_num)
      have hs_ne : s ≠ 1 := Subtype.coe_ne_coe.mp hs_lt.ne
      have hs_mem : s ∈ Metric.ball (1 : I) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_one,
          abs_of_neg (sub_neg.mpr hs_lt)]
        have hle : (1 - ε / 2 : ℝ) ≤ s := le_max_left _ _
        linarith
      have hψs : (t₁ : ℝ) ≤ ψ s := le_of_lt (hball hs_mem)
      have hval : γ.subpath t₀ t₁ s = γ.subpath t₀ t₁ 1 := by
        rw [heq]
        simp only [coe_reparam, comp_apply, cast_coe, truncateOfLE, truncate, coe_mk_mk, h1,
          Icc.coe_one]
        rw [max_eq_left (hlt.le.trans hψs), min_eq_right hψs, max_eq_left t₀.property.2,
          min_eq_right t₁.property.2]
      exact hs_ne (hinj hval)
  · rintro ⟨rfl, rfl⟩
    refine ⟨id, continuous_id, rfl, rfl, ?_⟩
    ext s
    simp [truncateOfLE, truncate, max_eq_left s.property.1, min_eq_left s.property.2]

/-- Concrete `[Nontrivial I]` obstruction witness: on `[1/4, 3/4] ⊂ I`, `Path.id.subpath` is not an
endpoint-fixing reparametrization of `Path.id.truncateOfLE`. -/
theorem not_exists_reparam_id_quarter_threeQuarters :
    let t₀ : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let t₁ : I := ⟨3 / 4, by norm_num, by norm_num⟩
    have hlt : (t₀ : ℝ) < t₁ := by norm_num [t₀, t₁]
    ¬ ∃ (ψ : I → I) (hψ : Continuous ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1),
      Path.id.subpath t₀ t₁ =
        ((Path.id.truncateOfLE hlt.le).cast
          (Path.id.extend_extends' t₀).symm
          (Path.id.extend_extends' t₁).symm).reparam ψ hψ h0 h1 := by
  intro t₀ t₁ hlt hex
  have hinj : Injective (Path.id : I → I) := fun _ _ h ↦ h
  have h01 := (exists_reparam_truncateOfLE_eq_subpath_iff hinj hlt).mp hex
  have hne : t₀ ≠ 0 := by
    intro h0
    have : (1 / 4 : ℝ) = 0 := congrArg Subtype.val h0
    norm_num at this
  exact hne h01.1

end SubpathTruncate

end Path

namespace ContinuousMap

section PathMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The bundled continuous map `Path x y → Path (f x) (f y)` induced by post-composition with
`f : C(X, Y)`. -/
def pathMap (f : C(X, Y)) {x y : X} : C(Path x y, Path (f x) (f y)) where
  toFun γ := γ.map f.continuous
  continuous_toFun := continuous_induced_rng.2 <|
    (ContinuousMap.continuous_postcomp f).comp continuous_induced_dom

/-- Explicit unfolding of `ContinuousMap.pathMap`. -/
theorem pathMap_def (f : C(X, Y)) {x y : X} (γ : Path x y) :
    f.pathMap γ = γ.map f.continuous :=
  rfl

/-- Pointwise evaluation of `ContinuousMap.pathMap` at `t : I`. -/
@[simp, grind =]
theorem pathMap_apply (f : C(X, Y)) {x y : X} (γ : Path x y) (t : I) :
    f.pathMap γ t = f (γ t) :=
  rfl

/-- `ContinuousMap.pathMap` preserves identity maps. -/
@[simp]
theorem pathMap_id {x y : X} :
    (ContinuousMap.id X).pathMap = ContinuousMap.id (Path x y) :=
  ContinuousMap.ext fun _ ↦ Path.ext (funext fun _ ↦ rfl)

/-- `ContinuousMap.pathMap` is functorial with respect to composition of continuous maps. -/
theorem pathMap_comp (g : C(Y, Z)) (f : C(X, Y)) {x y : X} :
    (g.comp f).pathMap (x := x) (y := y) = g.pathMap.comp f.pathMap :=
  ContinuousMap.ext fun _ ↦ Path.ext (funext fun _ ↦ rfl)

/-- `ContinuousMap.pathMap` sends the constant path at `x` to the constant path at `f x`. -/
@[simp]
theorem pathMap_refl (f : C(X, Y)) (x : X) :
    f.pathMap (Path.refl x) = Path.refl (f x) :=
  rfl

/-- `ContinuousMap.pathMap` commutes with path reversal. -/
@[simp]
theorem pathMap_symm (f : C(X, Y)) {x y : X} (γ : Path x y) :
    f.pathMap γ.symm = (f.pathMap γ).symm :=
  rfl

/-- `ContinuousMap.pathMap` commutes with path concatenation. -/
@[simp]
theorem pathMap_trans (f : C(X, Y)) {x y z : X} (γ : Path x y) (δ : Path y z) :
    f.pathMap (γ.trans δ) = (f.pathMap γ).trans (f.pathMap δ) :=
  Path.map_trans γ δ f.continuous

/-- Compatibility of `ContinuousMap.pathMap` with `TauCeti`'s `ContinuousMap.loopMap`. -/
theorem loopMap_eq_pathMap_cast (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) (γ : Path x x) :
    f.loopMap hf γ = (f.pathMap γ).cast hf.symm hf.symm := by
  ext t
  simp

/-- For the definitional equality `rfl : f x = f x`, `f.loopMap rfl` coincides with `f.pathMap`. -/
@[simp]
theorem loopMap_rfl_eq_pathMap (f : C(X, Y)) (x : X) :
    f.loopMap (rfl : f x = f x) = f.pathMap := by
  ext γ t
  simp

end PathMap

end ContinuousMap

namespace Path

/-- Post-composition of paths by a uniformly continuous map `f : C(X, Y)` is uniformly continuous
for the uniformities of uniform convergence on `I`. -/
theorem uniformContinuous_map {X Y : Type*} [UniformSpace X] [UniformSpace Y] {x y : X}
    {f : C(X, Y)} (hf : UniformContinuous f) :
    UniformContinuous (f.pathMap : Path x y → Path (f x) (f y)) :=
  hasBasis_uniformity.uniformContinuous_iff hasBasis_uniformity |>.mpr fun V hV ↦
    ⟨(fun p : X × X ↦ (f p.1, f p.2)) ⁻¹' V, hf hV, fun _ _ h t ↦ h t⟩

/-- Endpoint identification `γ ↦ γ.cast hx hy` is continuous between path spaces. -/
@[continuity, fun_prop]
theorem continuous_cast {X : Type*} [TopologicalSpace X] {x y x' y' : X} (hx : x' = x)
    (hy : y' = y) : Continuous (fun γ : Path x y ↦ γ.cast hx hy) :=
  continuous_induced_rng.2 continuous_induced_dom

end Path

namespace Homeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism `e : X ≃ₜ Y` induces a homeomorphism `Path x y ≃ₜ Path (e x) (e y)`. -/
def pathCongr (e : X ≃ₜ Y) {x y : X} : Path x y ≃ₜ Path (e x) (e y) where
  toFun γ := γ.map e.continuous
  invFun γ :=
    (γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  left_inv γ := by
    ext t
    simp
  right_inv γ := by
    ext t
    simp
  continuous_toFun := e.toContinuousMap.pathMap.continuous
  continuous_invFun :=
    (Path.continuous_cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm).comp
      e.symm.toContinuousMap.pathMap.continuous

/-- Pointwise evaluation of `e.pathCongr γ` at `t : I` equals `e (γ t)`. -/
@[simp, grind =]
theorem pathCongr_apply (e : X ≃ₜ Y) {x y : X} (γ : Path x y) (t : I) :
    e.pathCongr γ t = e (γ t) :=
  rfl

/-- Pointwise evaluation of `e.pathCongr.symm γ` at `t : I` equals `e.symm (γ t)`. -/
@[simp, grind =]
theorem pathCongr_symm_apply (e : X ≃ₜ Y) {x y : X} (γ : Path (e x) (e y)) (t : I) :
    e.pathCongr.symm γ t = e.symm (γ t) :=
  rfl

/-- `Homeomorph.pathCongr` sends the identity homeomorphism to the identity homeomorphism. -/
@[simp]
theorem pathCongr_refl {x y : X} :
    (Homeomorph.refl X).pathCongr = Homeomorph.refl (Path x y) :=
  Homeomorph.ext fun _ ↦ Path.ext (funext fun _ ↦ rfl)

/-- `Homeomorph.pathCongr` commutes with composition (`Homeomorph.trans`) of homeomorphisms. -/
theorem pathCongr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) {x y : X} :
    (e₁.trans e₂).pathCongr (x := x) (y := y) = e₁.pathCongr.trans e₂.pathCongr :=
  Homeomorph.ext fun _ ↦ Path.ext (funext fun _ ↦ rfl)

end Homeomorph

namespace Path

section Homeomorphs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- Path reversal `γ ↦ γ.symm` as an involutive homeomorphism `Path x y ≃ₜ Path y x`. -/
def symmHomeomorph : Path x y ≃ₜ Path y x where
  toFun := Path.symm
  invFun := Path.symm
  left_inv := Path.symm_symm
  right_inv := Path.symm_symm
  continuous_toFun := Path.continuous_symm
  continuous_invFun := Path.continuous_symm

/-- Evaluating `Path.symmHomeomorph` at `γ` yields `γ.symm`. -/
@[simp, grind =]
theorem symmHomeomorph_apply (γ : Path x y) : symmHomeomorph γ = γ.symm :=
  rfl

/-- Evaluating `Path.symmHomeomorph.symm` at `γ` yields `γ.symm`. -/
@[grind =]
theorem symmHomeomorph_symm_apply (γ : Path y x) : symmHomeomorph.symm γ = γ.symm :=
  rfl

/-- `Path.symmHomeomorph` is its own inverse homeomorphism. -/
@[simp]
theorem symmHomeomorph_symm :
    (symmHomeomorph : Path x y ≃ₜ Path y x).symm = symmHomeomorph :=
  rfl

/-- Endpoint identification along `hx : x' = x` and `hy : y' = y` as a homeomorphism
`Path x y ≃ₜ Path x' y'`. -/
def castHomeomorph {x' y' : X} (hx : x' = x) (hy : y' = y) : Path x y ≃ₜ Path x' y' where
  toFun γ := γ.cast hx hy
  invFun γ := γ.cast hx.symm hy.symm
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_cast hx hy
  continuous_invFun := continuous_cast hx.symm hy.symm

/-- Evaluating `Path.castHomeomorph hx hy` at `γ` yields `γ.cast hx hy`. -/
@[simp, grind =]
theorem castHomeomorph_apply {x' y' : X} (hx : x' = x) (hy : y' = y) (γ : Path x y) :
    castHomeomorph hx hy γ = γ.cast hx hy :=
  rfl

/-- Evaluating `(Path.castHomeomorph hx hy).symm` at `γ` yields `γ.cast hx.symm hy.symm`. -/
@[simp, grind =]
theorem castHomeomorph_symm_apply {x' y' : X} (hx : x' = x) (hy : y' = y) (γ : Path x' y') :
    (castHomeomorph hx hy).symm γ = γ.cast hx.symm hy.symm :=
  rfl

/-- Pointwise pairing `(γ₁, γ₂) ↦ γ₁.prod γ₂` as a homeomorphism
`Path x₁ x₂ × Path y₁ y₂ ≃ₜ Path (x₁, y₁) (x₂, y₂)`. -/
def prodHomeomorph {x₁ x₂ : X} {y₁ y₂ : Y} :
    Path x₁ x₂ × Path y₁ y₂ ≃ₜ Path (x₁, y₁) (x₂, y₂) where
  toFun p := p.1.prod p.2
  invFun γ := (ContinuousMap.fst.pathMap γ, ContinuousMap.snd.pathMap γ)
  left_inv p := by
    ext t <;> rfl
  right_inv γ := by
    ext t <;> rfl
  continuous_toFun := continuous_uncurry_iff.mp <| by
    change Continuous fun p : (Path x₁ x₂ × Path y₁ y₂) × I ↦ (p.1.1 p.2, p.1.2 p.2)
    fun_prop
  continuous_invFun := Continuous.prodMk ContinuousMap.fst.pathMap.continuous
    ContinuousMap.snd.pathMap.continuous

/-- Evaluating `Path.prodHomeomorph` at a pair `p` yields `p.1.prod p.2`. -/
@[simp, grind =]
theorem prodHomeomorph_apply {x₁ x₂ : X} {y₁ y₂ : Y} (p : Path x₁ x₂ × Path y₁ y₂) :
    prodHomeomorph p = p.1.prod p.2 :=
  rfl

/-- Evaluating `Path.prodHomeomorph.symm` at `γ` yields the projected component paths
`(γ.map continuous_fst, γ.map continuous_snd)`. -/
@[simp, grind =]
theorem prodHomeomorph_symm_apply {x₁ x₂ : X} {y₁ y₂ : Y} (γ : Path (x₁, y₁) (x₂, y₂)) :
    prodHomeomorph.symm γ = (γ.map continuous_fst, γ.map continuous_snd) :=
  rfl

/-- Coordinatewise assembly `γ ↦ Path.pi γ` as a homeomorphism
`(∀ i, Path (x i) (y i)) ≃ₜ Path x y`. -/
def piHomeomorph {ι : Type*} {χ : ι → Type*} [∀ i, TopologicalSpace (χ i)]
    {x y : ∀ i, χ i} : (∀ i, Path (x i) (y i)) ≃ₜ Path x y where
  toFun := Path.pi
  invFun γ i := (ContinuousMap.eval i).pathMap γ
  left_inv γ := by
    ext i t
    rfl
  right_inv γ := by
    ext t i
    rfl
  continuous_toFun := continuous_uncurry_iff.mp <| by
    change Continuous fun p : (∀ i, Path (x i) (y i)) × I ↦ fun i ↦ p.1 i p.2
    refine continuous_pi fun i ↦ ?_
    exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := continuous_pi fun i ↦ (ContinuousMap.eval i).pathMap.continuous

/-- Evaluating `Path.piHomeomorph` at an indexed family `γ` yields `Path.pi γ`. -/
@[simp, grind =]
theorem piHomeomorph_apply {ι : Type*} {χ : ι → Type*} [∀ i, TopologicalSpace (χ i)]
    {x y : ∀ i, χ i} (γ : ∀ i, Path (x i) (y i)) :
    piHomeomorph γ = Path.pi γ :=
  rfl

/-- Evaluating `Path.piHomeomorph.symm` at `γ` and index `i` yields
`γ.map (continuous_apply i)`. -/
@[simp, grind =]
theorem piHomeomorph_symm_apply {ι : Type*} {χ : ι → Type*} [∀ i, TopologicalSpace (χ i)]
    {x y : ∀ i, χ i} (γ : Path x y) (i : ι) :
    piHomeomorph.symm γ i = γ.map (continuous_apply i) :=
  rfl

end Homeomorphs

section UniformEquiv

variable {X : Type*} [UniformSpace X] {x y : X}

/-- Path reversal `γ ↦ γ.symm` as an involutive uniform equivalence `Path x y ≃ᵤ Path y x`. -/
def symmUniformEquiv : Path x y ≃ᵤ Path y x where
  toFun := Path.symm
  invFun := Path.symm
  left_inv := Path.symm_symm
  right_inv := Path.symm_symm
  uniformContinuous_toFun := Path.uniformContinuous_symm
  uniformContinuous_invFun := Path.uniformContinuous_symm

/-- Evaluating `Path.symmUniformEquiv` at `γ` yields `γ.symm`. -/
@[simp, grind =]
theorem symmUniformEquiv_apply (γ : Path x y) : symmUniformEquiv γ = γ.symm :=
  rfl

/-- Evaluating `Path.symmUniformEquiv.symm` at `γ` yields `γ.symm`. -/
@[simp, grind =]
theorem symmUniformEquiv_symm_apply (γ : Path y x) : symmUniformEquiv.symm γ = γ.symm :=
  rfl

/-- The underlying homeomorphism of `Path.symmUniformEquiv` is `Path.symmHomeomorph`. -/
@[simp]
theorem symmUniformEquiv_toHomeomorph :
    (symmUniformEquiv : Path x y ≃ᵤ Path y x).toHomeomorph = symmHomeomorph :=
  rfl

end UniformEquiv

end Path

end
