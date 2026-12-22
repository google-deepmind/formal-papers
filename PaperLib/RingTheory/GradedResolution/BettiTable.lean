module

public import TauCeti.Algebra.Bigraded.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Resolution
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial

import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Converse

/-!
# Shifted-Linear Graded Resolutions, Betti Table Shearing, and Syzygetic Regularity

Let `𝒜 : ℤ → Submodule k A` be an internal `ℤ`-grading of a `k`-algebra `A` and let `M` be a
graded `𝒜`-module. A graded projective resolution `r : TauCeti.GradedProjectiveResolution 𝒜 G` is
*`d₀`-linear* (`TauCeti.GradedProjectiveResolution.IsShiftLinear r d₀`, `d₀ : ℤ`) when its `n`-th
resolving term is generated over `A` in internal degree `d₀ + n`, specializing at `d₀ = 0` to
`TauCeti.GradedProjectiveResolution.IsLinear`. Over a nonnegatively graded algebra, every
`d₀`-linear resolution is minimal and is characterized among termwise bounded-below minimal
resolutions by vanishing of `Ext` off the `d₀`-strand against all concentrated graded modules.

At the level of bigraded Poincaré/Betti series `TauCeti.Bigraded.Series` (`AddMonoidAlgebra ℕ
(ℤ × ℤ)`), this module introduces:
- the graded free `Hom` and minimal-resolution `Ext` multiplicity formulas
  (`TauCeti.GradedModuleCat.finrank_free_hom_shiftObj`,
  `TauCeti.GradedProjectiveResolution.IsMinimal.finrank_ext_shiftObj_of_termObj_iso_free`);
- the Eisenbud–Macaulay2 Betti shear automorphism `TauCeti.Bigraded.bettiShearAddEquiv` /
  `TauCeti.Bigraded.bettiShearEquiv`, the Betti table entry `TauCeti.Bigraded.bettiTableEntry`, and
  the single-strand support predicate `TauCeti.Bigraded.IsSupportedOnStrand`;
- the syzygetic Castelnuovo–Mumford regularity `TauCeti.Bigraded.regularity : Series → WithBot ℤ`,
  its tropical addition and Künneth convolution laws (`regularity_add`, `regularity_mul`), strand
  characterizations, and the three short-exact-sequence regularity vanishing bounds on
  `TauCeti.GradedExt` in any `k`-linear abelian category with shift.

## Main declarations

- `TauCeti.GradedProjectiveResolution.IsShiftLinear`,
  `TauCeti.GradedProjectiveResolution.isShiftLinear_zero_iff`,
  `TauCeti.GradedProjectiveResolution.IsShiftLinear.piece_eq_bot_of_lt`,
  `TauCeti.GradedProjectiveResolution.IsShiftLinear.isMinimal`,
  `TauCeti.GradedProjectiveResolution.IsShiftLinear.isGeneratedInDegree`,
  `TauCeti.GradedProjectiveResolution.IsShiftLinear.subsingleton_ext_of_piece_eq_bot`,
  `TauCeti.GradedProjectiveResolution.IsShiftLinear.subsingleton_ext_of_ne`,
  `TauCeti.GradedProjectiveResolution.IsShiftLinear.subsingleton_ext_shiftObj_of_ne`,
  `TauCeti.GradedProjectiveResolution.IsMinimal.isShiftLinear_iff_subsingleton_ext`,
  `TauCeti.GradedProjectiveResolution.IsMinimal.isShiftLinear_iff_subsingleton_ext_of_finite`:
  shifted-linear graded projective resolutions and their graded `Ext` characterization.
- `TauCeti.GradedModuleCat.finrank_free_hom_shiftObj`,
  `TauCeti.GradedModuleCat.finrank_free_hom_shiftObj_of_finrank_eq_one`,
  `TauCeti.GradedProjectiveResolution.IsMinimal.finrank_ext_shiftObj_of_termObj_iso_free`,
  `TauCeti.GradedProjectiveResolution.IsMinimal.finrank_ext_shiftObj_of_iso_free_one`:
  graded free `Hom` and minimal resolution Betti multiplicity formulas.
- `TauCeti.Bigraded.bettiShearAddEquiv`, `TauCeti.Bigraded.bettiShearEquiv`,
  `TauCeti.Bigraded.bettiTableEntry`, `TauCeti.Bigraded.IsSupportedOnStrand`,
  `TauCeti.Bigraded.totalDim_bettiShearEquiv`,
  `TauCeti.Bigraded.isSupportedOnStrand_zero_iff`,
  `TauCeti.Bigraded.isSupportedOnStrand_iff_bettiShearEquiv_symm`:
  Betti table shearing and single-strand characterization.
- `TauCeti.Bigraded.regularity`, `TauCeti.Bigraded.regularity_add`,
  `TauCeti.Bigraded.regularity_mul`, `TauCeti.Bigraded.le_regularity_of_forall_add_le`,
  `TauCeti.Bigraded.regularity_eq_coe_iff_isSupportedOnStrand`:
  syzygetic Castelnuovo–Mumford regularity and Künneth additivity.
- `TauCeti.subsingleton_gradedExt_of_shortExact₂'`,
  `TauCeti.subsingleton_gradedExt_of_shortExact₁'`,
  `TauCeti.subsingleton_gradedExt_of_shortExact₃'`,
  `TauCeti.subsingleton_gradedExt_withBot_of_shortExact₂'`,
  `TauCeti.subsingleton_gradedExt_withBot_of_shortExact₁'`,
  `TauCeti.subsingleton_gradedExt_withBot_of_shortExact₃'`:
  short-exact-sequence regularity vanishing bounds on `TauCeti.GradedExt`.
-/

@[expose] public section

namespace TauCeti

/-! ### 1. Shifted-linear graded projective resolutions -/

namespace GradedProjectiveResolution

section Basic

universe uk uA uM w

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
variable {M : Type uM} [AddCommGroup M] [Module k M] [Module A M]
variable {G : InternalGrading k M ℤ}

/-- A graded projective resolution `r` is **`d₀`-linear** (shifted-linear of initial shift
`d₀ : ℤ`) if its `n`-th resolving term is generated over `A` by its homogeneous piece in internal
degree `d₀ + n` for every `n : ℕ`. -/
def IsShiftLinear (r : GradedProjectiveResolution.{uk, uA, uM, w} 𝒜 G) (d₀ : ℤ) : Prop :=
  ∀ n : ℕ, (r.grading n).IsGeneratedInDegree A (d₀ + n)

variable {r : GradedProjectiveResolution.{uk, uA, uM, w} 𝒜 G}

omit [GradedAlgebra 𝒜] in
/-- Defining equation for `IsShiftLinear`. -/
theorem isShiftLinear_def (d₀ : ℤ) :
    r.IsShiftLinear d₀ = ∀ n : ℕ, (r.grading n).IsGeneratedInDegree A (d₀ + n) :=
  rfl

omit [GradedAlgebra 𝒜] in
/-- Characterization of `d₀`-linearity as degree-`(d₀ + n)` generation of every term `r.grading n`.
-/
@[grind =]
theorem isShiftLinear_iff {d₀ : ℤ} :
    r.IsShiftLinear d₀ ↔ ∀ n : ℕ, (r.grading n).IsGeneratedInDegree A (d₀ + n) :=
  Iff.rfl

omit [GradedAlgebra 𝒜] in
/-- A `0`-linear graded projective resolution is equivalently a linear resolution in the sense of
`TauCeti.GradedProjectiveResolution.IsLinear`. -/
@[simp]
theorem isShiftLinear_zero_iff : r.IsShiftLinear 0 ↔ r.IsLinear := by
  simp [isShiftLinear_iff, isLinear_iff]

/-- Over a nonnegatively graded algebra (`∀ i < 0, 𝒜 i = ⊥`), the `n`-th term of a `d₀`-linear
graded projective resolution vanishes in every internal degree strictly below `d₀ + n`. -/
theorem IsShiftLinear.piece_eq_bot_of_lt (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {d₀ : ℤ}
    (hr : r.IsShiftLinear d₀) {n : ℕ} {p : ℤ} (hp : p < d₀ + n) :
    (r.grading n).piece p = ⊥ :=
  (hr n).piece_eq_bot_of_lt 𝒜 h𝒜 hp

/-- Over a nonnegatively graded algebra, every `d₀`-linear graded projective resolution is
minimal (`im (d n) ⊆ A₊ (X n)`). -/
theorem IsShiftLinear.isMinimal (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {d₀ : ℤ}
    (hr : r.IsShiftLinear d₀) : r.IsMinimal :=
  isMinimal_iff.mpr fun n ↦
    InternalGrading.apply_mem_smul_top_of_isGeneratedInDegree 𝒜 h𝒜
      (by simpa [Nat.cast_add, add_assoc] using hr (n + 1)) (hr n) (by omega)
      (r.isHomogeneous_d n)

omit [GradedAlgebra 𝒜] in
/-- A graded module admitting a `d₀`-linear graded projective resolution is generated over `A` in
internal degree `d₀`. -/
theorem IsShiftLinear.isGeneratedInDegree {d₀ : ℤ} (hr : r.IsShiftLinear d₀) :
    G.IsGeneratedInDegree A d₀ := by
  refine (G.isGeneratedInDegree_iff d₀).mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := r.surjective_π x
  have hy := ((r.grading 0).isGeneratedInDegree_iff _).mp (by simpa using hr 0) y
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span r.π hy)
  rintro _ ⟨z, hz, rfl⟩
  simpa using r.isHomogeneous_π.map_mem hz

omit [GradedAlgebra 𝒜] in
/-- Shifting the internal grading by `c` translates `d`-linearity to `(d + c)`-linearity. -/
@[simp]
theorem isShiftLinear_shift_iff (r : GradedProjectiveResolution.{uk, uA, uM, w} 𝒜 G)
    (c d : ℤ) :
    (r.shift c).IsShiftLinear d ↔ r.IsShiftLinear (d + c) := by
  simp only [isShiftLinear_iff, InternalGrading.isGeneratedInDegree_shift_iff, add_right_comm]

omit [GradedAlgebra 𝒜] in
/-- Shifting the internal grading of `r` by `d₀` yields a linear resolution if and only if `r` is
`d₀`-linear. -/
@[simp]
theorem isLinear_shift_iff (r : GradedProjectiveResolution.{uk, uA, uM, w} 𝒜 G) (d₀ : ℤ) :
    (r.shift d₀).IsLinear ↔ r.IsShiftLinear d₀ := by
  rw [← isShiftLinear_zero_iff, isShiftLinear_shift_iff, zero_add]

end Basic

section ExtCharacterization

open CategoryTheory CategoryTheory.Abelian

universe w v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {M N : GradedModuleCat.{v} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}

/-- The `n`-th term of a `d₀`-linear resolution admits no nonzero graded morphism into a target `N`
whose homogeneous piece in degree `d₀ + n` vanishes. -/
theorem IsShiftLinear.hom_eq_zero {d₀ : ℤ} (hr : r.IsShiftLinear d₀) (n : ℕ)
    (hN : N.grading.piece (d₀ + n) = ⊥) (f : r.termObj n ⟶ N) : f = 0 := by
  apply GradedModuleCat.hom_ext
  rw [GradedModuleCat.hom_zero]
  exact (r.grading n).linearMap_eq_zero_of_isGeneratedInDegree (isShiftLinear_iff.mp hr n)
    f.isHomogeneous (by simpa using hN)

/-- When `M` has a `d₀`-linear resolution, `Ext^n(M, N)` vanishes whenever `N` has trivial piece in
internal degree `d₀ + n`. -/
theorem IsShiftLinear.subsingleton_ext_of_piece_eq_bot [DirectSum.Decomposition 𝒜]
    [HasExt.{w} (GradedModuleCat.{v} 𝒜)] {d₀ : ℤ} (hr : r.IsShiftLinear d₀) (n : ℕ)
    (hN : N.grading.piece (d₀ + n) = ⊥) : Subsingleton (Ext.{w} M N n) := by
  have : Subsingleton (r.termObj n ⟶ N) :=
    subsingleton_of_forall_eq 0 (hr.hom_eq_zero n hN)
  have : Subsingleton (r.toProjectiveResolution.complex.X n ⟶ N) :=
    ((r.toProjectiveResolutionXIso n).homCongr (Iso.refl N)).injective.subsingleton
  exact r.toProjectiveResolution.subsingleton_ext_of_subsingleton_hom n

/-- A `d₀`-linear resolution forces `Ext^n(M, N)` to vanish against any target `N` concentrated in
an internal degree `p ≠ d₀ + n`. -/
theorem IsShiftLinear.subsingleton_ext_of_ne [DirectSum.Decomposition 𝒜]
    [HasExt.{w} (GradedModuleCat.{v} 𝒜)] {d₀ : ℤ} (hr : r.IsShiftLinear d₀) (p : ℤ)
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥) (n : ℕ) (hp : p ≠ d₀ + n) :
    Subsingleton (Ext.{w} M N n) :=
  hr.subsingleton_ext_of_piece_eq_bot n (hN (d₀ + n) hp.symm)

/-- With `(N.shiftObj j)_p = N_{p - j}`, a `d₀`-linear resolution of `M` forces
`Ext^n(M, N.shiftObj j)` to vanish for `j ≠ d₀ + n` whenever `N` is concentrated in degree `0`. -/
theorem IsShiftLinear.subsingleton_ext_shiftObj_of_ne [DirectSum.Decomposition 𝒜]
    [HasExt.{w} (GradedModuleCat.{v} 𝒜)] {d₀ : ℤ} (hr : r.IsShiftLinear d₀)
    (hN : ∀ q, q ≠ 0 → N.grading.piece q = ⊥) (n : ℕ) (j : ℤ) (hj : j ≠ d₀ + n) :
    Subsingleton (Ext.{w} M (N.shiftObj j) n) := by
  apply hr.subsingleton_ext_of_piece_eq_bot n
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [N.mem_shiftObj_piece_iff] at hy
  exact (Submodule.eq_bot_iff _).mp (hN (d₀ + n - j) (sub_ne_zero.mpr hj.symm)) y hy

/-- **Off-strand `Ext` vanishing characterizes `d₀`-linearity of bounded-below minimal
resolutions.** Over a nonnegatively graded algebra `𝒜`, a termwise bounded-below minimal graded
projective resolution of `M` is `d₀`-linear if and only if `Ext^n(M, N)` vanishes for every `n : ℕ`,
every `p ≠ d₀ + n`, and every graded module `N` concentrated in internal degree `p`. -/
theorem IsMinimal.isShiftLinear_iff_subsingleton_ext [GradedAlgebra 𝒜]
    [HasExt.{w} (GradedModuleCat.{v} 𝒜)] (hr : r.IsMinimal)
    (hneg : ∀ i < 0, 𝒜 i = ⊥) (b : ℕ → ℤ)
    (hbelow : ∀ n p, p < b n → (r.grading n).piece p = ⊥) (d₀ : ℤ) :
    r.IsShiftLinear d₀ ↔
      ∀ (n : ℕ) (p : ℤ), p ≠ d₀ + n →
        ∀ N : GradedModuleCat.{v} 𝒜,
          (∀ q, q ≠ p → N.grading.piece q = ⊥) →
          Subsingleton (Ext.{w} M N n) := by
  constructor
  · intro hlin n p hp N hN
    exact hlin.subsingleton_ext_of_ne p hN n hp
  · intro hExt
    rw [isShiftLinear_iff]
    intro n
    refine (InternalGrading.isGeneratedInDegree_iff_piece_le_positive_smul_top
      𝒜 hneg (b n) (hbelow n) (d₀ + n)).mpr fun p hp ↦ ?_
    have hQ : ∀ q, q ≠ p → ((r.termObj n).degreeQuotient p).grading.piece q = ⊥ :=
      fun _ hq ↦ (r.termObj n).degreeQuotient_piece_eq_bot hq
    exact (r.termObj n).piece_le_positive_smul_top_of_subsingleton_hom hneg p
      ((hr.subsingleton_ext_iff
        (((r.termObj n).degreeQuotient p).positive_smul_top_eq_bot_of_concentrated p hQ) n).mp
        (hExt n p hp _ hQ))

/-- Finite-term specialization of `IsMinimal.isShiftLinear_iff_subsingleton_ext`: when each term
`r.X n` is finite over `k`, finite grading support supplies the lower bounds automatically. -/
theorem IsMinimal.isShiftLinear_iff_subsingleton_ext_of_finite [GradedAlgebra 𝒜]
    [HasExt.{w} (GradedModuleCat.{v} 𝒜)] (hr : r.IsMinimal)
    [∀ n, Module.Finite k (r.X n)] (hneg : ∀ i < 0, 𝒜 i = ⊥) (d₀ : ℤ) :
    r.IsShiftLinear d₀ ↔
      ∀ (n : ℕ) (p : ℤ), p ≠ d₀ + n →
        ∀ N : GradedModuleCat.{v} 𝒜,
          (∀ q, q ≠ p → N.grading.piece q = ⊥) →
          Subsingleton (Ext.{w} M N n) := by
  classical
  choose b hb using fun n ↦ (r.grading n).finite_piece_ne_bot.bddBelow
  refine hr.isShiftLinear_iff_subsingleton_ext hneg b (fun n p hp ↦ ?_) d₀
  by_contra hne
  exact absurd (hb n hne) (not_le.mpr hp)

end ExtCharacterization

section Witnesses

open CategoryTheory

/-- Term family for the canonical length-`0` resolution of the `d₀`-shifted regular module over
`ℚ` with its trivial `ℤ`-grading (`ℚ` concentrated in degree `0`). -/
def trivialShiftCarrier : ℕ → Type
  | 0 => ℚ
  | _ + 1 => DirectSum PEmpty fun _ ↦ ℚ

/-- Pointwise `AddCommGroup` structure on `trivialShiftCarrier`. -/
scoped instance instAddCommGroupTrivialShiftCarrier :
    ∀ n : ℕ, AddCommGroup (trivialShiftCarrier n)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 1 => inferInstanceAs (AddCommGroup (DirectSum PEmpty fun _ ↦ ℚ))

/-- Pointwise `ℚ`-module structure on `trivialShiftCarrier`. -/
scoped instance instModuleTrivialShiftCarrier : ∀ n : ℕ, Module ℚ (trivialShiftCarrier n)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | _ + 1 => inferInstanceAs (Module ℚ (DirectSum PEmpty fun _ ↦ ℚ))

/-- Internal `ℤ`-grading on `trivialShiftCarrier n` placing `ℚ` at degree `d₀` for `n = 0` and
zero in positive homological degrees. -/
noncomputable def trivialShiftGrading (d₀ : ℤ) :
    ∀ n : ℕ, InternalGrading ℚ (trivialShiftCarrier n) ℤ
  | 0 => (InternalGrading.ofDecomposition (trivialGrading ℚ ℚ)).shift (-d₀)
  | _ + 1 => InternalGrading.directSum PEmpty.elim

private theorem subsingleton_trivialShiftCarrier_succ (n : ℕ) :
    Subsingleton (trivialShiftCarrier (n + 1)) :=
  ⟨fun _ _ ↦ DirectSum.ext fun i ↦ i.elim⟩

/-- Canonical length-`0` graded projective resolution of the `d₀`-shifted regular module over the
nontrivial `ℤ`-graded algebra `ℚ` concentrated in degree `0`. -/
noncomputable def trivialShiftResolution (d₀ : ℤ) :
    GradedProjectiveResolution.{0, 0, 0, 0} (trivialGrading ℚ ℚ)
      ((InternalGrading.ofDecomposition (trivialGrading ℚ ℚ)).shift (-d₀)) where
  X := trivialShiftCarrier
  grading := trivialShiftGrading d₀
  projective
    | 0 => inferInstanceAs (Module.Projective ℚ ℚ)
    | _ + 1 => inferInstanceAs (Module.Projective ℚ (DirectSum PEmpty fun _ ↦ ℚ))
  d _ := 0
  π := LinearMap.id
  isHomogeneous_d n := LinearMap.isHomogeneous_zero _ _ _
  isHomogeneous_π := LinearMap.isHomogeneous_id _
  surjective_π := Function.surjective_id
  exact_d_π x := by
    refine ⟨fun hx ↦ ⟨0, ?_⟩, ?_⟩
    · exact (map_zero _).trans hx.symm
    · rintro ⟨y, rfl⟩
      rfl
  exact_d_d n x := by
    have hsub := subsingleton_trivialShiftCarrier_succ n
    exact ⟨fun _ ↦ ⟨0, hsub.elim _ x⟩, fun _ ↦ rfl⟩

/-- Positive non-vacuity witness: over the nontrivial `ℤ`-graded algebra `ℚ` concentrated in degree
`0`, `trivialShiftResolution d₀` is `d₀`-linear for every `d₀ : ℤ`. -/
theorem isShiftLinear_trivialShiftResolution (d₀ : ℤ) :
    (trivialShiftResolution d₀).IsShiftLinear d₀ := by
  rw [isShiftLinear_iff]
  rintro (_ | n)
  · change ((InternalGrading.ofDecomposition
        (trivialGrading ℚ ℚ)).shift (-d₀)).IsGeneratedInDegree ℚ (d₀ + (0 : ℕ))
    rw [InternalGrading.isGeneratedInDegree_shift_iff]
    apply InternalGrading.isGeneratedInDegree_of_piece_eq_top
    rw [InternalGrading.ofDecomposition_piece]
    have hz : d₀ + (0 : ℕ) + -d₀ = 0 := by omega
    rw [hz, trivialGrading_zero]
  · rw [InternalGrading.isGeneratedInDegree_iff]
    intro x
    have hsub : Subsingleton ((trivialShiftResolution d₀).X (n + 1)) :=
      subsingleton_trivialShiftCarrier_succ n
    rw [hsub.elim x 0]
    exact Submodule.zero_mem _

/-- Negative non-vacuity witness: over the nontrivial `ℤ`-graded algebra `ℚ` concentrated in degree
`0`, `trivialShiftResolution d₀` is NOT `d₁`-linear whenever `d₁ ≠ d₀`. -/
theorem not_isShiftLinear_trivialShiftResolution_of_ne {d₀ d₁ : ℤ} (hne : d₁ ≠ d₀) :
    ¬ (trivialShiftResolution d₀).IsShiftLinear d₁ := by
  intro h
  have hgen :
      ((InternalGrading.ofDecomposition (trivialGrading ℚ ℚ)).shift (-d₀)).IsGeneratedInDegree
        ℚ (d₁ + (0 : ℕ)) := isShiftLinear_iff.mp h 0
  rw [InternalGrading.isGeneratedInDegree_shift_iff] at hgen
  have h0 := (InternalGrading.isGeneratedInDegree_iff _ _).mp hgen (1 : ℚ)
  have hnz : d₁ + (0 : ℕ) + -d₀ ≠ 0 := by omega
  rw [InternalGrading.ofDecomposition_piece, trivialGrading_eq_bot _ _ hnz] at h0
  simp at h0

end Witnesses

end GradedProjectiveResolution

/-! ### 2. Graded free `Hom` and minimal resolution Betti multiplicity formulas -/

namespace GradedModuleCat

section FreeMultiplicity

open CategoryTheory

universe uk uA uI

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- For a finite graded free `𝒜`-module `free 𝒜 d` (`[Fintype I]`) and a `k`-finite graded module
`N` concentrated in internal degree `0`, the dimension of `Hom_gr(free 𝒜 d, N.shiftObj j)` over `k`
equals `(Finset.univ.filter (d · = j)).card * finrank k N`. -/
theorem finrank_free_hom_shiftObj {I : Type uI} [Fintype I] (d : I → ℤ)
    (N : GradedModuleCat.{max uA uI} 𝒜) [Module.Finite k N]
    (hN : ∀ q, q ≠ 0 → N.grading.piece q = ⊥) (j : ℤ) :
    Module.finrank k (free 𝒜 d ⟶ N.shiftObj j) =
      (Finset.univ.filter fun i : I ↦ d i = j).card * Module.finrank k N := by
  classical
  have hNtop : N.grading.piece 0 = ⊤ := N.piece_eq_top_of_concentrated hN
  rw [(freeHomEquiv (d := d) (N.shiftObj j)).finrank_eq, Module.finrank_pi_fintype]
  have hpiece : ∀ i : I,
      Module.finrank k ((N.shiftObj j).grading.piece (d i)) =
        if d i = j then Module.finrank k N else 0 := by
    intro i
    have hshift : (N.shiftObj j).grading.piece (d i) = N.grading.piece (d i - j) := by
      ext x
      exact N.mem_shiftObj_piece_iff j (d i) x
    rw [hshift]
    by_cases hij : d i = j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim, hij, sub_self, hNtop]
      exact finrank_top k N
    · have hsub : d i - j ≠ 0 := sub_ne_zero.mpr hij
      rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, hN (d i - j) hsub]
      exact finrank_bot k N
  simp only [hpiece, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]

/-- Specialization of `finrank_free_hom_shiftObj` to a one-dimensional degree-`0` target (`finrank
k N = 1`), recovering the exact Betti multiplicity `(Finset.univ.filter (d · = j)).card`. -/
theorem finrank_free_hom_shiftObj_of_finrank_eq_one {I : Type uI} [Fintype I]
    (d : I → ℤ) (N : GradedModuleCat.{max uA uI} 𝒜) [Module.Finite k N]
    (hN : ∀ q, q ≠ 0 → N.grading.piece q = ⊥) (hdim : Module.finrank k N = 1) (j : ℤ) :
    Module.finrank k (free 𝒜 d ⟶ N.shiftObj j) =
      (Finset.univ.filter fun i : I ↦ d i = j).card := by
  rw [finrank_free_hom_shiftObj 𝒜 d N hN j, hdim, mul_one]

end FreeMultiplicity

end GradedModuleCat

namespace GradedProjectiveResolution

section MinimalMultiplicity

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe w uk uA uI

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  {M N : GradedModuleCat.{max uA uI} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, max uA uI, max uA uI} 𝒜 M.grading}
  [HasExt.{w} (GradedModuleCat.{max uA uI} 𝒜)]

/-- For a minimal graded projective resolution `r` of `M` whose `n`-th term is isomorphic in
`GradedModuleCat 𝒜` to a finite graded free module `free 𝒜 d` (`[Fintype I]`) and a `k`-finite
target `N` concentrated in degree `0`, `dim_k Ext^n(M, N.shiftObj j)` equals
`(Finset.univ.filter (d · = j)).card * finrank k N`. -/
theorem IsMinimal.finrank_ext_shiftObj_of_termObj_iso_free (hr : r.IsMinimal)
    {n : ℕ} {I : Type uI} [Fintype I] {d : I → ℤ} (e : r.termObj n ≅ free 𝒜 d)
    [Module.Finite k N] (hN : ∀ q, q ≠ 0 → N.grading.piece q = ⊥) (j : ℤ) :
    Module.finrank k (Ext.{w} M (N.shiftObj j) n) =
      (Finset.univ.filter fun i : I ↦ d i = j).card * Module.finrank k N := by
  have hNshift : ∀ q, q ≠ j → (N.shiftObj j).grading.piece q = ⊥ := by
    intro q hq
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [N.mem_shiftObj_piece_iff] at hy
    exact (Submodule.eq_bot_iff _).mp (hN (q - j) (sub_ne_zero.mpr hq)) y hy
  have hann : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k (N.shiftObj j)) = ⊥ :=
    (N.shiftObj j).positive_smul_top_eq_bot_of_concentrated j hNshift
  have heq := ((Linear.homCongr k e.symm (Iso.refl (N.shiftObj j))).trans
      (hr.extLinearEquiv hann n)).finrank_eq
  rw [← heq, finrank_free_hom_shiftObj 𝒜 d N hN j]

/-- One-dimensional target specialization of `IsMinimal.finrank_ext_shiftObj_of_termObj_iso_free`:
when `finrank k N = 1`, `dim_k Ext^n(M, N.shiftObj j) = (Finset.univ.filter (d · = j)).card`. -/
theorem IsMinimal.finrank_ext_shiftObj_of_iso_free_one
    (hr : r.IsMinimal) {n : ℕ} {I : Type uI} [Fintype I] {d : I → ℤ}
    (e : r.termObj n ≅ free 𝒜 d) [Module.Finite k N]
    (hN : ∀ q, q ≠ 0 → N.grading.piece q = ⊥) (hdim : Module.finrank k N = 1) (j : ℤ) :
    Module.finrank k (Ext.{w} M (N.shiftObj j) n) =
      (Finset.univ.filter fun i : I ↦ d i = j).card := by
  rw [hr.finrank_ext_shiftObj_of_termObj_iso_free e hN j, hdim, mul_one]

end MinimalMultiplicity

end GradedProjectiveResolution

/-! ### 3. Betti table shear and single-strand support -/

namespace Bigraded

open AddMonoidAlgebra

/-- The Betti shear additive automorphism `(i, r) ↦ (i, i + r)` on `ℤ × ℤ`, with inverse
`(i, j) ↦ (i, j - i)`. -/
def bettiShearAddEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun g := (g.1, g.1 + g.2)
  invFun g := (g.1, g.2 - g.1)
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp
  map_add' g h := by
    ext
    · rfl
    · dsimp
      omega

/-- Applying `bettiShearAddEquiv` sends `(g.1, g.2)` to `(g.1, g.1 + g.2)`. -/
@[simp, grind =]
theorem bettiShearAddEquiv_apply (g : ℤ × ℤ) :
    bettiShearAddEquiv g = (g.1, g.1 + g.2) :=
  rfl

/-- Applying `bettiShearAddEquiv.symm` sends `(g.1, g.2)` to `(g.1, g.2 - g.1)`. -/
@[simp, grind =]
theorem bettiShearAddEquiv_symm_apply (g : ℤ × ℤ) :
    bettiShearAddEquiv.symm g = (g.1, g.2 - g.1) :=
  rfl

/-- The semiring automorphism on bigraded Poincaré/Betti series `Series` (`AddMonoidAlgebra ℕ
(ℤ × ℤ)`) induced by `bettiShearAddEquiv`, sending `(i, r)` to `(i, i + r)`. -/
noncomputable def bettiShearEquiv : Series ≃+* Series :=
  (AddMonoidAlgebra.domCongr ℕ ℕ bettiShearAddEquiv).toRingEquiv

/-- Defining equation for `bettiShearEquiv`. -/
theorem bettiShearEquiv_def :
    bettiShearEquiv = (AddMonoidAlgebra.domCongr ℕ ℕ bettiShearAddEquiv).toRingEquiv :=
  rfl

/-- Action of `bettiShearEquiv` on a single bigraded monomial `single (i, r) c`. -/
@[simp, grind =]
theorem bettiShearEquiv_single (i r : ℤ) (c : ℕ) :
    bettiShearEquiv (single (i, r) c) = single (i, i + r) c := by
  simp [bettiShearEquiv_def]

/-- Action of `bettiShearEquiv.symm` on a single bigraded monomial `single (i, j) c`. -/
@[simp, grind =]
theorem bettiShearEquiv_symm_single (i j : ℤ) (c : ℕ) :
    bettiShearEquiv.symm (single (i, j) c) = single (i, j - i) c := by
  change (AddMonoidAlgebra.domCongr ℕ ℕ bettiShearAddEquiv.symm) (single (i, j) c) = _
  simp

/-- The `(i, j)`-th coefficient of `bettiShearEquiv P` equals `P.coeff (i, j - i)`. -/
@[simp, grind =]
theorem coeff_bettiShearEquiv (P : Series) (i j : ℤ) :
    (bettiShearEquiv P).coeff (i, j) = P.coeff (i, j - i) := by
  simp [bettiShearEquiv_def]

/-- The `(i, r)`-th coefficient of `bettiShearEquiv.symm P` equals `P.coeff (i, i + r)`. -/
@[simp, grind =]
theorem coeff_bettiShearEquiv_symm (P : Series) (i r : ℤ) :
    (bettiShearEquiv.symm P).coeff (i, r) = P.coeff (i, i + r) := by
  change ((AddMonoidAlgebra.domCongr ℕ ℕ bettiShearAddEquiv.symm) P).coeff (i, r) = _
  simp

/-- The Eisenbud–Macaulay2 Betti table entry in row `r : ℤ` and homological column `i : ℕ`:
`T_{r, i}(P) = P.coeff (i, i + r)`. -/
def bettiTableEntry (P : Series) (r : ℤ) (i : ℕ) : ℕ :=
  P.coeff ((i : ℤ), (i : ℤ) + r)

/-- Defining equation for `bettiTableEntry`. -/
theorem bettiTableEntry_def (P : Series) (r : ℤ) (i : ℕ) :
    bettiTableEntry P r i = P.coeff ((i : ℤ), (i : ℤ) + r) :=
  rfl

/-- Every Betti table entry of the zero series vanishes. -/
@[simp, grind =]
theorem bettiTableEntry_zero (r : ℤ) (i : ℕ) :
    bettiTableEntry 0 r i = 0 := by
  simp [bettiTableEntry_def]

/-- Betti table entries are additive in the bigraded series `P`. -/
@[simp]
theorem bettiTableEntry_add (P Q : Series) (r : ℤ) (i : ℕ) :
    bettiTableEntry (P + Q) r i = bettiTableEntry P r i + bettiTableEntry Q r i := by
  simp [bettiTableEntry_def]

/-- Betti table entry of a single bigraded monomial `single (m, a) c`. -/
@[simp]
theorem bettiTableEntry_single (m a r : ℤ) (i : ℕ) (c : ℕ) :
    bettiTableEntry (single (m, a) c) r i = if m = i ∧ a = (i : ℤ) + r then c else 0 := by
  simp only [bettiTableEntry_def, coeff_single, Finsupp.single_apply, Prod.mk.injEq]
  exact if_congr (and_congr eq_comm eq_comm) rfl rfl

/-- `bettiTableEntry P r i` is the `(i, r)` coefficient of the inverse-sheared series
`bettiShearEquiv.symm P`. -/
theorem bettiTableEntry_eq_coeff_bettiShearEquiv_symm (P : Series) (r : ℤ) (i : ℕ) :
    bettiTableEntry P r i = (bettiShearEquiv.symm P).coeff ((i : ℤ), r) :=
  (coeff_bettiShearEquiv_symm P (i : ℤ) r).symm

/-- Both `bettiShearEquiv` and its inverse preserve total Betti dimension `totalDim`. -/
@[simp]
theorem totalDim_bettiShearEquiv (P : Series) :
    totalDim (bettiShearEquiv P) = totalDim P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single g c =>
      obtain ⟨i, r⟩ := g
      simp

/-- The inverse Betti shear preserves total Betti dimension `totalDim`. -/
@[simp]
theorem totalDim_bettiShearEquiv_symm (P : Series) :
    totalDim (bettiShearEquiv.symm P) = totalDim P := by
  simpa using (totalDim_bettiShearEquiv (bettiShearEquiv.symm P)).symm

/-- A bigraded Poincaré series `P` is **supported on the `d₀`-strand** (`d₀ : ℤ`) when every
nonzero coefficient `P.coeff (m, a) ≠ 0` lies on the line `a = d₀ + m`. -/
def IsSupportedOnStrand (P : Series) (d₀ : ℤ) : Prop :=
  ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → a = d₀ + m

/-- Defining equation for `IsSupportedOnStrand`. -/
theorem isSupportedOnStrand_def (P : Series) (d₀ : ℤ) :
    IsSupportedOnStrand P d₀ = ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → a = d₀ + m :=
  rfl

/-- Characterization of `d₀`-strand support via nonzero coefficients of `P`. -/
@[grind =]
theorem isSupportedOnStrand_iff {P : Series} {d₀ : ℤ} :
    IsSupportedOnStrand P d₀ ↔ ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → a = d₀ + m :=
  Iff.rfl

/-- The zero series is vacuously supported on every strand `d₀`. -/
@[simp]
theorem isSupportedOnStrand_zero_series (d₀ : ℤ) : IsSupportedOnStrand 0 d₀ := by
  simp [isSupportedOnStrand_iff]

/-- A nonzero single monomial `single (m, a) c` is supported on the `d₀`-strand iff `a = d₀ + m`.
-/
@[simp]
theorem isSupportedOnStrand_single_iff {m a d₀ : ℤ} {c : ℕ} (hc : c ≠ 0) :
    IsSupportedOnStrand (single (m, a) c) d₀ ↔ a = d₀ + m := by
  rw [isSupportedOnStrand_iff]
  constructor
  · intro h
    exact h m a (by simp [hc])
  · intro ha m' a' hne
    rw [coeff_single, Finsupp.single_apply_ne_zero] at hne
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne.1.symm
    exact ha

/-- Support on the `d₀`-strand is closed under addition of bigraded series. -/
theorem IsSupportedOnStrand.add {P Q : Series} {d₀ : ℤ}
    (hP : IsSupportedOnStrand P d₀) (hQ : IsSupportedOnStrand Q d₀) :
    IsSupportedOnStrand (P + Q) d₀ := by
  rw [isSupportedOnStrand_iff] at hP hQ ⊢
  intro m a hne
  rw [coeff_add, add_apply, ne_eq, Nat.add_eq_zero_iff, not_and_or] at hne
  rcases hne with hneP | hneQ
  · exact hP m a (by simpa using hneP)
  · exact hQ m a (by simpa using hneQ)

/-- Support on the `0`-strand is equivalent to diagonal support `TauCeti.Bigraded.IsDiagonal`. -/
@[simp]
theorem isSupportedOnStrand_zero_iff (P : Series) :
    IsSupportedOnStrand P 0 ↔ IsDiagonal P := by
  rw [isSupportedOnStrand_iff, isDiagonal_iff]
  constructor
  · intro h m a hma
    by_contra hne
    exact hma (by simpa using (h m a hne).symm)
  · intro h m a hne
    by_contra hma
    exact hne (h m a (Ne.symm (by simpa using hma)))

/-- `P` is supported on the `d₀`-strand if and only if the inverse-sheared series
`bettiShearEquiv.symm P` is concentrated in second degree `d₀`. -/
theorem isSupportedOnStrand_iff_bettiShearEquiv_symm (P : Series) (d₀ : ℤ) :
    IsSupportedOnStrand P d₀ ↔
      ∀ i r : ℤ, (bettiShearEquiv.symm P).coeff (i, r) ≠ 0 → r = d₀ := by
  rw [isSupportedOnStrand_iff]
  constructor
  · intro h i r hne
    rw [coeff_bettiShearEquiv_symm] at hne
    have := h i (i + r) hne
    omega
  · intro h m a hne
    have hr := h m (a - m) (by
      rw [coeff_bettiShearEquiv_symm]
      simpa [add_sub_cancel] using hne)
    omega

/-- For a series supported in nonnegative homological degrees, `d₀`-strand support is equivalent to
concentration of `bettiTableEntry P` in row `d₀`. -/
theorem isSupportedOnStrand_iff_bettiTableEntry_of_nonneg (P : Series)
    (hnonneg : ∀ m a : ℤ, m < 0 → P.coeff (m, a) = 0) (d₀ : ℤ) :
    IsSupportedOnStrand P d₀ ↔ ∀ (i : ℕ) (r : ℤ), bettiTableEntry P r i ≠ 0 → r = d₀ := by
  rw [isSupportedOnStrand_iff_bettiShearEquiv_symm]
  constructor
  · intro h i r hne
    exact h (i : ℤ) r (by rwa [← bettiTableEntry_eq_coeff_bettiShearEquiv_symm])
  · intro h i r hne
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact h n r (by rwa [bettiTableEntry_eq_coeff_bettiShearEquiv_symm])
    · rw [coeff_bettiShearEquiv_symm, hnonneg i (i + r) (not_le.mp hi)] at hne
      exact (hne rfl).elim

/-- Positive non-vacuity witness: `single (1, d₀ + 1) 1` is a nonzero series supported on strand
`d₀`. -/
theorem exists_ne_zero_and_isSupportedOnStrand (d₀ : ℤ) :
    ∃ P : Series, P ≠ 0 ∧ IsSupportedOnStrand P d₀ := by
  refine ⟨single (1, d₀ + 1) 1, ?_, (isSupportedOnStrand_single_iff one_ne_zero).mpr rfl⟩
  intro h
  have := congrArg (fun Q : Series ↦ Q.coeff (1, d₀ + 1)) h
  simp at this

/-- Negative non-vacuity witness: `single (0, d₀ + 1) 1` is NOT supported on strand `d₀`. -/
theorem exists_not_isSupportedOnStrand (d₀ : ℤ) :
    ∃ P : Series, ¬ IsSupportedOnStrand P d₀ :=
  ⟨single (0, d₀ + 1) 1, by
    rw [isSupportedOnStrand_single_iff one_ne_zero]
    omega⟩

/-! ### 4. Syzygetic Castelnuovo–Mumford regularity -/

/-- The **syzygetic Castelnuovo–Mumford regularity** of a bigraded Poincaré/Betti series
`P : Series`, defined as `sup_{(i, j) ∈ supp(P)} (j - i)` in `WithBot ℤ` (taking the value `⊥` on
the zero series). -/
noncomputable def regularity (P : Series) : WithBot ℤ :=
  P.coeff.support.sup fun g ↦ ((g.2 - g.1 : ℤ) : WithBot ℤ)

/-- Defining equation for `regularity`. -/
theorem regularity_def (P : Series) :
    regularity P = P.coeff.support.sup fun g ↦ ((g.2 - g.1 : ℤ) : WithBot ℤ) :=
  rfl

/-- The regularity of the zero series is `⊥`. -/
@[simp]
theorem regularity_zero : regularity 0 = ⊥ := by
  simp [regularity_def]

/-- The regularity of `P` equals `⊥` if and only if `P = 0`. -/
@[simp, grind =]
theorem regularity_eq_bot_iff {P : Series} : regularity P = ⊥ ↔ P = 0 := by
  rw [regularity_def, Finset.sup_eq_bot_iff]
  constructor
  · intro h
    ext g
    by_cases hg : g ∈ P.coeff.support
    · exact absurd (h g hg) WithBot.coe_ne_bot
    · exact Finsupp.notMem_support_iff.mp hg
  · rintro rfl g hg
    simp at hg

/-- The regularity of a nonzero single monomial `single (i, j) c` is `j - i`. -/
@[simp]
theorem regularity_single {i j : ℤ} {c : ℕ} (hc : c ≠ 0) :
    regularity (single (i, j) c) = ((j - i : ℤ) : WithBot ℤ) := by
  have hsupp : (single (i, j) c : Series).coeff.support = {(i, j)} := by
    ext g
    rw [coeff_single, Finsupp.mem_support_single, Finset.mem_singleton]
    exact ⟨And.left, fun hg ↦ ⟨hg, hc⟩⟩
  rw [regularity_def, hsupp, Finset.sup_singleton]

/-- `regularity P ≤ r` holds iff `a - m ≤ r` whenever `P.coeff (m, a) ≠ 0`. -/
theorem regularity_le_iff {P : Series} {r : WithBot ℤ} :
    regularity P ≤ r ↔ ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → ((a - m : ℤ) : WithBot ℤ) ≤ r := by
  rw [regularity_def, Finset.sup_le_iff]
  constructor
  · intro h m a hne
    exact h (m, a) (Finsupp.mem_support_iff.mpr hne)
  · intro h g hg
    exact h g.1 g.2 (Finsupp.mem_support_iff.mp hg)

/-- Every bidegree `(m, a)` in the support of `P` bounds `regularity P` below by `a - m`. -/
theorem le_regularity_of_coeff_ne_zero {P : Series} {m a : ℤ} (h : P.coeff (m, a) ≠ 0) :
    ((a - m : ℤ) : WithBot ℤ) ≤ regularity P :=
  Finset.le_sup (f := fun g : ℤ × ℤ ↦ ((g.2 - g.1 : ℤ) : WithBot ℤ))
    (Finsupp.mem_support_iff.mpr h)

/-- Syzygetic regularity of a sum of nonnegative Betti series is the maximum of their
regularities. -/
@[simp]
theorem regularity_add (P Q : Series) :
    regularity (P + Q) = max (regularity P) (regularity Q) := by
  apply le_antisymm
  · rw [regularity_le_iff]
    intro m a hne
    rw [coeff_add, add_apply, ne_eq, Nat.add_eq_zero_iff, not_and_or] at hne
    rcases hne with hP | hQ
    · exact (le_regularity_of_coeff_ne_zero (by simpa using hP)).trans (le_max_left _ _)
    · exact (le_regularity_of_coeff_ne_zero (by simpa using hQ)).trans (le_max_right _ _)
  · exact max_le
      (regularity_le_iff.mpr fun m a hP ↦ le_regularity_of_coeff_ne_zero (by
        rw [coeff_add, add_apply]
        omega))
      (regularity_le_iff.mpr fun m a hQ ↦ le_regularity_of_coeff_ne_zero (by
        rw [coeff_add, add_apply]
        omega))

/-- **Künneth additivity of syzygetic regularity**: `regularity (P * Q) = regularity P +
regularity Q` in `WithBot ℤ` for all `P Q : Series`. -/
@[simp]
theorem regularity_mul (P Q : Series) :
    regularity (P * Q) = regularity P + regularity Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  have hPsupp : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hP)
  have hQsupp : Q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hQ)
  obtain ⟨gP, hgP, hmaxP⟩ := Finset.exists_mem_eq_sup P.coeff.support hPsupp
    (fun g : ℤ × ℤ ↦ ((g.2 - g.1 : ℤ) : WithBot ℤ))
  obtain ⟨gQ, hgQ, hmaxQ⟩ := Finset.exists_mem_eq_sup Q.coeff.support hQsupp
    (fun g : ℤ × ℤ ↦ ((g.2 - g.1 : ℤ) : WithBot ℤ))
  apply le_antisymm
  · rw [regularity_def, regularity_def, regularity_def]
    refine AddMonoidAlgebra.sup_support_coeff_mul_le (fun g h ↦ ?_) P Q
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    dsimp
    omega
  · have hprod_pos : 0 < (P * Q).coeff (gP + gQ) := by
      rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hgP)
      simpa only [neg_add_cancel_left] using
        Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hgP))
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hgQ))
    have hdiff : ((gP.2 - gP.1) + (gQ.2 - gQ.1) : ℤ) = (gP + gQ).2 - (gP + gQ).1 := by
      dsimp
      omega
    calc regularity P + regularity Q
        = ((gP.2 - gP.1 : ℤ) : WithBot ℤ) + ((gQ.2 - gQ.1 : ℤ) : WithBot ℤ) := by
            rw [regularity_def, regularity_def, hmaxP, hmaxQ]
      _ = (((gP + gQ).2 - (gP + gQ).1 : ℤ) : WithBot ℤ) := by
            rw [← WithBot.coe_add, hdiff]
      _ ≤ regularity (P * Q) := le_regularity_of_coeff_ne_zero hprod_pos.ne'

/-- Lower strand bound: if `P ≠ 0` has no support strictly below the `d₀`-strand (`d₀ + m ≤ a`
whenever `P.coeff (m, a) ≠ 0`), then `(d₀ : WithBot ℤ) ≤ regularity P`. -/
theorem le_regularity_of_forall_add_le {P : Series} {d₀ : ℤ}
    (hbelow : ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → d₀ + m ≤ a) (hP : P ≠ 0) :
    (d₀ : WithBot ℤ) ≤ regularity P := by
  have hsupp : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hP)
  obtain ⟨⟨m, a⟩, hg⟩ := hsupp
  have hne : P.coeff (m, a) ≠ 0 := Finsupp.mem_support_iff.mp hg
  have hle : (d₀ : WithBot ℤ) ≤ ((a - m : ℤ) : WithBot ℤ) :=
    WithBot.coe_le_coe.mpr (by have := hbelow m a hne; omega)
  exact hle.trans (le_regularity_of_coeff_ne_zero hne)

/-- If `P ≠ 0` is supported on strand `d₀`, then `regularity P = d₀`. -/
theorem IsSupportedOnStrand.regularity_eq_coe {P : Series} {d₀ : ℤ}
    (hstrand : IsSupportedOnStrand P d₀) (hP : P ≠ 0) :
    regularity P = (d₀ : WithBot ℤ) := by
  apply le_antisymm
  · rw [regularity_le_iff]
    intro m a hne
    rw [WithBot.coe_le_coe]
    have := hstrand m a hne
    omega
  · exact le_regularity_of_forall_add_le
      (fun m a hne ↦ by have := hstrand m a hne; omega) hP

/-- Under the lower strand bound `d₀ + m ≤ a` on `supp(P)`, `regularity P = d₀` if and only if
`P ≠ 0` and `P` is supported on strand `d₀`. -/
theorem regularity_eq_coe_iff_isSupportedOnStrand {P : Series} {d₀ : ℤ}
    (hbelow : ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → d₀ + m ≤ a) :
    regularity P = (d₀ : WithBot ℤ) ↔ P ≠ 0 ∧ IsSupportedOnStrand P d₀ := by
  constructor
  · intro hreg
    refine ⟨?_, isSupportedOnStrand_iff.mpr fun m a hne ↦ ?_⟩
    · rintro rfl
      rw [regularity_zero] at hreg
      exact WithBot.coe_ne_bot hreg.symm
    · have hupper : ((a - m : ℤ) : WithBot ℤ) ≤ (d₀ : WithBot ℤ) := by
        rw [← hreg]
        exact le_regularity_of_coeff_ne_zero hne
      have hle1 : a - m ≤ d₀ := WithBot.coe_le_coe.mp hupper
      have hle2 : d₀ + m ≤ a := hbelow m a hne
      omega
  · rintro ⟨hP, hstrand⟩
    exact hstrand.regularity_eq_coe hP

end Bigraded

/-! ### 5. Short-exact-sequence regularity vanishing bounds on `GradedExt` -/

section ExactRegularityBounds

open CategoryTheory CategoryTheory.Abelian

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {e : C ≌ C} {S : ShortComplex C} {Y : C}

/-- **Middle-term regularity bound** along a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`:
if `GradedExt e S.X₁ Y n j` vanishes for `j - n > r₁` and `GradedExt e S.X₃ Y n j` vanishes for
`j - n > r₃`, then `GradedExt e S.X₂ Y n j` vanishes for `j - n > max r₁ r₃`. -/
theorem subsingleton_gradedExt_of_shortExact₂' (hS : S.ShortExact) {r₁ r₃ : ℤ}
    (h₁ : ∀ (n : ℕ) (j : ℤ), r₁ < j - n → Subsingleton (GradedExt.{w} e S.X₁ Y n j))
    (h₃ : ∀ (n : ℕ) (j : ℤ), r₃ < j - n → Subsingleton (GradedExt.{w} e S.X₃ Y n j))
    (n : ℕ) (j : ℤ) (h : max r₁ r₃ < j - n) :
    Subsingleton (GradedExt.{w} e S.X₂ Y n j) := by
  have := h₃ n j ((le_max_right r₁ r₃).trans_lt h)
  have := h₁ n j ((le_max_left r₁ r₃).trans_lt h)
  exact subsingleton_of_exact (exact_precomp hS ((e ^ j).functor.obj Y) n)

/-- **Subobject regularity bound** along a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`:
if `GradedExt e S.X₂ Y n j` vanishes for `j - n > r₂` and `GradedExt e S.X₃ Y n j` vanishes for
`j - n > r₃`, then `GradedExt e S.X₁ Y n j` vanishes for `j - n > max r₂ (r₃ + 1)`. -/
theorem subsingleton_gradedExt_of_shortExact₁' (hS : S.ShortExact) {r₂ r₃ : ℤ}
    (h₂ : ∀ (n : ℕ) (j : ℤ), r₂ < j - n → Subsingleton (GradedExt.{w} e S.X₂ Y n j))
    (h₃ : ∀ (n : ℕ) (j : ℤ), r₃ < j - n → Subsingleton (GradedExt.{w} e S.X₃ Y n j))
    (n : ℕ) (j : ℤ) (h : max r₂ (r₃ + 1) < j - n) :
    Subsingleton (GradedExt.{w} e S.X₁ Y n j) := by
  have := h₂ n j ((le_max_left r₂ (r₃ + 1)).trans_lt h)
  have hr₃ : r₃ < j - ((n + 1 : ℕ) : ℤ) := by
    have := (le_max_right r₂ (r₃ + 1)).trans_lt h
    push_cast
    omega
  have := h₃ (n + 1) j hr₃
  exact subsingleton_of_exact (exact_precomp₁ hS ((e ^ j).functor.obj Y) n (n + 1) (Nat.one_add n))

/-- **Quotient regularity bound** along a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`:
if `GradedExt e S.X₁ Y n j` vanishes for `j - n > r₁` and `GradedExt e S.X₂ Y n j` vanishes for
`j - n > r₂`, then `GradedExt e S.X₃ Y n j` vanishes for `j - n > max (r₁ - 1) r₂`. -/
theorem subsingleton_gradedExt_of_shortExact₃' (hS : S.ShortExact) {r₁ r₂ : ℤ}
    (h₁ : ∀ (n : ℕ) (j : ℤ), r₁ < j - n → Subsingleton (GradedExt.{w} e S.X₁ Y n j))
    (h₂ : ∀ (n : ℕ) (j : ℤ), r₂ < j - n → Subsingleton (GradedExt.{w} e S.X₂ Y n j))
    (n : ℕ) (j : ℤ) (h : max (r₁ - 1) r₂ < j - n) :
    Subsingleton (GradedExt.{w} e S.X₃ Y n j) := by
  cases n with
  | zero =>
      have := hS.epi_g
      have := h₂ 0 j ((le_max_right (r₁ - 1) r₂).trans_lt h)
      exact (Ext.precomp_mk₀_injective_of_epi ((e ^ j).functor.obj Y) S.g).subsingleton
  | succ m =>
      have hr₁ : r₁ < j - (m : ℤ) := by
        have := (le_max_left (r₁ - 1) r₂).trans_lt h
        push_cast at this
        omega
      have := h₁ m j hr₁
      have := h₂ (m + 1) j ((le_max_right (r₁ - 1) r₂).trans_lt h)
      exact subsingleton_of_exact
        (exact_precomp₃ hS ((e ^ j).functor.obj Y) m (m + 1) (Nat.one_add m))

/-- Extended `WithBot ℤ` form of `subsingleton_gradedExt_of_shortExact₂'`, uniformly covering zero
objects whose regularity bound is `⊥ = -∞`. -/
theorem subsingleton_gradedExt_withBot_of_shortExact₂' (hS : S.ShortExact) {r₁ r₃ : WithBot ℤ}
    (h₁ : ∀ (n : ℕ) (j : ℤ), r₁ < ((j - n : ℤ) : WithBot ℤ) →
      Subsingleton (GradedExt.{w} e S.X₁ Y n j))
    (h₃ : ∀ (n : ℕ) (j : ℤ), r₃ < ((j - n : ℤ) : WithBot ℤ) →
      Subsingleton (GradedExt.{w} e S.X₃ Y n j))
    (n : ℕ) (j : ℤ) (h : max r₁ r₃ < ((j - n : ℤ) : WithBot ℤ)) :
    Subsingleton (GradedExt.{w} e S.X₂ Y n j) := by
  have := h₃ n j ((le_max_right r₁ r₃).trans_lt h)
  have := h₁ n j ((le_max_left r₁ r₃).trans_lt h)
  exact subsingleton_of_exact (exact_precomp hS ((e ^ j).functor.obj Y) n)

/-- Extended `WithBot ℤ` form of `subsingleton_gradedExt_of_shortExact₁'` (where `⊥ + 1 = ⊥` in
`WithBot ℤ`). -/
theorem subsingleton_gradedExt_withBot_of_shortExact₁' (hS : S.ShortExact) {r₂ r₃ : WithBot ℤ}
    (h₂ : ∀ (n : ℕ) (j : ℤ), r₂ < ((j - n : ℤ) : WithBot ℤ) →
      Subsingleton (GradedExt.{w} e S.X₂ Y n j))
    (h₃ : ∀ (n : ℕ) (j : ℤ), r₃ < ((j - n : ℤ) : WithBot ℤ) →
      Subsingleton (GradedExt.{w} e S.X₃ Y n j))
    (n : ℕ) (j : ℤ) (h : max r₂ (r₃ + 1) < ((j - n : ℤ) : WithBot ℤ)) :
    Subsingleton (GradedExt.{w} e S.X₁ Y n j) := by
  have := h₂ n j ((le_max_left r₂ (r₃ + 1)).trans_lt h)
  have hr₃ : r₃ < ((j - ((n + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ) := by
    cases r₃ with
    | bot => exact WithBot.bot_lt_coe _
    | coe a =>
        have ha : ((a + 1 : ℤ) : WithBot ℤ) < ((j - n : ℤ) : WithBot ℤ) :=
          (le_max_right r₂ ((a : WithBot ℤ) + 1)).trans_lt h
        rw [WithBot.coe_lt_coe] at ha ⊢
        push_cast
        omega
  have := h₃ (n + 1) j hr₃
  exact subsingleton_of_exact (exact_precomp₁ hS ((e ^ j).functor.obj Y) n (n + 1) (Nat.one_add n))

/-- Extended `WithBot ℤ` form of `subsingleton_gradedExt_of_shortExact₃'`, using `r₁ + (-1)` in
`WithBot ℤ` (so `⊥ + (-1) = ⊥` and `(a : WithBot ℤ) + (-1) = ((a - 1 : ℤ) : WithBot ℤ)`). -/
theorem subsingleton_gradedExt_withBot_of_shortExact₃' (hS : S.ShortExact) {r₁ r₂ : WithBot ℤ}
    (h₁ : ∀ (n : ℕ) (j : ℤ), r₁ < ((j - n : ℤ) : WithBot ℤ) →
      Subsingleton (GradedExt.{w} e S.X₁ Y n j))
    (h₂ : ∀ (n : ℕ) (j : ℤ), r₂ < ((j - n : ℤ) : WithBot ℤ) →
      Subsingleton (GradedExt.{w} e S.X₂ Y n j))
    (n : ℕ) (j : ℤ) (h : max (r₁ + (-1 : ℤ)) r₂ < ((j - n : ℤ) : WithBot ℤ)) :
    Subsingleton (GradedExt.{w} e S.X₃ Y n j) := by
  cases n with
  | zero =>
      have := hS.epi_g
      have := h₂ 0 j ((le_max_right (r₁ + (-1 : ℤ)) r₂).trans_lt h)
      exact (Ext.precomp_mk₀_injective_of_epi ((e ^ j).functor.obj Y) S.g).subsingleton
  | succ m =>
      have hr₁ : r₁ < ((j - m : ℤ) : WithBot ℤ) := by
        cases r₁ with
        | bot => exact WithBot.bot_lt_coe _
        | coe a =>
            have ha : (a : WithBot ℤ) + (-1 : ℤ) < ((j - ((m + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ) :=
              (le_max_left ((a : WithBot ℤ) + (-1 : ℤ)) r₂).trans_lt h
            rw [← WithBot.coe_add, WithBot.coe_lt_coe] at ha
            rw [WithBot.coe_lt_coe]
            push_cast at ha
            omega
      have := h₁ m j hr₁
      have := h₂ (m + 1) j ((le_max_right (r₁ + (-1 : ℤ)) r₂).trans_lt h)
      exact subsingleton_of_exact
        (exact_precomp₃ hS ((e ^ j).functor.obj Y) m (m + 1) (Nat.one_add m))

end ExactRegularityBounds

end TauCeti
