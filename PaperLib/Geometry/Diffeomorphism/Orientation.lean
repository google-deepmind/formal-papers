module

public import TauCeti.Geometry.Diffeomorphism.Cerf
public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Orientation.Sign

import Mathlib.GroupTheory.Index
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Diffeomorphism.Sphere.Isotopy
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Sphere.Connected
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Orientation-Preserving Diffeomorphisms and the Orientation Sign Character

Global orientation preservation and reversal for $C^n$ ($n \ge 1$) diffeomorphisms between oriented
finite-dimensional real manifolds (possibly with boundary or corners), the orientation-preserving
subgroup $\mathrm{Diff}_+^n(M, o)$, local constancy and the connected dichotomy of the pointwise
orientation sign, the global orientation sign character $\varepsilon_o \colon \mathrm{Diff}^n(M) \to
\mathbb{Z}^\times$, weak Whitney clopenness and path invariance, diffeotopy preservation, circle
witnesses on $\mathbb{R}/T\mathbb{Z}$, and Cerf's theorem via $\mathrm{Diff}_+^\infty(S^3)$.

## Main declarations

* `Diffeomorph.IsOrientationPreserving`, `Diffeomorph.IsOrientationReversing`: global orientation
  preservation and reversal, with `Diffeomorph.IsOrientationPreserving.refl`, `.trans`, `.symm`,
  `Diffeomorph.IsOrientationReversing.symm`, and `.trans_isOrientationReversing`.
* `Diffeomorph.orientationPreservingSubgroup`, `Diffeomorph.orientationPreservingCongr`: the
  subgroup $\mathrm{Diff}_+^n(M, o) \le \mathrm{Diff}^n(M)$ ($n \ne 0$) and conjugation isomorphism.
* `Diffeomorph.isLocallyConstant_orientationSign`,
  `Diffeomorph.isOrientationPreserving_or_isOrientationReversing`,
  `Diffeomorph.orientationSignHom`: local constancy, preconnected dichotomy, and the character
  $\varepsilon_o \colon \mathrm{Diff}^n(M) \to \mathbb{Z}^\times$ with kernel
  $\mathrm{Diff}_+^n(M, o)$ and index $\le 2$ (equal to $2$ under an orientation-reversing element).
* `TauCeti.Diffeotopy.final_mem_orientationPreservingSubgroup`,
  `Diffeomorph.isClopen_orientationPreservingSubgroup`,
  `Diffeomorph.orientationSignHom_eq_of_joined`:
  diffeotopy invariance and weak Whitney clopenness / path-component constancy.
* `Diffeomorph.addCircleAddRight`, `Diffeomorph.addCircleNeg`,
  `Diffeomorph.index_orientationPreservingSubgroup_addCircle`: circle witnesses of index $2$.
* `TauCeti.cerfTheorem_iff_forall_mem_orientationPreservingSubgroup_joined_one`: equivalence of
  `TauCeti.CerfTheorem` with path-connectedness of $\mathrm{Diff}_+^\infty(S^3, o)$.
-/

@[expose] public section

open Set Filter Topology Bundle Module Metric TauCeti.Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

/-! ### Global orientation preservation, reversal, and the orientation-preserving subgroup -/

section GlobalPreserving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N]
  {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold K 1 P] {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- A diffeomorphism $f \in \mathrm{Diff}^n(M, N)$ is globally orientation-preserving with respect
to $(o, o')$ if it preserves orientation at every point $x \in M$. -/
def IsOrientationPreserving (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : Prop :=
  ∀ x : M, o.IsOrientationPreservingAt o' f x

/-- Explicit pointwise definition of `Diffeomorph.IsOrientationPreserving`. -/
theorem isOrientationPreserving_def (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) :
    IsOrientationPreserving o o' f = ∀ x : M, o.IsOrientationPreservingAt o' f x := (rfl)

/-- Pointwise characterization of `Diffeomorph.IsOrientationPreserving`. -/
@[simp, grind =]
theorem isOrientationPreserving_iff {o : Orientation I M ι} {o' : Orientation J N ι}
    {f : M ≃ₘ^n⟮I, J⟯ N} :
    IsOrientationPreserving o o' f ↔ ∀ x : M, o.IsOrientationPreservingAt o' f x := Iff.rfl

/-- A diffeomorphism $f \in \mathrm{Diff}^n(M, N)$ is globally orientation-reversing with respect
to $(o, o')$ if it reverses orientation at every point $x \in M$. -/
def IsOrientationReversing (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : Prop :=
  ∀ x : M, o.IsOrientationReversingAt o' f x

/-- Explicit pointwise definition of `Diffeomorph.IsOrientationReversing`. -/
theorem isOrientationReversing_def (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) :
    IsOrientationReversing o o' f = ∀ x : M, o.IsOrientationReversingAt o' f x := (rfl)

/-- Pointwise characterization of `Diffeomorph.IsOrientationReversing`. -/
@[simp, grind =]
theorem isOrientationReversing_iff {o : Orientation I M ι} {o' : Orientation J N ι}
    {f : M ≃ₘ^n⟮I, J⟯ N} :
    IsOrientationReversing o o' f ↔ ∀ x : M, o.IsOrientationReversingAt o' f x := Iff.rfl

/-- Negating the source orientation exchanges global preservation and reversal. -/
@[grind =]
theorem isOrientationPreserving_neg_left (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : IsOrientationPreserving (-o) o' f ↔ IsOrientationReversing o o' f := by
  simp [isOrientationPreserving_iff, isOrientationReversing_iff]

/-- Negating the target orientation exchanges global preservation and reversal. -/
@[grind =]
theorem isOrientationPreserving_neg_right (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : IsOrientationPreserving o (-o') f ↔ IsOrientationReversing o o' f := by
  simp [isOrientationPreserving_iff, isOrientationReversing_iff]

/-- Negating the source orientation exchanges global reversal and preservation. -/
@[grind =]
theorem isOrientationReversing_neg_left (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : IsOrientationReversing (-o) o' f ↔ IsOrientationPreserving o o' f := by
  simp [isOrientationPreserving_iff, isOrientationReversing_iff]

/-- Negating the target orientation exchanges global reversal and preservation. -/
@[grind =]
theorem isOrientationReversing_neg_right (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : IsOrientationReversing o (-o') f ↔ IsOrientationPreserving o o' f := by
  simp [isOrientationPreserving_iff, isOrientationReversing_iff]

/-- Simultaneously negating both orientations leaves global orientation preservation unchanged. -/
theorem isOrientationPreserving_neg_left_neg_right (o : Orientation I M ι) (o' : Orientation J N ι)
    (f : M ≃ₘ^n⟮I, J⟯ N) : IsOrientationPreserving (-o) (-o') f ↔ IsOrientationPreserving o o' f :=
  (isOrientationPreserving_neg_left o (-o') f).trans (isOrientationReversing_neg_right o o' f)

/-- The identity diffeomorphism `Diffeomorph.refl` is globally orientation-preserving. -/
theorem IsOrientationPreserving.refl (o : Orientation I M ι) :
    IsOrientationPreserving o o (Diffeomorph.refl I M n) :=
  Orientation.isOrientationPreservingAt_id o

/-- The unit `1` of the self-diffeomorphism group is globally orientation-preserving. -/
theorem IsOrientationPreserving.one (o : Orientation I M ι) :
    IsOrientationPreserving o o (1 : M ≃ₘ^n⟮I, I⟯ M) := IsOrientationPreserving.refl o

/-- Composition (`Diffeomorph.trans`) preserves global orientation preservation. -/
theorem IsOrientationPreserving.trans {o : Orientation I M ι} {o' : Orientation J N ι}
    {o'' : Orientation K P ι} {f : M ≃ₘ^n⟮I, J⟯ N} {g : N ≃ₘ^n⟮J, K⟯ P}
    (hf : IsOrientationPreserving o o' f) (hg : IsOrientationPreserving o' o'' g) :
    IsOrientationPreserving o o'' (f.trans g) := fun x ↦ (hg (f x)).comp (hf x)

/-- Group multiplication `g * f = g ∘ f` of orientation-preserving self-diffeomorphisms is
orientation-preserving. -/
theorem IsOrientationPreserving.mul {o : Orientation I M ι} {g f : M ≃ₘ^n⟮I, I⟯ M}
    (hg : IsOrientationPreserving o o g) (hf : IsOrientationPreserving o o f) :
    IsOrientationPreserving o o (g * f) := hf.trans hg

/-- Composing two orientation-reversing diffeomorphisms is orientation-preserving. -/
theorem IsOrientationReversing.trans_isOrientationReversing {o : Orientation I M ι}
    {o' : Orientation J N ι} {o'' : Orientation K P ι} {f : M ≃ₘ^n⟮I, J⟯ N} {g : N ≃ₘ^n⟮J, K⟯ P}
    (hf : IsOrientationReversing o o' f) (hg : IsOrientationReversing o' o'' g) :
    IsOrientationPreserving o o'' (f.trans g) := fun x ↦ (hg (f x)).comp (hf x)

/-- Following an orientation-reversing diffeomorphism by an orientation-preserving one reverses. -/
theorem IsOrientationReversing.trans_isOrientationPreserving {o : Orientation I M ι}
    {o' : Orientation J N ι} {o'' : Orientation K P ι} {f : M ≃ₘ^n⟮I, J⟯ N} {g : N ≃ₘ^n⟮J, K⟯ P}
    (hf : IsOrientationReversing o o' f) (hg : IsOrientationPreserving o' o'' g) :
    IsOrientationReversing o o'' (f.trans g) := fun x ↦ (hg (f x)).comp_reversing (hf x)

/-- Following an orientation-preserving diffeomorphism by an orientation-reversing one reverses. -/
theorem IsOrientationPreserving.trans_isOrientationReversing {o : Orientation I M ι}
    {o' : Orientation J N ι} {o'' : Orientation K P ι} {f : M ≃ₘ^n⟮I, J⟯ N} {g : N ≃ₘ^n⟮J, K⟯ P}
    (hf : IsOrientationPreserving o o' f) (hg : IsOrientationReversing o' o'' g) :
    IsOrientationReversing o o'' (f.trans g) := fun x ↦ (hg (f x)).comp_preserving (hf x)

/-- Inversion of a $C^n$ ($n \ne 0$) orientation-preserving diffeomorphism preserves orientation. -/
theorem IsOrientationPreserving.symm {o : Orientation I M ι} {o' : Orientation J N ι}
    {f : M ≃ₘ^n⟮I, J⟯ N} (hf : IsOrientationPreserving o o' f) (hn : n ≠ 0) :
    IsOrientationPreserving o' o f.symm := fun y ↦ (hf (f.symm y)).diffeomorph_symm hn

/-- Inversion of a $C^n$ ($n \ne 0$) orientation-reversing diffeomorphism reverses orientation. -/
theorem IsOrientationReversing.symm {o : Orientation I M ι} {o' : Orientation J N ι}
    {f : M ≃ₘ^n⟮I, J⟯ N} (hf : IsOrientationReversing o o' f) (hn : n ≠ 0) :
    IsOrientationReversing o' o f.symm :=
  (isOrientationPreserving_neg_right o' o f.symm).mp
    (((isOrientationPreserving_neg_left o o' f).mpr hf).symm hn)

/-- Explicit carrier set of `Diffeomorph.orientationPreservingSubgroup`. -/
theorem orientationPreservingSubgroup_def (o : Orientation I M ι) (hn : n ≠ 0) :
    (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M)) =
      {f | IsOrientationPreserving o o f} := by
  ext f; exact mem_orientationPreservingSubgroup_iff

/-- Negating the manifold orientation leaves the orientation-preserving diffeomorphism subgroup
unchanged: $\mathrm{Diff}_+^n(M, -o) = \mathrm{Diff}_+^n(M, o)$. -/
@[simp]
theorem orientationPreservingSubgroup_neg (o : Orientation I M ι) (hn : n ≠ 0) :
    orientationPreservingSubgroup hn (-o) = orientationPreservingSubgroup hn o := by
  ext f
  simp only [mem_orientationPreservingSubgroup_iff, ← isOrientationPreserving_iff]
  exact isOrientationPreserving_neg_left_neg_right o o f

/-- Conjugating a self-diffeomorphism by an orientation-preserving diffeomorphism $e \colon
(M, o) \xrightarrow{\sim} (N, o')$ preserves global orientation preservation. -/
theorem isOrientationPreserving_diffCongr_iff {o : Orientation I M ι} {o' : Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : IsOrientationPreserving o o' e) (hn : n ≠ 0)
    (φ : M ≃ₘ^n⟮I, I⟯ M) :
    IsOrientationPreserving o' o' (diffCongr e φ) ↔ IsOrientationPreserving o o φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ diffCongr_apply e φ ▸ ((he.symm hn).trans h).trans he⟩
  have h' : IsOrientationPreserving o o (diffCongr e.symm (diffCongr e φ)) := by
    rw [diffCongr_apply, show e.symm.symm = e from Diffeomorph.ext fun _ ↦ rfl]
    exact (he.trans h).trans (he.symm hn)
  rwa [← diffCongr_symm, MulEquiv.symm_apply_apply] at h'

/-- Conjugation `Diffeomorph.diffCongr e` by an orientation-preserving diffeomorphism $e$ maps
$\mathrm{Diff}_+^n(M, o)$ onto $\mathrm{Diff}_+^n(N, o')$. -/
theorem map_orientationPreservingSubgroup_diffCongr {o : Orientation I M ι}
    {o' : Orientation J N ι} {e : M ≃ₘ^n⟮I, J⟯ N} (he : IsOrientationPreserving o o' e)
    (hn : n ≠ 0) :
    (orientationPreservingSubgroup hn o).map (diffCongr e).toMonoidHom =
      orientationPreservingSubgroup hn o' := by
  ext ψ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_orientationPreservingSubgroup_iff,
    ← isOrientationPreserving_iff]
  refine ⟨fun ⟨φ, hφ, hψ⟩ ↦ hψ ▸ (isOrientationPreserving_diffCongr_iff he hn φ).mpr hφ,
    fun hψ ↦ ⟨(diffCongr e).symm ψ, ?_, (diffCongr e).apply_symm_apply ψ⟩⟩
  rw [diffCongr_symm]
  exact (isOrientationPreserving_diffCongr_iff (he.symm hn) hn ψ).mpr hψ

/-- Group isomorphism $\mathrm{Diff}_+^n(M, o) \simeq^* \mathrm{Diff}_+^n(N, o')$ induced by
conjugation along an orientation-preserving diffeomorphism $e \in \mathrm{Diff}^n(M, N)$. -/
noncomputable def orientationPreservingCongr {o : Orientation I M ι} {o' : Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : IsOrientationPreserving o o' e) (hn : n ≠ 0) :
    orientationPreservingSubgroup hn o ≃* orientationPreservingSubgroup hn o' where
  toFun φ := ⟨diffCongr e φ.val, mem_orientationPreservingSubgroup_iff.mpr
    ((isOrientationPreserving_diffCongr_iff he hn φ.val).mpr
      (mem_orientationPreservingSubgroup_iff.mp φ.property))⟩
  invFun ψ := ⟨diffCongr e.symm ψ.val, mem_orientationPreservingSubgroup_iff.mpr
    ((isOrientationPreserving_diffCongr_iff (he.symm hn) hn ψ.val).mpr
      (mem_orientationPreservingSubgroup_iff.mp ψ.property))⟩
  left_inv φ := Subtype.ext <| by
    change diffCongr e.symm (diffCongr e φ.val) = φ.val
    rw [← diffCongr_symm, MulEquiv.symm_apply_apply]
  right_inv ψ := Subtype.ext <| by
    change diffCongr e (diffCongr e.symm ψ.val) = ψ.val
    rw [← diffCongr_symm, MulEquiv.apply_symm_apply]
  map_mul' φ₁ φ₂ := Subtype.ext <| map_mul (diffCongr e) φ₁.val φ₂.val

/-- Explicit elementwise formula for `Diffeomorph.orientationPreservingCongr`. -/
theorem orientationPreservingCongr_def {o : Orientation I M ι} {o' : Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : IsOrientationPreserving o o' e) (hn : n ≠ 0)
    (φ : orientationPreservingSubgroup hn o) :
    orientationPreservingCongr he hn φ =
      ⟨diffCongr e φ, mem_orientationPreservingSubgroup_iff.mpr
        ((isOrientationPreserving_diffCongr_iff he hn φ).mpr
          (mem_orientationPreservingSubgroup_iff.mp φ.property))⟩ := (rfl)

/-- Applying `Diffeomorph.orientationPreservingCongr` acts as `Diffeomorph.diffCongr` on the
underlying self-diffeomorphism. -/
@[simp, grind =]
theorem coe_orientationPreservingCongr_apply {o : Orientation I M ι} {o' : Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : IsOrientationPreserving o o' e) (hn : n ≠ 0)
    (φ : orientationPreservingSubgroup hn o) :
    (orientationPreservingCongr he hn φ : N ≃ₘ^n⟮J, J⟯ N) = diffCongr e φ := (rfl)

/-- The inverse of `Diffeomorph.orientationPreservingCongr he hn` conjugates by `e.symm`. -/
@[simp, grind =]
theorem orientationPreservingCongr_symm {o : Orientation I M ι} {o' : Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : IsOrientationPreserving o o' e) (hn : n ≠ 0) :
    (orientationPreservingCongr he hn).symm = orientationPreservingCongr (he.symm hn) hn := by
  ext ψ x; rfl

end GlobalPreserving

/-! ### Local constancy, connected dichotomy, and the orientation sign character -/

section OrientationSign

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- At every point of a $C^n$ ($n \ne 0$) diffeomorphism, the pointwise orientation sign is either
$1$ or $-1$. -/
theorem orientationSign_eq_one_or_eq_neg_one [IsManifold I 1 M] [IsManifold J 1 N]
    (o : Orientation I M ι) (o' : Orientation J N ι) (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M) :
    o.orientationSign o' f x = 1 ∨ o.orientationSign o' f x = -1 :=
  Orientation.orientationSign_eq_one_or_eq_neg_one (f.isInvertible_mfderiv hn)

/-- For every $C^n$ ($n \ne 0$) diffeomorphism $f \in \mathrm{Diff}^n(M, N)$, the pointwise
orientation sign $x \mapsto \mathrm{sgn}_{o, o'}(f, x)$ is locally constant on $M$. -/
theorem isLocallyConstant_orientationSign [IsManifold I 1 M] [IsManifold J 1 N]
    (o : Orientation I M ι) (o' : Orientation J N ι) (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) :
    IsLocallyConstant fun x : M ↦ o.orientationSign o' f x :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun _ ↦
    Orientation.eventually_orientationSign_eq
      (f.contMDiffAt.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)) (f.isInvertible_mfderiv hn)

/-- On a preconnected manifold $M$, the pointwise orientation sign of a $C^n$ ($n \ne 0$)
diffeomorphism is constant across all points of $M$. -/
theorem orientationSign_eq_orientationSign [IsManifold I 1 M] [IsManifold J 1 N]
    [PreconnectedSpace M] (o : Orientation I M ι) (o' : Orientation J N ι) (f : M ≃ₘ^n⟮I, J⟯ N)
    (hn : n ≠ 0) (x y : M) : o.orientationSign o' f x = o.orientationSign o' f y :=
  (isLocallyConstant_orientationSign o o' f hn).apply_eq_of_preconnectedSpace x y

/-- **Connected dichotomy**: on a preconnected oriented manifold $M$, every $C^n$ ($n \ne 0$)
diffeomorphism $f \in \mathrm{Diff}^n(M, N)$ is either globally orientation-preserving or globally
orientation-reversing. -/
theorem isOrientationPreserving_or_isOrientationReversing [IsManifold I 1 M] [IsManifold J 1 N]
    [PreconnectedSpace M] (o : Orientation I M ι) (o' : Orientation J N ι) (f : M ≃ₘ^n⟮I, J⟯ N)
    (hn : n ≠ 0) : IsOrientationPreserving o o' f ∨ IsOrientationReversing o o' f := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    rcases orientationSign_eq_one_or_eq_neg_one o o' f hn x₀ with h1 | hneg1
    · exact .inl fun x ↦ Orientation.orientationSign_eq_one_iff.mp
        ((orientationSign_eq_orientationSign o o' f hn x x₀).trans h1)
    · exact .inr fun x ↦ Orientation.orientationSign_eq_neg_one_iff.mp
        ((orientationSign_eq_orientationSign o o' f hn x x₀).trans hneg1)
  · exact .inl fun x ↦ (hM ⟨x⟩).elim

/-- On a nonempty manifold, no diffeomorphism is simultaneously globally orientation-preserving and
globally orientation-reversing. -/
theorem not_isOrientationPreserving_and_isOrientationReversing
    [IsManifold I 1 M] [IsManifold J 1 N] [Nonempty M]
    (o : Orientation I M ι) (o' : Orientation J N ι) (f : M ≃ₘ^n⟮I, J⟯ N) :
    ¬ (IsOrientationPreserving o o' f ∧ IsOrientationReversing o o' f) := fun ⟨hp, hr⟩ ↦
  let ⟨x₀⟩ := ‹Nonempty M›
  Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f x₀ ⟨hp x₀, hr x₀⟩

/-- On a connected manifold, global orientation reversal is the negation of global orientation
preservation for $C^n$ ($n \ne 0$) diffeomorphisms. -/
theorem isOrientationReversing_iff_not_isOrientationPreserving
    [IsManifold I 1 M] [IsManifold J 1 N] [ConnectedSpace M]
    (o : Orientation I M ι) (o' : Orientation J N ι) (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) :
    IsOrientationReversing o o' f ↔ ¬ IsOrientationPreserving o o' f :=
  ⟨fun hr hp ↦ not_isOrientationPreserving_and_isOrientationReversing o o' f ⟨hp, hr⟩,
    (isOrientationPreserving_or_isOrientationReversing o o' f hn).resolve_left⟩

end OrientationSign

section OrientationCharacter

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- The **orientation sign character** $\varepsilon_o \colon \mathrm{Diff}^n(M) \to
\mathbb{Z}^\times = \{\pm 1\}$ on a connected oriented manifold $(M, o)$ for $n \ne 0$, sending
globally orientation-preserving diffeomorphisms to $1$ and globally orientation-reversing
diffeomorphisms to $-1$. -/
noncomputable def orientationSignHom (o : Orientation I M ι) (hn : n ≠ 0) :
    (M ≃ₘ^n⟮I, I⟯ M) →* ℤˣ where
  toFun f := @ite _ (IsOrientationPreserving o o f) (Classical.propDecidable _) 1 (-1)
  map_one' := by
    change @ite _ (IsOrientationPreserving o o 1) (Classical.propDecidable _) 1 (-1) = 1
    exact ite_eq_left (IsOrientationPreserving.one o)
  map_mul' f g := by
    change @ite _ (IsOrientationPreserving o o (f * g)) (Classical.propDecidable _) 1 (-1) =
      @ite _ (IsOrientationPreserving o o f) (Classical.propDecidable _) 1 (-1) *
        @ite _ (IsOrientationPreserving o o g) (Classical.propDecidable _) 1 (-1)
    rcases isOrientationPreserving_or_isOrientationReversing o o f hn with hf | hf <;>
      rcases isOrientationPreserving_or_isOrientationReversing o o g hn with hg | hg
    · rw [ite_eq_left (hf.mul hg), ite_eq_left hf, ite_eq_left hg, mul_one]
    · have hng := (isOrientationReversing_iff_not_isOrientationPreserving o o g hn).mp hg
      have hnfg := (isOrientationReversing_iff_not_isOrientationPreserving o o (f * g) hn).mp
        (hg.trans_isOrientationPreserving hf)
      rw [ite_eq_right hnfg, ite_eq_left hf, ite_eq_right hng, one_mul]
    · have hnf := (isOrientationReversing_iff_not_isOrientationPreserving o o f hn).mp hf
      have hnfg := (isOrientationReversing_iff_not_isOrientationPreserving o o (f * g) hn).mp
        (hg.trans_isOrientationReversing hf)
      rw [ite_eq_right hnfg, ite_eq_right hnf, ite_eq_left hg, mul_one]
    · have hnf := (isOrientationReversing_iff_not_isOrientationPreserving o o f hn).mp hf
      have hng := (isOrientationReversing_iff_not_isOrientationPreserving o o g hn).mp hg
      have hfg : IsOrientationPreserving o o (f * g) := mul_def f g ▸
        hg.trans_isOrientationReversing hf
      rw [ite_eq_left hfg, ite_eq_right hnf, ite_eq_right hng, neg_one_mul, neg_neg]

/-- Explicit conditional formula for `Diffeomorph.orientationSignHom`. -/
theorem orientationSignHom_def (o : Orientation I M ι) {hn : n ≠ 0} (f : M ≃ₘ^n⟮I, I⟯ M) :
    orientationSignHom o hn f =
      @ite _ (IsOrientationPreserving o o f) (Classical.propDecidable _) 1 (-1) := (rfl)

/-- Coerced to $\mathbb{Z}$, `Diffeomorph.orientationSignHom o hn f` equals the pointwise
orientation sign `o.orientationSign o f x` at every point $x \in M$, establishing basepoint
independence. -/
theorem coe_orientationSignHom (o : Orientation I M ι) (hn : n ≠ 0) (f : M ≃ₘ^n⟮I, I⟯ M) (x : M) :
    (orientationSignHom o hn f : ℤ) = o.orientationSign o f x := by
  rw [orientationSignHom_def]
  rcases isOrientationPreserving_or_isOrientationReversing o o f hn with hf | hf
  · rw [ite_eq_left hf, Units.val_one,
      Orientation.orientationSign_of_isOrientationPreservingAt (hf x)]
  · rw [ite_eq_right ((isOrientationReversing_iff_not_isOrientationPreserving o o f hn).mp hf),
      Units.val_neg, Units.val_one, Orientation.orientationSign_of_isOrientationReversingAt (hf x)]

/-- Uniqueness of the orientation sign character: any homomorphism $\chi \colon \mathrm{Diff}^n(M)
\to \mathbb{Z}^\times$ whose integer value agrees with $\mathrm{sgn}_{o, o}(f, x_0)$ at some point
$x_0 \in M$ coincides with `Diffeomorph.orientationSignHom o hn`. -/
theorem orientationSignHom_eq_of_forall_coe (o : Orientation I M ι) (hn : n ≠ 0)
    (χ : (M ≃ₘ^n⟮I, I⟯ M) →* ℤˣ) (x₀ : M)
    (hχ : ∀ f : M ≃ₘ^n⟮I, I⟯ M, (χ f : ℤ) = o.orientationSign o f x₀) :
    χ = orientationSignHom o hn := by
  ext f; exact (hχ f).trans (coe_orientationSignHom o hn f x₀).symm

/-- `orientationSignHom o hn f = 1` if and only if $f$ is globally orientation-preserving. -/
@[simp, grind =]
theorem orientationSignHom_eq_one_iff {o : Orientation I M ι} {hn : n ≠ 0} {f : M ≃ₘ^n⟮I, I⟯ M} :
    orientationSignHom o hn f = 1 ↔ IsOrientationPreserving o o f := by
  rw [orientationSignHom_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `orientationSignHom o hn f = -1` if and only if $f$ is globally orientation-reversing. -/
@[simp, grind =]
theorem orientationSignHom_eq_neg_one_iff {o : Orientation I M ι} {hn : n ≠ 0}
    {f : M ≃ₘ^n⟮I, I⟯ M} : orientationSignHom o hn f = -1 ↔ IsOrientationReversing o o f := by
  rw [isOrientationReversing_iff_not_isOrientationPreserving o o f hn,
    ← orientationSignHom_eq_one_iff (hn := hn)]
  rcases Int.units_eq_one_or (orientationSignHom o hn f) with h | h <;> simp [h]

/-- The kernel of the orientation sign character is the orientation-preserving subgroup:
$\ker(\varepsilon_o) = \mathrm{Diff}_+^n(M, o)$. -/
@[simp]
theorem ker_orientationSignHom (o : Orientation I M ι) (hn : n ≠ 0) :
    (orientationSignHom o hn).ker = orientationPreservingSubgroup hn o := by
  ext f; exact orientationSignHom_eq_one_iff.trans mem_orientationPreservingSubgroup_iff.symm

/-- Reversing the manifold orientation leaves the global orientation sign character unchanged:
$\varepsilon_{-o} = \varepsilon_o$. -/
@[simp]
theorem orientationSignHom_neg (o : Orientation I M ι) (hn : n ≠ 0) :
    orientationSignHom (-o) hn = orientationSignHom o hn := by
  ext f
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  rw [coe_orientationSignHom (-o) hn f x₀, coe_orientationSignHom o hn f x₀,
    Orientation.orientationSign_neg_left, Orientation.orientationSign_neg_right, neg_neg]

/-- On a connected oriented manifold, $\mathrm{Diff}_+^n(M, o)$ is a normal subgroup of
$\mathrm{Diff}^n(M)$. -/
instance instNormalOrientationPreservingSubgroup (o : Orientation I M ι) (hn : n ≠ 0) :
    (orientationPreservingSubgroup hn o).Normal :=
  ker_orientationSignHom o hn ▸ (orientationSignHom o hn).normal_ker

/-- The index $[\mathrm{Diff}^n(M) : \mathrm{Diff}_+^n(M, o)]$ on a connected oriented manifold is
at most $2$. -/
theorem index_orientationPreservingSubgroup_le_two (o : Orientation I M ι) (hn : n ≠ 0) :
    (orientationPreservingSubgroup hn o).index ≤ 2 := by
  rw [← ker_orientationSignHom o hn, Subgroup.index_ker]
  exact (Nat.card_le_card_of_injective (orientationSignHom o hn).range.subtype
    Subtype.val_injective).trans (by simp)

/-- If $M$ admits an orientation-reversing $C^n$ ($n \ne 0$) self-diffeomorphism $r$, then the
orientation sign character $\varepsilon_o \colon \mathrm{Diff}^n(M) \to \mathbb{Z}^\times$ is
surjective. -/
theorem surjective_orientationSignHom_of_isOrientationReversing {o : Orientation I M ι}
    {hn : n ≠ 0} {r : M ≃ₘ^n⟮I, I⟯ M} (hr : IsOrientationReversing o o r) :
    Function.Surjective (orientationSignHom o hn) := fun u ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨r, orientationSignHom_eq_neg_one_iff.mpr hr⟩

/-- If $M$ admits an orientation-reversing $C^n$ ($n \ne 0$) self-diffeomorphism $r$, then
$[\mathrm{Diff}^n(M) : \mathrm{Diff}_+^n(M, o)] = 2$. -/
theorem index_orientationPreservingSubgroup_eq_two_of_isOrientationReversing {o : Orientation I M ι}
    {hn : n ≠ 0} {r : M ≃ₘ^n⟮I, I⟯ M} (hr : IsOrientationReversing o o r) :
    (orientationPreservingSubgroup hn o).index = 2 := by
  rw [← ker_orientationSignHom o hn, Subgroup.index_ker,
    (orientationSignHom o hn).range_eq_top_of_surjective
      (surjective_orientationSignHom_of_isOrientationReversing hr), Subgroup.card_top]; simp

end OrientationCharacter

/-! ### Weak Whitney clopenness and path-component invariance -/

section WeakWhitney

open scoped TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N] {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [CompactSpace M] [FiniteDimensional ℝ E'] in
private lemma fderivWithin_eq_inCoordinates
    (hn : 1 ≤ n) (f : M ≃ₘ^n⟮I, J⟯ N) (x : M) (b : N) :
    let : IsManifold I 1 M := .of_le hn
    let : IsManifold J 1 N := .of_le hn
    ∀ (hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet)
      (hfb : f x ∈ (trivializationAt E' (TangentSpace J) b).baseSet),
      fderivWithin ℝ (extChartAt J b ∘ f ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x x) =
        (((trivializationAt E' (TangentSpace J) b).continuousLinearEquivAt ℝ (f x) hfb :
          TangentSpace J (f x) →L[ℝ] E').comp
          ((mfderiv I J f x).comp
            (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x hx).symm :
              E →L[ℝ] TangentSpace I x))) := by
  intro _ _ hx hfb
  have hfx_chart : f x ∈ (chartAt H' b).source := by
    rwa [← TangentBundle.trivializationAt_baseSet (I := J)]
  have hfx_ext : f x ∈ (extChartAt J b).source := by rwa [extChartAt_source]
  have hset : ∀ᶠ y in 𝓝 (extChartAt I x x), (y ∈ (extChartAt I x).target ↔ y ∈ range I) := by
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (extChartAt_target_mem_nhdsWithin x)] with y hy
    exact ⟨fun h ↦ extChartAt_target_subset_range x h, hy⟩
  have h_in : ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J) x x b (f x)
      (mfderiv I J f x) =
      (((trivializationAt E' (TangentSpace J) b).continuousLinearEquivAt ℝ (f x) hfb :
        TangentSpace J (f x) →L[ℝ] E').comp
        ((mfderiv I J f x).comp
          (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x hx).symm :
            E →L[ℝ] TangentSpace I x))) :=
    ContinuousLinearMap.inCoordinates_eq hx hfb
  have h_core : ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J) x x b (f x)
      (mfderiv I J f x) =
      (tangentCoordChange J (f x) b (f x) ∘L mfderiv I J f x ∘L
        tangentCoordChange I x x x : E →L[ℝ] E') :=
    (tangentBundleCore I M).inCoordinates_eq (tangentBundleCore J N) (mfderiv I J f x)
      (mem_chart_source H x) hfx_chart
  rw [fderivWithin_congr_set (eventuallyEqSet_iff.mpr hset),
    f.continuous.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm
      (mem_extChartAt_source x) hfx_ext, ← h_core, h_in]

/-- Pointwise orientation preservation at $x \in M$ is an open condition on $\mathrm{Diff}^n(M, N)$
in the weak Whitney $C^n$ topology for $1 \le n$. -/
theorem eventually_isOrientationPreservingAt_weakWhitney
    (hn : 1 ≤ n) (o : Orientation I M ι) (o' : Orientation J N ι) {f₀ : M ≃ₘ^n⟮I, J⟯ N} {x : M} :
    let : IsManifold I 1 M := .of_le hn
    let : IsManifold J 1 N := .of_le hn
    o.IsOrientationPreservingAt o' f₀ x →
      ∀ᶠ f : M ≃ₘ^n⟮I, J⟯ N in 𝓝 f₀, o.IsOrientationPreservingAt o' f x := by
  classical
  intro _ _ h₀
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  let e := trivializationAt E (TangentSpace I) x
  let e' := trivializationAt E' (TangentSpace J) (f₀ x)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have ha : f₀ x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f₀ x)
  let D (f : M ≃ₘ^n⟮I, J⟯ N) := f.mfderivToContinuousLinearEquiv hn0 x
  have hDc (f : M ≃ₘ^n⟮I, J⟯ N) : (D f : TangentSpace I x →L[ℝ] TangentSpace J (f x)) =
      mfderiv I J f x := f.mfderivToContinuousLinearEquiv_coe hn0
  let T (f : M ≃ₘ^n⟮I, J⟯ N) (hf : f x ∈ e'.baseSet) : E ≃L[ℝ] E' :=
    ((e.continuousLinearEquivAt ℝ x hx).symm.trans (D f)).trans
      (e'.continuousLinearEquivAt ℝ (f x) hf)
  let η := e.mapOrientation ι hx (o.orientationAt x)
  have hread (f : M ≃ₘ^n⟮I, J⟯ N) (hf : f x ∈ e'.baseSet) :
      o.IsOrientationPreservingAt o' f x ↔ _root_.Orientation.map ι (T f hf).toLinearEquiv η =
        e'.mapOrientation ι hf (o'.orientationAt (f x)) :=
    Orientation.isOrientationPreservingAt_iff_map_eq o o' _ x (f₀ x) (D f) (hDc f) hx hf
  let c (f : M ≃ₘ^n⟮I, J⟯ N) : E →L[ℝ] E' :=
    fderivWithin ℝ (extChartAt J (f₀ x) ∘ f ∘ (extChartAt I x).symm)
      (extChartAt I x).target (extChartAt I x x)
  have hc_tendsto : ContinuousAt c f₀ := by
    have hw₀ : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
    have hf₀ : f₀.toContMDiffMap ((extChartAt I x).symm (extChartAt I x x)) ∈
        (extChartAt J (f₀ x)).source := by
      rw [Diffeomorph.coe_coe, (extChartAt I x).left_inv (mem_extChartAt_source x)]
      exact mem_extChartAt_source (f₀ x)
    exact (TauCeti.tendsto_fderivWithin_extChartAt hn hw₀ hf₀).comp
      (Diffeomorph.continuous_toContMDiffMap.continuousAt.tendsto.prodMk
        (tendsto_const_pure.mono_right (pure_le_nhdsWithin hw₀)))
  have hcT (f : M ≃ₘ^n⟮I, J⟯ N) (hf : f x ∈ e'.baseSet) : c f = (T f hf : E →L[ℝ] E') := by
    dsimp only [c]; rw [fderivWithin_eq_inCoordinates hn f x (f₀ x) hx hf]
    ext v; simp [T, ← hDc f, e, e']
  let K (f : M ≃ₘ^n⟮I, J⟯ N) : E →L[ℝ] E := ((T f₀ ha).symm : E' →L[ℝ] E).comp (c f)
  have hKa : K f₀ = ContinuousLinearMap.id ℝ E := by ext v; simp [K, hcT f₀ ha]
  have hpos : ∀ᶠ f : M ≃ₘ^n⟮I, J⟯ N in 𝓝 f₀, 0 < (K f).det := by
    have hdet_cont : ContinuousAt (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ (K f).det) f₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.clm_comp hc_tendsto)
    exact hdet_cont.eventually (lt_mem_nhds (by simp [hKa, ContinuousLinearMap.det]))
  have heval : Continuous fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f x := Diffeomorph.continuous_eval_const x
  have hbase : ∀ᶠ f : M ≃ₘ^n⟮I, J⟯ N in 𝓝 f₀, f x ∈ e'.baseSet :=
    heval.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds ha)
  have ho := o'.toVectorBundleOrientation.eventually_mapOrientation_eq o'.card_eq e' ha
  simp only [Orientation.toVectorBundleOrientation_apply] at ho
  have hop_ev : ∀ᶠ f : M ≃ₘ^n⟮I, J⟯ N in 𝓝 f₀, ∀ hf : f x ∈ e'.baseSet,
      e'.mapOrientation ι hf (o'.orientationAt (f x)) =
        e'.mapOrientation ι ha (o'.orientationAt (f₀ x)) := (heval.tendsto f₀).eventually ho
  filter_upwards [hpos, hbase, hop_ev] with f hpos_f hf hop
  have hmaps := (_root_.Orientation.map_eq_map_iff_det_pos η (T f hf).toLinearEquiv
    (T f₀ ha).toLinearEquiv o.card_eq).mpr (by convert hpos_f using 2; ext v; simp [K, hcT f hf])
  exact (hread f hf).mpr ((hmaps.trans ((hread f₀ ha).mp h₀)).trans (hop hf).symm)

/-- Pointwise orientation reversal at $x \in M$ is an open condition on $\mathrm{Diff}^n(M, N)$ in
the weak Whitney $C^n$ topology for $1 \le n$. -/
theorem eventually_isOrientationReversingAt_weakWhitney
    (hn : 1 ≤ n) (o : Orientation I M ι) (o' : Orientation J N ι) {f₀ : M ≃ₘ^n⟮I, J⟯ N} {x : M} :
    let : IsManifold I 1 M := .of_le hn
    let : IsManifold J 1 N := .of_le hn
    o.IsOrientationReversingAt o' f₀ x →
      ∀ᶠ f : M ≃ₘ^n⟮I, J⟯ N in 𝓝 f₀, o.IsOrientationReversingAt o' f x := by
  intro _ _ h₀
  simpa only [Orientation.isOrientationPreservingAt_neg_right] using
    eventually_isOrientationPreservingAt_weakWhitney hn o (-o')
      ((Orientation.isOrientationPreservingAt_neg_right o o' f₀ x).mpr h₀)

/-- On a compact connected oriented $C^n$ ($n \ne 0$) manifold, the orientation sign character
$\varepsilon_o \colon \mathrm{Diff}^n(M) \to \mathbb{Z}^\times$ is locally constant in the weak
Whitney topology. -/
theorem isLocallyConstant_orientationSignHom [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    IsLocallyConstant (orientationSignHom o hn) := by
  let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  have hn1 : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun f₀ ↦ ?_
  rcases isOrientationPreserving_or_isOrientationReversing o o f₀ hn with hf₀ | hf₀
  · filter_upwards [eventually_isOrientationPreservingAt_weakWhitney hn1 o o (hf₀ x₀)] with f hf
    have hfp := (isOrientationPreserving_or_isOrientationReversing o o f hn).resolve_right fun h ↦
      Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt o o f x₀ ⟨hf, h x₀⟩
    rw [orientationSignHom_eq_one_iff.mpr hfp, orientationSignHom_eq_one_iff.mpr hf₀]
  · filter_upwards [eventually_isOrientationReversingAt_weakWhitney hn1 o o (hf₀ x₀)] with f hf
    have hfr := (isOrientationPreserving_or_isOrientationReversing o o f hn).resolve_left fun h ↦
      Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt o o f x₀ ⟨h x₀, hf⟩
    rw [orientationSignHom_eq_neg_one_iff.mpr hfr, orientationSignHom_eq_neg_one_iff.mpr hf₀]

/-- On a compact connected oriented $C^n$ ($n \ne 0$) manifold, the orientation sign character
$\varepsilon_o \colon \mathrm{Diff}^n(M) \to \mathbb{Z}^\times$ is continuous in the weak Whitney
topology. -/
theorem continuous_orientationSignHom [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    Continuous (orientationSignHom o hn) :=
  (isLocallyConstant_orientationSignHom o hn).continuous

/-- On a compact connected oriented $C^n$ ($n \ne 0$) manifold, $\mathrm{Diff}_+^n(M, o)$ is open
in the weak Whitney topology. -/
theorem isOpen_orientationPreservingSubgroup [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    IsOpen (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M)) := by
  let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  change IsOpen (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M))
  rw [show (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M)) =
    orientationSignHom o hn ⁻¹' {(1 : ℤˣ)} from
    Set.ext fun _ ↦ mem_orientationPreservingSubgroup_iff.trans orientationSignHom_eq_one_iff.symm]
  exact (isLocallyConstant_orientationSignHom o hn) {(1 : ℤˣ)}

/-- On a compact connected oriented $C^n$ ($n \ne 0$) manifold, $\mathrm{Diff}_+^n(M, o)$ is closed
in the weak Whitney topology. -/
theorem isClosed_orientationPreservingSubgroup [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    IsClosed (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M)) := by
  let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  change IsClosed (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M))
  rw [show (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M)) =
    orientationSignHom o hn ⁻¹' {(1 : ℤˣ)} from
    Set.ext fun _ ↦ mem_orientationPreservingSubgroup_iff.trans orientationSignHom_eq_one_iff.symm]
  exact isClosed_singleton.preimage (continuous_orientationSignHom o hn)

/-- On a compact connected oriented $C^n$ ($n \ne 0$) manifold, $\mathrm{Diff}_+^n(M, o)$ is clopen
in the weak Whitney topology. -/
theorem isClopen_orientationPreservingSubgroup [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    IsClopen (orientationPreservingSubgroup hn o : Set (M ≃ₘ^n⟮I, I⟯ M)) :=
  ⟨isClosed_orientationPreservingSubgroup o hn, isOpen_orientationPreservingSubgroup o hn⟩

/-- **Path-component invariance of the orientation sign**: on a compact connected oriented $C^n$
($n \ne 0$) manifold, any two self-diffeomorphisms joined by a continuous path in the weak Whitney
topology have the same orientation sign. -/
theorem orientationSignHom_eq_of_joined [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) {f g : M ≃ₘ^n⟮I, I⟯ M} (h : Joined f g) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    orientationSignHom o hn f = orientationSignHom o hn g := by
  let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  obtain ⟨γ⟩ := h
  simpa using ((isLocallyConstant_orientationSignHom o hn).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace (0 : unitInterval) (1 : unitInterval)

/-- Along a continuous path in the weak Whitney topology on a compact connected oriented $C^n$
($n \ne 0$) manifold, membership in $\mathrm{Diff}_+^n(M, o)$ is invariant. -/
theorem mem_orientationPreservingSubgroup_iff_of_joined [ConnectedSpace M]
    (o : Orientation I M ι) (hn : n ≠ 0) {f g : M ≃ₘ^n⟮I, I⟯ M} (h : Joined f g) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    f ∈ orientationPreservingSubgroup hn o ↔ g ∈ orientationPreservingSubgroup hn o := by
  let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  change f ∈ orientationPreservingSubgroup hn o ↔ g ∈ orientationPreservingSubgroup hn o
  rw [← ker_orientationSignHom o hn, MonoidHom.mem_ker, MonoidHom.mem_ker]
  have heq : orientationSignHom o hn f = orientationSignHom o hn g :=
    orientationSignHom_eq_of_joined o hn h
  rw [heq]

end WeakWhitney

/-! ### Explicit witnesses on the circle `AddCircle T` -/

section AddCircle

variable (T : ℝ) [Fact (0 < T)] (n : ℕ∞ω)

/-- Right translation $\theta \mapsto \theta + c$ on $\mathbb{R}/T\mathbb{Z}$ as a $C^n$
self-diffeomorphism. -/
noncomputable def addCircleAddRight (c : AddCircle T) :
    AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.add contMDiff_const

/-- Underlying equivalence of `Diffeomorph.addCircleAddRight`. -/
theorem addCircleAddRight_def (c : AddCircle T) :
    (addCircleAddRight T n c).toEquiv = Equiv.addRight c := (rfl)

/-- Evaluating `Diffeomorph.addCircleAddRight T n c` at `x` gives `x + c`. -/
@[simp, grind =]
theorem addCircleAddRight_apply (c x : AddCircle T) : addCircleAddRight T n c x = x + c := (rfl)

/-- The inverse of circle translation by `c` is circle translation by `-c`. -/
@[simp, grind =]
theorem addCircleAddRight_symm (c : AddCircle T) :
    (addCircleAddRight T n c).symm = addCircleAddRight T n (-c) := by
  ext x; change Equiv.symm (Equiv.addRight c) x = x + -c; simp

/-- Circle translation by `0` is the identity diffeomorphism `1`. -/
@[simp]
theorem addCircleAddRight_zero : addCircleAddRight T n 0 = 1 := by ext x; simp

/-- Circle negation $\nu(\theta) = -\theta$ on $\mathbb{R}/T\mathbb{Z}$ as a $C^n$
self-diffeomorphism. -/
noncomputable def addCircleNeg : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T where
  toEquiv := Equiv.neg (AddCircle T)
  contMDiff_toFun := contMDiff_neg 𝓘(ℝ) n
  contMDiff_invFun := contMDiff_neg 𝓘(ℝ) n

/-- Underlying equivalence of `Diffeomorph.addCircleNeg`. -/
theorem addCircleNeg_def : (addCircleNeg T n).toEquiv = Equiv.neg (AddCircle T) := (rfl)

/-- Evaluating `Diffeomorph.addCircleNeg T n` at `x` gives `-x`. -/
@[simp, grind =]
theorem addCircleNeg_apply (x : AddCircle T) : addCircleNeg T n x = -x := (rfl)

/-- Circle negation `Diffeomorph.addCircleNeg` is its own inverse. -/
@[simp, grind =]
theorem addCircleNeg_symm : (addCircleNeg T n).symm = addCircleNeg T n := (rfl)

/-- Circle negation `Diffeomorph.addCircleNeg` is an involution in the self-diffeomorphism group. -/
@[simp]
theorem addCircleNeg_mul_self : addCircleNeg T n * addCircleNeg T n = 1 := by ext x; simp

/-- Every translation $\theta \mapsto \theta + c$ on $\mathbb{R}/T\mathbb{Z}$ preserves
`AddCircle.orientation T`. -/
theorem isOrientationPreserving_addCircleAddRight (c : AddCircle T) :
    IsOrientationPreserving (AddCircle.orientation T) (AddCircle.orientation T)
      (addCircleAddRight T n c) := AddCircle.isOrientationPreservingAt_add_right T c

/-- Circle negation $\theta \mapsto -\theta$ on $\mathbb{R}/T\mathbb{Z}$ reverses
`AddCircle.orientation T`. -/
theorem isOrientationReversing_addCircleNeg :
    IsOrientationReversing (AddCircle.orientation T) (AddCircle.orientation T)
      (addCircleNeg T n) := AddCircle.isOrientationReversingAt_neg T

variable {n}

/-- Circle translations lie in $\mathrm{Diff}_+^n(\mathbb{R}/T\mathbb{Z}, o_T)$ ($n \ne 0$). -/
theorem addCircleAddRight_mem_orientationPreservingSubgroup (hn : n ≠ 0) (c : AddCircle T) :
    addCircleAddRight T n c ∈ orientationPreservingSubgroup hn (AddCircle.orientation T) :=
  mem_orientationPreservingSubgroup_iff.mpr (isOrientationPreserving_addCircleAddRight T n c)

/-- Circle negation does not lie in $\mathrm{Diff}_+^n(\mathbb{R}/T\mathbb{Z}, o_T)$ ($n \ne 0$). -/
theorem addCircleNeg_notMem_orientationPreservingSubgroup (hn : n ≠ 0) :
    addCircleNeg T n ∉ orientationPreservingSubgroup hn (AddCircle.orientation T) := by
  rw [mem_orientationPreservingSubgroup_iff, ← isOrientationPreserving_iff,
    ← isOrientationReversing_iff_not_isOrientationPreserving (AddCircle.orientation T)
      (AddCircle.orientation T) (addCircleNeg T n) hn]
  exact isOrientationReversing_addCircleNeg T n

/-- Circle negation has orientation sign $-1$ with respect to `AddCircle.orientation T`. -/
@[simp]
theorem orientationSignHom_addCircleNeg_eq_neg_one (hn : n ≠ 0) :
    orientationSignHom (AddCircle.orientation T) hn (addCircleNeg T n) = -1 :=
  orientationSignHom_eq_neg_one_iff.mpr (isOrientationReversing_addCircleNeg T n)

/-- On $\mathbb{R}/T\mathbb{Z}$ ($T > 0$, $n \ne 0$), the orientation sign character
$\varepsilon_{o_T} \colon \mathrm{Diff}^n(\mathbb{R}/T\mathbb{Z}) \to \mathbb{Z}^\times$ is onto. -/
theorem surjective_orientationSignHom_addCircle (hn : n ≠ 0) :
    Function.Surjective (orientationSignHom (AddCircle.orientation T) hn) :=
  surjective_orientationSignHom_of_isOrientationReversing (isOrientationReversing_addCircleNeg T n)

/-- On $\mathbb{R}/T\mathbb{Z}$ ($T > 0$, $n \ne 0$), the orientation-preserving subgroup has index
$[\mathrm{Diff}^n(\mathbb{R}/T\mathbb{Z}) : \mathrm{Diff}_+^n(\mathbb{R}/T\mathbb{Z}, o_T)] = 2$. -/
theorem index_orientationPreservingSubgroup_addCircle (hn : n ≠ 0) :
    (orientationPreservingSubgroup hn (AddCircle.orientation T)).index = 2 :=
  index_orientationPreservingSubgroup_eq_two_of_isOrientationReversing
    (isOrientationReversing_addCircleNeg T n)

end AddCircle

end Diffeomorph

namespace TauCeti

/-! ### Diffeotopy invariance and Cerf's theorem via `Diff_+^∞(S³)` -/

namespace Diffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold I n M] {ι : Type*} [Fintype ι]

/-- The final diffeomorphism of a positive-order diffeotopy is globally orientation-preserving for
every orientation $o$ of $M$. -/
theorem isOrientationPreserving_final (Φ : Diffeotopy I n M) (hn : 1 ≤ n)
    (o : Orientation I M ι) :
    let : IsManifold I 1 M := .of_le hn
    Diffeomorph.IsOrientationPreserving o o Φ.final :=
  fun x ↦ Φ.isOrientationPreservingAt_final hn o x

/-- Every diffeomorphism smoothly diffeotopic to the identity on an oriented $C^n$ ($n \ne 0$)
manifold $(M, o)$ belongs to $\mathrm{Diff}_+^n(M, o)$. -/
theorem final_mem_orientationPreservingSubgroup (Φ : Diffeotopy I n M)
    (hn : n ≠ 0) (o : Orientation I M ι) :
    let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    Φ.final ∈ Diffeomorph.orientationPreservingSubgroup hn o :=
  let : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  Diffeomorph.mem_orientationPreservingSubgroup_iff.mpr
    (Φ.isOrientationPreserving_final (ENat.one_le_iff_ne_zero_withTop.mpr hn) o)

end Diffeotopy

section Cerf

open scoped _root_.TauCeti.EuclideanSpace TauCeti.DiffeomorphWeakWhitney

private lemma isOrientationReversingAt_unitSphereEquiv_of_det_neg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ} [NeZero d]
    [Fact (finrank ℝ V = d + 1)] (oV : _root_.Orientation ℝ V (Fin (d + 1))) (L : V ≃ₗᵢ[ℝ] V)
    (hdet : LinearMap.det (L.toLinearEquiv : V →ₗ[ℝ] V) < 0) (u : sphere (0 : V) 1) :
    oV.sphereOrientation.IsOrientationReversingAt oV.sphereOrientation
      (LinearIsometryEquiv.unitSphereEquiv L) u := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ d
  let bV := finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = d + 1)
  let f : sphere (0 : V) 1 ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ sphere (0 : V) 1 := L.unitSphereDiffeomorph ∞
  have hf_coe : (f : sphere (0 : V) 1 → sphere (0 : V) 1) = L.unitSphereEquiv :=
    funext fun x ↦ Subtype.ext <| by simp [f]
  let D := f.mfderivToContinuousLinearEquiv (by simp) u
  have hD : (D : TangentSpace (𝓡 d) u →L[ℝ] TangentSpace (𝓡 d) (f u)) = mfderiv (𝓡 d) (𝓡 d) f u :=
    f.mfderivToContinuousLinearEquiv_coe (by simp)
  let b₀ := finBasisOfFinrankEq ℝ (TangentSpace (𝓡 d) u)
    ((oV.sphereOrientation.finrank_tangentSpace_eq u).trans (Fintype.card_fin d))
  let b := b₀.adjustToOrientation (oV.sphereOrientation.orientationAt u)
  have hb_or : b.orientation = oV.sphereOrientation.orientationAt u :=
    b₀.orientation_adjustToOrientation (oV.sphereOrientation.orientationAt u)
  let b' := b.map D.toLinearEquiv
  have hbb' : ∀ i, mfderiv (𝓡 d) (𝓡 d) f u (b i) = b' i := fun i ↦ by rw [← hD]; rfl
  rw [← hf_coe, Orientation.isOrientationReversingAt_iff_of_basis b b' hbb', iff_true_left hb_or,
    _root_.Orientation.orientation_eq_neg_orientationAt_sphereOrientation_iff]
  have hpos := (_root_.Orientation.orientation_eq_orientationAt_sphereOrientation_iff oV b).mp hb_or
  have hcons : (Fin.cons ((f u : sphere (0 : V) 1) : V)
      (fun i ↦ mvfderiv (𝓡 d) ((↑) : sphere (0 : V) 1 → V) (f u) (b' i)) : Fin (d + 1) → V) =
      (L.toLinearEquiv : V →ₗ[ℝ] V) ∘
        Fin.cons (u : V) (fun j ↦ mvfderiv (𝓡 d) ((↑) : sphere (0 : V) 1 → V) u (b j)) := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Function.comp_apply, f,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]; rfl
    · simp only [Fin.cons_succ, Function.comp_apply, ← hbb' j]
      rw [hf_coe, LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv]; rfl
  rw [hcons]; rw [oV.volumeForm.eq_smul_basis_det bV] at hpos ⊢
  simp only [smul_apply, smul_eq_mul, bV.det_comp] at hpos ⊢
  nlinarith

private lemma isOrientationReversing_orthogonalDiagonalReflection_sphere {d : ℕ} [NeZero d]
    (m : ℕ∞ω) {ι : Type*} [Fintype ι]
    (o : Orientation (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ι) (i : Fin (d + 1)) :
    Diffeomorph.IsOrientationReversing o o
      (orthogonalToDiffSphere d m (orthogonalDiagonalReflection ℝ i)) := by
  let V := EuclideanSpace ℝ (Fin (d + 1))
  let : Fact (finrank ℝ V = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (E := V) d
  let eι : Fin d ≃ ι := (Fintype.equivFinOfCardEq (o.card_eq.trans finrank_euclideanSpace_fin)).symm
  let oV := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation
  let L : V ≃ₗᵢ[ℝ] V := Matrix.UnitaryGroup.toLinearIsometryEquiv (orthogonalDiagonalReflection ℝ i)
  have hdet : LinearMap.det (L.toLinearEquiv : V →ₗ[ℝ] V) < 0 := by
    have hd : LinearMap.det L.toLinearIsometry.toLinearMap = -1 := by
      rw [Matrix.UnitaryGroup.det_toLinearIsometryEquiv, det_orthogonalDiagonalReflection]
    exact hd.trans_lt neg_one_lt_zero
  intro u
  have hrev_fin := isOrientationReversingAt_unitSphereEquiv_of_det_neg oV L hdet u
  let oStd : Orientation (𝓡 d) (sphere (0 : V) 1) ι := oV.sphereOrientation.reindex eι
  have hcoe_orth : (orthogonalToDiffSphere d m (orthogonalDiagonalReflection ℝ i) :
      sphere (0 : V) 1 → sphere (0 : V) 1) = L.unitSphereEquiv := by
    funext x; rw [orthogonalToDiffSphere_apply, LinearIsometryEquiv.unitSphereDiffHom_apply]
    exact Subtype.ext ((L.coe_unitSphereDiffeomorph_apply x).trans
      (L.coe_unitSphereEquiv_apply x).symm)
  have hrev_std : oStd.IsOrientationReversingAt oStd
      (orthogonalToDiffSphere d m (orthogonalDiagonalReflection ℝ i)) u := by
    rw [hcoe_orth]
    obtain ⟨D, hD, hmap⟩ := (Orientation.isOrientationReversingAt_iff _ _ _ _).mp hrev_fin
    refine (Orientation.isOrientationReversingAt_iff _ _ _ _).mpr ⟨D, hD, ?_⟩
    dsimp only [oStd]
    rw [Orientation.orientationAt_reindex, Orientation.orientationAt_reindex,
      ← _root_.Orientation.reindex_neg, ← hmap, _root_.Orientation.map_reindex]
  rcases o.eq_or_eq_neg oStd with ho | ho <;> rw [ho]
  · exact hrev_std
  · simpa using hrev_std

/-- **Cerf's theorem via $\mathrm{Diff}_+^\infty(S^3)$**: for any manifold orientation $o$ of the
unit three-sphere $S^3 \subseteq \mathbb{R}^4$, `TauCeti.CerfTheorem` holds if and only if every
orientation-preserving smooth diffeomorphism $f \in \mathrm{Diff}_+^\infty(S^3, o)$ is joined by a
continuous path to $1$ in the weak Whitney topology on $\mathrm{Diff}^\infty(S^3)$. -/
theorem cerfTheorem_iff_forall_mem_orientationPreservingSubgroup_joined_one {ι : Type*} [Fintype ι]
    (o : Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ι) :
    CerfTheorem ↔
      ∀ f ∈ Diffeomorph.orientationPreservingSubgroup (by simp : (∞ : ℕ∞ω) ≠ 0) o,
        Joined 1 f := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_euclideanSphere (by simp)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set G := Diff (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  set ρ : G := orthogonalToDiffSphere 3 ∞ (orthogonalDiagonalReflection ℝ 0)
  have hmk : ∀ f g : G, ZerothHomotopy.mk f = ZerothHomotopy.mk g ↔ Joined f g :=
    fun _ _ ↦ Quotient.eq
  have hρ_sign : Diffeomorph.orientationSignHom o hn ρ = -1 :=
    Diffeomorph.orientationSignHom_eq_neg_one_iff.mpr
      (isOrientationReversing_orthogonalDiagonalReflection_sphere ∞ o 0)
  have hρ_ne : ZerothHomotopy.mk ρ ≠ ZerothHomotopy.mk (1 : G) := fun h ↦ by
    have hsign : _ = _ := Diffeomorph.orientationSignHom_eq_of_joined o hn ((hmk _ _).mp h)
    rw [hρ_sign, map_one] at hsign; exact absurd hsign (by decide)
  rw [cerfTheorem_iff_natCard_zerothHomotopy_eq_two,
    Nat.card_eq_two_iff' (ZerothHomotopy.mk (1 : G))]
  constructor
  · rintro ⟨c, _, hc_uniq⟩ f hf
    have hf_sign : Diffeomorph.orientationSignHom o hn f = 1 :=
      Diffeomorph.orientationSignHom_eq_one_iff.mpr
        (Diffeomorph.mem_orientationPreservingSubgroup_iff.mp hf)
    by_contra hnot
    have hf_ne : ZerothHomotopy.mk f ≠ ZerothHomotopy.mk (1 : G) :=
      fun heq ↦ hnot ((hmk _ _).mp heq).symm
    have hfρ : Joined f ρ := (hmk _ _).mp ((hc_uniq _ hf_ne).trans (hc_uniq _ hρ_ne).symm)
    have hsign : _ = _ := Diffeomorph.orientationSignHom_eq_of_joined o hn hfρ
    rw [hf_sign, hρ_sign] at hsign; exact absurd hsign (by decide)
  · refine fun hPos ↦ ⟨ZerothHomotopy.mk ρ, hρ_ne, fun c hc_ne ↦ ?_⟩
    induction c with | mk f => ?_
    rcases Diffeomorph.isOrientationPreserving_or_isOrientationReversing o o f hn with hf | hf
    · exact (hc_ne ((hmk _ _).mpr
        (hPos f (Diffeomorph.mem_orientationPreservingSubgroup_iff.mpr hf)).symm)).elim
    · have hρinv_f : ρ⁻¹ * f ∈ Diffeomorph.orientationPreservingSubgroup hn o := by
        rw [← Diffeomorph.ker_orientationSignHom o hn, MonoidHom.mem_ker, map_mul, map_inv,
          hρ_sign, Diffeomorph.orientationSignHom_eq_neg_one_iff.mpr hf]
        decide
      obtain ⟨γ⟩ := hPos (ρ⁻¹ * f) hρinv_f
      have hmul : Continuous fun g : G ↦ ρ * g :=
        Diffeomorph.continuous_trans.comp (continuous_id.prodMk continuous_const)
      have hjoined : Joined ρ f := ⟨(γ.map hmul).cast (mul_one ρ) (by simp)⟩
      exact (hmk _ _).mpr hjoined.symm

end Cerf

end TauCeti
