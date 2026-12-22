module

public import PaperLib.Geometry.Diffeomorphism.Orientation
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance

import TauCeti.Geometry.Diffeomorphism.Diffeotopy.AddCircle

/-!
# Smooth Isotopy Subgroups and the Smooth Mapping Class Group

Smooth isotopy (diffeotopy) equivalence on self-diffeomorphism groups $\mathrm{Diff}^n(M)$, the
normal diffeotopic-to-identity subgroup $\mathrm{Diff}_0^n(M)$, the smooth mapping class group
$\mathrm{MCG}^n(M) = \mathrm{Diff}^n(M) / \mathrm{Diff}_0^n(M)$, functorial conjugation across
diffeomorphisms, descent of the global orientation character
$\varepsilon_o \colon \mathrm{Diff}^n(M) \to \mathbb{Z}^\times$ and of the de Rham cohomology
representation $H_{\mathrm{dR}}^k(M)$,
comparison with the weak Whitney path-component subgroup $\mathrm{Diff}_{\mathrm{path}}^n(M)$ and
$\pi_0(\mathrm{Diff}^n(M))$, and the exact circle calculation
$\mathrm{MCG}^n(\mathbb{R}/T\mathbb{Z}) \simeq^* \mathbb{Z}^\times$ ($T > 0$, $n \ne 0$).

## Main declarations

* `Diffeomorph.AreDiffeotopic`: smooth diffeotopy relation `∃ Φ, Φ.final * f = g` on
  `M ≃ₘ^n⟮J, J⟯ M`, proved to be an equivalence relation (`Diffeomorph.equivalence_areDiffeotopic`).
* `Diffeomorph.diffeotopicOneSubgroup`, `Diffeomorph.instNormalDiffeotopicOneSubgroup`: the normal
  subgroup $\mathrm{Diff}_0^n(M) \trianglelefteq \mathrm{Diff}^n(M)$ of final slices of $C^n$
  diffeotopies.
* `Diffeomorph.MappingClassGroup`, `Diffeomorph.mappingClassMk`,
  `Diffeomorph.mappingClassGroupCongr`: the smooth mapping class group
  $\mathrm{MCG}^n(M) = \mathrm{Diff}^n(M) / \mathrm{Diff}_0^n(M)$, its quotient homomorphism, and
  conjugation functoriality across `e : M ≃ₘ^n⟮J, J⟯ N`.
* `Diffeomorph.diffeotopicOneSubgroup_le_orientationPreservingSubgroup`,
  `Diffeomorph.mappingClassOrientationSignHom`: descent of $\varepsilon_o$ to
  $\overline{\varepsilon}_o \colon \mathrm{MCG}^n(M) \to \mathbb{Z}^\times$.
* `Diffeomorph.equivOfDiffeomorph_eq_refl_of_mem_diffeotopicOneSubgroup`,
  `Diffeomorph.deRhamPushforwardHom`, `Diffeomorph.mappingClassDeRhamHom`: triviality of
  $\mathrm{Diff}_0^\infty(M)$ on $H_{\mathrm{dR}}^k(M)$ and descended covariant de Rham
  representation of $\mathrm{MCG}^\infty(M)$.
* `Diffeomorph.joinedOneSubgroup`, `Diffeomorph.joinedQuotientEquivZerothHomotopy`,
  `Diffeomorph.mappingClassToJoinedQuotientHom`: weak Whitney path-component normal subgroup
  $\mathrm{Diff}_{\mathrm{path}}^n(M)$, coset identification with `ZerothHomotopy`, and surjective
  comparison homomorphism from $\mathrm{MCG}^n(M)$.
* `Diffeomorph.diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup`,
  `Diffeomorph.diffeotopicOneSubgroup_addCircle_eq_joinedOneSubgroup`,
  `Diffeomorph.mappingClassGroupAddCircleMulEquiv`,
  `Diffeomorph.card_mappingClassGroup_addCircle`: exact equality
  $\mathrm{Diff}_0^n(\mathbb{R}/T\mathbb{Z}) = \mathrm{Diff}_+^n(\mathbb{R}/T\mathbb{Z}, o_T) =
  \mathrm{Diff}_{\mathrm{path}}^n(\mathbb{R}/T\mathbb{Z})$ and group isomorphism
  $\mathrm{MCG}^n(\mathbb{R}/T\mathbb{Z}) \simeq^* \mathbb{Z}^\times$ of order $2$.
-/

@[expose] public section

noncomputable section

open Function Set Topology TauCeti.Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

/-! ### Diffeotopic equivalence, `diffeotopicOneSubgroup`, and `MappingClassGroup` -/

section MappingClassGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {n : ℕ∞ω}

/-- Two $C^n$ self-diffeomorphisms $f, g \in \mathrm{Diff}^n(M)$ are **diffeotopic** if there
exists a $C^n$ diffeotopy $\Phi$ of $M$ starting at the identity such that $\Phi_1 \circ f = g$. -/
def AreDiffeotopic (f g : M ≃ₘ^n⟮J, J⟯ M) : Prop :=
  ∃ Φ : TauCeti.Diffeotopy J n M, Φ.final * f = g

/-- Explicit existential formula for `Diffeomorph.AreDiffeotopic`. -/
theorem areDiffeotopic_def (f g : M ≃ₘ^n⟮J, J⟯ M) :
    AreDiffeotopic f g = ∃ Φ : TauCeti.Diffeotopy J n M, Φ.final * f = g := (rfl)

/-- Existential characterization of `Diffeomorph.AreDiffeotopic`. -/
@[simp, grind =]
theorem areDiffeotopic_iff {f g : M ≃ₘ^n⟮J, J⟯ M} :
    AreDiffeotopic f g ↔ ∃ Φ : TauCeti.Diffeotopy J n M, Φ.final * f = g := Iff.rfl

/-- Every self-diffeomorphism is diffeotopic to itself via the constant diffeotopy. -/
theorem AreDiffeotopic.refl (f : M ≃ₘ^n⟮J, J⟯ M) : AreDiffeotopic f f :=
  ⟨.refl J n M, by rw [TauCeti.Diffeotopy.final_refl, ← one_def, one_mul]⟩

/-- Symmetry of the diffeotopy relation via the inverse diffeotopy. -/
theorem AreDiffeotopic.symm {f g : M ≃ₘ^n⟮J, J⟯ M} (h : AreDiffeotopic f g) :
    AreDiffeotopic g f := by
  obtain ⟨Φ, rfl⟩ := h
  exact ⟨Φ.symm, by rw [TauCeti.Diffeotopy.final_symm, ← inv_def, inv_mul_cancel_left]⟩

/-- Transitivity of the diffeotopy relation via composition of diffeotopies. -/
theorem AreDiffeotopic.trans {f g h : M ≃ₘ^n⟮J, J⟯ M} (hfg : AreDiffeotopic f g)
    (hgh : AreDiffeotopic g h) : AreDiffeotopic f h := by
  obtain ⟨Φ, rfl⟩ := hfg
  obtain ⟨Ψ, rfl⟩ := hgh
  refine ⟨Φ.trans Ψ, ?_⟩
  rw [TauCeti.Diffeotopy.final_trans, ← mul_def, mul_assoc]

/-- Being smoothly diffeotopic is an equivalence relation on $\mathrm{Diff}^n(M)$. -/
theorem equivalence_areDiffeotopic :
    Equivalence (AreDiffeotopic (J := J) (M := M) (n := n)) :=
  ⟨AreDiffeotopic.refl, AreDiffeotopic.symm, AreDiffeotopic.trans⟩

variable (J M n) in
/-- The **diffeotopic-to-identity subgroup** $\mathrm{Diff}_0^n(M) \le \mathrm{Diff}^n(M)$
consisting of the final time-one slices of $C^n$ diffeotopies of $M$. -/
def diffeotopicOneSubgroup : Subgroup (M ≃ₘ^n⟮J, J⟯ M) where
  carrier := {f | ∃ Φ : TauCeti.Diffeotopy J n M, Φ.final = f}
  one_mem' := ⟨.refl J n M, TauCeti.Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, rfl⟩ ⟨Ψ, rfl⟩
    exact ⟨Ψ.trans Φ, (Ψ.final_trans Φ).trans (mul_def Φ.final Ψ.final).symm⟩
  inv_mem' := by
    rintro _ ⟨Φ, rfl⟩
    exact ⟨Φ.symm, Φ.final_symm⟩

variable (J M n) in
/-- Explicit carrier set of `Diffeomorph.diffeotopicOneSubgroup`. -/
theorem diffeotopicOneSubgroup_def :
    (diffeotopicOneSubgroup J M n : Set (M ≃ₘ^n⟮J, J⟯ M)) =
      {f | ∃ Φ : TauCeti.Diffeotopy J n M, Φ.final = f} := (rfl)

/-- Membership in `Diffeomorph.diffeotopicOneSubgroup` means being the final slice of a $C^n$
diffeotopy of $M$. -/
@[simp, grind =]
theorem mem_diffeotopicOneSubgroup_iff {f : M ≃ₘ^n⟮J, J⟯ M} :
    f ∈ diffeotopicOneSubgroup J M n ↔ ∃ Φ : TauCeti.Diffeotopy J n M, Φ.final = f := Iff.rfl

/-- Conjugation of diffeotopies makes $\mathrm{Diff}_0^n(M)$ a normal subgroup of
$\mathrm{Diff}^n(M)$. -/
instance instNormalDiffeotopicOneSubgroup : (diffeotopicOneSubgroup J M n).Normal where
  conj_mem := by
    rintro _ ⟨Φ, rfl⟩ h
    refine ⟨Φ.transDiffeomorph h, ?_⟩
    rw [Φ.final_transDiffeomorph h]
    ext x
    simp

/-- Two self-diffeomorphisms $f, g$ are diffeotopic if and only if $g f^{-1} \in
\mathrm{Diff}_0^n(M)$. -/
theorem areDiffeotopic_iff_mul_inv_mem {f g : M ≃ₘ^n⟮J, J⟯ M} :
    AreDiffeotopic f g ↔ g * f⁻¹ ∈ diffeotopicOneSubgroup J M n := by
  rw [areDiffeotopic_iff, mem_diffeotopicOneSubgroup_iff]
  exact exists_congr fun Φ ↦ eq_mul_inv_iff_mul_eq.symm

/-- Two self-diffeomorphisms $f, g$ are diffeotopic if and only if $f^{-1} g \in
\mathrm{Diff}_0^n(M)$. -/
theorem areDiffeotopic_iff_inv_mul_mem {f g : M ≃ₘ^n⟮J, J⟯ M} :
    AreDiffeotopic f g ↔ f⁻¹ * g ∈ diffeotopicOneSubgroup J M n := by
  rw [areDiffeotopic_iff_mul_inv_mem]
  constructor <;> intro h
  · simpa [mul_assoc] using (instNormalDiffeotopicOneSubgroup (J := J) (M := M) (n := n)).conj_mem
      _ h f⁻¹
  · simpa [mul_assoc] using (instNormalDiffeotopicOneSubgroup (J := J) (M := M) (n := n)).conj_mem
      _ h f

/-- A self-diffeomorphism is diffeotopic to $1$ if and only if it belongs to
$\mathrm{Diff}_0^n(M)$. -/
theorem areDiffeotopic_one_left_iff {f : M ≃ₘ^n⟮J, J⟯ M} :
    AreDiffeotopic 1 f ↔ f ∈ diffeotopicOneSubgroup J M n := by
  rw [areDiffeotopic_iff_inv_mul_mem, inv_one, one_mul]

variable (J M n) in
/-- The **smooth mapping class group** $\mathrm{MCG}^n(M) = \mathrm{Diff}^n(M) /
\mathrm{Diff}_0^n(M)$ of a manifold $M$ modelled on $J$ at regularity $n$. -/
abbrev MappingClassGroup : Type _ :=
  (M ≃ₘ^n⟮J, J⟯ M) ⧸ diffeotopicOneSubgroup J M n

/-- Canonical quotient homomorphism $[\cdot] \colon \mathrm{Diff}^n(M) \twoheadrightarrow
\mathrm{MCG}^n(M)$. -/
def mappingClassMk : (M ≃ₘ^n⟮J, J⟯ M) →* MappingClassGroup J M n :=
  QuotientGroup.mk' (diffeotopicOneSubgroup J M n)

/-- Explicit definition of `Diffeomorph.mappingClassMk` as `QuotientGroup.mk'`. -/
theorem mappingClassMk_def :
    mappingClassMk (J := J) (M := M) (n := n) =
      QuotientGroup.mk' (diffeotopicOneSubgroup J M n) := (rfl)

/-- Evaluating `Diffeomorph.mappingClassMk` on `f` gives its coset
`(f : MappingClassGroup J M n)`. -/
theorem coe_mappingClassMk (f : M ≃ₘ^n⟮J, J⟯ M) :
    mappingClassMk f = (f : MappingClassGroup J M n) := (rfl)

/-- The canonical projection $\mathrm{Diff}^n(M) \to \mathrm{MCG}^n(M)$ is surjective. -/
theorem mappingClassMk_surjective :
    Surjective (mappingClassMk (J := J) (M := M) (n := n)) :=
  QuotientGroup.mk'_surjective (diffeotopicOneSubgroup J M n)

/-- The kernel of `Diffeomorph.mappingClassMk` is `Diffeomorph.diffeotopicOneSubgroup`. -/
@[simp]
theorem ker_mappingClassMk :
    (mappingClassMk (J := J) (M := M) (n := n)).ker = diffeotopicOneSubgroup J M n :=
  QuotientGroup.ker_mk' (diffeotopicOneSubgroup J M n)

/-- The mapping class $[f]$ is trivial if and only if $f \in \mathrm{Diff}_0^n(M)$. -/
@[simp, grind =]
theorem mappingClassMk_eq_one_iff {f : M ≃ₘ^n⟮J, J⟯ M} :
    mappingClassMk f = 1 ↔ f ∈ diffeotopicOneSubgroup J M n :=
  QuotientGroup.eq_one_iff f

/-- Two self-diffeomorphisms define the same mapping class $[f] = [g]$ if and only if
$f^{-1} g \in \mathrm{Diff}_0^n(M)$. -/
theorem mappingClassMk_eq_iff {f g : M ≃ₘ^n⟮J, J⟯ M} :
    mappingClassMk f = mappingClassMk g ↔ f⁻¹ * g ∈ diffeotopicOneSubgroup J M n :=
  QuotientGroup.eq

/-- Two self-diffeomorphisms define the same mapping class $[f] = [g]$ if and only if
$g f^{-1} \in \mathrm{Diff}_0^n(M)$. -/
theorem mappingClassMk_eq_iff_mul_inv_mem {f g : M ≃ₘ^n⟮J, J⟯ M} :
    mappingClassMk f = mappingClassMk g ↔ g * f⁻¹ ∈ diffeotopicOneSubgroup J M n := by
  rw [mappingClassMk_eq_iff, ← areDiffeotopic_iff_inv_mul_mem, areDiffeotopic_iff_mul_inv_mem]

/-- Two self-diffeomorphisms define the same mapping class $[f] = [g]$ if and only if they are
smoothly diffeotopic. -/
theorem mappingClassMk_eq_iff_areDiffeotopic {f g : M ≃ₘ^n⟮J, J⟯ M} :
    mappingClassMk f = mappingClassMk g ↔ AreDiffeotopic f g :=
  mappingClassMk_eq_iff.trans areDiffeotopic_iff_inv_mul_mem.symm

/-- Conjugation `Diffeomorph.diffCongr e` along a $C^n$ diffeomorphism $e \in \mathrm{Diff}^n(M, N)$
maps $\mathrm{Diff}_0^n(M)$ onto $\mathrm{Diff}_0^n(N)$. -/
theorem map_diffeotopicOneSubgroup_diffCongr (e : M ≃ₘ^n⟮J, J⟯ N) :
    (diffeotopicOneSubgroup J M n).map (diffCongr e).toMonoidHom =
      diffeotopicOneSubgroup J N n := by
  ext ψ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_diffeotopicOneSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨Φ, rfl⟩, rfl⟩
    exact ⟨Φ.transDiffeomorph e,
      (Φ.final_transDiffeomorph e).trans (diffCongr_apply e Φ.final).symm⟩
  · rintro ⟨Ψ, rfl⟩
    refine ⟨(Ψ.transDiffeomorph e.symm).final, ⟨Ψ.transDiffeomorph e.symm, rfl⟩, ?_⟩
    rw [Ψ.final_transDiffeomorph e.symm, diffCongr_apply]
    ext y
    simp

/-- Group isomorphism $\overline{c}_e \colon \mathrm{MCG}^n(M) \simeq^* \mathrm{MCG}^n(N)$ induced
by conjugation along a $C^n$ diffeomorphism $e \in \mathrm{Diff}^n(M, N)$. -/
def mappingClassGroupCongr (e : M ≃ₘ^n⟮J, J⟯ N) :
    MappingClassGroup J M n ≃* MappingClassGroup J N n :=
  QuotientGroup.congr (diffeotopicOneSubgroup J M n) (diffeotopicOneSubgroup J N n)
    (diffCongr e) (map_diffeotopicOneSubgroup_diffCongr e)

/-- Explicit definition of `Diffeomorph.mappingClassGroupCongr` via `QuotientGroup.congr`. -/
theorem mappingClassGroupCongr_def (e : M ≃ₘ^n⟮J, J⟯ N) :
    mappingClassGroupCongr e =
      QuotientGroup.congr (diffeotopicOneSubgroup J M n) (diffeotopicOneSubgroup J N n)
        (diffCongr e) (map_diffeotopicOneSubgroup_diffCongr e) := (rfl)

/-- Evaluating `Diffeomorph.mappingClassGroupCongr e` on a mapping class `[f]` gives
`[Diffeomorph.diffCongr e f]`. -/
@[simp, grind =]
theorem mappingClassGroupCongr_mk (e : M ≃ₘ^n⟮J, J⟯ N) (f : M ≃ₘ^n⟮J, J⟯ M) :
    mappingClassGroupCongr e (mappingClassMk f) = mappingClassMk (diffCongr e f) := (rfl)

/-- Conjugating $\mathrm{MCG}^n(M)$ by the identity diffeomorphism is the identity isomorphism. -/
@[simp]
theorem mappingClassGroupCongr_refl :
    mappingClassGroupCongr (Diffeomorph.refl J M n) = MulEquiv.refl (MappingClassGroup J M n) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H f =>
    rw [← coe_mappingClassMk, mappingClassGroupCongr_mk, diffCongr_refl, MulEquiv.refl_apply,
      MulEquiv.refl_apply]

/-- Functoriality of `Diffeomorph.mappingClassGroupCongr` under composition of diffeomorphisms. -/
theorem mappingClassGroupCongr_trans (e : M ≃ₘ^n⟮J, J⟯ N) (e' : N ≃ₘ^n⟮J, J⟯ P) :
    mappingClassGroupCongr (e.trans e') =
      (mappingClassGroupCongr e).trans (mappingClassGroupCongr e') := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H f =>
    rw [← coe_mappingClassMk, mappingClassGroupCongr_mk, MulEquiv.trans_apply,
      mappingClassGroupCongr_mk, mappingClassGroupCongr_mk, diffCongr_trans,
      MulEquiv.trans_apply]

/-- The inverse of `Diffeomorph.mappingClassGroupCongr e` conjugates by `e.symm`. -/
@[simp, grind =]
theorem mappingClassGroupCongr_symm (e : M ≃ₘ^n⟮J, J⟯ N) :
    (mappingClassGroupCongr e).symm = mappingClassGroupCongr e.symm := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    refine (mappingClassGroupCongr e).injective ?_
    rw [MulEquiv.apply_symm_apply, ← MulEquiv.trans_apply, ← mappingClassGroupCongr_trans,
      Diffeomorph.symm_trans_self, mappingClassGroupCongr_refl, MulEquiv.refl_apply]

end MappingClassGroup

end Diffeomorph

namespace TauCeti.Diffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The final slice of every $C^n$ diffeotopy belongs to `Diffeomorph.diffeotopicOneSubgroup`. -/
theorem final_mem_diffeotopicOneSubgroup (Φ : TauCeti.Diffeotopy J n M) :
    Φ.final ∈ Diffeomorph.diffeotopicOneSubgroup J M n :=
  ⟨Φ, rfl⟩

end TauCeti.Diffeotopy

namespace Diffeomorph

/-! ### Descent of the orientation character to the mapping class group -/

section OrientationDescent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold J n M] {ι : Type*} [Fintype ι]

/-- On an oriented $C^n$ ($n \ne 0$) finite-dimensional real manifold $(M, o)$, every element of
$\mathrm{Diff}_0^n(M)$ preserves $o$: $\mathrm{Diff}_0^n(M) \le \mathrm{Diff}_+^n(M, o)$. -/
theorem diffeotopicOneSubgroup_le_orientationPreservingSubgroup
    (o : Orientation J M ι) (hn : n ≠ 0) :
    let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    diffeotopicOneSubgroup J M n ≤ orientationPreservingSubgroup hn o := by
  rintro _ _ ⟨Φ, rfl⟩
  exact Φ.final_mem_orientationPreservingSubgroup hn o

/-- On a connected oriented $C^n$ ($n \ne 0$) finite-dimensional real manifold $(M, o)$,
$\mathrm{Diff}_0^n(M)$ lies in the kernel of `Diffeomorph.orientationSignHom`. -/
theorem diffeotopicOneSubgroup_le_ker_orientationSignHom [ConnectedSpace M]
    (o : Orientation J M ι) (hn : n ≠ 0) :
    let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    diffeotopicOneSubgroup J M n ≤ (orientationSignHom o hn).ker := by
  intro _
  rw [ker_orientationSignHom]
  exact diffeotopicOneSubgroup_le_orientationPreservingSubgroup o hn

/-- The **mapping-class orientation character** $\overline{\varepsilon}_o \colon \mathrm{MCG}^n(M)
\to \mathbb{Z}^\times$ descended from `Diffeomorph.orientationSignHom` on a connected oriented
$C^n$ ($n \ne 0$) manifold $(M, o)$. -/
def mappingClassOrientationSignHom [ConnectedSpace M]
    (o : Orientation J M ι) (hn : n ≠ 0) : MappingClassGroup J M n →* ℤˣ :=
  let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  QuotientGroup.lift (diffeotopicOneSubgroup J M n) (orientationSignHom o hn)
    (diffeotopicOneSubgroup_le_ker_orientationSignHom o hn)

/-- Explicit definition of `Diffeomorph.mappingClassOrientationSignHom` via `QuotientGroup.lift`. -/
theorem mappingClassOrientationSignHom_def [ConnectedSpace M]
    (o : Orientation J M ι) (hn : n ≠ 0) :
    let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    mappingClassOrientationSignHom o hn =
      QuotientGroup.lift (diffeotopicOneSubgroup J M n) (orientationSignHom o hn)
        (diffeotopicOneSubgroup_le_ker_orientationSignHom o hn) := (rfl)

/-- Evaluating `Diffeomorph.mappingClassOrientationSignHom o hn` on `[f]` yields
`Diffeomorph.orientationSignHom o hn f`. -/
@[simp]
theorem mappingClassOrientationSignHom_mk [ConnectedSpace M]
    (o : Orientation J M ι) (hn : n ≠ 0) (f : M ≃ₘ^n⟮J, J⟯ M) :
    let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    mappingClassOrientationSignHom o hn (mappingClassMk f) = orientationSignHom o hn f := (rfl)

/-- Uniqueness of the descended orientation character on $\mathrm{MCG}^n(M)$. -/
theorem mappingClassOrientationSignHom_unique [ConnectedSpace M]
    (o : Orientation J M ι) (hn : n ≠ 0) (χ : MappingClassGroup J M n →* ℤˣ) :
    let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    (∀ f : M ≃ₘ^n⟮J, J⟯ M, χ (mappingClassMk f) = orientationSignHom o hn f) →
      χ = mappingClassOrientationSignHom o hn := by
  intro _ hχ
  exact DFunLike.ext _ _ fun q ↦ QuotientGroup.induction_on q hχ

/-- Reversing the ambient manifold orientation leaves `Diffeomorph.mappingClassOrientationSignHom`
unchanged. -/
@[simp]
theorem mappingClassOrientationSignHom_neg [ConnectedSpace M]
    (o : Orientation J M ι) (hn : n ≠ 0) :
    mappingClassOrientationSignHom (-o) hn = mappingClassOrientationSignHom o hn := by
  let : IsManifold J 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  exact DFunLike.ext _ _ fun q ↦
    QuotientGroup.induction_on q fun f ↦ DFunLike.congr_fun (orientationSignHom_neg o hn) f

end OrientationDescent

/-! ### Action of the smooth mapping class group on de Rham cohomology -/

section DeRham

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- Every smooth self-diffeomorphism smoothly diffeotopic to the identity induces the identity
linear equivalence on $k$-th de Rham cohomology $H_{\mathrm{dR}}^k(M)$ (including on manifolds with
boundary or corners). -/
theorem equivOfDiffeomorph_eq_refl_of_mem_diffeotopicOneSubgroup {f : M ≃ₘ^∞⟮J, J⟯ M}
    (hf : f ∈ diffeotopicOneSubgroup J M ∞) (k : ℕ) :
    TauCeti.deRhamCohomology.equivOfDiffeomorph f k = LinearEquiv.refl ℝ _ := by
  obtain ⟨Φ, rfl⟩ := hf
  ext c
  rw [TauCeti.deRhamCohomology.equivOfDiffeomorph_apply, LinearEquiv.refl_apply]
  have h := TauCeti.deRhamCohomology.map_eq_of_homotopy
    (f := id) (g := Φ.final) contMDiff_id Φ.final.contMDiff Φ.contMDiff_cylinderMap
    (fun x ↦ (Φ.cylinderMap_apply (x, 0)).trans (Φ.apply_zero x))
    (fun x ↦ (Φ.cylinderMap_apply (x, 1)).trans (Φ.final_apply x).symm) k
  simpa using LinearMap.congr_fun h.symm c

/-- Covariant pushforward representation $\rho_k \colon \mathrm{Diff}^\infty(M) \to
\mathrm{Aut}_{\mathbb{R}}(H_{\mathrm{dR}}^k(M))$ sending $f \mapsto (f^{-1})^*$. -/
def deRhamPushforwardHom (k : ℕ) :
    (M ≃ₘ^∞⟮J, J⟯ M) →*
      (TauCeti.deRhamCohomology J M k ≃ₗ[ℝ] TauCeti.deRhamCohomology J M k) where
  toFun f := TauCeti.deRhamCohomology.equivOfDiffeomorph f.symm k
  map_one' := by
    ext c
    rw [TauCeti.deRhamCohomology.equivOfDiffeomorph_apply]
    have hid : ((1 : M ≃ₘ^∞⟮J, J⟯ M).symm : M → M) = id := rfl
    simp [hid]
  map_mul' f g := by
    ext c
    rw [TauCeti.deRhamCohomology.equivOfDiffeomorph_apply, mul_apply_eq_comp,
      TauCeti.deRhamCohomology.equivOfDiffeomorph_apply,
      TauCeti.deRhamCohomology.equivOfDiffeomorph_apply]
    have hcomp : ((f * g).symm : M → M) = g.symm ∘ f.symm := rfl
    simp [hcomp]

/-- Explicit formula for `Diffeomorph.deRhamPushforwardHom`. -/
theorem deRhamPushforwardHom_def (k : ℕ) (f : M ≃ₘ^∞⟮J, J⟯ M) :
    deRhamPushforwardHom k f = TauCeti.deRhamCohomology.equivOfDiffeomorph f.symm k := (rfl)

/-- Applying `Diffeomorph.deRhamPushforwardHom k f` to a cohomology class `c` pulls `c` back along
`f.symm`. -/
@[simp, grind =]
theorem deRhamPushforwardHom_apply_apply (k : ℕ) (f : M ≃ₘ^∞⟮J, J⟯ M)
    (c : TauCeti.deRhamCohomology J M k) :
    deRhamPushforwardHom k f c = TauCeti.deRhamCohomology.map f.symm f.symm.contMDiff k c :=
  TauCeti.deRhamCohomology.equivOfDiffeomorph_apply f.symm k c

/-- Applying `(Diffeomorph.deRhamPushforwardHom k f).symm` to a cohomology class `c` pulls `c` back
along `f`. -/
@[simp, grind =]
theorem deRhamPushforwardHom_symm_apply (k : ℕ) (f : M ≃ₘ^∞⟮J, J⟯ M)
    (c : TauCeti.deRhamCohomology J M k) :
    (deRhamPushforwardHom k f).symm c = TauCeti.deRhamCohomology.map f f.contMDiff k c := by
  rw [deRhamPushforwardHom_def, TauCeti.deRhamCohomology.equivOfDiffeomorph_symm_apply]
  rfl

/-- Every smooth self-diffeomorphism diffeotopic to the identity lies in the kernel of
`Diffeomorph.deRhamPushforwardHom k`. -/
theorem diffeotopicOneSubgroup_le_ker_deRhamPushforwardHom (k : ℕ) :
    diffeotopicOneSubgroup J M ∞ ≤ (deRhamPushforwardHom k).ker := by
  intro f hf
  rw [MonoidHom.mem_ker, deRhamPushforwardHom_def, ← inv_def]
  exact equivOfDiffeomorph_eq_refl_of_mem_diffeotopicOneSubgroup
    ((diffeotopicOneSubgroup J M ∞).inv_mem hf) k

/-- Left linear representation $\mathrm{MCG}^\infty(M) \to
\mathrm{Aut}_{\mathbb{R}}(H_{\mathrm{dR}}^k(M))$ descended from
`Diffeomorph.deRhamPushforwardHom k`. -/
def mappingClassDeRhamHom (k : ℕ) :
    MappingClassGroup J M ∞ →*
      (TauCeti.deRhamCohomology J M k ≃ₗ[ℝ] TauCeti.deRhamCohomology J M k) :=
  QuotientGroup.lift (diffeotopicOneSubgroup J M ∞) (deRhamPushforwardHom k)
    (diffeotopicOneSubgroup_le_ker_deRhamPushforwardHom k)

/-- Explicit definition of `Diffeomorph.mappingClassDeRhamHom` via `QuotientGroup.lift`. -/
theorem mappingClassDeRhamHom_def (k : ℕ) :
    mappingClassDeRhamHom (J := J) (M := M) k =
      QuotientGroup.lift (diffeotopicOneSubgroup J M ∞) (deRhamPushforwardHom k)
        (diffeotopicOneSubgroup_le_ker_deRhamPushforwardHom k) := (rfl)

/-- Evaluating `Diffeomorph.mappingClassDeRhamHom` on `[f]` gives pullback along `f.symm`. -/
theorem mappingClassDeRhamHom_mk (k : ℕ) (f : M ≃ₘ^∞⟮J, J⟯ M) :
    mappingClassDeRhamHom k (mappingClassMk f) =
      TauCeti.deRhamCohomology.equivOfDiffeomorph f.symm k := (rfl)

/-- Applying `Diffeomorph.mappingClassDeRhamHom k [f]` to a cohomology class `c` pulls `c` back
along `f.symm`. -/
@[simp, grind =]
theorem mappingClassDeRhamHom_mk_apply (k : ℕ) (f : M ≃ₘ^∞⟮J, J⟯ M)
    (c : TauCeti.deRhamCohomology J M k) :
    mappingClassDeRhamHom k (mappingClassMk f) c =
      TauCeti.deRhamCohomology.map f.symm f.symm.contMDiff k c :=
  TauCeti.deRhamCohomology.equivOfDiffeomorph_apply f.symm k c

end DeRham

/-! ### Path-component subgroup and comparison with $\pi_0(\mathrm{Diff}^n(M))$ -/

section PathComponents

open scoped TauCeti.DiffeomorphWeakWhitney

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] {n : ℕ∞ω} [IsManifold J n M]

variable (J M n) in
/-- The **path-component subgroup** $\mathrm{Diff}_{\mathrm{path}}^n(M) \le \mathrm{Diff}^n(M)$
consisting of self-diffeomorphisms joined by a continuous path to $1$ in the weak Whitney $C^n$
topology (constructed from joint continuity of multiplication without `T2Space M`). -/
def joinedOneSubgroup : Subgroup (M ≃ₘ^n⟮J, J⟯ M) where
  toSubmonoid := Submonoid.pathComponentOne (M ≃ₘ^n⟮J, J⟯ M)
  inv_mem' {f} := fun ⟨γ⟩ ↦
    ⟨(γ.symm.map (continuous_const_mul f⁻¹)).cast (inv_mul_cancel f).symm (mul_one f⁻¹).symm⟩

/-- Explicit underlying submonoid of `Diffeomorph.joinedOneSubgroup` as
`Submonoid.pathComponentOne`. -/
theorem joinedOneSubgroup_def :
    (joinedOneSubgroup J M n).toSubmonoid = Submonoid.pathComponentOne (M ≃ₘ^n⟮J, J⟯ M) := (rfl)

/-- The carrier set of `Diffeomorph.joinedOneSubgroup` is the path component of `1`. -/
@[simp]
theorem coe_joinedOneSubgroup :
    (joinedOneSubgroup J M n : Set (M ≃ₘ^n⟮J, J⟯ M)) = pathComponent (1 : M ≃ₘ^n⟮J, J⟯ M) := (rfl)

/-- Membership in `Diffeomorph.joinedOneSubgroup` is equivalent to `Joined 1 f`. -/
@[simp, grind =]
theorem mem_joinedOneSubgroup_iff {f : M ≃ₘ^n⟮J, J⟯ M} :
    f ∈ joinedOneSubgroup J M n ↔ Joined 1 f := Iff.rfl

/-- On any compact $C^n$ manifold with locally compact model space,
$\mathrm{Diff}_{\mathrm{path}}^n(M)$ is a normal subgroup of $\mathrm{Diff}^n(M)$. -/
instance instNormalJoinedOneSubgroup : (joinedOneSubgroup J M n).Normal where
  conj_mem _ := fun ⟨γ⟩ g ↦
    ⟨(γ.map ((continuous_const_mul g).mul continuous_const)).cast
      (by simp) (rfl)⟩

/-- Two self-diffeomorphisms are joined in the weak Whitney topology if and only if $f^{-1} g$ lies
in `Diffeomorph.joinedOneSubgroup`. -/
theorem joined_iff_inv_mul_mem_joinedOneSubgroup {f g : M ≃ₘ^n⟮J, J⟯ M} :
    Joined f g ↔ f⁻¹ * g ∈ joinedOneSubgroup J M n := by
  rw [mem_joinedOneSubgroup_iff]
  constructor
  · rintro ⟨γ⟩
    exact ⟨(γ.map (continuous_const_mul f⁻¹)).cast (inv_mul_cancel f).symm rfl⟩
  · rintro ⟨γ⟩
    exact ⟨(γ.map (continuous_const_mul f)).cast (mul_one f).symm (mul_inv_cancel_left f g).symm⟩

/-- Canonical bijection identifying the quotient group $\mathrm{Diff}^n(M) /
\mathrm{Diff}_{\mathrm{path}}^n(M)$ with the path-component set
$\pi_0(\mathrm{Diff}^n(M)) = \mathrm{ZerothHomotopy}(\mathrm{Diff}^n(M))$. -/
def joinedQuotientEquivZerothHomotopy :
    (M ≃ₘ^n⟮J, J⟯ M) ⧸ joinedOneSubgroup J M n ≃ ZerothHomotopy (M ≃ₘ^n⟮J, J⟯ M) where
  toFun := Quotient.lift ZerothHomotopy.mk fun a b h ↦ by
    have hab : a⁻¹ * b ∈ joinedOneSubgroup J M n := QuotientGroup.leftRel_apply.mp h
    exact Quotient.sound (joined_iff_inv_mul_mem_joinedOneSubgroup.mpr hab)
  invFun := ZerothHomotopy.lift (QuotientGroup.mk' (joinedOneSubgroup J M n)) fun a b p ↦
    QuotientGroup.eq.mpr (joined_iff_inv_mul_mem_joinedOneSubgroup.mp ⟨p⟩)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => rfl
  right_inv c := by
    induction c with
    | mk g => rfl

/-- Evaluating `Diffeomorph.joinedQuotientEquivZerothHomotopy` on the coset of `f` yields
`ZerothHomotopy.mk f`. -/
@[simp, grind =]
theorem joinedQuotientEquivZerothHomotopy_mk (f : M ≃ₘ^n⟮J, J⟯ M) :
    joinedQuotientEquivZerothHomotopy (f : (M ≃ₘ^n⟮J, J⟯ M) ⧸ joinedOneSubgroup J M n) =
      ZerothHomotopy.mk f := (rfl)

/-- Evaluating `Diffeomorph.joinedQuotientEquivZerothHomotopy.symm` on `ZerothHomotopy.mk f`
yields the coset of `f`. -/
@[simp, grind =]
theorem joinedQuotientEquivZerothHomotopy_symm_mk (f : M ≃ₘ^n⟮J, J⟯ M) :
    joinedQuotientEquivZerothHomotopy.symm (ZerothHomotopy.mk f) =
      (f : (M ≃ₘ^n⟮J, J⟯ M) ⧸ joinedOneSubgroup J M n) := (rfl)

/-- Every $C^n$ diffeotopy traces a continuous path in the weak Whitney topology, so
$\mathrm{Diff}_0^n(M) \le \mathrm{Diff}_{\mathrm{path}}^n(M)$. -/
theorem diffeotopicOneSubgroup_le_joinedOneSubgroup :
    diffeotopicOneSubgroup J M n ≤ joinedOneSubgroup J M n := by
  rintro _ ⟨Φ, rfl⟩
  exact Φ.joined_one_final

/-- Canonical quotient group homomorphism $\mathrm{MCG}^n(M) \twoheadrightarrow
\mathrm{Diff}^n(M) / \mathrm{Diff}_{\mathrm{path}}^n(M)$ comparing smooth isotopy classes with
weak Whitney path components. -/
def mappingClassToJoinedQuotientHom :
    MappingClassGroup J M n →* (M ≃ₘ^n⟮J, J⟯ M) ⧸ joinedOneSubgroup J M n :=
  QuotientGroup.map (diffeotopicOneSubgroup J M n) (joinedOneSubgroup J M n) (MonoidHom.id _)
    diffeotopicOneSubgroup_le_joinedOneSubgroup

/-- Explicit definition of `Diffeomorph.mappingClassToJoinedQuotientHom` via `QuotientGroup.map`. -/
theorem mappingClassToJoinedQuotientHom_def :
    mappingClassToJoinedQuotientHom (J := J) (M := M) (n := n) =
      QuotientGroup.map (diffeotopicOneSubgroup J M n) (joinedOneSubgroup J M n) (MonoidHom.id _)
        diffeotopicOneSubgroup_le_joinedOneSubgroup := (rfl)

/-- Evaluating `Diffeomorph.mappingClassToJoinedQuotientHom` on `[f]` yields the coset of `f`
modulo `Diffeomorph.joinedOneSubgroup`. -/
@[simp, grind =]
theorem mappingClassToJoinedQuotientHom_mk (f : M ≃ₘ^n⟮J, J⟯ M) :
    mappingClassToJoinedQuotientHom (mappingClassMk f) =
      (f : (M ≃ₘ^n⟮J, J⟯ M) ⧸ joinedOneSubgroup J M n) := (rfl)

/-- The comparison homomorphism $\mathrm{MCG}^n(M) \to \mathrm{Diff}^n(M) /
\mathrm{Diff}_{\mathrm{path}}^n(M)$ is surjective. -/
theorem mappingClassToJoinedQuotientHom_surjective :
    Surjective (mappingClassToJoinedQuotientHom (J := J) (M := M) (n := n)) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H f => exact ⟨mappingClassMk f, rfl⟩

end PathComponents

/-! ### Exact smooth mapping class group of the circle `AddCircle T` -/

section AddCircle

open scoped TauCeti.DiffeomorphWeakWhitney

variable (T : ℝ) [Fact (0 < T)] {n : ℕ∞ω}

/-- On the circle $\mathbb{R}/T\mathbb{Z}$ ($T > 0$) for $n \ne 0$, the diffeotopic-to-identity
subgroup coincides with the orientation-preserving subgroup:
$\mathrm{Diff}_0^n(\mathbb{R}/T\mathbb{Z}) = \mathrm{Diff}_+^n(\mathbb{R}/T\mathbb{Z}, o_T)$. -/
theorem diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup (hn : n ≠ 0) :
    diffeotopicOneSubgroup 𝓘(ℝ) (AddCircle T) n =
      orientationPreservingSubgroup hn (AddCircle.orientation T) := by
  refine le_antisymm
    (diffeotopicOneSubgroup_le_orientationPreservingSubgroup (AddCircle.orientation T) hn) ?_
  intro φ hφ
  obtain ⟨Ψ, hΨ | hΨ⟩ := exists_diffeotopy_final_eq_or_final_eq_comp_neg φ hn
  · exact ⟨Ψ, Diffeomorph.ext (congrFun hΨ)⟩
  · exfalso
    have hmul : Ψ.final = φ * addCircleNeg T n := Diffeomorph.ext (congrFun hΨ)
    have h1 : orientationSignHom (AddCircle.orientation T) hn Ψ.final = 1 :=
      orientationSignHom_eq_one_iff.mpr (mem_orientationPreservingSubgroup_iff.mp
        (Ψ.final_mem_orientationPreservingSubgroup hn (AddCircle.orientation T)))
    have hφ1 : orientationSignHom (AddCircle.orientation T) hn φ = 1 :=
      orientationSignHom_eq_one_iff.mpr (mem_orientationPreservingSubgroup_iff.mp hφ)
    rw [hmul, map_mul, hφ1, orientationSignHom_addCircleNeg_eq_neg_one T hn, one_mul] at h1
    exact absurd h1 (by decide)

/-- On the circle $\mathbb{R}/T\mathbb{Z}$ ($T > 0$) for $n \ne 0$, the weak Whitney
path-component subgroup coincides with the orientation-preserving subgroup:
$\mathrm{Diff}_{\mathrm{path}}^n(\mathbb{R}/T\mathbb{Z}) =
\mathrm{Diff}_+^n(\mathbb{R}/T\mathbb{Z}, o_T)$. -/
theorem joinedOneSubgroup_addCircle_eq_orientationPreservingSubgroup (hn : n ≠ 0) :
    joinedOneSubgroup 𝓘(ℝ) (AddCircle T) n =
      orientationPreservingSubgroup hn (AddCircle.orientation T) := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    have hiff : (1 : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T) ∈
        orientationPreservingSubgroup hn (AddCircle.orientation T) ↔
        φ ∈ orientationPreservingSubgroup hn (AddCircle.orientation T) :=
      mem_orientationPreservingSubgroup_iff_of_joined (AddCircle.orientation T) hn hφ
    exact hiff.mp (orientationPreservingSubgroup hn (AddCircle.orientation T)).one_mem
  · rw [← diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn]
    exact diffeotopicOneSubgroup_le_joinedOneSubgroup

/-- On the circle $\mathbb{R}/T\mathbb{Z}$ ($T > 0$) for $n \ne 0$, smooth diffeotopy to $1$ and
weak Whitney path-connectedness to $1$ define the same subgroup:
$\mathrm{Diff}_0^n(\mathbb{R}/T\mathbb{Z}) =
\mathrm{Diff}_{\mathrm{path}}^n(\mathbb{R}/T\mathbb{Z})$. -/
theorem diffeotopicOneSubgroup_addCircle_eq_joinedOneSubgroup (hn : n ≠ 0) :
    diffeotopicOneSubgroup 𝓘(ℝ) (AddCircle T) n = joinedOneSubgroup 𝓘(ℝ) (AddCircle T) n :=
  (diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn).trans
    (joinedOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn).symm

/-- Every circle translation $\theta \mapsto \theta + c$ belongs to
$\mathrm{Diff}_0^n(\mathbb{R}/T\mathbb{Z})$ for $n \ne 0$. -/
theorem addCircleAddRight_mem_diffeotopicOneSubgroup (hn : n ≠ 0) (c : AddCircle T) :
    addCircleAddRight T n c ∈ diffeotopicOneSubgroup 𝓘(ℝ) (AddCircle T) n := by
  rw [diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn]
  exact addCircleAddRight_mem_orientationPreservingSubgroup T hn c

/-- Circle negation $\nu(\theta) = -\theta$ is not smoothly diffeotopic to the identity for
$n \ne 0$. -/
theorem addCircleNeg_notMem_diffeotopicOneSubgroup (hn : n ≠ 0) :
    addCircleNeg T n ∉ diffeotopicOneSubgroup 𝓘(ℝ) (AddCircle T) n := by
  rw [diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn]
  exact addCircleNeg_notMem_orientationPreservingSubgroup T hn

/-- **Exact smooth mapping class group of the circle**: for $T > 0$ and $n \ne 0$, the descended
orientation character is a group isomorphism $\mathrm{MCG}^n(\mathbb{R}/T\mathbb{Z}) \simeq^*
\mathbb{Z}^\times = \{\pm 1\}$ with explicit inverse $1 \mapsto [1]$ and $-1 \mapsto [\nu]$. -/
def mappingClassGroupAddCircleMulEquiv (hn : n ≠ 0) :
    MappingClassGroup 𝓘(ℝ) (AddCircle T) n ≃* ℤˣ where
  toFun := mappingClassOrientationSignHom (AddCircle.orientation T) hn
  invFun u := if u = 1 then 1 else mappingClassMk (addCircleNeg T n)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H φ =>
      change (if mappingClassOrientationSignHom (AddCircle.orientation T) hn (mappingClassMk φ) = 1
        then 1 else mappingClassMk (addCircleNeg T n)) = mappingClassMk φ
      rw [mappingClassOrientationSignHom_mk]
      rcases Int.units_eq_one_or (orientationSignHom (AddCircle.orientation T) hn φ) with h1 | hneg1
      · rw [ite_eq_left h1, eq_comm, mappingClassMk_eq_one_iff,
          diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn,
          ← ker_orientationSignHom, MonoidHom.mem_ker]
        exact h1
      · rw [ite_eq_right (by rw [hneg1]; decide), eq_comm, mappingClassMk_eq_iff,
          diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup T hn,
          ← ker_orientationSignHom, MonoidHom.mem_ker, map_mul, map_inv, hneg1,
          orientationSignHom_addCircleNeg_eq_neg_one T hn]
        decide
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · change mappingClassOrientationSignHom (AddCircle.orientation T) hn
        (if (-1 : ℤˣ) = 1 then 1 else mappingClassMk (addCircleNeg T n)) = -1
      rw [ite_eq_right (by decide : ¬ (-1 : ℤˣ) = 1), mappingClassOrientationSignHom_mk,
        orientationSignHom_addCircleNeg_eq_neg_one T hn]
  map_mul' := map_mul (mappingClassOrientationSignHom (AddCircle.orientation T) hn)

/-- Explicit forward formula for `Diffeomorph.mappingClassGroupAddCircleMulEquiv`. -/
theorem mappingClassGroupAddCircleMulEquiv_def (hn : n ≠ 0)
    (q : MappingClassGroup 𝓘(ℝ) (AddCircle T) n) :
    mappingClassGroupAddCircleMulEquiv T hn q =
      mappingClassOrientationSignHom (AddCircle.orientation T) hn q := (rfl)

/-- Evaluating `Diffeomorph.mappingClassGroupAddCircleMulEquiv` on `[φ]` yields its orientation
sign on `AddCircle T`. -/
@[simp, grind =]
theorem mappingClassGroupAddCircleMulEquiv_mk (hn : n ≠ 0)
    (φ : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T) :
    mappingClassGroupAddCircleMulEquiv T hn (mappingClassMk φ) =
      orientationSignHom (AddCircle.orientation T) hn φ := (rfl)

/-- The inverse of `Diffeomorph.mappingClassGroupAddCircleMulEquiv` maps `1 : ℤˣ` to `1`. -/
@[simp]
theorem mappingClassGroupAddCircleMulEquiv_symm_one (hn : n ≠ 0) :
    (mappingClassGroupAddCircleMulEquiv T hn).symm 1 = 1 := (rfl)

/-- The inverse of `Diffeomorph.mappingClassGroupAddCircleMulEquiv` maps `-1 : ℤˣ` to the mapping
class of circle negation `Diffeomorph.addCircleNeg T n`. -/
@[simp]
theorem mappingClassGroupAddCircleMulEquiv_symm_neg_one (hn : n ≠ 0) :
    (mappingClassGroupAddCircleMulEquiv T hn).symm (-1) =
      mappingClassMk (addCircleNeg T n) := by
  change (if (-1 : ℤˣ) = 1 then (1 : MappingClassGroup 𝓘(ℝ) (AddCircle T) n)
    else mappingClassMk (addCircleNeg T n)) = mappingClassMk (addCircleNeg T n)
  exact ite_eq_right (by decide : ¬ (-1 : ℤˣ) = 1)

/-- The smooth mapping class group $\mathrm{MCG}^n(\mathbb{R}/T\mathbb{Z})$ ($T > 0$, $n \ne 0$) has
cardinality $2$. -/
theorem card_mappingClassGroup_addCircle (hn : n ≠ 0) :
    Nat.card (MappingClassGroup 𝓘(ℝ) (AddCircle T) n) = 2 := by
  rw [Nat.card_congr (mappingClassGroupAddCircleMulEquiv T hn).toEquiv]
  simp

/-- For $T > 0$ and $n \ne 0$, the smooth mapping class group
$\mathrm{MCG}^n(\mathbb{R}/T\mathbb{Z})$ is nontrivial. -/
theorem nontrivial_mappingClassGroup_addCircle (hn : n ≠ 0) :
    Nontrivial (MappingClassGroup 𝓘(ℝ) (AddCircle T) n) :=
  ⟨⟨1, mappingClassMk (addCircleNeg T n), fun h ↦
    addCircleNeg_notMem_diffeotopicOneSubgroup T hn (mappingClassMk_eq_one_iff.mp h.symm)⟩⟩

/-- At any nonzero regularity `[NeZero n]`, $\mathrm{MCG}^n(\mathbb{R}/T\mathbb{Z})$ is a
`Nontrivial` group. -/
scoped instance instNontrivialMappingClassGroupAddCircle [NeZero n] :
    Nontrivial (MappingClassGroup 𝓘(ℝ) (AddCircle T) n) :=
  nontrivial_mappingClassGroup_addCircle T (NeZero.ne n)

end AddCircle

end Diffeomorph

end
