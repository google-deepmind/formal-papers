module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Borel Subgroups, Invariant Lines, and Reducibility in $\mathrm{GL}_2$

A two-dimensional linear representation factoring through $\mathrm{GL}_2(R)$ over a commutative
ring $R$ is reducible when the free rank-$2$ module $R^2$ admits a nonzero vector spanning a line
stable under the group action. In standard coordinates, the stabilizer of the first basis line
$R e_0$ is the upper-triangular Borel subgroup $B_2(R) \le \mathrm{GL}_2(R)$ of invertible
$2 \times 2$ matrices with vanishing bottom-left entry.

This module constructs `Matrix.GeneralLinearGroup.upperTriangularSubgroup` over any commutative
ring $R$, characterizes its elements via `Matrix.IsUpperTriangular`, defines invariant lines
(`Matrix.GeneralLinearGroup.IsInvariantLine`) and reducible and irreducible subgroups of
$\mathrm{GL}_2(R)$ (`Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup`,
`Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup`), proves subgroup/overgroup monotonicity,
cyclic submodule-span equivalence, reducibility of Borel subgroups over nontrivial commutative
rings, irreducibility of subgroups containing the elementary transvections $T_{0, 1}(1)$ and
$T_{1, 0}(1)$ over reduced commutative rings, and Borel conjugacy characterization of reducibility
over fields, together with explicit positive and negative witnesses over $\mathbb{Z}$ and
$\mathbb{Q}$.

## Main declarations

- `Matrix.GeneralLinearGroup.upperTriangularSubgroup`: the upper-triangular Borel subgroup
  $B_2(R) \le \mathrm{GL}_2(R)$ defined by $g_{1, 0} = 0$, with
  `Matrix.GeneralLinearGroup.upperTriangularSubgroup_def`,
  `Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff`, and
  `Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff_isUpperTriangular`.
- `Matrix.GeneralLinearGroup.IsInvariantLine`: predicate stating that a nonzero vector
  $v \in R^2$ spans a line preserved up to scalar multiples by every $g \in G$, with
  `Matrix.GeneralLinearGroup.isInvariantLine_def` and
  `Matrix.GeneralLinearGroup.isInvariantLine_iff`.
- `Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup`,
  `Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup`: reducibility and irreducibility of
  subgroups $G \le \mathrm{GL}_2(R)$, with `Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_def`,
  `Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff`,
  `Matrix.GeneralLinearGroup.isIrreducibleGL2Subgroup_def`, and
  `Matrix.GeneralLinearGroup.isIrreducibleGL2Subgroup_iff`.
- `Matrix.GeneralLinearGroup.IsInvariantLine.mono`,
  `Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup.mono`,
  `Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup.mono`: subgroup/overgroup monotonicity.
- `Matrix.GeneralLinearGroup.isInvariantLine_upperTriangularSubgroup`,
  `Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_upperTriangularSubgroup`,
  `Matrix.GeneralLinearGroup.isInvariantLine_of_le_upperTriangularSubgroup`,
  `Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_of_le_upperTriangularSubgroup`: invariant line
  $e_0 = (1, 0)$ and reducibility for $B_2(R)$ and its subgroups over `[Nontrivial R]`.
- `Matrix.GeneralLinearGroup.isIrreducibleGL2Subgroup_of_transvection_mem`,
  `Matrix.GeneralLinearGroup.isIrreducibleGL2Subgroup_top`: irreducibility criterion from the two
  elementary transvections $T_{0, 1}(1), T_{1, 0}(1)$ and irreducibility of $\mathrm{GL}_2(R)$
  over reduced commutative rings.
- `Matrix.GeneralLinearGroup.exists_gl2_mulVec_e0_eq`,
  `Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff_exists_conj_upperTriangular`,
  `Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff_exists_invariant_span`: Borel conjugation
  characterization over fields and cyclic submodule-span characterization over commutative rings.
-/

public section

namespace Matrix.GeneralLinearGroup

section BorelAndReducibility

/-- The upper-triangular Borel subgroup $B_2(R) \le \mathrm{GL}_2(R)$ over a commutative ring $R$,
consisting of invertible $2 \times 2$ matrices $g \in \mathrm{GL}_2(R)$ with bottom-left entry
$g_{1, 0} = 0$. -/
@[expose]
def upperTriangularSubgroup (R : Type*) [CommRing R] :
    Subgroup (GeneralLinearGroup (Fin 2) R) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at ha hb ⊢
    rw [ha, hb, zero_mul, mul_zero, add_zero]
  inv_mem' {a} ha := by
    have hmul : (a⁻¹.val * a.val) 1 0 = 0 := by
      have h1 : a⁻¹.val * a.val = 1 := Units.inv_mul a
      rw [h1]
      rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, mul_zero, add_zero] at hmul
    have hdet : IsUnit (a.val 0 0 * a.val 1 1) := by
      have hd : a.val.det = a.val 0 0 * a.val 1 1 := by
        rw [Matrix.det_fin_two, ha, mul_zero, sub_zero]
      rw [← hd]
      exact a.det.isUnit
    have hu00 : IsUnit (a.val 0 0) := isUnit_of_mul_isUnit_left hdet
    exact hu00.mul_left_eq_zero.mp hmul

variable {R : Type*} [CommRing R]

/-- The underlying carrier set of `Matrix.GeneralLinearGroup.upperTriangularSubgroup` over $R$ is
$\{g \in \mathrm{GL}_2(R) \mid g_{1, 0} = 0\}$. -/
lemma upperTriangularSubgroup_def :
    (upperTriangularSubgroup R : Set (GeneralLinearGroup (Fin 2) R)) = {g | g.val 1 0 = 0} :=
  rfl

/-- Membership in `Matrix.GeneralLinearGroup.upperTriangularSubgroup` over $R$ is equivalent to
vanishing of the $(1, 0)$ entry. -/
@[simp, grind =]
lemma mem_upperTriangularSubgroup_iff {g : GeneralLinearGroup (Fin 2) R} :
    g ∈ upperTriangularSubgroup R ↔ g.val 1 0 = 0 :=
  Iff.rfl

/-- An element $g \in \mathrm{GL}_2(R)$ belongs to
`Matrix.GeneralLinearGroup.upperTriangularSubgroup` over $R$ if and only if its underlying matrix
is upper triangular (`Matrix.IsUpperTriangular`). -/
lemma mem_upperTriangularSubgroup_iff_isUpperTriangular (g : GeneralLinearGroup (Fin 2) R) :
    g ∈ upperTriangularSubgroup R ↔ g.val.IsUpperTriangular := by
  rw [mem_upperTriangularSubgroup_iff]
  constructor
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hij).elim
    · exact h
    · exact (lt_irrefl _ hij).elim
  · intro h
    exact h (by decide : (0 : Fin 2) < 1)

/-- A nonzero vector $v \in R^2$ spans a $G$-invariant line for $G \le \mathrm{GL}_2(R)$ if every
$g \in G$ maps $v$ to a scalar multiple of $v$. -/
@[expose]
def IsInvariantLine (G : Subgroup (GeneralLinearGroup (Fin 2) R)) (v : Fin 2 → R) : Prop :=
  v ≠ 0 ∧ ∀ g ∈ G, ∃ c : R, g.val.mulVec v = c • v

/-- Definitional equality unfolding `Matrix.GeneralLinearGroup.IsInvariantLine`. -/
lemma isInvariantLine_def (G : Subgroup (GeneralLinearGroup (Fin 2) R)) (v : Fin 2 → R) :
    IsInvariantLine G v = (v ≠ 0 ∧ ∀ g ∈ G, ∃ c : R, g.val.mulVec v = c • v) :=
  rfl

/-- Logical characterization of `Matrix.GeneralLinearGroup.IsInvariantLine`. -/
lemma isInvariantLine_iff {G : Subgroup (GeneralLinearGroup (Fin 2) R)} {v : Fin 2 → R} :
    IsInvariantLine G v ↔ v ≠ 0 ∧ ∀ g ∈ G, ∃ c : R, g.val.mulVec v = c • v :=
  Iff.rfl

/-- A subgroup $G \le \mathrm{GL}_2(R)$ is reducible if it admits a $G$-invariant line in $R^2$. -/
@[expose]
def IsReducibleGL2Subgroup (G : Subgroup (GeneralLinearGroup (Fin 2) R)) : Prop :=
  ∃ v : Fin 2 → R, IsInvariantLine G v

/-- Definitional equality unfolding `Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup`. -/
lemma isReducibleGL2Subgroup_def (G : Subgroup (GeneralLinearGroup (Fin 2) R)) :
    IsReducibleGL2Subgroup G = (∃ v : Fin 2 → R, IsInvariantLine G v) :=
  rfl

/-- Logical characterization of `Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup`. -/
lemma isReducibleGL2Subgroup_iff {G : Subgroup (GeneralLinearGroup (Fin 2) R)} :
    IsReducibleGL2Subgroup G ↔ ∃ v : Fin 2 → R, IsInvariantLine G v :=
  Iff.rfl

/-- A subgroup $G \le \mathrm{GL}_2(R)$ is irreducible if it is not reducible (equivalently, it
admits no $G$-invariant line in $R^2$). -/
@[expose]
def IsIrreducibleGL2Subgroup (G : Subgroup (GeneralLinearGroup (Fin 2) R)) : Prop :=
  ¬ IsReducibleGL2Subgroup G

/-- Definitional equality unfolding `Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup`. -/
lemma isIrreducibleGL2Subgroup_def (G : Subgroup (GeneralLinearGroup (Fin 2) R)) :
    IsIrreducibleGL2Subgroup G = ¬ IsReducibleGL2Subgroup G :=
  rfl

/-- Logical characterization of `Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup`. -/
@[simp, grind =]
lemma isIrreducibleGL2Subgroup_iff {G : Subgroup (GeneralLinearGroup (Fin 2) R)} :
    IsIrreducibleGL2Subgroup G ↔ ¬ IsReducibleGL2Subgroup G :=
  Iff.rfl

/-- The zero vector never spans a $G$-invariant line for any subgroup $G \le \mathrm{GL}_2(R)$. -/
lemma not_isInvariantLine_zero (G : Subgroup (GeneralLinearGroup (Fin 2) R)) :
    ¬ IsInvariantLine G (0 : Fin 2 → R) :=
  fun h ↦ h.1 rfl

/-- Over any nontrivial commutative ring $R$, the first standard basis vector $e_0 = (1, 0)$ spans
an invariant line for `Matrix.GeneralLinearGroup.upperTriangularSubgroup` over $R$. -/
lemma isInvariantLine_upperTriangularSubgroup [Nontrivial R] :
    IsInvariantLine (upperTriangularSubgroup R) ![1, 0] := by
  refine ⟨fun h ↦ one_ne_zero (congr_fun h 0), fun g hg ↦ ⟨g.val 0 0, ?_⟩⟩
  rw [mem_upperTriangularSubgroup_iff] at hg
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg]

/-- Over any nontrivial commutative ring $R$, the upper-triangular Borel subgroup
`Matrix.GeneralLinearGroup.upperTriangularSubgroup` over $R$ is reducible. -/
theorem isReducibleGL2Subgroup_upperTriangularSubgroup [Nontrivial R] :
    IsReducibleGL2Subgroup (upperTriangularSubgroup R) :=
  ⟨![1, 0], isInvariantLine_upperTriangularSubgroup⟩

/-- If $H_1 \le H_2 \le \mathrm{GL}_2(R)$ and $v \in R^2$ spans an $H_2$-invariant line, then $v$
spans an $H_1$-invariant line. -/
lemma IsInvariantLine.mono {H₁ H₂ : Subgroup (GeneralLinearGroup (Fin 2) R)} (hle : H₁ ≤ H₂)
    {v : Fin 2 → R} (hv : IsInvariantLine H₂ v) : IsInvariantLine H₁ v :=
  ⟨hv.1, fun g hg ↦ hv.2 g (hle hg)⟩

/-- If $H_1 \le H_2 \le \mathrm{GL}_2(R)$ and $H_2$ is reducible, then $H_1$ is reducible. -/
lemma IsReducibleGL2Subgroup.mono {H₁ H₂ : Subgroup (GeneralLinearGroup (Fin 2) R)}
    (hle : H₁ ≤ H₂) (h₂ : IsReducibleGL2Subgroup H₂) : IsReducibleGL2Subgroup H₁ := by
  rcases h₂ with ⟨v, hv⟩
  exact ⟨v, hv.mono hle⟩

/-- If $H_1 \le H_2 \le \mathrm{GL}_2(R)$ and $H_1$ is irreducible, then $H_2$ is irreducible. -/
lemma IsIrreducibleGL2Subgroup.mono {H₁ H₂ : Subgroup (GeneralLinearGroup (Fin 2) R)}
    (hle : H₁ ≤ H₂) (h₁ : IsIrreducibleGL2Subgroup H₁) : IsIrreducibleGL2Subgroup H₂ :=
  fun h₂ ↦ h₁ (h₂.mono hle)

/-- Over any nontrivial commutative ring $R$, if $H \le B_2(R)$, then the standard basis vector
$e_0 = (1, 0)$ spans an $H$-invariant line. -/
theorem isInvariantLine_of_le_upperTriangularSubgroup [Nontrivial R]
    {H : Subgroup (GeneralLinearGroup (Fin 2) R)} (hle : H ≤ upperTriangularSubgroup R) :
    IsInvariantLine H ![1, 0] :=
  isInvariantLine_upperTriangularSubgroup.mono hle

/-- Over any nontrivial commutative ring $R$, every subgroup $H \le B_2(R)$ of
`Matrix.GeneralLinearGroup.upperTriangularSubgroup` is reducible. -/
theorem isReducibleGL2Subgroup_of_le_upperTriangularSubgroup [Nontrivial R]
    {H : Subgroup (GeneralLinearGroup (Fin 2) R)} (hle : H ≤ upperTriangularSubgroup R) :
    IsReducibleGL2Subgroup H :=
  isReducibleGL2Subgroup_upperTriangularSubgroup.mono hle

/-- Over any reduced commutative ring $R$, if a subgroup $H \le \mathrm{GL}_2(R)$ contains both
elementary transvections $T_{0, 1}(1)$ and $T_{1, 0}(1)$, then $H$ is irreducible. -/
theorem isIrreducibleGL2Subgroup_of_transvection_mem [IsReduced R]
    {H : Subgroup (GeneralLinearGroup (Fin 2) R)}
    (ht01 : SpecialLinearGroup.toGL
      (SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : R)) ∈ H)
    (ht10 : SpecialLinearGroup.toGL
      (SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : R)) ∈ H) :
    IsIrreducibleGL2Subgroup H := by
  rintro ⟨v, hv_ne, hv⟩
  obtain ⟨c₁, hc₁⟩ := hv _ ht01
  obtain ⟨c₂, hc₂⟩ := hv _ ht10
  have h01_0 : v 0 + v 1 = c₁ * v 0 := by
    simpa [SpecialLinearGroup.toGL, SpecialLinearGroup.transvection, Matrix.transvection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply] using congr_fun hc₁ 0
  have h01_1 : v 1 = c₁ * v 1 := by
    simpa [SpecialLinearGroup.toGL, SpecialLinearGroup.transvection, Matrix.transvection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply] using congr_fun hc₁ 1
  have h10_0 : v 0 = c₂ * v 0 := by
    simpa [SpecialLinearGroup.toGL, SpecialLinearGroup.transvection, Matrix.transvection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply] using congr_fun hc₂ 0
  have h10_1 : v 0 + v 1 = c₂ * v 1 := by
    simpa [SpecialLinearGroup.toGL, SpecialLinearGroup.transvection, Matrix.transvection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, add_comm] using
        congr_fun hc₂ 1
  have hv1_sq : v 1 ^ 2 = 0 := by
    calc
      v 1 ^ 2 = ((v 0 + v 1) - v 0) * v 1 := by ring
      _ = (c₁ * v 0 - v 0) * v 1 := by rw [h01_0]
      _ = v 0 * (c₁ * v 1 - v 1) := by ring
      _ = v 0 * (v 1 - v 1) := by rw [← h01_1]
      _ = 0 := by ring
  have hv0_sq : v 0 ^ 2 = 0 := by
    calc
      v 0 ^ 2 = ((v 0 + v 1) - v 1) * v 0 := by ring
      _ = (c₂ * v 1 - v 1) * v 0 := by rw [h10_1]
      _ = v 1 * (c₂ * v 0 - v 0) := by ring
      _ = v 1 * (v 0 - v 0) := by rw [← h10_0]
      _ = 0 := by ring
  apply hv_ne
  ext i
  fin_cases i
  · exact eq_zero_of_pow_eq_zero hv0_sq
  · exact eq_zero_of_pow_eq_zero hv1_sq

/-- Over any reduced commutative ring $R$, the full general linear group
$\top \le \mathrm{GL}_2(R)$ is irreducible. -/
theorem isIrreducibleGL2Subgroup_top [IsReduced R] :
    IsIrreducibleGL2Subgroup (⊤ : Subgroup (GeneralLinearGroup (Fin 2) R)) :=
  isIrreducibleGL2Subgroup_of_transvection_mem trivial trivial

/-- Over a commutative ring $R$, a subgroup $H \le \mathrm{GL}_2(R)$ is reducible if and only if
there exists a nonzero vector $v \in R^2$ whose cyclic $R$-submodule $\mathrm{span}_R\{v\}$ is
invariant under every $g \in H$. -/
theorem isReducibleGL2Subgroup_iff_exists_invariant_span
    (H : Subgroup (GeneralLinearGroup (Fin 2) R)) :
    IsReducibleGL2Subgroup H ↔
      ∃ v : Fin 2 → R, v ≠ 0 ∧
        ∀ g ∈ H, ∀ w ∈ Submodule.span R ({v} : Set (Fin 2 → R)),
          g.val.mulVec w ∈ Submodule.span R ({v} : Set (Fin 2 → R)) := by
  refine ⟨fun ⟨v, hv_ne, hv⟩ ↦ ⟨v, hv_ne, fun g hg w hw ↦ ?_⟩,
    fun ⟨v, hv_ne, hspan⟩ ↦ ⟨v, hv_ne, fun g hg ↦ ?_⟩⟩
  · rw [Submodule.mem_span_singleton] at hw ⊢
    rcases hw with ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hv g hg
    refine ⟨a * c, ?_⟩
    rw [Matrix.mulVec_smul, hc, smul_smul]
  · have hmem : g.val.mulVec v ∈ Submodule.span R ({v} : Set (Fin 2 → R)) :=
      hspan g hg v (Submodule.subset_span (Set.mem_singleton v))
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

end BorelAndReducibility

section FieldConjugation

variable {K : Type*} [Field K]

/-- Given a nonzero vector $v \in K^2$ over a field $K$, there exists an invertible matrix
$C \in \mathrm{GL}_2(K)$ whose first column $C e_0$ equals $v$. -/
lemma exists_gl2_mulVec_e0_eq {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ C : GeneralLinearGroup (Fin 2) K, C.val.mulVec ![1, 0] = v := by
  by_cases hv0 : v 0 ≠ 0
  · let M : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun | 0, 0 => v 0 | 0, 1 => 0 | 1, 0 => v 1 | 1, 1 => 1
    have hdet : IsUnit M.det := by
      rw [Matrix.det_fin_two]
      simpa [M] using hv0
    refine ⟨GeneralLinearGroup.mk'' M hdet, ?_⟩
    ext i
    fin_cases i <;>
      simp [M, GeneralLinearGroup.mk'', Matrix.nonsingInvUnit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    let M : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => v 1 | 1, 1 => 0
    have hdet : IsUnit M.det := by
      rw [Matrix.det_fin_two]
      simpa [M] using hv1
    refine ⟨GeneralLinearGroup.mk'' M hdet, ?_⟩
    ext i
    fin_cases i <;>
      simp [M, GeneralLinearGroup.mk'', Matrix.nonsingInvUnit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv0]

/-- Over a field $K$, a subgroup $H \le \mathrm{GL}_2(K)$ is reducible if and only if there exists
$C \in \mathrm{GL}_2(K)$ conjugating $H$ into `Matrix.GeneralLinearGroup.upperTriangularSubgroup`
over $K$. -/
theorem isReducibleGL2Subgroup_iff_exists_conj_upperTriangular
    (H : Subgroup (GeneralLinearGroup (Fin 2) K)) :
    IsReducibleGL2Subgroup H ↔
      ∃ C : GeneralLinearGroup (Fin 2) K, ∀ g ∈ H, C⁻¹ * g * C ∈ upperTriangularSubgroup K := by
  refine ⟨fun ⟨v, hv_ne, hv⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨C, hCv⟩ := exists_gl2_mulVec_e0_eq hv_ne
    refine ⟨C, fun g hg ↦ ?_⟩
    obtain ⟨c, hc⟩ := hv g hg
    rw [mem_upperTriangularSubgroup_iff]
    have hmul : (C⁻¹ * g * C).val.mulVec ![1, 0] = c • ![1, 0] := by
      calc
        (C⁻¹ * g * C).val.mulVec ![1, 0] =
            C⁻¹.val.mulVec (g.val.mulVec (C.val.mulVec ![1, 0])) := by
          simp only [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = C⁻¹.val.mulVec (c • C.val.mulVec ![1, 0]) := by rw [hCv, hc]
        _ = c • (C⁻¹ * C).val.mulVec ![1, 0] := by
          rw [Matrix.mulVec_smul, Units.val_mul, Matrix.mulVec_mulVec]
        _ = c • ![1, 0] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmul 1
  · refine ⟨C.val.mulVec ![1, 0], ?_, fun g hg ↦ ?_⟩
    · intro h0
      have h1 : ((C⁻¹ * C).val.mulVec ![1, 0]) 0 = 0 := by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, Pi.zero_apply]
      rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h1
      exact one_ne_zero h1
    · let B : GeneralLinearGroup (Fin 2) K := C⁻¹ * g * C
      have hB : B.val 1 0 = 0 := hC g hg
      refine ⟨B.val 0 0, ?_⟩
      have hB_vec : B.val.mulVec ![1, 0] = B.val 0 0 • ![1, 0] := by
        ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB]
      calc
        g.val.mulVec (C.val.mulVec ![1, 0]) = ((C * B).val).mulVec ![1, 0] := by
          have hCB : C * B = g * C := by simp only [B, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [hCB, Units.val_mul, Matrix.mulVec_mulVec]
        _ = C.val.mulVec (B.val.mulVec ![1, 0]) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
        _ = B.val 0 0 • C.val.mulVec ![1, 0] := by rw [hB_vec, Matrix.mulVec_smul]

end FieldConjugation

section SpecializationsAndWitnesses

/-- The first standard basis vector $e_0 = (1, 0)$ spans an invariant line for the upper-triangular
Borel subgroup $B_2(\mathbb{Q}) \le \mathrm{GL}_2(\mathbb{Q})$. -/
lemma isInvariantLine_std_basis_upperTriangular :
    IsInvariantLine (upperTriangularSubgroup ℚ) ![1, 0] :=
  isInvariantLine_upperTriangularSubgroup

/-- The upper-triangular Borel subgroup $B_2(\mathbb{Q}) \le \mathrm{GL}_2(\mathbb{Q})$ is
reducible. -/
lemma isReducibleGL2Subgroup_upperTriangular :
    IsReducibleGL2Subgroup (upperTriangularSubgroup ℚ) :=
  isReducibleGL2Subgroup_upperTriangularSubgroup

/-- Positive reducibility witness over $\mathbb{Z}$: the Borel subgroup
$B_2(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{Z})$ is reducible. -/
lemma isReducibleGL2Subgroup_upperTriangularSubgroup_int :
    IsReducibleGL2Subgroup (upperTriangularSubgroup ℤ) :=
  isReducibleGL2Subgroup_upperTriangularSubgroup

/-- Negative irreducibility witness over $\mathbb{Z}$: the Borel subgroup
$B_2(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{Z})$ is not irreducible. -/
lemma not_isIrreducibleGL2Subgroup_upperTriangularSubgroup_int :
    ¬ IsIrreducibleGL2Subgroup (upperTriangularSubgroup ℤ) :=
  not_not.mpr isReducibleGL2Subgroup_upperTriangularSubgroup_int

/-- Positive irreducibility witness over $\mathbb{Z}$: the full general linear group
$\top \le \mathrm{GL}_2(\mathbb{Z})$ is irreducible. -/
lemma isIrreducibleGL2Subgroup_top_int :
    IsIrreducibleGL2Subgroup (⊤ : Subgroup (GeneralLinearGroup (Fin 2) ℤ)) :=
  isIrreducibleGL2Subgroup_top

/-- Negative reducibility witness over $\mathbb{Z}$: the full general linear group
$\top \le \mathrm{GL}_2(\mathbb{Z})$ is not reducible. -/
lemma not_isReducibleGL2Subgroup_top_int :
    ¬ IsReducibleGL2Subgroup (⊤ : Subgroup (GeneralLinearGroup (Fin 2) ℤ)) :=
  isIrreducibleGL2Subgroup_top_int

end SpecializationsAndWitnesses

end Matrix.GeneralLinearGroup
