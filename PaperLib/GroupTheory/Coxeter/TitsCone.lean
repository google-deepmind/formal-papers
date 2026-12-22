module

public import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# The Tits Cone, Fundamental-Domain Rigidity, and Finiteness of Coxeter Groups

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system with simple reflections indexed by `B`,
acting on `B →₀ ℝ` via `cs.geometricRepresentation` and contragrediently on the algebraic dual
`Module.Dual ℝ (B →₀ ℝ)` via `cs.dualRepresentation`. Without any finiteness assumption on `W` or
`B`, this module develops the geometry and stabilizer theory of the Tits cone:

1. **Wall stabilizers, fundamental faces, Tits cone, and contragredient stabilizers**:
   `CoxeterSystem.wallStabilizerSet`, `CoxeterSystem.fundamentalFace`, `CoxeterSystem.titsCone`,
   and `CoxeterSystem.dualStabilizer`.
2. **Fundamental-domain rigidity, parabolic stabilizers, face partition, and chamber freeness**:
   any `W`-translate within `cs.fundamentalChamber` fixes the point and lies in the standard
   parabolic subgroup of its wall-stabilizer set; stabilizers of points in `cs.fundamentalChamber`
   are standard parabolic subgroups; the fundamental faces partition `cs.fundamentalChamber`; and
   open/closed Coxeter chambers depend injectively on `w : W` with pairwise disjoint open chambers.
3. **Root-finiteness characterization and convexity of the Tits cone**: a linear functional `φ`
   belongs to `cs.titsCone` if and only if `{β ∈ cs.posGeometricRoots | φ β < 0}` is finite; hence
   `cs.titsCone` is a `W`-invariant pointed convex cone in `Module.Dual ℝ (B →₀ ℝ)`.
4. **Finiteness characterization of the Tits cone**: for arbitrary `(W, B)`, `Finite W`,
   `{t : W | cs.IsReflection t}.Finite`, `cs.posGeometricRoots.Finite`, and
   `cs.titsCone = Set.univ` are equivalent (`List.TFAE`).
5. **Non-vacuity witnesses**: both positive (`TauCeti.permCoxeterSystem 3`, where
   `titsCone = Set.univ`) and negative (`CoxeterMatrix.infiniteDihedral`, where `M_inf 0 1 = 0`,
   `Nontrivial M_inf.Group`, and `-Finsupp.linearCombination ℝ (fun _ ↦ 1) ∉ titsCone`).

## Main declarations

* `CoxeterSystem.wallStabilizerSet`, `CoxeterSystem.fundamentalFace`, `CoxeterSystem.titsCone`,
  `CoxeterSystem.dualStabilizer`: core Tits-cone and stabilizer definitions in
  `Module.Dual ℝ (B →₀ ℝ)`.
* `CoxeterSystem.eq_and_mem_parabolic_of_dualRepresentation_eq`,
  `CoxeterSystem.dualStabilizer_eq_parabolic`,
  `CoxeterSystem.dualStabilizer_dualRepresentation_eq_map_parabolic`: fundamental-domain rigidity
  and the parabolic stabilizer theorem.
* `CoxeterSystem.fundamentalFace_empty`, `CoxeterSystem.fundamentalFace_univ`,
  `CoxeterSystem.fundamentalFace_nonempty`, `CoxeterSystem.pairwise_disjoint_fundamentalFace`,
  `CoxeterSystem.iUnion_fundamentalFace`: partition of `cs.fundamentalChamber` into faces.
* `CoxeterSystem.openChamber_inter_nonempty_iff`, `CoxeterSystem.disjoint_openChamber_iff`,
  `CoxeterSystem.openChamber_eq_iff`, `CoxeterSystem.chamber_eq_iff`: chamber freeness and
  injectivity.
* `CoxeterSystem.mem_titsCone_iff_finite_neg_posGeometricRoots`, `CoxeterSystem.convex_titsCone`,
  `CoxeterSystem.titsConvexCone`, `CoxeterSystem.titsPointedCone`: root-finiteness criterion and
  convex-cone structure on `cs.titsCone`.
* `CoxeterSystem.titsCone_eq_univ_tfae`, `CoxeterSystem.titsCone_eq_univ_iff_finite`: equivalence
  between finiteness of `W` and `cs.titsCone = Set.univ` for arbitrary `(W, B)`.
* `CoxeterMatrix.infiniteDihedral`, `CoxeterSystem.titsCone_eq_univ_permCoxeterSystem_three`,
  `CoxeterSystem.exists_infiniteDihedral_notMem_titsCone`: positive and negative non-vacuity
  witnesses.

## References

* David G. Radcliffe, *Rigidity of Right-Angled Coxeter Groups*, arXiv:math/9901049 (1999)
  (source licensed under CC BY 4.0).
-/

public section

open Function

namespace CoxeterSystem

/-! ### Wall stabilizers, fundamental faces, Tits cone, and contragredient stabilizers -/

section Definitions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The wall-stabilizer index set of a linear functional `φ : Module.Dual ℝ (B →₀ ℝ)`: the set of
indices `i : B` on whose simple root `Finsupp.single i 1` the functional `φ` vanishes. -/
def wallStabilizerSet (_ : CoxeterSystem M W) (φ : Module.Dual ℝ (B →₀ ℝ)) : Set B :=
  {i : B | φ (Finsupp.single i 1) = 0}

theorem wallStabilizerSet_def (φ : Module.Dual ℝ (B →₀ ℝ)) :
    cs.wallStabilizerSet φ = {i : B | φ (Finsupp.single i 1) = 0} := (rfl)

@[simp, grind =]
theorem mem_wallStabilizerSet {φ : Module.Dual ℝ (B →₀ ℝ)} {i : B} :
    i ∈ cs.wallStabilizerSet φ ↔ φ (Finsupp.single i 1) = 0 := Iff.rfl

/-- The fundamental face of type `I : Set B` inside `cs.fundamentalChamber`: linear functionals in
the closed fundamental chamber whose wall-stabilizer index set equals `I`. -/
def fundamentalFace (cs : CoxeterSystem M W) (I : Set B) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  {φ ∈ cs.fundamentalChamber | cs.wallStabilizerSet φ = I}

theorem fundamentalFace_def (I : Set B) :
    cs.fundamentalFace I = {φ ∈ cs.fundamentalChamber | cs.wallStabilizerSet φ = I} := (rfl)

@[simp, grind =]
theorem mem_fundamentalFace {I : Set B} {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.fundamentalFace I ↔ φ ∈ cs.fundamentalChamber ∧ cs.wallStabilizerSet φ = I := Iff.rfl

/-- Every fundamental face is contained in the closed fundamental chamber. -/
theorem fundamentalFace_subset_fundamentalChamber (I : Set B) :
    cs.fundamentalFace I ⊆ cs.fundamentalChamber :=
  fun _ h ↦ h.1

/-- The Tits cone of `cs` in `Module.Dual ℝ (B →₀ ℝ)`, defined as the union of all closed Coxeter
chambers `cs.chamber w` as `w` ranges over `W`. -/
noncomputable def titsCone (cs : CoxeterSystem M W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  ⋃ w : W, cs.chamber w

theorem titsCone_def : cs.titsCone = ⋃ w : W, cs.chamber w := (rfl)

/-- A linear functional belongs to `cs.titsCone` if and only if it lies in `cs.chamber w` for
some `w : W`. -/
@[grind =]
theorem mem_titsCone {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.titsCone ↔ ∃ w : W, φ ∈ cs.chamber w :=
  Set.mem_iUnion

/-- Every closed Coxeter chamber `cs.chamber w` is contained in `cs.titsCone`. -/
theorem chamber_subset_titsCone (w : W) : cs.chamber w ⊆ cs.titsCone :=
  Set.subset_iUnion cs.chamber w

/-- The closed fundamental chamber `cs.fundamentalChamber` is contained in `cs.titsCone`. -/
theorem fundamentalChamber_subset_titsCone : cs.fundamentalChamber ⊆ cs.titsCone :=
  cs.chamber_one ▸ cs.chamber_subset_titsCone 1

/-- The stabilizer subgroup of a linear functional `φ : Module.Dual ℝ (B →₀ ℝ)` under the
contragredient representation `cs.dualRepresentation`. -/
noncomputable def dualStabilizer (cs : CoxeterSystem M W)
    (φ : Module.Dual ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := {w : W | cs.dualRepresentation w φ = φ}
  mul_mem' {u v} hu hv := by
    change cs.dualRepresentation (u * v) φ = φ
    rw [map_mul, mul_apply_eq_comp, hv, hu]
  one_mem' := by
    change cs.dualRepresentation 1 φ = φ
    simp
  inv_mem' {u} hu := by
    change cs.dualRepresentation u⁻¹ φ = φ
    have h := congrArg (cs.dualRepresentation u⁻¹) hu
    simpa using h.symm

theorem dualStabilizer_def (φ : Module.Dual ℝ (B →₀ ℝ)) :
    (cs.dualStabilizer φ : Set W) = {w : W | cs.dualRepresentation w φ = φ} := (rfl)

/-- An element `w : W` belongs to `cs.dualStabilizer φ` if and only if
`cs.dualRepresentation w φ = φ`. -/
@[simp, grind =]
theorem mem_dualStabilizer_iff {φ : Module.Dual ℝ (B →₀ ℝ)} {w : W} :
    w ∈ cs.dualStabilizer φ ↔ cs.dualRepresentation w φ = φ := Iff.rfl

@[simp]
theorem dualStabilizer_zero : cs.dualStabilizer 0 = ⊤ := by
  ext w
  simp

/-- Conjugation equivariance of `cs.dualStabilizer` under `cs.dualRepresentation`: the stabilizer
of `u · φ` is the conjugate `u (cs.dualStabilizer φ) u⁻¹`. -/
theorem dualStabilizer_dualRepresentation (u : W) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    cs.dualStabilizer (cs.dualRepresentation u φ) =
      Subgroup.map (MulAut.conj u).toMonoidHom (cs.dualStabilizer φ) := by
  ext w
  simp only [mem_dualStabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  refine ⟨fun hw ↦ ⟨u⁻¹ * w * u, ?_, by group⟩, ?_⟩
  · calc
      cs.dualRepresentation (u⁻¹ * w * u) φ
          = cs.dualRepresentation u⁻¹
              (cs.dualRepresentation w (cs.dualRepresentation u φ)) := by
            rw [mul_assoc, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
      _ = cs.dualRepresentation u⁻¹ (cs.dualRepresentation u φ) := by rw [hw]
      _ = φ := Representation.inv_self_apply cs.dualRepresentation u φ
  · rintro ⟨x, hx, rfl⟩
    calc
      cs.dualRepresentation (u * x * u⁻¹) (cs.dualRepresentation u φ)
          = cs.dualRepresentation ((u * x * u⁻¹) * u) φ := by
            rw [← mul_apply_eq_comp, ← map_mul]
      _ = cs.dualRepresentation (u * x) φ := by
            congr 2
            group
      _ = cs.dualRepresentation u (cs.dualRepresentation x φ) := by
            rw [map_mul, mul_apply_eq_comp]
      _ = cs.dualRepresentation u φ := by rw [hx]

end Definitions

/-! ### Fundamental-domain rigidity, parabolic stabilizers, faces, and chamber freeness -/

section FundamentalDomain

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A simple reflection `cs.simple i` fixes `φ` under `cs.dualRepresentation` if and only if `i`
belongs to `cs.wallStabilizerSet φ`. -/
theorem dualRepresentation_simple_eq_self_iff {φ : Module.Dual ℝ (B →₀ ℝ)} {i : B} :
    cs.dualRepresentation (cs.simple i) φ = φ ↔ i ∈ cs.wallStabilizerSet φ := by
  rw [mem_wallStabilizerSet]
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · have heval := LinearMap.congr_fun h (Finsupp.single i 1)
    rw [dualRepresentation_apply, cs.inv_simple, cs.geometricRepresentation_simple,
      M.geometricReflection_apply_single_self, map_neg] at heval
    linarith
  · refine LinearMap.ext fun x ↦ ?_
    rw [dualRepresentation_apply, cs.inv_simple, cs.geometricRepresentation_simple,
      M.geometricReflection_apply, map_sub, map_smul, smul_eq_mul, h0, mul_zero, sub_zero]

/-- A simple reflection `cs.simple i` lies in `cs.dualStabilizer φ` if and only if `i` belongs to
`cs.wallStabilizerSet φ`. -/
theorem simple_mem_dualStabilizer_iff {φ : Module.Dual ℝ (B →₀ ℝ)} {i : B} :
    cs.simple i ∈ cs.dualStabilizer φ ↔ i ∈ cs.wallStabilizerSet φ := by
  rw [mem_dualStabilizer_iff, cs.dualRepresentation_simple_eq_self_iff]

/-- A standard parabolic subgroup `cs.parabolic J` is contained in `cs.dualStabilizer φ` if and
only if `J ⊆ cs.wallStabilizerSet φ`. -/
theorem parabolic_le_dualStabilizer_iff {J : Set B} {φ : Module.Dual ℝ (B →₀ ℝ)} :
    cs.parabolic J ≤ cs.dualStabilizer φ ↔ J ⊆ cs.wallStabilizerSet φ := by
  rw [cs.parabolic_le_iff]
  exact forall₂_congr fun _ _ ↦ cs.simple_mem_dualStabilizer_iff

/-- For every linear functional `φ`, the standard parabolic subgroup generated by its
wall-stabilizer set fixes `φ`. -/
theorem parabolic_wallStabilizerSet_le_dualStabilizer (φ : Module.Dual ℝ (B →₀ ℝ)) :
    cs.parabolic (cs.wallStabilizerSet φ) ≤ cs.dualStabilizer φ :=
  cs.parabolic_le_dualStabilizer_iff.mpr Set.Subset.rfl

/-- Fundamental-domain rigidity for the closed fundamental chamber: if `φ` and `ψ` both lie in
`cs.fundamentalChamber` and `cs.dualRepresentation w φ = ψ`, then `ψ = φ` and `w` belongs to the
standard parabolic subgroup `cs.parabolic (cs.wallStabilizerSet φ)`. -/
theorem eq_and_mem_parabolic_of_dualRepresentation_eq {φ ψ : Module.Dual ℝ (B →₀ ℝ)} {w : W}
    (hφ : φ ∈ cs.fundamentalChamber) (hψ : ψ ∈ cs.fundamentalChamber)
    (hw : cs.dualRepresentation w φ = ψ) :
    ψ = φ ∧ w ∈ cs.parabolic (cs.wallStabilizerSet φ) := by
  induction hn : cs.length w generalizing w with
  | zero =>
    rw [cs.length_eq_zero_iff.mp hn] at hw ⊢
    exact ⟨by simpa using hw.symm, one_mem _⟩
  | succ n ih =>
    have hw1 : w ≠ 1 := mt cs.length_eq_zero_iff.mpr (by omega)
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
    have hneg : cs.geometricRepresentation w (Finsupp.single i 1) < 0 :=
      (cs.geometricRepresentation_single_neg_iff w i).mpr hi
    have hle : ψ (cs.geometricRepresentation w (Finsupp.single i 1)) ≤ 0 := by
      have hnn := cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hψ (neg_pos.mpr hneg)
      rwa [map_neg, Left.nonneg_neg_iff] at hnn
    have heval : ψ (cs.geometricRepresentation w (Finsupp.single i 1)) =
        φ (Finsupp.single i 1) := by
      rw [← hw, dualRepresentation_apply, Representation.inv_self_apply]
    have hφi_zero : φ (Finsupp.single i 1) = 0 :=
      le_antisymm (heval ▸ hle) (cs.mem_fundamentalChamber.mp hφ i)
    have hi_wall : i ∈ cs.wallStabilizerSet φ := hφi_zero
    have hfix : cs.dualRepresentation (cs.simple i) φ = φ :=
      cs.dualRepresentation_simple_eq_self_iff.mpr hi_wall
    set w' := w * cs.simple i
    have hw'_len : cs.length w' = n := by
      have hlen := cs.isRightDescent_iff.mp hi
      change cs.length w' + 1 = cs.length w at hlen
      omega
    have hw'_act : cs.dualRepresentation w' φ = ψ := by
      rw [show w' = w * cs.simple i from rfl, map_mul, mul_apply_eq_comp, hfix, hw]
    obtain ⟨hψε, hw'_mem⟩ := ih hw'_act hw'_len
    have hw_eq : w = w' * cs.simple i := by simp [w']
    exact ⟨hψε, hw_eq ▸ mul_mem hw'_mem (cs.simple_mem_parabolic hi_wall)⟩

/-- Any element `w : W` carrying `φ ∈ cs.fundamentalChamber` into `cs.fundamentalChamber` lies in
`cs.parabolic (cs.wallStabilizerSet φ)`. -/
theorem mem_parabolic_wallStabilizerSet_of_dualRepresentation_eq {φ ψ : Module.Dual ℝ (B →₀ ℝ)}
    {w : W} (hφ : φ ∈ cs.fundamentalChamber) (hψ : ψ ∈ cs.fundamentalChamber)
    (hw : cs.dualRepresentation w φ = ψ) : w ∈ cs.parabolic (cs.wallStabilizerSet φ) :=
  (cs.eq_and_mem_parabolic_of_dualRepresentation_eq hφ hψ hw).2

/-- Parabolic stabilizer theorem on the closed fundamental chamber: for any
`φ ∈ cs.fundamentalChamber`, the stabilizer `cs.dualStabilizer φ` equals the standard parabolic
subgroup `cs.parabolic (cs.wallStabilizerSet φ)`. -/
theorem dualStabilizer_eq_parabolic {φ : Module.Dual ℝ (B →₀ ℝ)} (hφ : φ ∈ cs.fundamentalChamber) :
    cs.dualStabilizer φ = cs.parabolic (cs.wallStabilizerSet φ) :=
  le_antisymm
    (fun _ hw ↦ cs.mem_parabolic_wallStabilizerSet_of_dualRepresentation_eq hφ hφ hw)
    (cs.parabolic_wallStabilizerSet_le_dualStabilizer φ)

/-- Parabolic stabilizer theorem on arbitrary Coxeter chambers: for any
`φ ∈ cs.fundamentalChamber` and `u : W`, the stabilizer of `cs.dualRepresentation u φ` is the
`u`-conjugate of `cs.parabolic (cs.wallStabilizerSet φ)`. -/
theorem dualStabilizer_dualRepresentation_eq_map_parabolic {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.fundamentalChamber) (u : W) :
    cs.dualStabilizer (cs.dualRepresentation u φ) =
      Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic (cs.wallStabilizerSet φ)) := by
  rw [cs.dualStabilizer_dualRepresentation, cs.dualStabilizer_eq_parabolic hφ]

/-- A point `φ ∈ cs.fundamentalChamber` also belongs to `cs.chamber w` if and only if `w` lies in
`cs.parabolic (cs.wallStabilizerSet φ)`. -/
theorem mem_chamber_iff_mem_parabolic_wallStabilizerSet {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.fundamentalChamber) {w : W} :
    φ ∈ cs.chamber w ↔ w ∈ cs.parabolic (cs.wallStabilizerSet φ) := by
  rw [cs.chamber_def]
  refine ⟨?_, fun hw ↦ ⟨φ, hφ, cs.parabolic_wallStabilizerSet_le_dualStabilizer φ hw⟩⟩
  rintro ⟨ψ, hψ, hw⟩
  obtain ⟨heq, hw_mem⟩ := cs.eq_and_mem_parabolic_of_dualRepresentation_eq hψ hφ hw
  exact heq.symm ▸ hw_mem

@[simp, grind =]
theorem wallStabilizerSet_zero : cs.wallStabilizerSet 0 = Set.univ :=
  Set.eq_univ_of_forall fun i ↦ by simp

/-- The wall-stabilizer index set of `φ` is `Set.univ` if and only if `φ = 0`. -/
@[simp, grind =]
theorem wallStabilizerSet_eq_univ_iff {φ : Module.Dual ℝ (B →₀ ℝ)} :
    cs.wallStabilizerSet φ = Set.univ ↔ φ = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun v ↦ ?_, fun h ↦ h ▸ cs.wallStabilizerSet_zero⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i a =>
    have hi : φ (Finsupp.single i 1) = 0 :=
      cs.mem_wallStabilizerSet.mp (h ▸ Set.mem_univ i)
    have hsmul : Finsupp.single i a = a • Finsupp.single i (1 : ℝ) := by simp
    rw [hsmul, map_smul, hi, smul_zero, LinearMap.zero_apply]

/-- The fundamental face of empty wall-stabilizer type is the open fundamental chamber. -/
@[simp]
theorem fundamentalFace_empty : cs.fundamentalFace ∅ = cs.openFundamentalChamber := by
  ext φ
  simp only [mem_fundamentalFace, mem_fundamentalChamber, mem_openFundamentalChamber,
    Set.eq_empty_iff_forall_notMem, mem_wallStabilizerSet]
  exact ⟨fun ⟨hle, hne⟩ i ↦ lt_of_le_of_ne (hle i) (Ne.symm (hne i)),
    fun hpos ↦ ⟨fun i ↦ (hpos i).le, fun i ↦ (hpos i).ne'⟩⟩

/-- The fundamental face of full wall-stabilizer type `Set.univ` is `{0}`. -/
@[simp]
theorem fundamentalFace_univ : cs.fundamentalFace Set.univ = {0} := by
  ext φ
  simp only [mem_fundamentalFace, wallStabilizerSet_eq_univ_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ by simp, h⟩⟩

/-- Distinct wall-stabilizer index sets determine disjoint fundamental faces. -/
theorem pairwise_disjoint_fundamentalFace : Pairwise (Disjoint on cs.fundamentalFace) := by
  intro I J hIJ
  rw [Function.onFun, Set.disjoint_left]
  rintro φ ⟨-, rfl⟩ ⟨-, hJ⟩
  exact hIJ hJ

/-- The fundamental faces `cs.fundamentalFace I` indexed by `I : Set B` cover the closed
fundamental chamber. -/
theorem iUnion_fundamentalFace :
    (⋃ I : Set B, cs.fundamentalFace I) = cs.fundamentalChamber := by
  ext φ
  simp

/-- Every fundamental face `cs.fundamentalFace I` is nonempty, witnessed by the functional sending
simple roots in `I` to `0` and simple roots outside `I` to `1`. -/
theorem fundamentalFace_nonempty (I : Set B) : (cs.fundamentalFace I).Nonempty := by
  classical
  refine ⟨Finsupp.linearCombination ℝ (fun i : B ↦ if i ∈ I then (0 : ℝ) else 1), ?_⟩
  rw [mem_fundamentalFace, mem_fundamentalChamber]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Finsupp.linearCombination_single, one_smul]
    split_ifs <;> norm_num
  · ext i
    simp [mem_wallStabilizerSet]

/-- Every open Coxeter chamber `cs.openChamber u` is nonempty. -/
theorem openChamber_nonempty (u : W) : (cs.openChamber u).Nonempty := by
  rw [cs.openChamber_def]
  exact cs.openFundamentalChamber_nonempty.image _

/-- An open chamber `cs.openChamber u` meets a closed chamber `cs.chamber v` if and only if
`u = v`. -/
theorem openChamber_inter_chamber_nonempty_iff {u v : W} :
    (cs.openChamber u ∩ cs.chamber v).Nonempty ↔ u = v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨χ, hχu, hχv⟩
    apply cs.rootInversions_injective
    ext β
    refine ⟨fun hβu ↦ ?_, fun hβv ↦ ?_⟩
    · by_contra hnotv
      have hpos := cs.rootInversions_subset_posGeometricRoots u hβu
      exact not_le_of_gt (cs.apply_lt_zero_of_mem_openChamber_of_mem_rootInversions hχu hβu)
        (cs.apply_nonneg_of_mem_chamber_of_notMem_rootInversions hχv hpos hnotv)
    · by_contra hnotu
      have hpos := cs.rootInversions_subset_posGeometricRoots v hβv
      exact not_lt_of_ge (cs.apply_le_zero_of_mem_chamber_of_mem_rootInversions hχv hβv)
        (cs.apply_pos_of_mem_openChamber_of_notMem_rootInversions hχu hpos hnotu)
  · rintro rfl
    obtain ⟨χ, hχ⟩ := cs.openChamber_nonempty u
    exact ⟨χ, hχ, cs.openChamber_subset_chamber u hχ⟩

/-- Two open Coxeter chambers `cs.openChamber u` and `cs.openChamber v` have nonempty intersection
if and only if `u = v`. -/
theorem openChamber_inter_nonempty_iff {u v : W} :
    (cs.openChamber u ∩ cs.openChamber v).Nonempty ↔ u = v := by
  refine ⟨fun h ↦ cs.openChamber_inter_chamber_nonempty_iff.mp
    (h.mono (Set.inter_subset_inter_right _ (cs.openChamber_subset_chamber v))), ?_⟩
  rintro rfl
  simpa using cs.openChamber_nonempty u

/-- Two open Coxeter chambers `cs.openChamber u` and `cs.openChamber v` are disjoint if and only
if `u ≠ v`. -/
theorem disjoint_openChamber_iff {u v : W} :
    Disjoint (cs.openChamber u) (cs.openChamber v) ↔ u ≠ v := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    cs.openChamber_inter_nonempty_iff]

/-- Open Coxeter chambers are uniquely indexed by `W`: `cs.openChamber u = cs.openChamber v` if
and only if `u = v`. -/
theorem openChamber_eq_iff {u v : W} : cs.openChamber u = cs.openChamber v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨χ, hχ⟩ := cs.openChamber_nonempty u
  exact cs.openChamber_inter_nonempty_iff.mp ⟨χ, hχ, h ▸ hχ⟩

/-- Closed Coxeter chambers are uniquely indexed by `W`: `cs.chamber u = cs.chamber v` if and only
if `u = v`. -/
theorem chamber_eq_iff {u v : W} : cs.chamber u = cs.chamber v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨χ, hχ⟩ := cs.openChamber_nonempty u
  exact cs.openChamber_inter_chamber_nonempty_iff.mp
    ⟨χ, hχ, h ▸ cs.openChamber_subset_chamber u hχ⟩

end FundamentalDomain

/-! ### Root-finiteness characterization and convexity of the Tits cone -/

section Convexity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma geometricReflection_involutive (i : B) :
    Function.Involutive (M.geometricReflection i) :=
  fun v ↦ LinearMap.congr_fun (M.geometricReflection_mul_self i) v

private lemma image_neg_posGeometricRoots_dualRepresentation_simple
    (φ : Module.Dual ℝ (B →₀ ℝ)) {i : B} (hneg : φ (Finsupp.single i 1) < 0) :
    {β ∈ cs.posGeometricRoots | cs.dualRepresentation (cs.simple i) φ β < 0} =
      M.geometricReflection i ''
        ({β ∈ cs.posGeometricRoots | φ β < 0} \ {Finsupp.single i 1}) := by
  have hinv := geometricReflection_involutive (M := M) i
  ext β
  simp only [Set.mem_sep_iff, dualRepresentation_apply, cs.inv_simple,
    cs.geometricRepresentation_simple, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hβpos, hφlt⟩ ↦ ?_, ?_⟩
  · have hβne : β ≠ Finsupp.single i 1 := by
      rintro rfl
      rw [M.geometricReflection_apply_single_self, map_neg] at hφlt
      linarith
    have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβpos, hβne⟩
    exact ⟨M.geometricReflection i β, ⟨⟨hmaps.1, hφlt⟩, hmaps.2⟩, hinv β⟩
  · rintro ⟨γ, ⟨⟨hγpos, hφγ⟩, hγne⟩, rfl⟩
    have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hγpos, hγne⟩
    exact ⟨hmaps.1, by rwa [hinv γ]⟩

/-- Root-finiteness characterization of the Tits cone (without any finiteness assumption on `W` or
`B`): a linear functional `φ : Module.Dual ℝ (B →₀ ℝ)` belongs to `cs.titsCone` if and only if
it takes strictly negative values on only finitely many positive geometric roots. -/
theorem mem_titsCone_iff_finite_neg_posGeometricRoots {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.titsCone ↔ {β ∈ cs.posGeometricRoots | φ β < 0}.Finite := by
  refine ⟨?_, fun hfin ↦ ?_⟩
  · rw [cs.mem_titsCone]
    rintro ⟨w, hφw⟩
    refine (cs.finite_rootInversions w).subset fun β ⟨hβpos, hφβ⟩ ↦ ?_
    by_contra hnot
    exact not_le_of_gt hφβ
      (cs.apply_nonneg_of_mem_chamber_of_notMem_rootInversions hφw hβpos hnot)
  · generalize hn : {β ∈ cs.posGeometricRoots | φ β < 0}.ncard = n
    induction n generalizing φ with
    | zero =>
      have hemp : {β ∈ cs.posGeometricRoots | φ β < 0} = ∅ :=
        (Set.ncard_eq_zero hfin).mp hn
      refine cs.fundamentalChamber_subset_titsCone (cs.mem_fundamentalChamber.mpr fun i ↦ ?_)
      by_contra! hlt
      have hmem : Finsupp.single i 1 ∈ {β ∈ cs.posGeometricRoots | φ β < 0} :=
        ⟨cs.single_mem_posGeometricRoots i, hlt⟩
      rw [hemp] at hmem
      exact hmem
    | succ n ih =>
      have hne : {β ∈ cs.posGeometricRoots | φ β < 0}.Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      have hnot_fund : φ ∉ cs.fundamentalChamber := fun hfund ↦ by
        obtain ⟨β, hβpos, hφβ⟩ := hne
        exact not_le_of_gt hφβ
          (cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hfund
            (cs.mem_posGeometricRoots.mp hβpos).2)
      rw [cs.mem_fundamentalChamber, not_forall] at hnot_fund
      obtain ⟨i, hi_not_le⟩ := hnot_fund
      have hi_lt : φ (Finsupp.single i 1) < 0 := lt_of_not_ge hi_not_le
      set ψ := cs.dualRepresentation (cs.simple i) φ
      have hset : {β ∈ cs.posGeometricRoots | ψ β < 0} =
          M.geometricReflection i ''
            ({β ∈ cs.posGeometricRoots | φ β < 0} \ {Finsupp.single i 1}) :=
        image_neg_posGeometricRoots_dualRepresentation_simple cs φ hi_lt
      have hfin_ψ : {β ∈ cs.posGeometricRoots | ψ β < 0}.Finite := by
        rw [hset]
        exact hfin.sdiff.image _
      have hi_mem : Finsupp.single i 1 ∈ {β ∈ cs.posGeometricRoots | φ β < 0} :=
        ⟨cs.single_mem_posGeometricRoots i, hi_lt⟩
      have hncard_ψ : {β ∈ cs.posGeometricRoots | ψ β < 0}.ncard = n := by
        rw [hset, Set.ncard_image_of_injective _
          (geometricReflection_involutive (M := M) i).injective,
          Set.ncard_sdiff_singleton_of_mem hi_mem, hn, Nat.add_sub_cancel]
      obtain ⟨u, hψu⟩ := cs.mem_titsCone.mp (ih hfin_ψ hncard_ψ)
      refine cs.mem_titsCone.mpr ⟨cs.simple i * u, ?_⟩
      rw [cs.chamber_mul]
      refine ⟨ψ, hψu, ?_⟩
      simp [ψ, ← mul_apply_eq_comp, ← map_mul]

/-- The Tits cone is invariant under `cs.dualRepresentation`. -/
theorem dualRepresentation_mem_titsCone {w : W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.titsCone) : cs.dualRepresentation w φ ∈ cs.titsCone := by
  obtain ⟨u, hu⟩ := cs.mem_titsCone.mp hφ
  exact cs.mem_titsCone.mpr ⟨w * u, cs.chamber_mul w u ▸ ⟨φ, hu, rfl⟩⟩

/-- Membership in `cs.titsCone` is preserved and reflected by the contragredient `W`-action. -/
@[grind =]
theorem dualRepresentation_mem_titsCone_iff {w : W} {φ : Module.Dual ℝ (B →₀ ℝ)} :
    cs.dualRepresentation w φ ∈ cs.titsCone ↔ φ ∈ cs.titsCone :=
  ⟨fun h ↦ by simpa [← mul_apply_eq_comp, ← map_mul] using
      cs.dualRepresentation_mem_titsCone (w := w⁻¹) h,
    cs.dualRepresentation_mem_titsCone⟩

/-- The zero functional belongs to the Tits cone. -/
@[simp]
theorem zero_mem_titsCone : (0 : Module.Dual ℝ (B →₀ ℝ)) ∈ cs.titsCone :=
  cs.fundamentalChamber_subset_titsCone (by simp)

/-- The Tits cone is closed under addition. -/
theorem add_mem_titsCone {φ ψ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.titsCone) (hψ : ψ ∈ cs.titsCone) : φ + ψ ∈ cs.titsCone := by
  rw [cs.mem_titsCone_iff_finite_neg_posGeometricRoots] at hφ hψ ⊢
  refine (hφ.union hψ).subset fun β ⟨hβpos, hsum⟩ ↦ ?_
  simp only [LinearMap.add_apply] at hsum
  by_cases hlt : φ β < 0
  · exact Or.inl ⟨hβpos, hlt⟩
  · exact Or.inr ⟨hβpos, by linarith⟩

/-- The Tits cone is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_titsCone {c : ℝ} (hc : 0 ≤ c) {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.titsCone) : c • φ ∈ cs.titsCone := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [cs.mem_titsCone_iff_finite_neg_posGeometricRoots] at hφ ⊢
    refine hφ.subset fun β ⟨hβpos, hsmul⟩ ↦ ⟨hβpos, ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul] at hsmul
    exact ((mul_neg_iff.mp hsmul).resolve_right fun h ↦ lt_asymm hc_pos h.1).2

/-- The Tits cone of `cs` bundled as a `ConvexCone` in `Module.Dual ℝ (B →₀ ℝ)`. -/
noncomputable def titsConvexCone (cs : CoxeterSystem M W) :
    ConvexCone ℝ (Module.Dual ℝ (B →₀ ℝ)) where
  carrier := cs.titsCone
  smul_mem' _ hc _ hφ := cs.smul_mem_titsCone hc.le hφ
  add_mem' _ hφ _ hψ := cs.add_mem_titsCone hφ hψ

@[simp, norm_cast]
theorem coe_titsConvexCone :
    (cs.titsConvexCone : Set (Module.Dual ℝ (B →₀ ℝ))) = cs.titsCone := (rfl)

@[simp, grind =]
theorem mem_titsConvexCone {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.titsConvexCone ↔ φ ∈ cs.titsCone := Iff.rfl

/-- `cs.titsConvexCone` is pointed (`0 ∈ cs.titsConvexCone`). -/
theorem pointed_titsConvexCone : cs.titsConvexCone.Pointed :=
  cs.zero_mem_titsCone

/-- The Tits cone of `cs` bundled as a `PointedCone` in `Module.Dual ℝ (B →₀ ℝ)`. -/
noncomputable def titsPointedCone (cs : CoxeterSystem M W) :
    PointedCone ℝ (Module.Dual ℝ (B →₀ ℝ)) :=
  cs.titsConvexCone.toPointedCone cs.pointed_titsConvexCone

theorem titsPointedCone_def :
    cs.titsPointedCone = cs.titsConvexCone.toPointedCone cs.pointed_titsConvexCone := (rfl)

@[simp, norm_cast]
theorem coe_titsPointedCone :
    (cs.titsPointedCone : Set (Module.Dual ℝ (B →₀ ℝ))) = cs.titsCone := (rfl)

@[simp, grind =]
theorem mem_titsPointedCone {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.titsPointedCone ↔ φ ∈ cs.titsCone := Iff.rfl

/-- The Tits cone `cs.titsCone` is a convex subset of `Module.Dual ℝ (B →₀ ℝ)`. -/
theorem convex_titsCone : Convex ℝ cs.titsCone :=
  cs.titsConvexCone.convex

end Convexity

/-! ### Finiteness characterization of the Tits cone -/

section Finiteness

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma finite_of_finite_setOf_isReflection
    (hT : {t : W | cs.IsReflection t}.Finite) : Finite W := by
  have hpow : {t : W | cs.IsReflection t}.powerset.Finite := hT.powerset
  have hrange : (Set.range cs.leftInversions).Finite := by
    refine hpow.subset ?_
    rintro _ ⟨w, rfl⟩ t ht
    exact cs.isReflection_of_mem_leftInversions ht
  have : Finite (Set.range cs.leftInversions) := hrange.to_subtype
  exact Finite.of_injective (Set.rangeFactorization cs.leftInversions) fun u v huv ↦
    cs.leftInversions_injective (congrArg Subtype.val huv)

private lemma posGeometricRoots_finite_of_neg_ones_mem_titsCone
    (hmem : -Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ)) ∈ cs.titsCone) :
    cs.posGeometricRoots.Finite := by
  let φ₀ : Module.Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))
  have hφ₀ : φ₀ ∈ cs.openFundamentalChamber :=
    cs.mem_openFundamentalChamber.mpr fun i ↦ by simp [φ₀]
  have hfin := cs.mem_titsCone_iff_finite_neg_posGeometricRoots.mp hmem
  refine hfin.subset fun β hβpos ↦ ⟨hβpos, ?_⟩
  simp only [LinearMap.neg_apply, Left.neg_neg_iff]
  exact cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ₀ (cs.mem_posGeometricRoots.mp hβpos).2

/-- Finiteness characterization of the Tits cone for an arbitrary Coxeter system `(W, B)` (with no
finiteness hypothesis on `B`): the following four statements are equivalent:
1. `Finite W`;
2. `{t : W | cs.IsReflection t}.Finite`;
3. `cs.posGeometricRoots.Finite`;
4. `cs.titsCone = Set.univ`. -/
theorem titsCone_eq_univ_tfae :
    List.TFAE [Finite W, {t : W | cs.IsReflection t}.Finite,
      cs.posGeometricRoots.Finite, cs.titsCone = Set.univ] := by
  tfae_have 1 → 2 := fun hW ↦ by
    have : Finite W := hW
    exact Set.toFinite {t : W | cs.IsReflection t}
  tfae_have 2 → 3 := fun hT ↦ by
    have : Finite {t : W // cs.IsReflection t} := hT.to_subtype
    have : Finite cs.posGeometricRoots := Finite.of_equiv _ cs.reflectionOfPosRoot.symm
    exact Set.toFinite cs.posGeometricRoots
  tfae_have 3 → 4 := fun hP ↦ Set.eq_univ_of_forall fun φ ↦
    cs.mem_titsCone_iff_finite_neg_posGeometricRoots.mpr (hP.subset fun _ h ↦ h.1)
  tfae_have 4 → 3 := fun huniv ↦
    posGeometricRoots_finite_of_neg_ones_mem_titsCone cs
      (huniv ▸ Set.mem_univ (-Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))))
  tfae_have 3 → 2 := fun hP ↦ by
    have : Finite cs.posGeometricRoots := hP.to_subtype
    have : Finite {t : W // cs.IsReflection t} := Finite.of_equiv _ cs.reflectionOfPosRoot
    exact Set.toFinite {t : W | cs.IsReflection t}
  tfae_have 2 → 1 := finite_of_finite_setOf_isReflection cs
  tfae_finish

/-- For an arbitrary Coxeter system `(W, B)`, the Tits cone equals the entire dual space
`Module.Dual ℝ (B →₀ ℝ)` if and only if `W` is finite. -/
theorem titsCone_eq_univ_iff_finite : cs.titsCone = Set.univ ↔ Finite W :=
  cs.titsCone_eq_univ_tfae.out 4 1

/-- When `W` is finite, `cs.titsCone` equals `Set.univ` (without assuming `Finite B`). -/
theorem titsCone_eq_univ [Finite W] : cs.titsCone = Set.univ :=
  cs.titsCone_eq_univ_iff_finite.mpr ‹Finite W›

/-- The set of positive geometric roots `cs.posGeometricRoots` is finite if and only if `W` is
finite. -/
theorem posGeometricRoots_finite_iff_finite : cs.posGeometricRoots.Finite ↔ Finite W :=
  cs.titsCone_eq_univ_tfae.out 3 1

/-- The set of reflections `{t : W | cs.IsReflection t}` is finite if and only if `W` is finite. -/
theorem setOf_isReflection_finite_iff_finite : {t : W | cs.IsReflection t}.Finite ↔ Finite W :=
  cs.titsCone_eq_univ_tfae.out 2 1

/-- The anti-dominant functional `-Finsupp.linearCombination ℝ (fun _ : B ↦ 1)` lies in
`cs.titsCone` if and only if `W` is finite. -/
theorem neg_linearCombination_one_mem_titsCone_iff_finite :
    -Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ)) ∈ cs.titsCone ↔ Finite W :=
  ⟨fun h ↦ cs.posGeometricRoots_finite_iff_finite.mp
    (posGeometricRoots_finite_of_neg_ones_mem_titsCone cs h),
   fun hW ↦ (cs.titsCone_eq_univ_iff_finite.mpr hW) ▸ Set.mem_univ _⟩

end Finiteness

end CoxeterSystem

/-! ### Non-vacuity witnesses: type `A₂` (`S₃`) and infinite dihedral `I₂(∞)` -/

namespace CoxeterMatrix

/-- The infinite dihedral Coxeter matrix on `Fin 2`, having `1` on the diagonal and `0` (standing
for `∞`) off the diagonal. -/
def infiniteDihedral : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by grind [Matrix.of_apply]
  diagonal := by simp
  off_diagonal := by simp

theorem infiniteDihedral_def :
    infiniteDihedral.M = Matrix.of (fun i j : Fin 2 ↦ if i = j then 1 else 0) := (rfl)

@[simp, grind =]
theorem infiniteDihedral_apply (i j : Fin 2) :
    infiniteDihedral i j = if i = j then 1 else 0 := (rfl)

/-- The off-diagonal Coxeter entry `CoxeterMatrix.infiniteDihedral 0 1` equals `0` (`∞`). -/
theorem infiniteDihedral_zero_one : infiniteDihedral 0 1 = 0 := by decide

/-- The infinite dihedral Coxeter group `CoxeterMatrix.infiniteDihedral.Group` is nontrivial. -/
instance instNontrivialInfiniteDihedralGroup : Nontrivial infiniteDihedral.Group := by
  let cs := infiniteDihedral.toCoxeterSystem
  refine ⟨cs.simple 0, 1, fun h ↦ ?_⟩
  have hlen := congrArg cs.length h
  rw [cs.length_simple, cs.length_one] at hlen
  exact one_ne_zero hlen

/-- The infinite dihedral Coxeter group `CoxeterMatrix.infiniteDihedral.Group` is infinite. -/
theorem not_finite_infiniteDihedral_group : ¬ Finite infiniteDihedral.Group := by
  intro hfin
  cases nonempty_fintype infiniteDihedral.Group
  let cs := infiniteDihedral.toCoxeterSystem
  have hpos : 0 < orderOf (cs.simple 0 * cs.simple 1) := orderOf_pos (cs.simple 0 * cs.simple 1)
  rw [cs.orderOf_simple_mul_simple 0 1, infiniteDihedral_zero_one] at hpos
  exact Nat.lt_irrefl 0 hpos

end CoxeterMatrix

namespace CoxeterSystem

/-- Positive non-vacuity witness on `TauCeti.permCoxeterSystem 3`: the symmetric group
`Equiv.Perm (Fin 3)` is a nontrivial finite Coxeter group whose Tits cone covers the entire dual
space `Module.Dual ℝ (Fin 2 →₀ ℝ)`, and which possesses a boundary functional in
`cs.fundamentalFace {0}` stabilized by the rank-one parabolic subgroup `cs.parabolic {0}`. -/
theorem titsCone_eq_univ_permCoxeterSystem_three :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.titsCone = Set.univ ∧
      ∃ φ ∈ cs.fundamentalFace ({0} : Set (Fin 2)),
        cs.dualStabilizer φ = cs.parabolic {0} ∧
        cs.simple 0 ∈ cs.dualStabilizer φ ∧
        cs.simple 1 ∉ cs.dualStabilizer φ := by
  let cs := TauCeti.permCoxeterSystem 3
  refine ⟨inferInstance, cs.titsCone_eq_univ, ?_⟩
  obtain ⟨φ, hφ⟩ := cs.fundamentalFace_nonempty ({0} : Set (Fin 2))
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · rw [cs.dualStabilizer_eq_parabolic hφ.1, hφ.2]
  · rw [cs.simple_mem_dualStabilizer_iff, hφ.2]
    exact Set.mem_singleton 0
  · rw [cs.simple_mem_dualStabilizer_iff, hφ.2, Set.mem_singleton_iff]
    decide

/-- Negative non-vacuity witness: the infinite dihedral Coxeter matrix
`M_inf = CoxeterMatrix.infiniteDihedral` on `Fin 2` satisfies `M_inf 0 1 = 0`, has a nontrivial
Coxeter group `M_inf.Group`, and has a proper Tits cone missing
`-Finsupp.linearCombination ℝ (fun _ : Fin 2 ↦ (1 : ℝ))`. -/
theorem exists_infiniteDihedral_notMem_titsCone :
    ∃ M_inf : CoxeterMatrix (Fin 2),
      M_inf 0 1 = 0 ∧
      Nontrivial M_inf.Group ∧
      -Finsupp.linearCombination ℝ (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ M_inf.toCoxeterSystem.titsCone ∧
      M_inf.toCoxeterSystem.titsCone ≠ Set.univ := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  refine ⟨CoxeterMatrix.infiniteDihedral, CoxeterMatrix.infiniteDihedral_zero_one, inferInstance,
    ?_, ?_⟩
  · rw [cs.neg_linearCombination_one_mem_titsCone_iff_finite]
    exact CoxeterMatrix.not_finite_infiniteDihedral_group
  · rw [ne_eq, cs.titsCone_eq_univ_iff_finite]
    exact CoxeterMatrix.not_finite_infiniteDihedral_group

end CoxeterSystem

end
