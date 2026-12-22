module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.SupClosed
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kamke's Type K Condition, Irreducible Metzler Cuts, and ODE Comparison

Finite-dimensional differential-inequality comparison and order-interval trapping for cooperative
autonomous ODEs under standard Lean axioms: cross-cut and quiver characterizations of canonical
irreducible Metzler matrices (`Matrix.IsIrreducibleMetzler` from
`PaperLib.LinearAlgebra.Matrix.MetzlerPerron`), Kamke's Type K condition and Metzler Jacobian
characterization (`ODE`), exponential barrier comparison and `[a, b]` trapping (`ODE`), and planar
nonlinear / three-dimensional non-Metzler Hurwitz witnesses (`ODE`).

## Main declarations

- `Matrix.isIrreducibleMetzler_iff_forall_exists_pos`,
  `Matrix.IsIrreducibleMetzler.exists_pos_of_nonempty_ne_univ`,
  `Matrix.IsIrreducibleMetzler.mono_offDiag`, `Matrix.isIrreducibleMetzler_fin_two_iff`,
  `Matrix.IsIrreducible.isIrreducibleMetzler`,
  `Matrix.IsIrreducible.isIrreducibleMetzler_of_le_offDiag`,
  `Matrix.isIrreducibleMetzler_iff_offDiag_isIrreducible`,
  `Matrix.isIrreducibleMetzler_iff_exists_add_smul_one_isIrreducible`.
- `ODE.IsTypeKOn`, `ODE.isTypeKOn_def`, `ODE.isTypeKOn_iff`, `ODE.IsTypeKOn.mono`,
  `ODE.IsTypeKOn.add`, `ODE.IsTypeKOn.const_smul`, `ODE.isTypeKOn_coordwise`,
  `ODE.isMetzler_fin_two_iff_offDiag_rowSum_nonneg`, `ODE.exists_segment_coord_sub_eq`,
  `ODE.isTypeKOn_of_forall_isMetzler`, `ODE.isTypeKOn_of_forall_hasFDerivAt_isMetzler`,
  `ODE.isMetzler_of_isTypeKOn_of_isOpen`.
- `ODE.le_of_isTypeKOn_lipschitzOnWith`, `ODE.le_of_forall_isMetzler_bdd_deriv_le`,
  `ODE.exists_bound_jacobian_on_segments`, `ODE.le_of_forall_isMetzler_deriv_le`,
  `ODE.monotone_sol_of_forall_isMetzler`, `ODE.monotone_sol_Ici_of_forall_isMetzler`,
  `ODE.mem_Icc_of_forall_isMetzler`.
- `ODE.exists_nonlinear_isTypeKOn_trapping_fin_two`,
  `ODE.exists_offDiag_rowSum_nonneg_not_isTypeKOn_fin_three`.

## Source correspondence

- Erich Kamke, *Acta Mathematica* 58 (1932), 57–85; Hal L. Smith, *Monotone Dynamical Systems*,
  Mathematical Surveys and Monographs, vol. 41, AMS, 1995, Chapter 3, Sections 3.1–3.2.

## References

* Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, *Modelling polarity-driven laminar
  patterns in bilayer tissues with mixed signalling mechanisms*, arXiv:2209.06753 (2022) (source
  licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2209.06753):
  https://github.com/joshwillmoore1/Mixed_Signal_mechanisms.
-/

public section

open Filter Set
open scoped Matrix NNReal Topology

/-! ### 1. Cut and quiver characterizations of `Matrix.IsIrreducibleMetzler` -/

namespace Matrix

section IrreducibleMetzlerCut

private lemma exists_cross_edge_of_path {ι R : Type*} [Ring R] [LinearOrder R] {B : Matrix ι ι R}
    {S : Set ι} {u v : ι} (p : @Quiver.Path ι (toQuiver B) u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ i ∉ S, ∃ j ∈ S, 0 < B i j := by
  let _ : Quiver ι := toQuiver B
  induction p with
  | nil => exact False.elim (hu hv)
  | @cons b c _ e ih =>
    by_cases hb : b ∈ S
    · exact ih hb
    · exact ⟨b, hb, c, hv, e.down⟩

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- Cross-cut characterization of `Matrix.IsIrreducibleMetzler`: a square matrix `M` over a
strictly linearly ordered commutative ring is irreducible Metzler if and only if it is Metzler and
every nonempty proper subset `S` of indices receives a strictly positive coupling entry `0 < M i j`
from `S` into `Sᶜ`. -/
theorem isIrreducibleMetzler_iff_forall_exists_pos {M : Matrix ι ι R} :
    M.IsIrreducibleMetzler ↔
      M.IsMetzler ∧ ∀ S : Set ι, S.Nonempty → S ≠ Set.univ → ∃ i ∉ S, ∃ j ∈ S, 0 < M i j := by
  constructor
  · intro hM
    refine ⟨hM.isMetzler, fun S ⟨j₀, hj₀⟩ hSu ↦ ?_⟩
    obtain ⟨α, hPrim⟩ := (isIrreducibleMetzler_iff_exists_isPrimitive_add_smul_one M).mp hM
    have hIrr : (M + α • (1 : Matrix ι ι R)).IsIrreducible := hPrim.isIrreducible
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := not_forall.mp fun hall ↦ hSu (eq_univ_of_forall hall)
    obtain ⟨p, _⟩ := hIrr.connected i₀ j₀
    obtain ⟨i, hi, j, hj, hpos⟩ := exists_cross_edge_of_path p hi₀ hj₀
    exact ⟨i, hi, j, hj, by simpa [show i ≠ j from fun h ↦ hi (h ▸ hj)] using hpos⟩
  · rintro ⟨hMetz, hcut⟩
    rw [isIrreducibleMetzler_iff_exists_isPrimitive_add_smul_one]
    let α : R := 1 + ∑ l : ι, max (-M l l) 0
    refine ⟨α, ?_⟩
    let A : Matrix ι ι R := M + α • (1 : Matrix ι ι R)
    have hdiag : ∀ i, 0 < A i i := by
      intro i
      have hterm : -M i i ≤ ∑ l : ι, max (-M l l) 0 :=
        (le_max_left _ _).trans <|
          Finset.single_le_sum (fun l _ ↦ le_max_right (-M l l) 0) (Finset.mem_univ i)
      simp only [A, α, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith [zero_lt_one (α := R)]
    have hAnn : A.IsEntrywiseNonneg := by
      intro i j
      by_cases hij : i = j
      · subst hij; exact (hdiag i).le
      · simpa [A, hij] using hMetz.offDiag hij
    rcases isEmpty_or_nonempty ι with hempty | hne
    · exact ⟨hAnn, 1, Nat.one_pos, fun i _ ↦ IsEmpty.elim hempty i⟩
    · obtain ⟨i₀⟩ := hne
      refine isPrimitive_of_isIrreducible_of_pos_diag ⟨hAnn, ?_⟩ ⟨i₀, hdiag i₀⟩
      let _ : Quiver ι := toQuiver A
      have hreach : ∀ u v : ι, Nonempty (@Quiver.Path ι (toQuiver A) u v) := fun u v ↦ by
        let S : Set ι := {w : ι | Nonempty (@Quiver.Path ι (toQuiver A) w v)}
        have hSu : S = Set.univ := by
          by_contra hne
          obtain ⟨i, hi, j, ⟨p⟩, hpos⟩ := hcut S ⟨v, ⟨@Quiver.Path.nil ι (toQuiver A) v⟩⟩ hne
          have hij : i ≠ j := fun h ↦ hi (h ▸ ⟨p⟩)
          let e : @Quiver.Hom ι (toQuiver A) i j := PLift.up (by simpa [A, hij] using hpos)
          exact hi ⟨(@Quiver.Hom.toPath ι (toQuiver A) i j e).comp p⟩
        have huS : u ∈ S := hSu ▸ trivial
        exact huS
      intro u v
      by_cases huv : u = v
      · subst huv
        exact ⟨@Quiver.Hom.toPath ι (toQuiver A) u u (PLift.up (hdiag u)), by simp⟩
      · obtain ⟨p⟩ := hreach u v
        exact ⟨p, Nat.pos_of_ne_zero fun h0 ↦
          huv (@Quiver.Path.eq_of_length_zero ι (toQuiver A) u v p h0)⟩

/-- Extract a strictly positive cross-cut coupling `0 < M i j` (`i ∉ S`, `j ∈ S`). -/
theorem IsIrreducibleMetzler.exists_pos_of_nonempty_ne_univ {M : Matrix ι ι R}
    (hM : M.IsIrreducibleMetzler) {S : Set ι} (hS : S.Nonempty) (hSu : S ≠ Set.univ) :
    ∃ i ∉ S, ∃ j ∈ S, 0 < M i j :=
  (isIrreducibleMetzler_iff_forall_exists_pos.mp hM).2 S hS hSu

/-- Off-diagonal entrywise domination preserves `Matrix.IsIrreducibleMetzler`. -/
theorem IsIrreducibleMetzler.mono_offDiag {A M : Matrix ι ι R} (hA : A.IsIrreducibleMetzler)
    (hle : ∀ i j, i ≠ j → A i j ≤ M i j) : M.IsIrreducibleMetzler := by
  rw [isIrreducibleMetzler_iff_forall_exists_pos] at hA ⊢
  refine ⟨fun i j hij ↦ (hA.1.offDiag hij).trans (hle i j hij), fun S hS hSu ↦ ?_⟩
  obtain ⟨i, hi, j, hj, hpos⟩ := hA.2 S hS hSu
  exact ⟨i, hi, j, hj, hpos.trans_le (hle i j fun h ↦ hi (h ▸ hj))⟩

/-- On `Fin 2`, `M.IsIrreducibleMetzler` holds iff `0 < M 0 1` and `0 < M 1 0`. -/
theorem isIrreducibleMetzler_fin_two_iff {M : Matrix (Fin 2) (Fin 2) R} :
    M.IsIrreducibleMetzler ↔ 0 < M 0 1 ∧ 0 < M 1 0 := by
  rw [isIrreducibleMetzler_iff_forall_exists_pos]
  constructor
  · intro hM
    obtain ⟨i, hi, j, rfl, hij⟩ := hM.2 {1} ⟨1, rfl⟩
      (fun h ↦ by have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ trivial; simp at this)
    fin_cases i
    · obtain ⟨k, hk, l, rfl, hkl⟩ := hM.2 {0} ⟨0, rfl⟩
        (fun h ↦ by have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ trivial; simp at this)
      fin_cases k
      · exact False.elim (hk rfl)
      · exact ⟨hij, hkl⟩
    · exact False.elim (hi rfl)
  · rintro ⟨h01, h10⟩
    refine ⟨fun i j hij ↦ ?_, fun S ⟨j₀, hj₀⟩ hSu ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hij rfl) | exact h01.le | exact h10.le
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, i₀ ∉ S :=
        not_forall.mp fun hall ↦ hSu (eq_univ_of_forall hall)
      refine ⟨i₀, hi₀, j₀, hj₀, ?_⟩
      fin_cases i₀ <;> fin_cases j₀ <;>
        first | exact False.elim (hi₀ hj₀) | exact h01 | exact h10

/-- Every irreducible nonnegative matrix (`Matrix.IsIrreducible`) is irreducible Metzler. -/
theorem IsIrreducible.isIrreducibleMetzler {A : Matrix ι ι R} (hA : A.IsIrreducible) :
    A.IsIrreducibleMetzler := by
  rw [isIrreducibleMetzler_iff_forall_exists_pos]
  refine ⟨fun i j _ ↦ hA.nonneg i j, fun S ⟨j₀, hj₀⟩ hSu ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := not_forall.mp fun hall ↦ hSu (eq_univ_of_forall hall)
  obtain ⟨p, _⟩ := hA.connected i₀ j₀
  exact exists_cross_edge_of_path p hi₀ hj₀

/-- Off-diagonal domination of an irreducible nonnegative matrix gives `IsIrreducibleMetzler`. -/
theorem IsIrreducible.isIrreducibleMetzler_of_le_offDiag {A M : Matrix ι ι R}
    (hA : A.IsIrreducible) (hle : ∀ i j, i ≠ j → A i j ≤ M i j) :
    M.IsIrreducibleMetzler :=
  hA.isIrreducibleMetzler.mono_offDiag hle

/-- Over a strictly linearly ordered commutative ring with `[Nontrivial ι]`,
`M.IsIrreducibleMetzler` is equivalent to `Matrix.IsIrreducible` of the zero-diagonal off-diagonal
part of `M`. -/
theorem isIrreducibleMetzler_iff_offDiag_isIrreducible [Nontrivial ι] {M : Matrix ι ι R} :
    M.IsIrreducibleMetzler ↔ (Matrix.of fun i j ↦ if i = j then 0 else M i j).IsIrreducible := by
  rw [isIrreducibleMetzler_iff_forall_exists_pos]
  set B : Matrix ι ι R := Matrix.of fun i j ↦ if i = j then 0 else M i j
  constructor
  · intro hM
    refine ⟨fun i j ↦ ?_, ?_⟩
    · dsimp [B]; split_ifs with hij
      · exact le_rfl
      · exact hM.1.offDiag hij
    · let _ : Quiver ι := toQuiver B
      have hreach : ∀ u v : ι, Nonempty (@Quiver.Path ι (toQuiver B) u v) := fun u v ↦ by
        let S : Set ι := {w : ι | Nonempty (@Quiver.Path ι (toQuiver B) w v)}
        have hSu : S = Set.univ := by
          by_contra hne
          obtain ⟨i, hi, j, ⟨p⟩, hpos⟩ := hM.2 S ⟨v, ⟨@Quiver.Path.nil ι (toQuiver B) v⟩⟩ hne
          have hij : i ≠ j := fun h ↦ hi (h ▸ ⟨p⟩)
          let e : @Quiver.Hom ι (toQuiver B) i j := PLift.up (by simpa [B, hij] using hpos)
          exact hi ⟨(@Quiver.Hom.toPath ι (toQuiver B) i j e).comp p⟩
        have huS : u ∈ S := hSu ▸ trivial
        exact huS
      intro u v
      by_cases huv : u = v
      · subst huv
        obtain ⟨w, hwu⟩ := exists_ne u
        obtain ⟨p₁⟩ := hreach u w; obtain ⟨p₂⟩ := hreach w u
        have hp₁ : 0 < p₁.length := Nat.pos_of_ne_zero fun h0 ↦
          hwu.symm (@Quiver.Path.eq_of_length_zero ι (toQuiver B) u w p₁ h0)
        exact ⟨p₁.comp p₂, by rw [Quiver.Path.length_comp]; omega⟩
      · obtain ⟨p⟩ := hreach u v
        exact ⟨p, Nat.pos_of_ne_zero fun h0 ↦
          huv (@Quiver.Path.eq_of_length_zero ι (toQuiver B) u v p h0)⟩
  · intro hB
    refine ⟨fun i j hij ↦ by simpa [B, hij] using hB.nonneg i j, fun S ⟨j₀, hj₀⟩ hSu ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := not_forall.mp fun hall ↦ hSu (eq_univ_of_forall hall)
    obtain ⟨p, _⟩ := hB.connected i₀ j₀
    obtain ⟨i, hi, j, hj, hBij⟩ := exists_cross_edge_of_path p hi₀ hj₀
    exact ⟨i, hi, j, hj, by simpa [B, show i ≠ j from fun h ↦ hi (h ▸ hj)] using hBij⟩

/-- On any finite index type over a strictly linearly ordered commutative ring,
`M.IsIrreducibleMetzler` holds iff some nonnegative scalar shift `M + c • 1` (`0 ≤ c`) satisfies
`Matrix.IsIrreducible`. -/
theorem isIrreducibleMetzler_iff_exists_add_smul_one_isIrreducible {M : Matrix ι ι R} :
    M.IsIrreducibleMetzler ↔ ∃ c : R, 0 ≤ c ∧ (M + c • (1 : Matrix ι ι R)).IsIrreducible := by
  constructor
  · intro hM
    by_cases hnt : Nontrivial ι
    · obtain ⟨c, hc, hnn⟩ := (isMetzler_iff_exists_add_smul_one_nonneg M).mp hM.isMetzler
      have hB := isIrreducibleMetzler_iff_offDiag_isIrreducible.mp hM
      refine ⟨c, hc, hnn, ?_⟩
      let B : Matrix ι ι R := Matrix.of fun i j ↦ if i = j then 0 else M i j
      let A : Matrix ι ι R := M + c • (1 : Matrix ι ι R)
      have hlift : ∀ {u v : ι} (p : @Quiver.Path ι (toQuiver B) u v),
          ∃ q : @Quiver.Path ι (toQuiver A) u v,
            @Quiver.Path.length ι (toQuiver A) u v q > 0 ↔
              @Quiver.Path.length ι (toQuiver B) u v p > 0 := by
        intro u v p
        induction p with
        | nil => exact ⟨@Quiver.Path.nil ι (toQuiver A) u, Iff.rfl⟩
        | @cons b d q e ih =>
          obtain ⟨q', _⟩ := ih
          have hbd : b ≠ d := fun h ↦ by
            subst h; have h0 : (0 : R) < B b b := e.down; simp [B] at h0
          exact ⟨@Quiver.Path.cons ι (toQuiver A) u b d q'
            (PLift.up (by simpa [A, B, hbd] using e.down)), by simp⟩
      intro u v
      obtain ⟨p, hp⟩ := hB.connected u v; obtain ⟨q, hq⟩ := hlift p; exact ⟨q, hq.mpr hp⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      by_cases hempty : IsEmpty ι
      · exact ⟨0, le_rfl, fun i ↦ hempty.elim i, fun i ↦ hempty.elim i⟩
      · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
        have h1 : (1 : R) ≤ M i₀ i₀ + max 0 (1 - M i₀ i₀) := by
          simpa [add_sub_cancel] using add_le_add_right (le_max_right 0 (1 - M i₀ i₀)) (M i₀ i₀)
        refine ⟨max 0 (1 - M i₀ i₀), le_max_left _ _, fun i j ↦ ?_, fun i j ↦ ?_⟩
        · rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]; simpa using zero_le_one.trans h1
        · rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
          let A : Matrix ι ι R := M + max 0 (1 - M i₀ i₀) • (1 : Matrix ι ι R)
          exact ⟨@Quiver.Hom.toPath ι (toQuiver A) i₀ i₀
            (PLift.up (by simpa [A] using zero_lt_one.trans_le h1)), by simp⟩
  · rintro ⟨c, _, hIrr⟩
    rw [isIrreducibleMetzler_iff_forall_exists_pos]
    refine ⟨(isMetzler_add_smul_one_iff M c).mp (IsEntrywiseNonneg.isMetzler hIrr.nonneg),
      fun S ⟨j₀, hj₀⟩ hSu ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := not_forall.mp fun hall ↦ hSu (eq_univ_of_forall hall)
    obtain ⟨p, _⟩ := hIrr.connected i₀ j₀
    obtain ⟨i, hi, j, hj, hpos⟩ := exists_cross_edge_of_path p hi₀ hj₀
    exact ⟨i, hi, j, hj, by simpa [show i ≠ j from fun h ↦ hi (h ▸ hj)] using hpos⟩

end IrreducibleMetzlerCut

end Matrix

/-! ### 2. Kamke's Type K condition and Metzler Jacobian characterization -/

namespace ODE

section TypeKBasic

/-- **Kamke's Type K condition** (quasimonotonicity) on `Z ⊆ (ι → R)`: `a, b ∈ Z`, `a ≤ b`, and
`a i = b i` imply `g a i ≤ g b i`. -/
def IsTypeKOn {ι R : Type*} [Preorder R] (g : (ι → R) → (ι → R)) (Z : Set (ι → R)) : Prop :=
  ∀ ⦃a⦄, a ∈ Z → ∀ ⦃b⦄, b ∈ Z → a ≤ b → ∀ i : ι, a i = b i → g a i ≤ g b i

theorem isTypeKOn_def {ι R : Type*} [Preorder R] (g : (ι → R) → (ι → R)) (Z : Set (ι → R)) :
    IsTypeKOn g Z ↔
      ∀ ⦃a⦄, a ∈ Z → ∀ ⦃b⦄, b ∈ Z → a ≤ b → ∀ i : ι, a i = b i → g a i ≤ g b i :=
  Iff.rfl

@[simp, grind =]
theorem isTypeKOn_iff {ι R : Type*} [Preorder R] {g : (ι → R) → (ι → R)} {Z : Set (ι → R)} :
    IsTypeKOn g Z ↔
      ∀ ⦃a⦄, a ∈ Z → ∀ ⦃b⦄, b ∈ Z → a ≤ b → ∀ i : ι, a i = b i → g a i ≤ g b i :=
  Iff.rfl

/-- `ODE.IsTypeKOn` is preserved by restricting to a subset. -/
theorem IsTypeKOn.mono {ι R : Type*} [Preorder R] {g : (ι → R) → (ι → R)} {Z₁ Z₂ : Set (ι → R)}
    (hg : IsTypeKOn g Z₂) (hsub : Z₁ ⊆ Z₂) : IsTypeKOn g Z₁ :=
  fun _ ha _ hb hab i hai ↦ hg (hsub ha) (hsub hb) hab i hai

/-- Sum of two Type K vector fields on `Z` is Type K on `Z`. -/
theorem IsTypeKOn.add {ι R : Type*} [Add R] [Preorder R] [AddLeftMono R] [AddRightMono R]
    {g₁ g₂ : (ι → R) → (ι → R)} {Z : Set (ι → R)}
    (hg₁ : IsTypeKOn g₁ Z) (hg₂ : IsTypeKOn g₂ Z) : IsTypeKOn (g₁ + g₂) Z :=
  fun _ ha _ hb hab i hai ↦ add_le_add (hg₁ ha hb hab i hai) (hg₂ ha hb hab i hai)

/-- Nonnegative scalar multiple of a Type K vector field on `Z` is Type K on `Z`. -/
theorem IsTypeKOn.const_smul {ι S R : Type*} [Zero S] [Preorder S] [Zero R] [Preorder R]
    [SMulWithZero S R] [PosSMulMono S R] {c : S} (hc : 0 ≤ c) {g : (ι → R) → (ι → R)}
    {Z : Set (ι → R)} (hg : IsTypeKOn g Z) : IsTypeKOn (c • g) Z :=
  fun _ ha _ hb hab i hai ↦ smul_le_smul_of_nonneg_left (hg ha hb hab i hai) hc

/-- Any purely diagonal coordinatewise map `x ↦ fun i ↦ d i (x i)` satisfies `ODE.IsTypeKOn`. -/
theorem isTypeKOn_coordwise {ι R : Type*} [Preorder R] (d : ι → R → R) (Z : Set (ι → R)) :
    IsTypeKOn (fun x i ↦ d i (x i)) Z :=
  fun _ _ _ _ _ _ hai ↦ by simp [hai]

/-- On `Fin 2`, `M.IsMetzler` holds iff each off-diagonal row sum is nonnegative. -/
theorem isMetzler_fin_two_iff_offDiag_rowSum_nonneg {R : Type*} [AddCommMonoid R] [LE R]
    {M : Matrix (Fin 2) (Fin 2) R} :
    M.IsMetzler ↔ ∀ i : Fin 2, 0 ≤ ∑ j ∈ Finset.univ.erase i, M i j := by
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.forall_fin_two, h0, h1, Finset.sum_singleton, Finset.sum_singleton]
  refine ⟨fun hM ↦ ⟨hM.offDiag (by decide), hM.offDiag (by decide)⟩, fun ⟨h01, h10⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact h01 | exact h10

end TypeKBasic

section TypeKJacobian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinatewise mean-value identity along a segment inside a convex domain `Z ⊆ (ι → ℝ)`. -/
theorem exists_segment_coord_sub_eq {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    {x y : ι → ℝ} (hx : x ∈ Z) (hy : y ∈ Z) (i : ι) :
    ∃ z ∈ segment ℝ x y, g y i - g x i = ∑ j : ι, J z i j * (y j - x j) := by
  let proj_i : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  obtain ⟨z, hz_seg, h_eq⟩ := domain_mvt
    (fun z hz ↦ proj_i.hasFDerivAt.comp_hasFDerivWithinAt z (hg z hz)) hZ hx hy
  exact ⟨z, hz_seg, by simpa [proj_i, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h_eq⟩

/-- **Metzler Jacobian implies Kamke's Type K condition on convex domains**. -/
theorem isTypeKOn_of_forall_isMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) :
    IsTypeKOn g Z := by
  intro a ha b hb hab i hai
  obtain ⟨z, hz_seg, h_eq⟩ := exists_segment_coord_sub_eq hZ hg ha hb i
  have hnonneg : 0 ≤ ∑ j : ι, J z i j * (b j - a j) := Finset.sum_nonneg fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp [hai]
    · exact mul_nonneg ((hJ z (hZ.segment_subset ha hb hz_seg)).offDiag (Ne.symm hji))
        (sub_nonneg.mpr (hab j))
  linarith

/-- Specialization of `ODE.isTypeKOn_of_forall_isMetzler` to ambient `HasFDerivAt` hypotheses. -/
theorem isTypeKOn_of_forall_hasFDerivAt_isMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) :
    IsTypeKOn g Z :=
  isTypeKOn_of_forall_isMetzler hZ (fun z hz ↦ (hg z hz).hasFDerivWithinAt) hJ

/-- **Converse Metzler characterization on open domains**: if `Z ⊆ (ι → ℝ)` is open,
`IsTypeKOn g Z`, and `g` has Fréchet derivative `M` at `z ∈ Z`, then `M.IsMetzler`. -/
theorem isMetzler_of_isTypeKOn_of_isOpen {Z : Set (ι → ℝ)} (hZ : IsOpen Z)
    {g : (ι → ℝ) → (ι → ℝ)} (hgK : IsTypeKOn g Z) {z : ι → ℝ} (hz : z ∈ Z)
    {M : Matrix ι ι ℝ}
    (hg' : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) z) :
    M.IsMetzler := by
  intro i j hij
  let e_j : ι → ℝ := Pi.single j 1
  have hline : HasDerivAt (fun h : ℝ ↦ z + h • e_j) e_j 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_j).const_add z
  have hg'0 : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' M))
      (z + (0 : ℝ) • e_j) := by simpa using hg'
  have hg_comp := hg'0.comp_hasDerivAt 0 hline
  have hcoord : HasDerivAt (fun h : ℝ ↦ (g ∘ fun s ↦ z + s • e_j) h i) (M i j) 0 := by
    simpa [e_j, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hasDerivAt_pi.mp hg_comp i
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h⁻¹ • (g (z + h • e_j) i - g z i) := by
    have hcont : Continuous (fun h : ℝ ↦ z + h • e_j) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), z + h • e_j ∈ Z :=
      hcont.tendsto 0 |>.eventually (by simpa using hZ.mem_nhds hz)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with h hh_pos hz_mem
    have hle : z ≤ z + h • e_j := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [e_j, hh_pos.le]
      · simp [e_j, hkj]
    exact smul_nonneg (inv_nonneg.mpr hh_pos.le)
      (sub_nonneg.mpr (hgK hz hz_mem hle i (by simp [e_j, hij])))
  exact ge_of_tendsto
    (by simpa [Function.comp_def, zero_add] using hcoord.tendsto_slope_zero_right) hev

end TypeKJacobian

/-! ### 3. Kamke differential-inequality comparison and order-interval trapping -/

section KamkeComparison

private lemma le_of_barrier_step_Ioc {ι : Type*} [Finite ι] {T L : ℝ} (hL : 0 ≤ L)
    {x y x' y' : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioc 0 T, HasDerivWithinAt x (x' t) (Iic t) t)
    (hy_deriv : ∀ t ∈ Ioc 0 T, HasDerivWithinAt y (y' t) (Iic t) t)
    (hstep : ∀ t ∈ Ioc 0 T, ∀ δ > 0, (∀ j, -δ ≤ y t j - x t j) →
      ∀ i, y t i - x t i = -δ → -L * δ ≤ y' t i - x' t i)
    (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  intro t₀ ht₀ i₀
  rcases eq_or_lt_of_le (ht₀.1.trans ht₀.2) with _ | _
  · have ht0 : t₀ = 0 := by linarith [ht₀.1, ht₀.2]
    subst ht0; exact h0 i₀
  by_contra! hlt
  let C : ℝ := L + 1
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := (x t₀ i₀ - y t₀ i₀) / (2 * Real.exp (C * t₀))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  let δ : ℝ → ℝ := fun t ↦ ε * Real.exp (C * t)
  let w : ℝ → (ι → ℝ) := fun t j ↦ y t j - x t j + δ t
  have hδ_cont : Continuous δ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hw_cont : ∀ j : ι, ContinuousOn (fun t ↦ w t j) (Icc 0 T) := fun j ↦
    (((continuous_apply j).comp_continuousOn hy_cont).sub
      ((continuous_apply j).comp_continuousOn hx_cont)).add hδ_cont.continuousOn
  let B : Set ℝ := ⋃ j : ι, Icc 0 T ∩ (fun t ↦ w t j) ⁻¹' Iic 0
  have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun j ↦
    (hw_cont j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀_mem : t₀ ∈ B := by
    refine mem_iUnion.mpr ⟨i₀, ht₀, ?_⟩
    have hδ_t₀ : δ t₀ = (x t₀ i₀ - y t₀ i₀) / 2 := by dsimp [δ, ε]; field_simp
    change y t₀ i₀ - x t₀ i₀ + δ t₀ ≤ 0; linarith
  have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ by
    rcases mem_iUnion.mp hs with ⟨_, hsIcc, _⟩; exact hsIcc.1⟩
  let t_star : ℝ := sInf B
  rcases mem_iUnion.mp (hB_closed.csInf_mem ⟨t₀, ht₀_mem⟩ hB_bdd) with
    ⟨i, ht_star_Icc, hwi_nonpos⟩
  have hw0_pos : ∀ j : ι, 0 < w 0 j := fun j ↦ by
    have h0j : 0 ≤ y 0 j - x 0 j := sub_nonneg.mpr (h0 j)
    have hδ0 : δ 0 = ε := by simp [δ]
    change 0 < y 0 j - x 0 j + δ 0; linarith
  have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_Icc.1 fun h0_eq ↦
    (not_lt_of_ge hwi_nonpos) (h0_eq ▸ hw0_pos i)
  have ht_star_Ioc : t_star ∈ Ioc 0 T := ⟨ht_star_pos, ht_star_Icc.2⟩
  have hbefore : ∀ s ∈ Ioo 0 t_star, ∀ j : ι, 0 < w s j := fun s hs j ↦ by
    by_contra! hle
    exact not_lt_of_ge
      (csInf_le hB_bdd (mem_iUnion.mpr ⟨j, ⟨hs.1.le, hs.2.le.trans ht_star_Icc.2⟩, hle⟩)) hs.2
  have hIcc_lt : Icc 0 T ∈ 𝓝[<] t_star :=
    mem_of_superset (Ioo_mem_nhdsLT ht_star_pos) fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_star_Icc.2⟩
  have hw_star_nonneg : ∀ j : ι, 0 ≤ w t_star j := fun j ↦ by
    refine ge_of_tendsto ((hw_cont j t_star ht_star_Icc).mono_of_mem_nhdsWithin hIcc_lt) ?_
    filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with s hs using (hbefore s hs j).le
  have hwi_zero : w t_star i = 0 := le_antisymm hwi_nonpos (hw_star_nonneg i)
  have hδ_star_pos : 0 < δ t_star := by dsimp [δ]; positivity
  have hall_ge : ∀ j : ι, -δ t_star ≤ y t_star j - x t_star j := fun j ↦ by
    have hj := hw_star_nonneg j; change 0 ≤ y t_star j - x t_star j + δ t_star at hj; linarith
  have hi_eq : y t_star i - x t_star i = -δ t_star := by
    change y t_star i - x t_star i + δ t_star = 0 at hwi_zero; linarith
  have hderiv_step : -L * δ t_star ≤ y' t_star i - x' t_star i :=
    hstep t_star ht_star_Ioc (δ t_star) hδ_star_pos hall_ge i hi_eq
  have hδ_d : HasDerivAt δ (C * δ t_star) t_star := by
    convert (((hasDerivAt_id' t_star).const_mul C).exp).const_mul ε using 1
    dsimp [δ]; ring
  have hwi_Iio : HasDerivWithinAt (fun t ↦ w t i)
      (y' t_star i - x' t_star i + C * δ t_star) (Iio t_star) t_star :=
    (((hasDerivWithinAt_pi.mp (hy_deriv t_star ht_star_Ioc) i).sub
      (hasDerivWithinAt_pi.mp (hx_deriv t_star ht_star_Ioc) i)).add hδ_d.hasDerivWithinAt).mono
      Iio_subset_Iic_self
  have hslope_lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t_star)).mp hwi_Iio
  have hslope_nonpos : ∀ᶠ s in 𝓝[<] t_star, slope (fun t ↦ w t i) t_star s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with s hs
    rw [slope_def_field, hwi_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hbefore s hs i).le (sub_nonpos.mpr hs.2.le)
  have hderiv_nonpos : y' t_star i - x' t_star i + C * δ t_star ≤ 0 :=
    le_of_tendsto hslope_lim hslope_nonpos
  have hderiv_pos : 0 < y' t_star i - x' t_star i + C * δ t_star := by dsimp [C]; nlinarith
  linarith

private lemma le_of_barrier_step {ι : Type*} [Finite ι] {T L : ℝ} (hL : 0 ≤ L)
    {x y x' y' : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (x' t) (Iic t) t)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (y' t) (Iic t) t)
    (hstep : ∀ t ∈ Ioo 0 T, ∀ δ > 0, (∀ j, -δ ≤ y t j - x t j) →
      ∀ i, y t i - x t i = -δ → -L * δ ≤ y' t i - x' t i)
    (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with htT | rfl
  · exact le_of_barrier_step_Ioc hL
      (hx_cont.mono (Icc_subset_Icc_right ht.2)) (hy_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_lt htT⟩)
      (fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.trans_lt htT⟩)
      (fun s hs ↦ hstep s ⟨hs.1, hs.2.trans_lt htT⟩) h0 t ⟨ht.1, le_rfl⟩
  · rcases eq_or_lt_of_le ht.1 with h0T | h0T
    · subst h0T; exact h0
    · intro i
      have hmem : Icc 0 t ∈ 𝓝[<] t :=
        mem_of_superset (Ioo_mem_nhdsLT h0T) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩
      refine le_of_tendsto_of_tendsto
        (((continuous_apply i).comp_continuousOn hx_cont t ht).mono_of_mem_nhdsWithin hmem)
        (((continuous_apply i).comp_continuousOn hy_cont t ht).mono_of_mem_nhdsWithin hmem) ?_
      filter_upwards [Ioo_mem_nhdsLT h0T] with s hs using le_of_barrier_step_Ioc hL
        (hx_cont.mono (Icc_subset_Icc_right hs.2.le)) (hy_cont.mono (Icc_subset_Icc_right hs.2.le))
        (fun u hu ↦ hx_deriv u ⟨hu.1, hu.2.trans_lt hs.2⟩)
        (fun u hu ↦ hy_deriv u ⟨hu.1, hu.2.trans_lt hs.2⟩)
        (fun u hu ↦ hstep u ⟨hu.1, hu.2.trans_lt hs.2⟩) h0 s ⟨hs.1.le, le_rfl⟩ i

/-- **Kamke's differential-inequality comparison theorem under Lipschitz Type K regularity**:
if `SupClosed Z`, `ODE.IsTypeKOn g Z`, and `LipschitzOnWith K g Z`, then
`x' t - g (x t) ≤ y' t - g (y t)` on `Ioo 0 T` and `x 0 ≤ y 0` imply `x t ≤ y t` on `Icc 0 T`. -/
theorem le_of_isTypeKOn_lipschitzOnWith {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)}
    (hZ : SupClosed Z) {g : (ι → ℝ) → (ι → ℝ)} (hgK : IsTypeKOn g Z)
    {K : ℝ≥0} (hgL : LipschitzOnWith K g Z) {T : ℝ} {x y x' y' : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_mem : ∀ t ∈ Ioo 0 T, x t ∈ Z) (hy_mem : ∀ t ∈ Ioo 0 T, y t ∈ Z)
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (x' t) (Iic t) t)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (y' t) (Iic t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t - g (x t) ≤ y' t - g (y t))
    (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  refine le_of_barrier_step (NNReal.coe_nonneg K) hx_cont hy_cont hx_deriv hy_deriv ?_ h0
  intro t ht δ hδ hge i hi
  let u : ι → ℝ := x t; let v : ι → ℝ := y t
  have hu : u ∈ Z := hx_mem t ht; have hv : v ∈ Z := hy_mem t ht
  have hsup : u ⊔ v ∈ Z := hZ hu hv
  have hvi_lt : v i < u i := by have : v i - u i = -δ := hi; linarith
  have hgu : g u i ≤ g (u ⊔ v) i := hgK hu hsup le_sup_left i (max_eq_left hvi_lt.le).symm
  have hdist : dist (u ⊔ v) v ≤ δ := by
    rw [dist_pi_le_iff hδ.le]; intro j
    have hmv : (u ⊔ v) j - v j = max (u j - v j) 0 := by
      change max (u j) (v j) - v j = max (u j - v j) 0
      rcases le_total (u j) (v j) with hle | hle
      · rw [max_eq_right hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
    rw [Real.dist_eq, abs_of_nonneg (hmv ▸ le_max_right _ _), hmv]
    exact max_le (by have := hge j; change -δ ≤ v j - u j at this; linarith) hδ.le
  have hgi_dist : |g (u ⊔ v) i - g v i| ≤ (K : ℝ) * δ :=
    (Real.dist_eq _ _).symm.le.trans <| (dist_le_pi_dist (g (u ⊔ v)) (g v) i).trans <|
      (hgL.dist_le_mul (u ⊔ v) hsup v hv).trans
        (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K))
  have hg_sub : -(K : ℝ) * δ ≤ g v i - g u i := by linarith [(abs_le.mp hgi_dist).2, hgu]
  have hineq_i : x' t i - g u i ≤ y' t i - g v i := hineq t ht i
  linarith

/-- Uniform entrywise bound on a continuous Jacobian `J` along the compact family of segments
`segment ℝ (x t) (y t)` (`t ∈ Icc 0 T`) inside a convex domain `Z`. -/
theorem exists_bound_jacobian_on_segments {ι : Type*} [Finite ι] {Z : Set (ι → ℝ)}
    (hZ : Convex ℝ Z) {J : (ι → ℝ) → Matrix ι ι ℝ} (hJ_cont : ContinuousOn J Z)
    {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Z) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ segment ℝ (x t) (y t), ∀ i j, |J z i j| ≤ M := by
  let _ := Fintype.ofFinite ι
  let K₀ : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (0 : ℝ) 1
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  have hK₀_ne : K₀.Nonempty := ⟨(0, 0), ⟨le_rfl, hT⟩, ⟨le_rfl, zero_le_one⟩⟩
  let Φ : ℝ × ℝ → (ι → ℝ) := fun p ↦ (1 - p.2) • x p.1 + p.2 • y p.1
  have hfst : MapsTo Prod.fst K₀ (Icc 0 T) := fun _ hp ↦ hp.1
  have hΦ_cont : ContinuousOn Φ K₀ :=
    ((continuous_const.sub continuous_snd).continuousOn.smul
      (hx_cont.comp continuous_fst.continuousOn hfst)).add
      (continuous_snd.continuousOn.smul (hy_cont.comp continuous_fst.continuousOn hfst))
  have hΦ_maps : MapsTo Φ K₀ Z := fun ⟨t, θ⟩ ⟨ht, hθ⟩ ↦
    hZ (hx_mem t ht) (hy_mem t ht) (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  have hentry_max : ∀ (i j : ι), ∃ p₀ ∈ K₀, IsMaxOn (fun p ↦ |J (Φ p) i j|) K₀ p₀ := fun i j ↦
    hK₀_comp.exists_isMaxOn hK₀_ne (continuous_abs.comp_continuousOn
      ((continuous_apply_apply i j).comp_continuousOn (hJ_cont.comp hΦ_cont hΦ_maps)))
  choose p₀ _ hp₀_max using hentry_max
  refine ⟨∑ i : ι, ∑ j : ι, |J (Φ (p₀ i j)) i j|,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _, ?_⟩
  intro t ht z hz i j
  rcases segment_eq_image ℝ (x t) (y t) ▸ hz with ⟨θ, hθ, rfl⟩
  have h1 : |J (Φ (t, θ)) i j| ≤ |J (Φ (p₀ i j)) i j| := hp₀_max i j ⟨ht, hθ⟩
  have h2 : |J (Φ (p₀ i j)) i j| ≤ ∑ k : ι, |J (Φ (p₀ i k)) i k| :=
    Finset.single_le_sum (f := fun k ↦ |J (Φ (p₀ i k)) i k|)
      (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact (h1.trans h2).trans (Finset.single_le_sum
    (f := fun l ↦ ∑ k : ι, |J (Φ (p₀ l k)) l k|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

section MetzlerComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kamke differential-inequality comparison under bounded Metzler Jacobians on convex sets**. -/
theorem le_of_forall_isMetzler_bdd_deriv_le {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) {T M : ℝ} (hM : 0 ≤ M) {x y x' y' : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_mem : ∀ t ∈ Ioo 0 T, x t ∈ Z) (hy_mem : ∀ t ∈ Ioo 0 T, y t ∈ Z)
    (hJ_bdd : ∀ t ∈ Ioo 0 T, ∀ z ∈ segment ℝ (x t) (y t), ∀ i j, |J z i j| ≤ M)
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (x' t) (Iic t) t)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (y' t) (Iic t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t - g (x t) ≤ y' t - g (y t)) (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  refine le_of_barrier_step (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hM)
    hx_cont hy_cont hx_deriv hy_deriv ?_ h0
  intro t ht δ hδ hge i hi
  obtain ⟨z, hz_seg, h_eq⟩ := exists_segment_coord_sub_eq hZ hg (hx_mem t ht) (hy_mem t ht) i
  have hzZ : z ∈ Z := hZ.segment_subset (hx_mem t ht) (hy_mem t ht) hz_seg
  have hterm : ∀ j : ι, -M * δ ≤ J z i j * (y t j - x t j) := fun j ↦ by
    have hJup : J z i j ≤ M := (abs_le.mp (hJ_bdd t ht z hz_seg i j)).2
    by_cases hji : j = i
    · subst hji; rw [hi]; nlinarith
    · have h1 : J z i j * (-δ) ≤ J z i j * (y t j - x t j) :=
        mul_le_mul_of_nonneg_left (hge j) ((hJ z hzZ).offDiag (Ne.symm hji))
      nlinarith
  have hsum : -((Fintype.card ι : ℝ) * M) * δ ≤ ∑ j : ι, J z i j * (y t j - x t j) :=
    calc
      -((Fintype.card ι : ℝ) * M) * δ = ∑ _j : ι, (-M * δ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j : ι, J z i j * (y t j - x t j) := Finset.sum_le_sum fun j _ ↦ hterm j
  have hineq_i : x' t i - g (x t) i ≤ y' t i - g (y t) i := hineq t ht i
  linarith

/-- **Kamke differential-inequality comparison under continuous Metzler Jacobians**. -/
theorem le_of_forall_isMetzler_deriv_le {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z) {T : ℝ} {x y x' y' : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Z) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Z)
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (x' t) (Iic t) t)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (y' t) (Iic t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t - g (x t) ≤ y' t - g (y t)) (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  by_cases hT : 0 ≤ T
  · obtain ⟨M, hM, hJ_bdd⟩ :=
      exists_bound_jacobian_on_segments hZ hJ_cont hT hx_cont hy_cont hx_mem hy_mem
    exact le_of_forall_isMetzler_bdd_deriv_le hZ hg hJ hM hx_cont hy_cont
      (fun t ht ↦ hx_mem t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ hy_mem t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ hJ_bdd t (Ioo_subset_Icc_self ht)) hx_deriv hy_deriv hineq h0
  · intro t ht; linarith [ht.1, ht.2]

/-- **Cooperative ODE flow monotonicity on `[0, T]`** under continuous Metzler Jacobians. -/
theorem monotone_sol_of_forall_isMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z) {T : ℝ} {x y : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Z) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Z)
    (hx_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (g (x t)) (Icc 0 T) t)
    (hy_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (g (y t)) (Icc 0 T) t) (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t :=
  le_of_forall_isMetzler_deriv_le hZ hg hJ hJ_cont hx_cont hy_cont hx_mem hy_mem
    (fun t ht ↦ ((hx_sol t ht).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (fun t ht ↦ ((hy_sol t ht).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (fun _ _ ↦ by simp) h0

/-- **Cooperative ODE flow monotonicity on `[0, +∞)`** under continuous Metzler Jacobians. -/
theorem monotone_sol_Ici_of_forall_isMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z) {x y : ℝ → (ι → ℝ)}
    (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ Z) (hy_mem : ∀ t ∈ Ici (0 : ℝ), y t ∈ Z)
    (hx_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (g (x t)) (Ici 0) t)
    (hy_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (g (y t)) (Ici 0) t) (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Ici (0 : ℝ), x t ≤ y t := by
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx_sol s hs).continuousWithinAt
  have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦ (hy_sol s hs).continuousWithinAt
  exact fun t ht ↦ monotone_sol_of_forall_isMetzler hZ hg hJ hJ_cont
    (hx_cont.mono Icc_subset_Ici_self) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx_mem s hs.1) (fun s hs ↦ hy_mem s hs.1)
    (fun s hs ↦ (hx_sol s hs.1.le).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hy_sol s hs.1.le).mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩

/-- **Order-interval trapping for cooperative ODEs**: sub- and supersolutions `0 ≤ g a` and
`g b ≤ 0` on convex `Z` trap every forward solution starting in `Set.Icc a b`. -/
theorem mem_Icc_of_forall_isMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z)
    {a b : ι → ℝ} (haZ : a ∈ Z) (hbZ : b ∈ Z) (hga : 0 ≤ g a) (hgb : g b ≤ 0)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hz0 : z 0 ∈ Set.Icc a b) :
    ∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc a b := by
  have hz_cont : ContinuousOn z (Ici 0) := fun s hs ↦ (hz_sol s hs).continuousWithinAt
  have hzd : ∀ s : ℝ, 0 < s → HasDerivWithinAt z (g (z s)) (Iic s) s :=
    fun s hs ↦ ((hz_sol s hs.le).hasDerivAt (Ici_mem_nhds hs)).hasDerivWithinAt
  refine fun t ht ↦ ⟨le_of_forall_isMetzler_deriv_le hZ hg hJ hJ_cont
    continuousOn_const (hz_cont.mono Icc_subset_Ici_self)
    (fun _ _ ↦ haZ) (fun s hs ↦ hz_mem s hs.1) (fun s _ ↦ hasDerivWithinAt_const s _ a)
    (fun s hs ↦ hzd s hs.1)
    (fun _ _ i ↦ by have := hga i; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith)
    hz0.1 t ⟨ht, le_rfl⟩,
    le_of_forall_isMetzler_deriv_le hZ hg hJ hJ_cont
    (hz_cont.mono Icc_subset_Ici_self) continuousOn_const
    (fun s hs ↦ hz_mem s hs.1) (fun _ _ ↦ hbZ) (fun s hs ↦ hzd s hs.1)
    (fun s _ ↦ hasDerivWithinAt_const s _ b)
    (fun _ _ i ↦ by have := hgb i; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith)
    hz0.2 t ⟨ht, le_rfl⟩⟩

end MetzlerComparison

end KamkeComparison

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive planar nonlinear Type K and order-interval trapping witness**: the nonlinear vector
field `g(x₀, x₁) = (-x₀ + 2 - exp(-x₁), 2 - exp(-x₀) - x₁)` on `Fin 2 → ℝ` has a non-constant
globally irreducible Metzler Jacobian, satisfies `ODE.IsTypeKOn g Set.univ`, and traps every
forward solution starting in `Set.Icc 0 ![2, 2]`. -/
theorem exists_nonlinear_isTypeKOn_trapping_fin_two :
    ∃ (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
      J 0 ≠ J ![1, 1] ∧
      (∀ z, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z) ∧
      (∀ z, (J z).IsIrreducibleMetzler) ∧ IsTypeKOn g Set.univ ∧ 0 ≤ g 0 ∧ g ![2, 2] ≤ 0 ∧
      ∀ z : ℝ → (Fin 2 → ℝ), (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t) →
        z 0 ∈ Set.Icc 0 ![2, 2] → ∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc 0 ![2, 2] := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ ![-x 0 + 2 - Real.exp (-x 1), 2 - Real.exp (-x 0) - x 1]
  let J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun z ↦ Matrix.of ![![-1, Real.exp (-z 1)], ![Real.exp (-z 0), -1]]
  have hJ_ne : J 0 ≠ J ![1, 1] := fun h ↦ by
    have hexp : (1 : ℝ) = Real.exp (-1) := by simpa [J] using congrArg (fun M ↦ M 0 1) h
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hg_fderiv : ∀ z,
      HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z := fun z ↦ by
    have hL : LinearMap.toContinuousLinearMap (Matrix.toLin' (J z)) =
        ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) := by ext v i; rfl
    rw [hL]; refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    fin_cases i
    · refine ((((p0.hasFDerivAt (x := z)).neg).add_const (2 : ℝ)).sub
        ((p1.hasFDerivAt (x := z)).neg.exp)).congr_fderiv ?_
      ext v; simp [p0, p1, J, dotProduct, Fin.sum_univ_two]
    · refine (((hasFDerivAt_const (2 : ℝ) z).sub ((p0.hasFDerivAt (x := z)).neg.exp)).sub
        (p1.hasFDerivAt (x := z))).congr_fderiv ?_
      ext v; simp [p0, p1, J, dotProduct, Fin.sum_univ_two]; ring
  have hJ_irr : ∀ z, (J z).IsIrreducibleMetzler := fun z ↦
    Matrix.isIrreducibleMetzler_fin_two_iff.mpr ⟨Real.exp_pos _, Real.exp_pos _⟩
  have hJ_cont : ContinuousOn J Set.univ := by
    refine continuous_pi (fun i ↦ continuous_pi fun j ↦ ?_) |>.continuousOn
    fin_cases i <;> fin_cases j <;> simp only [J, Matrix.of_apply]
    · exact continuous_const
    · exact Real.continuous_exp.comp (continuous_apply 1).neg
    · exact Real.continuous_exp.comp (continuous_apply 0).neg
    · exact continuous_const
  have hg0 : 0 ≤ g 0 := fun i ↦ by fin_cases i <;> simp [g]
  have hg2 : g ![2, 2] ≤ 0 := fun i ↦ by fin_cases i <;> simp [g] <;> linarith [Real.exp_pos (-2)]
  exact ⟨g, J, hJ_ne, hg_fderiv, hJ_irr,
    isTypeKOn_of_forall_hasFDerivAt_isMetzler convex_univ (fun z _ ↦ hg_fderiv z)
      (fun z _ ↦ (hJ_irr z).isMetzler), hg0, hg2,
    fun z hz_sol hz0 ↦ mem_Icc_of_forall_isMetzler convex_univ
      (fun u _ ↦ (hg_fderiv u).hasFDerivWithinAt) (fun u _ ↦ (hJ_irr u).isMetzler) hJ_cont
      trivial trivial hg0 hg2 (fun _ _ ↦ trivial) hz_sol hz0⟩

/-- **Three-dimensional off-diagonal row-sum sharpness counterexample**: on `Fin 3`, there exists a
Hurwitz-stable matrix `M` with strictly positive off-diagonal row sums and irreducible modulus
matrix `|M|` whose linear field fails `ODE.IsTypeKOn` on `{z | 0 ≤ z}` and whose exponential
semigroup fails to preserve order on `{z | 0 ≤ z}`. -/
theorem exists_offDiag_rowSum_nonneg_not_isTypeKOn_fin_three :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsHurwitzStable ∧
      (∀ i : Fin 3, 0 < ∑ j ∈ Finset.univ.erase i, M i j) ∧
      (Matrix.of fun i j ↦ |M i j|).IsIrreducible ∧
      ¬ IsTypeKOn (fun z ↦ M *ᵥ z) {z | 0 ≤ z} ∧
      ¬ (∀ t : ℝ, 0 ≤ t → ∀ x y : Fin 3 → ℝ, 0 ≤ x → x ≤ y →
          NormedSpace.exp (t • M) *ᵥ x ≤ NormedSpace.exp (t • M) *ᵥ y) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-4, 2, -1], ![1, -4, 1], ![1, 1, -4]]
  have hhurw : M.IsHurwitzStable := by
    refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> norm_num [M]
  have hrow_pos : ∀ i : Fin 3, 0 < ∑ j ∈ Finset.univ.erase i, M i j := fun i ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> norm_num [M]
  have hirr : (Matrix.of fun i j ↦ |M i j|).IsIrreducible := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ |M i j|
    have hpos : ∀ u v : Fin 3, 0 < B u v := fun u v ↦ by
      fin_cases u <;> fin_cases v <;> norm_num [B, M]
    exact ⟨fun i j ↦ abs_nonneg (M i j),
      fun u v ↦ ⟨@Quiver.Hom.toPath (Fin 3) (Matrix.toQuiver B) u v (PLift.up (hpos u v)),
        by simp⟩⟩
  have hnot_typeK : ¬ IsTypeKOn (fun z ↦ M *ᵥ z) {z | 0 ≤ z} := fun hK ↦ by
    let x : Fin 3 → ℝ := ![0, 0, 0]; let y : Fin 3 → ℝ := ![0, 0, 1]
    have hx : x ∈ {z : Fin 3 → ℝ | 0 ≤ z} := fun i ↦ by fin_cases i <;> norm_num [x]
    have hy : y ∈ {z : Fin 3 → ℝ | 0 ≤ z} := fun i ↦ by fin_cases i <;> norm_num [y]
    have h0 := hK hx hy (fun i ↦ by fin_cases i <;> norm_num [x, y]) 0 rfl
    norm_num [M, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hnot_exp : ¬ (∀ t : ℝ, 0 ≤ t → ∀ x y : Fin 3 → ℝ, 0 ≤ x → x ≤ y →
      NormedSpace.exp (t • M) *ᵥ x ≤ NormedSpace.exp (t • M) *ᵥ y) := fun hexp ↦ by
    have hmetz : M.IsMetzler := (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg M).mpr
      fun t ht y hy i ↦ by simpa using hexp t ht 0 y (fun _ ↦ le_rfl) hy i
    have h02 := hmetz.offDiag (show (0 : Fin 3) ≠ 2 by decide)
    norm_num [M] at h02
  exact ⟨M, hhurw, hrow_pos, hirr, hnot_typeK, hnot_exp⟩

end Witnesses

end ODE
