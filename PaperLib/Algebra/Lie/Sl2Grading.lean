module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.Weights.Projection
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# The `sl₂`-Grading of a Killing Lie Algebra, Centralizer Parity, and Symplectic Form

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form `κ` over a field `K`
of characteristic zero, let `H` be a splitting Cartan subalgebra of `L`, and let
`t : IsSl2Triple ((2 : K) • (x : L)) e f` be an `sl₂`-triple with `x ∈ H`. The adjoint action of
`x` grades `L` by its eigenspaces `𝔤_j = ker (ad x - j · id)`, and `κ` induces a non-degenerate
alternating form `ω_{1/2}(u, v) = κ(f, [u, v])` on `𝔤_{1/2}` under standard Lean axioms.

## Main declarations

* `LieAlgebra.sl2GradeSubmodule`, `LieAlgebra.centralizerSubmodule`,
  `LieAlgebra.cartanCentralizer`, `LieAlgebra.sl2ZeroPosRoots`, `LieAlgebra.sl2HalfRoots`,
  `LieAlgebra.sl2HalfRootsFinset`, `LieAlgebra.sl2HalfSymplecticForm`.
* `LieAlgebra.sl2Grading_finrank_centralizer`, `LieAlgebra.sl2Grading_finrank_zero_eq`,
  `LieAlgebra.sl2Grading_finrank_half_eq`,
  `LieAlgebra.sl2Grading_lie_e_eq_zero_of_mem_cartanCentralizer`.
* `LieAlgebra.sl2HalfSymplecticForm_isAlt`, `LieAlgebra.sl2HalfSymplecticForm_nondegenerate`,
  `LieAlgebra.sl2HalfSymplecticForm_ad_skew`.
* `LieAlgebra.sl2Grading_even_finrank_half`, `LieAlgebra.sl2Grading_even_card_halfRoots`,
  `LieAlgebra.sl2Grading_even_rank_add_centralizer`,
  `LieAlgebra.sl2Grading_even_three_mul_rank_sub_centralizer`.
* `LieAlgebra.sl2Grading_ncard_halfRoots_restrict_eq_neg`,
  `LieAlgebra.sl2Grading_even_ncard_halfRoots_restrict_zero`,
  `LieAlgebra.sl2Grading_exists_balanced_halfRoots`,
  `LieAlgebra.sl2Grading_prod_balanced_halfRoots_sq`,
  `LieAlgebra.sl2Grading_prod_balanced_halfRoots_eq`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, 1993, §3.4.
* V. G. Kac, S.-S. Roan, and M. Wakimoto, *Comm. Math. Phys.* 241 (2003), 307–342, §2.
* Minoru Wakimoto, *A note on modular properties of non-principal and non-coprincipal admissible
  $C^{(1)}_2$-modules of integer level*, arXiv:2512.10556 (2025) (source licensed under CC0
  1.0).
-/

public section

namespace LieAlgebra

open LieModule Module

universe u v w

/-! ### Graded pieces, centralizers, and basic API -/

section CommRing

variable {K : Type u} {L : Type v} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The `j`-eigenspace `𝔤_j = ker (ad x - j · id)` of the adjoint action of a Cartan element
`x ∈ H` on `L`. -/
def sl2GradeSubmodule {H : LieSubalgebra K L} (x : H) (j : K) : Submodule K L :=
  (LieAlgebra.ad K L (x : L)).eigenspace j

theorem sl2GradeSubmodule_def {H : LieSubalgebra K L} (x : H) (j : K) :
    sl2GradeSubmodule x j = (LieAlgebra.ad K L (x : L)).eigenspace j := by rfl

@[simp]
theorem mem_sl2GradeSubmodule_iff {H : LieSubalgebra K L} (x : H) (j : K) {v : L} :
    v ∈ sl2GradeSubmodule x j ↔ ⁅(x : L), v⁆ = j • v := by simp [sl2GradeSubmodule]

/-- If `H` is an abelian Lie subalgebra, every element of `H` preserves each graded piece
`sl2GradeSubmodule x j`. -/
theorem lie_mem_sl2GradeSubmodule_of_mem_cartan {H : LieSubalgebra K L} [IsLieAbelian H]
    (x h' : H) (j : K) {v : L} (hv : v ∈ sl2GradeSubmodule x j) :
    ⁅(h' : L), v⁆ ∈ sl2GradeSubmodule x j := by
  rw [mem_sl2GradeSubmodule_iff] at hv ⊢
  have hxh' : ⁅(x : L), (h' : L)⁆ = 0 := by
    simpa using congrArg Subtype.val (LieModule.IsTrivial.trivial x h')
  rw [leibniz_lie, hxh', zero_lie, zero_add, hv, lie_smul]

variable (K) in
/-- The centralizer `𝔤^f = ker (ad f)` of an element `f` in `L`, as a `K`-submodule of `L`. -/
def centralizerSubmodule (f : L) : Submodule K L := LinearMap.ker (LieAlgebra.ad K L f)

variable (K) in
theorem centralizerSubmodule_def (f : L) :
    centralizerSubmodule K f = LinearMap.ker (LieAlgebra.ad K L f) := by rfl

@[simp]
theorem mem_centralizerSubmodule_iff {f v : L} :
    v ∈ centralizerSubmodule K f ↔ ⁅f, v⁆ = 0 := by simp [centralizerSubmodule]

/-- The Cartan centralizer `𝔥^f = {h' ∈ H | [f, h'] = 0}` of an element `f ∈ L` inside a Lie
subalgebra `H`, as a `K`-submodule of `H`. -/
def cartanCentralizer (H : LieSubalgebra K L) (f : L) : Submodule K H :=
  LinearMap.ker ((LieAlgebra.ad K L f).comp H.toSubmodule.subtype)

theorem cartanCentralizer_def (H : LieSubalgebra K L) (f : L) :
    cartanCentralizer H f =
      LinearMap.ker ((LieAlgebra.ad K L f).comp H.toSubmodule.subtype) := by rfl

@[simp]
theorem mem_cartanCentralizer_iff {H : LieSubalgebra K L} {f : L} {h' : H} :
    h' ∈ cartanCentralizer H f ↔ ⁅f, (h' : L)⁆ = 0 := by simp [cartanCentralizer]; rfl

end CommRing

/-! ### The alternating bilinear form on `𝔤_{1/2}` -/

section FieldBasic

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- The bilinear form `ω_{1/2}(u, v) = κ(f, [u, v])` on the graded piece `𝔤_{1/2}`, built from
the Killing form `κ` and the lowering element `f`. -/
noncomputable def sl2HalfSymplecticForm {H : LieSubalgebra K L} (x : H) (f : L) :
    LinearMap.BilinForm K (sl2GradeSubmodule x (2⁻¹ : K)) :=
  LinearMap.mk₂ K
    (fun (u v : sl2GradeSubmodule x (2⁻¹ : K)) ↦ killingForm K L f ⁅(u : L), (v : L)⁆)
    (fun _ _ _ ↦ by simp [add_lie, map_add]) (fun _ _ _ ↦ by simp [smul_lie, map_smul])
    (fun _ _ _ ↦ by simp [lie_add, map_add]) (fun _ _ _ ↦ by simp [lie_smul, map_smul])

theorem sl2HalfSymplecticForm_def {H : LieSubalgebra K L} (x : H) (f : L) :
    sl2HalfSymplecticForm x f =
      LinearMap.mk₂ K
        (fun (u v : sl2GradeSubmodule x (2⁻¹ : K)) ↦ killingForm K L f ⁅(u : L), (v : L)⁆)
        (fun _ _ _ ↦ by simp [add_lie, map_add]) (fun _ _ _ ↦ by simp [smul_lie, map_smul])
        (fun _ _ _ ↦ by simp [lie_add, map_add]) (fun _ _ _ ↦ by simp [lie_smul, map_smul]) := by
  rfl

@[simp]
theorem sl2HalfSymplecticForm_apply {H : LieSubalgebra K L} (x : H) (f : L)
    (u v : sl2GradeSubmodule x (2⁻¹ : K)) :
    sl2HalfSymplecticForm x f u v = killingForm K L f ⁅(u : L), (v : L)⁆ := by rfl

/-- The form `ω_{1/2}(u, v) = κ(f, [u, v])` on `𝔤_{1/2}` is alternating. -/
theorem sl2HalfSymplecticForm_isAlt {H : LieSubalgebra K L} (x : H) (f : L) :
    (sl2HalfSymplecticForm x f).IsAlt := fun _ ↦ by simp [sl2HalfSymplecticForm_apply]

/-- For every `h' ∈ 𝔥^f`, the adjoint operator `ad h'` on `𝔤_{1/2}` is skew-symmetric with respect
to `ω_{1/2}`: `ω_{1/2}([h', u], v) + ω_{1/2}(u, [h', v]) = 0`. -/
theorem sl2HalfSymplecticForm_ad_skew {H : LieSubalgebra K L} [IsLieAbelian H]
    {x : H} {f : L} {h' : H} (hh' : h' ∈ cartanCentralizer H f)
    (u v : sl2GradeSubmodule x (2⁻¹ : K)) :
    sl2HalfSymplecticForm x f
        ⟨⁅(h' : L), (u : L)⁆, lie_mem_sl2GradeSubmodule_of_mem_cartan x h' (2⁻¹ : K) u.property⟩ v +
      sl2HalfSymplecticForm x f u
        ⟨⁅(h' : L), (v : L)⁆,
          lie_mem_sl2GradeSubmodule_of_mem_cartan x h' (2⁻¹ : K) v.property⟩ = 0 := by
  simp only [sl2HalfSymplecticForm_apply]
  rw [← map_add, ← leibniz_lie, ← LieModule.traceForm_apply_lie_apply,
    mem_cartanCentralizer_iff.mp hh', map_zero, LinearMap.zero_apply]

private theorem killingForm_eq_zero_of_mem_eigenspace_of_add_ne_zero {h u v : L} {i j : K}
    (hu : u ∈ (LieAlgebra.ad K L h).eigenspace i) (hv : v ∈ (LieAlgebra.ad K L h).eigenspace j)
    (hij : i + j ≠ 0) :
    killingForm K L u v = 0 := by
  rw [Module.End.mem_eigenspace_iff, ad_apply] at hu hv
  have hinv := LieModule.traceForm_apply_lie_apply' K L L h u v
  rw [hu, hv, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hinv
  exact (mul_eq_zero.mp (by rw [add_mul, hinv, neg_add_cancel])).resolve_left hij

end FieldBasic

/-! ### Centralizer dimension, triple invariance, and non-degeneracy of `ω_{1/2}` -/

section Sl2TripleBasic

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- The `j`-eigenspace of `ad x` equals the `(2 * j)`-eigenspace of `ad (2 • x)`. -/
theorem sl2GradeSubmodule_eq_eigenspace_two_smul {H : LieSubalgebra K L} (x : H) (j : K) :
    sl2GradeSubmodule x j = (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (2 * j) := by
  ext v
  rw [mem_sl2GradeSubmodule_iff, Module.End.mem_eigenspace_iff, ad_apply, smul_lie, mul_smul]
  exact (smul_right_inj (two_ne_zero (α := K))).symm

/-- The `j`-eigenspace of `ad x` equals the `-(2 * j)`-eigenspace of `ad (-(2 • x))`. -/
theorem sl2GradeSubmodule_eq_eigenspace_neg_two_smul {H : LieSubalgebra K L} (x : H) (j : K) :
    sl2GradeSubmodule x j =
      (LieAlgebra.ad K L (-((2 : K) • (x : L)))).eigenspace (-(2 * j)) := by
  ext v
  rw [sl2GradeSubmodule_eq_eigenspace_two_smul, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff, ad_apply, ad_apply, neg_lie, neg_smul, neg_inj]

private lemma sl2GradeSubmodule_half_eq_eigenspace_two_smul {H : LieSubalgebra K L} (x : H) :
    sl2GradeSubmodule x (2⁻¹ : K) = (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace 1 := by
  rw [sl2GradeSubmodule_eq_eigenspace_two_smul, mul_inv_cancel₀ (two_ne_zero (α := K))]

private lemma sl2GradeSubmodule_neg_half_eq_eigenspace_two_smul {H : LieSubalgebra K L} (x : H) :
    sl2GradeSubmodule x (-(2⁻¹ : K)) =
      (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (-1) := by
  rw [sl2GradeSubmodule_eq_eigenspace_two_smul, mul_neg, mul_inv_cancel₀ (two_ne_zero (α := K))]

variable [FiniteDimensional K L]

private lemma disjoint_ker_ad_f_eigenspace_one {H : LieSubalgebra K L} {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Disjoint (LinearMap.ker (LieAlgebra.ad K L f))
      ((LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (1 : K)) := by
  refine t.disjoint_ker_toEnd_f_eigenspace (K := K) (M := L) (μ := (1 : K)) fun n hn ↦ ?_
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) (by push_cast; rw [hn]; ring)

/-- In an `sl₂`-grading, the `(-1/2)`- and `(1/2)`-graded pieces have equal dimension, because
`ad f` maps `𝔤_{1/2}` bijectively onto `𝔤_{-1/2}`. -/
theorem sl2Grading_finrank_neg_half_eq_finrank_half {H : LieSubalgebra K L} {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Module.finrank K (sl2GradeSubmodule x (-(2⁻¹ : K))) =
      Module.finrank K (sl2GradeSubmodule x (2⁻¹ : K)) := by
  rw [sl2GradeSubmodule_neg_half_eq_eigenspace_two_smul,
    sl2GradeSubmodule_half_eq_eigenspace_two_smul]
  set p := (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (1 : K)
  have hmap : p.map (LieAlgebra.ad K L f) =
      (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (-1 : K) := by
    have h := t.map_toEnd_f_eigenspace (K := K) (M := L) (μ := (1 : K)) fun n hn ↦
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) (by push_cast; rw [← hn]; ring)
    change p.map (LieAlgebra.ad K L f) =
      (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace ((1 : K) - 2) at h
    rwa [show (1 : K) - 2 = -1 by ring] at h
  have hker : LinearMap.ker ((LieAlgebra.ad K L f).domRestrict p) = ⊥ := by
    rw [LinearMap.ker_domRestrict, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hvf
    exact Subtype.ext (Submodule.disjoint_def.mp (disjoint_ker_ad_f_eigenspace_one t) v hvf hv)
  have hrg := LinearMap.finrank_range_add_finrank_ker ((LieAlgebra.ad K L f).domRestrict p)
  rw [LinearMap.range_domRestrict, hmap, hker, finrank_bot, add_zero] at hrg
  exact hrg

/-- **Dimension of the centralizer of `f`**: for an `sl₂`-triple `(2 • x, e, f)` in a
finite-dimensional Lie algebra over a field of characteristic zero,
`dim 𝔤^f = dim 𝔤_0 + dim 𝔤_{1/2}`. -/
theorem sl2Grading_finrank_centralizer {H : LieSubalgebra K L} {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Module.finrank K (centralizerSubmodule K f) =
      Module.finrank K (sl2GradeSubmodule x 0) +
        Module.finrank K (sl2GradeSubmodule x (2⁻¹ : K)) := by
  rw [centralizerSubmodule_def]
  have hsymm : Module.finrank K (LinearMap.ker (LieAlgebra.ad K L f)) =
      Module.finrank K ((LieAlgebra.ad K L (-((2 : K) • (x : L)))).eigenspace 0) +
        Module.finrank K ((LieAlgebra.ad K L (-((2 : K) • (x : L)))).eigenspace 1) :=
    t.symm.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one
      (K := K) (M := L)
  have h0 : (LieAlgebra.ad K L (-((2 : K) • (x : L)))).eigenspace 0 = sl2GradeSubmodule x 0 := by
    simpa using (sl2GradeSubmodule_eq_eigenspace_neg_two_smul x 0).symm
  have h1 : (LieAlgebra.ad K L (-((2 : K) • (x : L)))).eigenspace 1 =
      sl2GradeSubmodule x (-(2⁻¹ : K)) := by
    have heq : -(2 * -(2⁻¹ : K)) = 1 := by
      rw [mul_neg, neg_neg, mul_inv_cancel₀ (two_ne_zero (α := K))]
    simpa [heq] using (sl2GradeSubmodule_eq_eigenspace_neg_two_smul x (-(2⁻¹ : K))).symm
  rw [hsymm, h0, h1, sl2Grading_finrank_neg_half_eq_finrank_half t]

/-- Every element of `𝔥^f` commutes with the raising element `e` of the `sl₂`-triple
`(2 • x, e, f)` (as well as with `2 • x` and `f`). -/
theorem sl2Grading_lie_e_eq_zero_of_mem_cartanCentralizer {H : LieSubalgebra K L} [IsLieAbelian H]
    {x : H} {e f : L} (t : IsSl2Triple ((2 : K) • (x : L)) e f)
    {h' : H} (hh' : h' ∈ cartanCentralizer H f) :
    ⁅e, (h' : L)⁆ = 0 := by
  have hxh' : ⁅(x : L), (h' : L)⁆ = 0 := by
    simpa using congrArg Subtype.val (LieModule.IsTrivial.trivial x h')
  have hneg : (h' : L) ∈ LinearMap.ker (LieAlgebra.ad K L (-((2 : K) • (x : L)))) := by
    rw [LinearMap.mem_ker, ad_apply, neg_lie, smul_lie, hxh', smul_zero, neg_zero]
  have hf : (h' : L) ∈ LinearMap.ker (LieAlgebra.ad K L f) := by
    rw [LinearMap.mem_ker, ad_apply]; exact mem_cartanCentralizer_iff.mp hh'
  simpa [LinearMap.mem_ker] using
    t.symm.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (K := K) (M := L) ⟨hneg, hf⟩

/-- **Non-degeneracy of `ω_{1/2}`**: on a finite-dimensional Killing Lie algebra over a field of
characteristic zero, the alternating form `ω_{1/2}(u, v) = κ(f, [u, v])` on `𝔤_{1/2}` is
non-degenerate. -/
theorem sl2HalfSymplecticForm_nondegenerate [IsKilling K L] {H : LieSubalgebra K L}
    {x : H} {e f : L} (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    (sl2HalfSymplecticForm x f).Nondegenerate := by
  refine (sl2HalfSymplecticForm_isAlt x f).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro u hu; by_contra hu0
  have hu1 : (u : L) ∈ (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (1 : K) := by
    rw [← sl2GradeSubmodule_half_eq_eigenspace_two_smul]; exact u.property
  have hfu0 : ⁅f, (u : L)⁆ ≠ 0 := fun h ↦
    hu0 (Subtype.ext (Submodule.disjoint_def.mp (disjoint_ker_ad_f_eigenspace_one t)
      (u : L) (by simpa [LinearMap.mem_ker] using h) hu1))
  have hfu_mem : ⁅f, (u : L)⁆ ∈ (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (-1 : K) := by
    simpa [show (1 : K) - 2 = -1 by ring] using
      t.isSl2TripleOrZero.lie_mem_eigenspace_sub_two (M := L) hu1
  refine hfu0 ((IsKilling.killingForm_nondegenerate K L).1 _ fun y ↦ ?_)
  have htop : ⨆ z : ℤ, (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (z : K) = ⊤ :=
    TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (M := L) t
  refine Submodule.iSup_induction (motive := fun y ↦ killingForm K L ⁅f, (u : L)⁆ y = 0)
    (fun z : ℤ ↦ (LieAlgebra.ad K L ((2 : K) • (x : L))).eigenspace (z : K))
    (htop ▸ Submodule.mem_top) (fun z w hw ↦ ?_) (by simp) (fun _ _ ha hb ↦ by simp [ha, hb])
  by_cases hz : z = 1
  · subst hz; rw [LieModule.traceForm_apply_lie_apply]
    exact hu ⟨w, by rw [sl2GradeSubmodule_half_eq_eigenspace_two_smul]; simpa using hw⟩
  · exact killingForm_eq_zero_of_mem_eigenspace_of_add_ne_zero hfu_mem hw fun hadd ↦
      hz (by simpa using eq_neg_of_add_eq_zero_right hadd)

/-- **Evenness of `dim 𝔤_{1/2}`**: carrying the non-degenerate alternating form `ω_{1/2}`, the
graded piece `𝔤_{1/2}` has even dimension. -/
theorem sl2Grading_even_finrank_half [IsKilling K L] {H : LieSubalgebra K L}
    {x : H} {e f : L} (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Even (Module.finrank K (sl2GradeSubmodule x (2⁻¹ : K))) :=
  (sl2HalfSymplecticForm_isAlt x f).even_finrank (sl2HalfSymplecticForm_nondegenerate t)

end Sl2TripleBasic

/-! ### Half-root sets and basic API -/

section HalfRootsDef

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

/-- The set `Δ_{1/2}` of roots taking the value `1/2` on `x ∈ H`. -/
def sl2HalfRoots (x : H) : Set H.root := {α | α.val x = (2 : K)⁻¹}

theorem sl2HalfRoots_def (x : H) : sl2HalfRoots H x = {α | α.val x = (2 : K)⁻¹} := by rfl

@[simp]
theorem mem_sl2HalfRoots_iff (x : H) {α : H.root} :
    α ∈ sl2HalfRoots H x ↔ α.val x = (2 : K)⁻¹ := Iff.rfl

/-- The finset of `1/2`-roots `Δ_{1/2}`, for finite sums and products. -/
noncomputable def sl2HalfRootsFinset (x : H) : Finset H.root :=
  (Set.toFinite (sl2HalfRoots H x)).toFinset

theorem sl2HalfRootsFinset_def (x : H) :
    sl2HalfRootsFinset H x = (Set.toFinite (sl2HalfRoots H x)).toFinset := by rfl

@[simp]
theorem mem_sl2HalfRootsFinset_iff (x : H) {α : H.root} :
    α ∈ sl2HalfRootsFinset H x ↔ α ∈ sl2HalfRoots H x :=
  (Set.toFinite (sl2HalfRoots H x)).mem_toFinset

theorem card_sl2HalfRootsFinset (x : H) :
    (sl2HalfRootsFinset H x).card = (sl2HalfRoots H x).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite (sl2HalfRoots H x))).symm

theorem sl2HalfRootsFinset_eq_toFinset (x : H) [DecidablePred (· ∈ sl2HalfRoots H x)] :
    sl2HalfRootsFinset H x = (sl2HalfRoots H x).toFinset := by ext α; simp

end HalfRootsDef

/-! ### Root-space decomposition of graded pieces and parity laws -/

section RootDecomposition

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- The set `Δ_0^+` of positive roots (relative to a base `b`) that vanish on `x ∈ H`. -/
def sl2ZeroPosRoots (b : (IsKilling.rootSystem H).Base) (x : H) : Set H.root :=
  {α | b.IsPos α ∧ α.val x = 0}

theorem sl2ZeroPosRoots_def (b : (IsKilling.rootSystem H).Base) (x : H) :
    sl2ZeroPosRoots b x = {α | b.IsPos α ∧ α.val x = 0} := by rfl

@[simp]
theorem mem_sl2ZeroPosRoots_iff (b : (IsKilling.rootSystem H).Base) (x : H) {α : H.root} :
    α ∈ sl2ZeroPosRoots b x ↔ b.IsPos α ∧ α.val x = 0 := Iff.rfl

private theorem sl2GradeSubmodule_eq_biSup_rootSpace (x : H) (j : K) :
    sl2GradeSubmodule x j =
      ⨆ (α : Weight K H L) (_ : α x = j), (rootSpace H (α : H → K)).toSubmodule := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun α hα v hv ↦ by
    rw [mem_sl2GradeSubmodule_iff, ← hα]
    exact (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hv) x)
  intro v hv
  rw [mem_sl2GradeSubmodule_iff] at hv
  have hvsum := (TauCeti.sum_genWeightSpaceProjection_apply (K := K) (L := H) (M := L) v).symm
  rw [hvsum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  by_cases hα : α x = j
  · exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα
      (TauCeti.genWeightSpaceProjection_apply_mem α v))
  · set vα := TauCeti.genWeightSpaceProjection K H L α v
    have hvα_mem := TauCeti.genWeightSpaceProjection_apply_mem (K := K) (L := H) (M := L) α v
    have h1 : j • vα = TauCeti.genWeightSpaceProjection K H L α ⁅(x : L), v⁆ := by
      rw [hv, map_smul]
    have h2 : TauCeti.genWeightSpaceProjection K H L α ⁅(x : L), v⁆ = α x • vα := by
      conv_lhs => rw [hvsum]
      rw [lie_sum, map_sum, Finset.sum_eq_single α]
      · rw [(TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hvα_mem) x, map_smul,
          TauCeti.genWeightSpaceProjection_apply_of_mem hvα_mem]
      · intro β _ hβα
        have hβmem := TauCeti.genWeightSpaceProjection_apply_mem (K := K) (L := H) (M := L) β v
        rw [(TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hβmem) x, map_smul,
          TauCeti.genWeightSpaceProjection_apply_of_mem_of_ne hβα hβmem, smul_zero]
      · intro h; exact absurd (Finset.mem_univ α) h
    have hvα0 : vα = 0 :=
      (smul_eq_zero.mp (by rw [sub_smul, ← h2, ← h1, sub_self])).resolve_left (sub_ne_zero.mpr hα)
    rw [hvα0]; exact Submodule.zero_mem _

private theorem finrank_sl2GradeSubmodule_eq_sum [DecidableEq K] (x : H) (j : K) :
    Module.finrank K (sl2GradeSubmodule x j) =
      ∑ α ∈ Finset.univ.filter (fun α : Weight K H L ↦ α x = j),
        Module.finrank K (rootSpace H (α : H → K)) := by
  classical
  set S : Finset (Weight K H L) := Finset.univ.filter fun α : Weight K H L ↦ α x = j
  have hsup : sl2GradeSubmodule x j =
      ⨆ α : S, (rootSpace H (α.val : H → K)).toSubmodule := by
    rw [sl2GradeSubmodule_eq_biSup_rootSpace]
    refine le_antisymm (iSup₂_le fun α hα ↦ le_iSup_of_le ⟨α, by simp [S, hα]⟩ le_rfl)
      (iSup_le fun α ↦ le_iSup₂_of_le α.val (Finset.mem_filter.mp α.property).2 le_rfl)
  have hindep : iSupIndep fun α : S ↦ (rootSpace H (α.val : H → K)).toSubmodule :=
    (TauCeti.isInternal_rootSpace H).submodule_iSupIndep.comp Subtype.val_injective
  rw [hsup, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
  simp only [LieSubmodule.finrank_toSubmodule]
  exact Finset.sum_coe_sort S fun α ↦ Module.finrank K (rootSpace H (α : H → K))

/-- **Dimension of `𝔤_0`**: for any Cartan element `x ∈ H` and any base `b` of the root system
of `(L, H)`, `dim 𝔤_0 = dim H + 2 · #Δ_0^+`. -/
theorem sl2Grading_finrank_zero_eq (b : (IsKilling.rootSystem H).Base) (x : H) :
    Module.finrank K (sl2GradeSubmodule x 0) =
      Module.finrank K H + 2 * (sl2ZeroPosRoots b x).ncard := by
  classical
  let P := IsKilling.rootSystem H
  set S : Finset (Weight K H L) := Finset.univ.filter fun α : Weight K H L ↦ α x = 0
  have hcompl_eq : S.filter (fun α ↦ α ∉ H.root) = H.rootᶜ := by
    ext α; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, S]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have h0 : (α : H → K) = 0 := by simpa [LieSubalgebra.root] using h
    simp [h0]
  have hnonroot : ∑ α ∈ S.filter (fun α ↦ α ∉ H.root),
      Module.finrank K (rootSpace H (α : H → K)) = Module.finrank K H := by
    rw [hcompl_eq]
    have hmem : ∀ α : Weight K H L, α ∈ H.rootᶜ ↔ (α : H → K) = 0 := fun α ↦ by simp
    by_cases h0 : rootSpace H (0 : H → K) = ⊥
    · have hempty : (H.rootᶜ : Finset (Weight K H L)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun α hα ↦
          Weight.genWeightSpace_ne_bot L α ((hmem α).mp hα ▸ h0)
      rw [hempty, Finset.sum_empty, ← TauCeti.finrank_rootSpace_zero_eq_finrank_cartan H,
        ← LieSubmodule.finrank_toSubmodule, h0, LieSubmodule.bot_toSubmodule, finrank_bot]
    · have hsingle : (H.rootᶜ : Finset (Weight K H L)) = {⟨0, h0⟩} := by
        ext α; rw [hmem α, Finset.mem_singleton, ← Weight.ext_iff']; simp
      rw [hsingle, Finset.sum_singleton]; exact TauCeti.finrank_rootSpace_zero_eq_finrank_cartan H
  have hroot_sum : ∑ α ∈ S.filter (fun α ↦ α ∈ H.root),
      Module.finrank K (rootSpace H (α : H → K)) =
      ({α : H.root | α.val x = 0} : Set H.root).ncard := by
    rw [Finset.sum_congr rfl fun α hα ↦ IsKilling.finrank_rootSpace_eq_one α
          (H.isNonZero_coe_root ⟨α, (Finset.mem_filter.mp hα).2⟩),
      Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun α hα ↦ ⟨α, (Finset.mem_filter.mp hα).2⟩)
      (fun α hα ↦ by simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun α hα ↦ ⟨α.val, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hα⟩, α.property⟩,
          Subtype.eta α α.property⟩)
  have hneg_val : ∀ α : H.root, (P.reflectionPerm α α).val x = -(α.val x) := fun α ↦ by
    have hroot : P.root (P.reflectionPerm α α) = -P.root α := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    exact congrArg (fun f : Dual K H ↦ f x) hroot
  have hpos_neg : ({α : H.root | α.val x = 0} : Set H.root) =
      sl2ZeroPosRoots b x ∪ {α : H.root | ¬ b.IsPos α ∧ α.val x = 0} := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_union, mem_sl2ZeroPosRoots_iff]; tauto
  have hdisj : Disjoint (sl2ZeroPosRoots b x) {α : H.root | ¬ b.IsPos α ∧ α.val x = 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have himg : (fun α : H.root ↦ P.reflectionPerm α α) '' sl2ZeroPosRoots b x =
      {α : H.root | ¬ b.IsPos α ∧ α.val x = 0} := by
    ext α; constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨fun hp ↦ (TauCeti.mem_negRoots P b β).mp
          ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b β).mp hp) hβ.1,
        by rw [hneg_val, hβ.2, neg_zero]⟩
    · rintro ⟨hneg, hx0⟩
      exact ⟨P.reflectionPerm α α,
        ⟨(TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b α).mpr
            ((TauCeti.mem_negRoots P b α).mpr hneg), by rw [hneg_val, hx0, neg_zero]⟩,
        TauCeti.reflectionPerm_self_involutive P α⟩
  rw [finrank_sl2GradeSubmodule_eq_sum, ← Finset.sum_filter_add_sum_filter_not S (· ∈ H.root),
    add_comm, hnonroot, hroot_sum, hpos_neg,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← himg,
    Set.ncard_image_of_injective _ (TauCeti.reflectionPerm_self_involutive P).injective, two_mul]

variable (H) in
/-- **Dimension of `𝔤_{1/2}`**: for any Cartan element `x ∈ H`, the dimension of `𝔤_{1/2}` is the
number of roots taking value `1/2` on `x`. -/
theorem sl2Grading_finrank_half_eq (x : H) :
    Module.finrank K (sl2GradeSubmodule x (2⁻¹ : K)) = (sl2HalfRoots H x).ncard := by
  classical
  rw [finrank_sl2GradeSubmodule_eq_sum]
  have hnz : ∀ α : Weight K H L, α x = (2⁻¹ : K) → α.IsNonZero := fun α hα h0 ↦
    inv_ne_zero (two_ne_zero (α := K)) (hα.symm.trans (by simp [h0]))
  rw [Finset.sum_congr rfl fun α hα ↦
      IsKilling.finrank_rootSpace_eq_one α (hnz α (Finset.mem_filter.mp hα).2),
    Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  refine Finset.card_bij
    (fun α hα ↦ ⟨α, by simpa [LieSubalgebra.root] using hnz α (Finset.mem_filter.mp hα).2⟩)
    (fun α hα ↦ by
      simp only [Set.mem_toFinset, mem_sl2HalfRoots_iff]; exact (Finset.mem_filter.mp hα).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun α hα ↦ ⟨α.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hα⟩,
      Subtype.eta α α.property⟩)

/-- **Evenness of `#Δ_{1/2}`**: the number of `1/2`-roots attached to an `sl₂`-triple
`(2 • x, e, f)` is even. -/
theorem sl2Grading_even_card_halfRoots {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Even (sl2HalfRoots H x).ncard :=
  sl2Grading_finrank_half_eq H x ▸ sl2Grading_even_finrank_half t

/-- **Centralizer-rank parity law**: `dim H + dim 𝔤^f` is even for any `sl₂`-triple
`(2 • x, e, f)` with `x ∈ H`. -/
theorem sl2Grading_even_rank_add_centralizer {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Even (Module.finrank K H + Module.finrank K (centralizerSubmodule K f)) := by
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  obtain ⟨k, hk⟩ := sl2Grading_even_finrank_half t
  rw [sl2Grading_finrank_centralizer t, sl2Grading_finrank_zero_eq b x, hk]
  exact ⟨Module.finrank K H + (sl2ZeroPosRoots b x).ncard + k, by omega⟩

/-- **Signed centralizer-rank parity law**: `3 · dim H - dim 𝔤^f` is an even integer for any
`sl₂`-triple `(2 • x, e, f)` with `x ∈ H`. -/
theorem sl2Grading_even_three_mul_rank_sub_centralizer {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Even (3 * (Module.finrank K H : ℤ) - (Module.finrank K (centralizerSubmodule K f) : ℤ)) := by
  obtain ⟨m, hm⟩ := sl2Grading_even_rank_add_centralizer t
  have hcast : (Module.finrank K H : ℤ) + (Module.finrank K (centralizerSubmodule K f) : ℤ) =
      (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
  exact ⟨2 * (Module.finrank K H : ℤ) - (m : ℤ), by omega⟩

end RootDecomposition

/-! ### Balanced half-root partitions and even-function product invariance -/

section BalancedHalfRoots

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

private def halfRestrictSet (x : H) (f : L) (ψ : cartanCentralizer H f → K) : Set H.root :=
  {α : H.root | α ∈ sl2HalfRoots H x ∧ (fun h' : cartanCentralizer H f ↦ α.val h'.val) = ψ}

private def halfRestrictSubmodule (x : H) (f : L) (ψ : cartanCentralizer H f → K) :
    Submodule K (sl2GradeSubmodule x (2⁻¹ : K)) :=
  (⨆ α : halfRestrictSet x f ψ, (rootSpace H (α.val.val : H → K)).toSubmodule).comap
    (sl2GradeSubmodule x (2⁻¹ : K)).subtype

private theorem map_subtype_halfRestrictSubmodule (x : H) (f : L)
    (ψ : cartanCentralizer H f → K) :
    (halfRestrictSubmodule x f ψ).map (sl2GradeSubmodule x (2⁻¹ : K)).subtype =
      ⨆ α : halfRestrictSet x f ψ, (rootSpace H (α.val.val : H → K)).toSubmodule := by
  rw [halfRestrictSubmodule, Submodule.map_comap_subtype, inf_eq_right]
  refine iSup_le fun α v hv ↦ ?_
  rw [mem_sl2GradeSubmodule_iff, ← (mem_sl2HalfRoots_iff H x).mp α.property.1]
  exact (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hv) x

private theorem iSup_halfRestrictSubmodule_eq_top (x : H) (f : L) :
    ⨆ ψ : cartanCentralizer H f → K, halfRestrictSubmodule x f ψ = ⊤ := by
  apply Submodule.map_injective_of_injective (sl2GradeSubmodule x (2⁻¹ : K)).injective_subtype
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_iSup]
  simp_rw [map_subtype_halfRestrictSubmodule]
  refine le_antisymm (iSup_le fun _ ↦ iSup_le fun α v hv ↦ by
    rw [mem_sl2GradeSubmodule_iff, ← (mem_sl2HalfRoots_iff H x).mp α.property.1]
    exact (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hv) x) ?_
  rw [sl2GradeSubmodule_eq_biSup_rootSpace]
  refine iSup₂_le fun α hα ↦ ?_
  have hnz : α.IsNonZero := fun h0 ↦
    inv_ne_zero (two_ne_zero (α := K)) (hα.symm.trans (by simp [h0]))
  let α' : H.root := ⟨α, by simpa [LieSubalgebra.root] using hnz⟩
  exact le_iSup_of_le (fun h' : cartanCentralizer H f ↦ α'.val h'.val)
    (le_iSup_of_le (⟨α', hα, rfl⟩ : halfRestrictSet x f _) le_rfl)

private theorem lie_eq_smul_of_mem_halfRestrictSubmodule (x : H) (f : L)
    (ψ : cartanCentralizer H f → K) {u : sl2GradeSubmodule x (2⁻¹ : K)}
    (hu : u ∈ halfRestrictSubmodule x f ψ) (h' : cartanCentralizer H f) :
    ⁅(h'.val : L), (u : L)⁆ = ψ h' • (u : L) := by
  refine Submodule.iSup_induction (motive := fun w ↦ ⁅(h'.val : L), w⁆ = ψ h' • w)
    (fun α : halfRestrictSet x f ψ ↦ (rootSpace H (α.val.val : H → K)).toSubmodule)
    hu (fun α w hw ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, smul_add])
  rw [← congrFun α.property.2 h']
  exact (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hw) h'.val

private theorem sl2HalfSymplecticForm_eq_zero_of_mem_halfRestrictSubmodule (x : H) (f : L)
    {ψ φ : cartanCentralizer H f → K} (hφ : φ ≠ -ψ)
    {u v : sl2GradeSubmodule x (2⁻¹ : K)}
    (hu : u ∈ halfRestrictSubmodule x f ψ) (hv : v ∈ halfRestrictSubmodule x f φ) :
    sl2HalfSymplecticForm x f u v = 0 := by
  obtain ⟨h', hh'⟩ : ∃ h' : cartanCentralizer H f, ψ h' + φ h' ≠ 0 := by
    by_contra! hall; exact hφ (funext fun h' ↦ eq_neg_of_add_eq_zero_right (hall h'))
  have hskew := sl2HalfSymplecticForm_ad_skew h'.property u v
  have hu' : (⟨⁅(h'.val : L), (u : L)⁆,
      lie_mem_sl2GradeSubmodule_of_mem_cartan x h'.val (2⁻¹ : K) u.property⟩ :
      sl2GradeSubmodule x (2⁻¹ : K)) = ψ h' • u :=
    Subtype.ext (lie_eq_smul_of_mem_halfRestrictSubmodule x f ψ hu h')
  have hv' : (⟨⁅(h'.val : L), (v : L)⁆,
      lie_mem_sl2GradeSubmodule_of_mem_cartan x h'.val (2⁻¹ : K) v.property⟩ :
      sl2GradeSubmodule x (2⁻¹ : K)) = φ h' • v :=
    Subtype.ext (lie_eq_smul_of_mem_halfRestrictSubmodule x f φ hv h')
  rw [hu', hv', map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← add_mul] at hskew
  exact (mul_eq_zero.mp hskew).resolve_left hh'

private theorem exists_partner_halfRestrict {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) {ψ : cartanCentralizer H f → K}
    {u : sl2GradeSubmodule x (2⁻¹ : K)} (hu : u ∈ halfRestrictSubmodule x f ψ) (hu0 : u ≠ 0) :
    ∃ w ∈ halfRestrictSubmodule x f (-ψ), sl2HalfSymplecticForm x f u w ≠ 0 := by
  obtain ⟨w, hw, hwu⟩ :=
    (sl2HalfSymplecticForm_nondegenerate t).exists_mem_apply_ne_zero_of_iSup_eq_top
      neg_involutive (iSup_halfRestrictSubmodule_eq_top x f)
      (fun _ _ hab _ ha _ hb ↦
        sl2HalfSymplecticForm_eq_zero_of_mem_halfRestrictSubmodule x f hab ha hb) hu hu0
  exact ⟨w, hw, fun h ↦ hwu (by rw [← (sl2HalfSymplecticForm_isAlt x f).neg_eq u w, h, neg_zero])⟩

private theorem finrank_halfRestrictSubmodule_eq_ncard (x : H) (f : L)
    (ψ : cartanCentralizer H f → K) :
    Module.finrank K (halfRestrictSubmodule x f ψ) =
      ({α : H.root | α ∈ sl2HalfRoots H x ∧
        (fun h' : cartanCentralizer H f ↦ α.val h'.val) = ψ}).ncard := by
  classical
  have hindep : iSupIndep fun α : halfRestrictSet x f ψ ↦
      (rootSpace H (α.val.val : H → K)).toSubmodule :=
    (TauCeti.isInternal_rootSpace H).submodule_iSupIndep.comp
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  rw [← Submodule.finrank_map_subtype_eq (sl2GradeSubmodule x (2⁻¹ : K)),
    map_subtype_halfRestrictSubmodule, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
  simp only [LieSubmodule.finrank_toSubmodule]
  rw [Finset.sum_congr rfl fun α _ ↦
      IsKilling.finrank_rootSpace_eq_one α.val.val (H.isNonZero_coe_root α.val),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rfl

/-- **Symmetry of `𝔥^f`-restriction multiplicities on `Δ_{1/2}`**: for every linear functional
`ψ : 𝔥^f → K`, the number of `1/2`-roots restricting to `ψ` on `𝔥^f` equals the number restricting
to `-ψ`. -/
theorem sl2Grading_ncard_halfRoots_restrict_eq_neg {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) (ψ : cartanCentralizer H f → K) :
    ({α : H.root | α ∈ sl2HalfRoots H x ∧
        (fun h' : cartanCentralizer H f ↦ α.val h'.val) = ψ}).ncard =
      ({α : H.root | α ∈ sl2HalfRoots H x ∧
        (fun h' : cartanCentralizer H f ↦ α.val h'.val) = -ψ}).ncard := by
  rw [← finrank_halfRestrictSubmodule_eq_ncard, ← finrank_halfRestrictSubmodule_eq_ncard]
  have hle : ∀ φ : cartanCentralizer H f → K,
      Module.finrank K (halfRestrictSubmodule x f φ) ≤
        Module.finrank K (halfRestrictSubmodule x f (-φ)) := fun φ ↦ by
    let Φ : halfRestrictSubmodule x f φ →ₗ[K] Module.Dual K (halfRestrictSubmodule x f (-φ)) :=
      (sl2HalfSymplecticForm x f).compl₁₂ (halfRestrictSubmodule x f φ).subtype
        (halfRestrictSubmodule x f (-φ)).subtype
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
      obtain ⟨w, hw, huw⟩ := exists_partner_halfRestrict t u.property (fun h ↦ hu0 (Subtype.ext h))
      exact huw (congrArg (fun g : Module.Dual K (halfRestrictSubmodule x f (-φ)) ↦ g ⟨w, hw⟩) hu)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans Subspace.dual_finrank_eq.le
  have hrev := hle (-ψ); rw [neg_neg] at hrev
  exact le_antisymm (hle ψ) hrev

/-- **Evenness of the zero-restriction fiber in `Δ_{1/2}`**: the number of `1/2`-roots vanishing
on `𝔥^f` is even. -/
theorem sl2Grading_even_ncard_halfRoots_restrict_zero {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    Even ({α : H.root | α ∈ sl2HalfRoots H x ∧
        (fun h' : cartanCentralizer H f ↦ α.val h'.val) = 0}).ncard := by
  rw [← finrank_halfRestrictSubmodule_eq_ncard]
  set W₀ := halfRestrictSubmodule x f 0
  have hAlt : ((sl2HalfSymplecticForm x f).restrict W₀).IsAlt :=
    fun u ↦ sl2HalfSymplecticForm_isAlt x f u.val
  refine hAlt.even_finrank (hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_)
  by_contra hu0
  obtain ⟨w, hw, huw⟩ := exists_partner_halfRestrict t u.property (fun h ↦ hu0 (Subtype.ext h))
  exact huw (hu ⟨w, by simpa [W₀] using hw⟩)

private theorem exists_balanced_half_finset {ι A : Type*} [DecidableEq A]
    [AddCommGroup A] (h2 : ∀ a : A, a + a = 0 → a = 0) (res : ι → A) (T : Finset ι)
    (hneg : ∀ a : A, (T.filter fun α ↦ res α = a).card = (T.filter fun α ↦ res α = -a).card)
    (hzero : Even (T.filter fun α ↦ res α = 0).card) :
    ∃ (S : Finset ι) (σ : ι → ι),
      S ⊆ T ∧ 2 * S.card = T.card ∧ (∀ α ∈ S, σ α ∈ T ∧ σ α ∉ S) ∧
        Set.InjOn σ (S : Set ι) ∧ ∀ α ∈ S, res (σ α) = -res α := by
  classical
  have card_er : ∀ (s : Finset ι) (x : ι),
      (s.erase x).card = s.card - if x ∈ s then 1 else 0 := fun s x ↦ by
    by_cases hx : x ∈ s <;> simp [hx, Finset.card_erase_of_mem]
  induction hN : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨α₀, hα₀⟩
    · exact ⟨∅, id, Finset.empty_subset _, by simp [← hN], by simp, by simp, by simp⟩
    obtain ⟨β₀, hβ₀T, hβα, hresβ⟩ : ∃ β₀ ∈ T, β₀ ≠ α₀ ∧ res β₀ = -res α₀ := by
      by_cases ha0 : res α₀ = 0
      · have : 0 < (T.filter fun α ↦ res α = 0).card :=
          Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨hα₀, ha0⟩⟩
        obtain ⟨k, hk⟩ := hzero
        obtain ⟨β₀, hβ₀f, hne⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (T.filter fun α ↦ res α = 0).card) α₀
        exact ⟨β₀, (Finset.mem_filter.mp hβ₀f).1, hne,
          by rw [(Finset.mem_filter.mp hβ₀f).2, ha0, neg_zero]⟩
      · obtain ⟨β₀, hβ₀f⟩ := Finset.card_pos.mp (by
          rw [← hneg (res α₀)]; exact Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨hα₀, rfl⟩⟩)
        obtain ⟨hβ₀T, hβ₀r⟩ := Finset.mem_filter.mp hβ₀f
        exact ⟨β₀, hβ₀T, fun heq ↦ by
          rw [heq] at hβ₀r; exact ha0 (h2 _ (by nth_rw 1 [hβ₀r]; exact neg_add_cancel _)), hβ₀r⟩
    set T' := (T.erase α₀).erase β₀
    have hcardT' : T'.card + 2 = T.card := by
      have h1 : (T.erase α₀).card + 1 = T.card := Finset.card_erase_add_one hα₀
      have h2' : T'.card + 1 = (T.erase α₀).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hβα, hβ₀T⟩)
      omega
    have hfib_er : ∀ a : A, (T'.filter fun α ↦ res α = a).card =
        (T.filter fun α ↦ res α = a).card -
          (if res α₀ = a then 1 else 0) - (if res β₀ = a then 1 else 0) := fun a ↦ by
      have heq : T'.filter (fun α ↦ res α = a) =
          ((T.filter fun α ↦ res α = a).erase α₀).erase β₀ := by
        ext α; simp only [T', Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, card_er, card_er]; simp [hα₀, hβ₀T, hβα]
    have hneg' : ∀ a : A,
        (T'.filter fun α ↦ res α = a).card = (T'.filter fun α ↦ res α = -a).card := fun a ↦ by
      rw [hfib_er a, hfib_er (-a), hneg a, hresβ]; simp only [neg_eq_iff_eq_neg, neg_neg]; omega
    have hzero' : Even (T'.filter fun α ↦ res α = 0).card := by
      rw [hfib_er 0, hresβ]; obtain ⟨k, hk⟩ := hzero
      by_cases ha0 : res α₀ = 0
      · have : 0 < (T.filter fun α ↦ res α = 0).card :=
          Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨hα₀, ha0⟩⟩
        simp only [ha0, neg_zero, ↓reduceIte]; exact ⟨k - 1, by omega⟩
      · simp only [ha0, show -res α₀ ≠ 0 by simp [ha0], ↓reduceIte, Nat.sub_zero]; exact ⟨k, hk⟩
    obtain ⟨S', σ', hS'sub, hS'card, hS'mem, hS'inj, hS'neg⟩ :=
      ih T'.card (by omega) T' hneg' hzero' rfl
    have hT'sub : T' ⊆ T := (Finset.erase_subset β₀ _).trans (Finset.erase_subset α₀ T)
    have hα₀_notT' : α₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hβ₀_notT' : β₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hα₀_notS' : α₀ ∉ S' := fun h ↦ hα₀_notT' (hS'sub h)
    let σ : ι → ι := fun α ↦ if α = α₀ then β₀ else σ' α
    have hσ : ∀ {α}, α ∈ S' → σ α = σ' α := fun h ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ h) hα₀_notS'
    refine ⟨insert α₀ S', σ, Finset.insert_subset hα₀ (hS'sub.trans hT'sub),
      by rw [Finset.card_insert_of_notMem hα₀_notS']; omega, ?_, ?_, ?_⟩
    · intro α hα
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · exact ⟨by simp [σ, hβ₀T], fun hm ↦ by
          simp only [σ, ↓reduceIte, Finset.mem_insert] at hm
          exact hm.elim hβα fun h ↦ hβ₀_notT' (hS'sub h)⟩
      · rw [hσ hα']
        exact ⟨hT'sub (hS'mem α hα').1, fun hm ↦
          (Finset.mem_insert.mp hm).elim (fun h ↦ hα₀_notT' (h ▸ (hS'mem α hα').1))
            (hS'mem α hα').2⟩
    · intro α₁ hα₁ α₂ hα₂ hσeq
      simp only [Finset.mem_coe, Finset.mem_insert] at hα₁ hα₂
      rcases hα₁ with h1 | hα₁' <;> rcases hα₂ with h2 | hα₂'
      · exact h1.trans h2.symm
      · rw [h1, hσ hα₂'] at hσeq
        exact absurd ((by simpa [σ] using hσeq) ▸ (hS'mem α₂ hα₂').1) hβ₀_notT'
      · rw [h2, hσ hα₁'] at hσeq
        exact absurd ((by simpa [σ] using hσeq.symm) ▸ (hS'mem α₁ hα₁').1) hβ₀_notT'
      · rw [hσ hα₁', hσ hα₂'] at hσeq; exact hS'inj hα₁' hα₂' hσeq
    · intro α hα
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · simp [σ, hresβ]
      · rw [hσ hα']; exact hS'neg α hα'

/-- **Existence of a balanced half-root partition of `Δ_{1/2}`**: there exist a subset
`S ⊆ Δ_{1/2}` of half the cardinality and an injection `σ : S → Δ_{1/2} \ S` such that
`(σ α)(h') = -α(h')` for every `α ∈ S` and every `h' ∈ H` centralizing `f`. -/
theorem sl2Grading_exists_balanced_halfRoots {x : H} {e f : L}
    (t : IsSl2Triple ((2 : K) • (x : L)) e f) :
    ∃ (S : Finset H.root) (σ : H.root → H.root),
      (S : Set H.root) ⊆ sl2HalfRoots H x ∧ 2 * S.card = (sl2HalfRoots H x).ncard ∧
        (∀ α ∈ S, σ α ∈ sl2HalfRoots H x ∧ σ α ∉ S) ∧ Set.InjOn σ (S : Set H.root) ∧
        (∀ α ∈ S, ∀ h' : H, ⁅f, (h' : L)⁆ = 0 → (σ α).val h' = -(α.val h')) := by
  classical
  let res : H.root → (cartanCentralizer H f → K) := fun α h' ↦ α.val h'.val
  have h2 : ∀ a : cartanCentralizer H f → K, a + a = 0 → a = 0 := fun a ha ↦
    funext fun h' ↦ (mul_eq_zero.mp (by rw [two_mul]; exact congrFun ha h')).resolve_left
      (two_ne_zero (α := K))
  have hfib : ∀ ψ : cartanCentralizer H f → K,
      ((sl2HalfRootsFinset H x).filter fun α ↦ res α = ψ).card =
        ({α : H.root | α ∈ sl2HalfRoots H x ∧
          (fun h' : cartanCentralizer H f ↦ α.val h'.val) = ψ}).ncard := fun ψ ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext α; simp [res]
  obtain ⟨S, σ, hsub, hcard, hmem, hinj, hσneg⟩ :=
    exists_balanced_half_finset h2 res (sl2HalfRootsFinset H x)
      (fun ψ ↦ by rw [hfib ψ, hfib (-ψ)]; exact sl2Grading_ncard_halfRoots_restrict_eq_neg t ψ)
      (by rw [hfib 0]; exact sl2Grading_even_ncard_halfRoots_restrict_zero t)
  exact ⟨S, σ, fun α hα ↦ (mem_sl2HalfRootsFinset_iff H x).mp (hsub hα),
    by rwa [card_sl2HalfRootsFinset] at hcard,
    fun α hα ↦ ⟨(mem_sl2HalfRootsFinset_iff H x).mp (hmem α hα).1, (hmem α hα).2⟩, hinj,
    fun α hα h' hh' ↦ congrFun (hσneg α hα) ⟨h', mem_cartanCentralizer_iff.mpr hh'⟩⟩

end BalancedHalfRoots

section BalancedHalfRootProducts

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

private theorem balanced_halfRoots_union_image [DecidableEq H.root] {x : H}
    {S : Finset H.root} {σ : H.root → H.root} (hsub : (S : Set H.root) ⊆ sl2HalfRoots H x)
    (hcard : 2 * S.card = (sl2HalfRoots H x).ncard)
    (hmem : ∀ α ∈ S, σ α ∈ sl2HalfRoots H x ∧ σ α ∉ S) (hinj : Set.InjOn σ (S : Set H.root)) :
    Disjoint S (S.image σ) ∧ S ∪ S.image σ = sl2HalfRootsFinset H x := by
  have hdisj : Disjoint S (S.image σ) := Finset.disjoint_right.mpr fun β hβ hβS ↦ by
    obtain ⟨α, hαS, rfl⟩ := Finset.mem_image.mp hβ; exact (hmem α hαS).2 hβS
  have hunion_sub : S ∪ S.image σ ⊆ sl2HalfRootsFinset H x := fun β hβ ↦ by
    rw [mem_sl2HalfRootsFinset_iff]
    exact (Finset.mem_union.mp hβ).elim (fun h ↦ hsub h) fun h ↦ by
      obtain ⟨α, hαS, rfl⟩ := Finset.mem_image.mp h; exact (hmem α hαS).1
  refine ⟨hdisj, Finset.eq_of_subset_of_card_le hunion_sub ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, ← two_mul, hcard,
    card_sl2HalfRootsFinset]

/-- **Square identity for even functions on a balanced half-root subset**: for any even function
`φ : K → M` into a commutative monoid `M` and any balanced half-subset `(S, σ)` of `Δ_{1/2}`
for `h' ∈ H`, the square of the product over `S` equals the full product over `Δ_{1/2}`. -/
theorem sl2Grading_prod_balanced_halfRoots_sq {M : Type w} [CommMonoid M]
    {x : H} {φ : K → M} (hφ : ∀ c : K, φ (-c) = φ c) (h' : H)
    {S : Finset H.root} {σ : H.root → H.root} (hsub : (S : Set H.root) ⊆ sl2HalfRoots H x)
    (hcard : 2 * S.card = (sl2HalfRoots H x).ncard)
    (hmem : ∀ α ∈ S, σ α ∈ sl2HalfRoots H x ∧ σ α ∉ S) (hinj : Set.InjOn σ (S : Set H.root))
    (hneg : ∀ α ∈ S, (σ α).val h' = -(α.val h')) :
    (∏ α ∈ S, φ (α.val h')) ^ 2 = ∏ α ∈ sl2HalfRootsFinset H x, φ (α.val h') := by
  classical
  obtain ⟨hdisj, hunion⟩ := balanced_halfRoots_union_image hsub hcard hmem hinj
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_image hinj, sq]
  exact congrArg _ (Finset.prod_congr rfl fun α hα ↦ by rw [hneg α hα, hφ])

/-- **Choice-independence of balanced half-root products**: for any even function `φ : K → M` into
a commutative monoid `M` and any two balanced half-subsets `(S₁, σ₁)` and `(S₂, σ₂)` of `Δ_{1/2}`
for `h' ∈ H`, the products `∏ α ∈ S₁, φ (α(h'))` and `∏ α ∈ S₂, φ (α(h'))` are equal. -/
theorem sl2Grading_prod_balanced_halfRoots_eq {M : Type w} [CommMonoid M]
    {x : H} {φ : K → M} (hφ : ∀ c : K, φ (-c) = φ c) (h' : H)
    {S₁ S₂ : Finset H.root} {σ₁ σ₂ : H.root → H.root}
    (hsub₁ : (S₁ : Set H.root) ⊆ sl2HalfRoots H x)
    (hcard₁ : 2 * S₁.card = (sl2HalfRoots H x).ncard)
    (hmem₁ : ∀ α ∈ S₁, σ₁ α ∈ sl2HalfRoots H x ∧ σ₁ α ∉ S₁)
    (hinj₁ : Set.InjOn σ₁ (S₁ : Set H.root)) (hneg₁ : ∀ α ∈ S₁, (σ₁ α).val h' = -(α.val h'))
    (hsub₂ : (S₂ : Set H.root) ⊆ sl2HalfRoots H x)
    (hcard₂ : 2 * S₂.card = (sl2HalfRoots H x).ncard)
    (hmem₂ : ∀ α ∈ S₂, σ₂ α ∈ sl2HalfRoots H x ∧ σ₂ α ∉ S₂)
    (hinj₂ : Set.InjOn σ₂ (S₂ : Set H.root)) (hneg₂ : ∀ α ∈ S₂, (σ₂ α).val h' = -(α.val h')) :
    ∏ α ∈ S₁, φ (α.val h') = ∏ α ∈ S₂, φ (α.val h') := by
  classical
  let cls : H.root → Finset K := fun α ↦ {α.val h', -(α.val h')}
  have hcls_eq : ∀ α β : H.root, cls α = cls β → φ (α.val h') = φ (β.val h') := fun α β h ↦ by
    have hm : α.val h' ∈ cls β := h ▸ Finset.mem_insert_self _ _
    simp only [cls, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with heq | heq <;> simp [heq, hφ]
  have hcls_fiber : ∀ (S : Finset H.root) (σ : H.root → H.root),
      (S : Set H.root) ⊆ sl2HalfRoots H x → 2 * S.card = (sl2HalfRoots H x).ncard →
      (∀ α ∈ S, σ α ∈ sl2HalfRoots H x ∧ σ α ∉ S) → Set.InjOn σ (S : Set H.root) →
      (∀ α ∈ S, (σ α).val h' = -(α.val h')) → ∀ U : Finset K,
        2 * (S.filter fun α ↦ cls α = U).card =
          ((sl2HalfRootsFinset H x).filter fun α ↦ cls α = U).card := by
    intro S σ hsub hcard hmem hinj hneg U
    obtain ⟨hdisj, hunion⟩ := balanced_halfRoots_union_image hsub hcard hmem hinj
    have hclsσ : ∀ α ∈ S, cls (σ α) = cls α := fun α hα ↦ by
      ext c; simp only [cls, hneg α hα, neg_neg, Finset.mem_insert, Finset.mem_singleton]; tauto
    have himg : (S.image σ).filter (fun α ↦ cls α = U) =
        (S.filter fun α ↦ cls α = U).image σ := by
      ext β; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨α, hα, hβ⟩, hU⟩ ↦ ⟨α, ⟨hα, (hclsσ α hα).symm.trans (hβ ▸ hU)⟩, hβ⟩,
        fun ⟨α, ⟨hα, hU⟩, hβ⟩ ↦ ⟨⟨α, hα, hβ⟩, hβ ▸ (hclsσ α hα).trans hU⟩⟩
    rw [← hunion, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      himg, Finset.card_image_of_injOn (hinj.mono fun _ h ↦ (Finset.mem_filter.mp h).1), two_mul]
  rw [← Finset.prod_fiberwise_of_maps_to (t := (sl2HalfRootsFinset H x).image cls)
        (fun α hα ↦ Finset.mem_image_of_mem cls
          ((mem_sl2HalfRootsFinset_iff H x).mpr (hsub₁ hα))),
      ← Finset.prod_fiberwise_of_maps_to (t := (sl2HalfRootsFinset H x).image cls)
        (fun α hα ↦ Finset.mem_image_of_mem cls
          ((mem_sl2HalfRootsFinset_iff H x).mpr (hsub₂ hα)))]
  refine Finset.prod_congr rfl fun U _ ↦ ?_
  have hcard_eq : (S₁.filter fun α ↦ cls α = U).card = (S₂.filter fun α ↦ cls α = U).card := by
    have h1 := hcls_fiber S₁ σ₁ hsub₁ hcard₁ hmem₁ hinj₁ hneg₁ U
    have h2 := hcls_fiber S₂ σ₂ hsub₂ hcard₂ hmem₂ hinj₂ hneg₂ U
    omega
  rcases (S₁.filter fun α ↦ cls α = U).eq_empty_or_nonempty with hempty | ⟨α₀, hα₀⟩
  · have hempty₂ : S₂.filter (fun α ↦ cls α = U) = ∅ :=
      Finset.card_eq_zero.mp (by rw [← hcard_eq, hempty, Finset.card_empty])
    rw [hempty, hempty₂, Finset.prod_empty]
  · have hα₀U : cls α₀ = U := (Finset.mem_filter.mp hα₀).2
    rw [Finset.prod_congr rfl fun α hα ↦
        hcls_eq α α₀ ((Finset.mem_filter.mp hα).2.trans hα₀U.symm),
      Finset.prod_congr rfl fun α hα ↦
        hcls_eq α α₀ ((Finset.mem_filter.mp hα).2.trans hα₀U.symm),
      Finset.prod_const, Finset.prod_const, hcard_eq]

end BalancedHalfRootProducts

end LieAlgebra
